module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Support
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope
import Purelib.Curves.Superelliptic.Charts.Branch.Cap.Support

/-! # The fixed-slope primitive on the native cap corner bank -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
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

namespace CornerBank

variable {modelSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}

set_option cleanup.letToHave false in
/-- A saved stationary corner lies in the fixed modeling support paid by its original physical cap.

The proof retains the literal face address, saved query and independently
specified observation stage. The physical to model radius comparison pays
the same strict interior gap used by the annular and inner face readers.
-/
public theorem fixedSlope_reading_inside (bank : CornerBank G cap)
    (support : modelSource.FixedSlopeSupport higher) (radiusBound : overlaps.cap.radius * 2 ≤ support.cap.radius)
    (face : Fin cap.triangles.length) (corner : Fin 3) (stage : Nat) :
    support.cap.box.Contains (chartParameter G cap (queries G cap bank face corner) stage) := by
  have gap := overlaps.cap.strict_support_of_twice_radius_le support.cap radiusBound
  exact chartParameter_inside_support G cap (queries G cap bank face corner) gap.1 gap.2 stage

end CornerBank
end FaceQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
