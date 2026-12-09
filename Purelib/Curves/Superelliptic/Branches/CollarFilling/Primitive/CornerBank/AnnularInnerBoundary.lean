module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.InnerBoundary.Parameter
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.Annular
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Inner.Attachment

/-! Stationary samples of the retained annular boundary against the inner filling. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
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
    {square : Purelib.Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

namespace FaceQuery

namespace CornerBank

set_option cleanup.letToHave false in
/-- The original annular inner side reaches the exact native filling endpoints.

Both stationary samples come from the saved corner bank on the same annular
face. The filling side uses its original host and the complementary clock.
-/
public theorem annular_innerBoundary_samples (bank : CornerBank G cap)
    (row : Fin G.collar.count)
    (owner : cap.InnerBoundarySource (Fin.cast G.collar.count_eq row))
    (stage : Nat) :
    let face := cap.annularIndex row (Fin.last (cap.interior + 1))
    chartParameter G cap (queries G cap bank face 1) stage =
        PreparedCapAt.InnerBoundarySource.point cap owner 0 ∧
      chartParameter G cap (queries G cap bank face 2) stage =
        PreparedCapAt.InnerBoundarySource.point cap owner 1 := by
  let face := Fin.last (cap.interior + 1)
  let zero : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1 := by decide
  let one : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1 := by decide
  have start := chartParameter_annular G cap bank row face 1 stage
  have finish := chartParameter_annular G cap bank row face 2 stage
  let first := prepareAnnular G cap ⟨row, face⟩ 1 0 one zero
  let last := prepareAnnular G cap ⟨row, face⟩ 1 1 one one
  exact ⟨start.trans (AnnularQuery.second_filling_sample G cap row 0 zero one first owner stage),
    finish.trans (AnnularQuery.second_filling_sample G cap row 1 one one last owner stage)⟩

end CornerBank

end FaceQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
