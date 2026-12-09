module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.RowSeamOuterBudget.Selection
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction

/-! Read back both paid samples of the original outer row-contact comparison. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Gaussian.Equivalence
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

set_option cleanup.letToHave false in
/-- The two actual outer corner parameters meet the paid tolerance at every pair of later stages.

The signed face owners, stationary clocks and original sample indices
are the same ones the native row contact and corner bank retain.
-/
public theorem row_outer_samples_paid (queries : CornerQueries G cap)
    (index : Fin G.collar.count)
    {firstStart lastStart : Nat} {target : Fraction.Rational}
    (payment :
      let outer := rowOuterQueries G cap queries index
      Comparison outer.1.2.2.input.toApproximation outer.2.2.2.input.toApproximation
        firstStart lastStart target)
    {firstStage lastStage : Nat}
    (firstLater : payment.leftIndex ≤ firstStage) (lastLater : payment.rightIndex ≤ lastStage) :
    let contact := PreparedCapAt.rowContact G cap index
    normSq (chartParameter G cap (queries contact.left.source contact.left.last) firstStage -
      chartParameter G cap (queries contact.right.source contact.right.first) lastStage) < target := by
  intro contact
  have read := row_outer_parameters G cap queries index firstStage lastStage
  rw [read.1, read.2]
  exact payment.close firstLater lastLater

end FaceQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
