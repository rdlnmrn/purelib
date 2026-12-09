module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecant.Request
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecant
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Nat.Order

/-! # Finite same-stage requests for the original annular fan row -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Product
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Geometry.Rational.Polygon.Collar
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces
open Purelib.Approximation.Rational

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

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
  {requested : Fraction.Rational} {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
  {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

set_option cleanup.letToHave false in
/-- Retain all original fan secant requests once and select their common later stage.

The dependent vector follows the original native fan positions. The
maximum is taken over the same retained requests; no chart sample or
corner bank is rebuilt in this operation.
-/
public def prepareFanSecantRow
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count) (floor : Nat) :
    (requests : DependentVector fun fan : Fin (cap.interior + 1) => FanSecantRequest G cap index fan) ×
      {stage : Nat // floor ≤ stage ∧ ∀ fan, (requests.get fan).stage ≤ stage} := by
  let requests := DependentVector.ofFn fun fan => prepareFanSecantRequest G cap index fan
  let weight (fan : Fin (cap.interior + 1)) (request : FanSecantRequest G cap index fan) := request.stage
  let stage := max floor (requests.maximum weight)
  exact ⟨requests, stage, Nat.Order.le_max_left floor _, fun fan =>
    (DependentVector.get_le_maximum weight requests fan).trans (Nat.Order.le_max_right floor _)⟩

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
