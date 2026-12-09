module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecant.Requests
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecant
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Nat.Order

/-! # Secant requests and common stage of the complete native annulus -/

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

/-- The exact retained values of the original request producer for one annular row. -/
public abbrev FanSecantRow
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (row : Fin G.collar.count) (floor : Nat) :=
  (requests : DependentVector fun fan : Fin (cap.interior + 1) => FanSecantRequest G cap row fan) ×
    {stage : Nat // floor ≤ stage ∧ ∀ fan, (requests.get fan).stage ≤ stage}

/-- The annular secant requests and common stage of every original cap row.

The row and interval indices retain the actual cap and its supplied
observation floor.
-/
@[expose] public def FanSecantBank
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (floor : Nat) : Type _ :=
  (bank : DependentVector fun row => FanSecantRow G cap row floor) ×
    {stage : Nat // floor ≤ stage ∧ ∀ row fan, ((bank.get row).1.get fan).stage ≤ stage}

set_option cleanup.letToHave false in
/-- Pay every saved annular row once and take the latest of their actual requested stages.

Each block is the original native row request produced on its retained
fan intervals. The supplied floor remains paid even in an empty sum,
and the original geometry and stationary query banks stay available.
-/
public def prepareFanSecantBank
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (floor : Nat) : FanSecantBank G cap floor := by
  let bank := DependentVector.ofFn (size := G.collar.count)
    (family := fun row => FanSecantRow G cap row floor) fun row => prepareFanSecantRow G cap row floor
  let weight (row : Fin G.collar.count) (entry : FanSecantRow G cap row floor) :=
    entry.2.val
  let stage := max floor (bank.maximum weight)
  have rowLe (row : Fin G.collar.count) : (bank.get row).2.val ≤ stage :=
    (DependentVector.get_le_maximum weight bank row).trans (Nat.Order.le_max_right floor _)
  exact ⟨bank, stage, Nat.Order.le_max_left floor _, fun row fan =>
    ((bank.get row).2.property.2 fan).trans (rowLe row)⟩

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
