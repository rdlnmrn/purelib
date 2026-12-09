module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Labels
import Purelib.Curves.Superelliptic.Branches.Collars.Labels
import Purelib.Data.Fin.Family

/-! The retained cap lift reads shared vertices through the original common injection. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

namespace Collar.SeparatedBalancedPreparation

open LiftedMeshes.VertexPreparation.Collars (LabelRow)

namespace PreparedCapAt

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
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square} {budget : Fraction.Rational}
  {path : ParameterPath overlaps budget} {polygon : Polygon path} {directions : polygon.CornerDirections}
  {collar : Collar polygon directions} {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat}
  {blockSizes : Nat → Nat} {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes}
  {block : Fin blockCount} {blockSize_eq : collar.count = blockSizes block.val}

/-- Read a common original vertex through this cap's actual stored global lift. -/
theorem labelLift_shared
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (vertex : Fin fineVertices.count) :
    cap.labelLift (Fin.castAdd collar.count vertex) = Fin.castAdd blockTotal vertex :=
  LabelRow.lift_shared cap.subdivisionTail.fillingTail.closureTail.labelledResult.2.1 vertex

end PreparedCapAt

end Collar.SeparatedBalancedPreparation

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
