module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Indexed.Endpoints
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Labels
import Purelib.Geometry.Rational.Polygon.Collar.Strip.Parameters.Refinement
import Purelib.Data.Fin.Product.Code
import Purelib.Tactic.QuotientFreeOmega

/-! Identical parent clocks on the radial side between two successive annular fan children. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Product
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Geometry.Rational.Polygon.Collar
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

/-- Closed statement that successive retained fan faces agree on their common radial side. -/
@[expose] public def FanSeamParametersStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Purelib.Geometry.Rational.Box}
    {overlaps : BranchOverlaps cycle start square} {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count) (fan : Fin cap.interior)
    (time : Fraction.Rational)
    (oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1)
    (reversedUnit : 0 ≤ 1 - time ∧ 1 - time ≤ 1),
    (annularParameters G cap ⟨index, fan.castSucc.castSucc⟩ 1 (1 - time) oneUnit reversedUnit).val =
      (annularParameters G cap ⟨index, fan.succ.castSucc⟩ (1 - time) 1 reversedUnit oneUnit).val

set_option cleanup.letToHave false in
/-- Successive retained fan faces use the same clocks on their common radial side.

The fan order reverses the original adjacent dyadic intervals of the
same row. The two directed sides use opposite clocks while reading the
same exact normalized shared endpoint.
-/
public theorem fan_seam_parameters : FanSeamParametersStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap index fan time oneUnit
    reversedUnit
  let outer := cap.subdivisionTail
  let polygon := G.polygon
  let collar := G.collar
  let native (child : Fin (cap.interior + 1)) :=
    BoundaryCurve.OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
      (cap.interior + 1) cap.stages.interior.property outer.indexed.val outer.indexed.property (Code.encode index child)
  let first := native fan.castSucc.rev
  let last := native fan.succ.rev
  have firstIndex := BoundaryCurve.OuterSubdivision.entryAtCode_indices polygon collar.count collar.count_eq
    (cap.interior + 1) cap.stages.interior.property outer.indexed.val outer.indexed.property index fan.castSucc.rev
  have lastIndex := BoundaryCurve.OuterSubdivision.entryAtCode_indices polygon collar.count collar.count_eq
    (cap.interior + 1) cap.stages.interior.property outer.indexed.val outer.indexed.property index fan.succ.rev
  have sameRow : last.parent.index = first.parent.index := Fin.ext (lastIndex.1.trans firstIndex.1.symm)
  have consecutive : fan.succ.rev.val + 1 = fan.castSucc.rev.val := by
    change cap.interior + 1 - (fan.val + 1 + 1) + 1 = cap.interior + 1 - (fan.val + 1)
    have bound := fan.isLt
    omega0
  have next : last.index.val + 1 = first.index.val :=
    ((congrArg (fun i => i + 1) lastIndex.2).trans consecutive).trans firstIndex.2.symm
  have common := last.right_eq_left_of_adjacent first sameRow next
  have firstRead := annularParameters_fan G cap index fan.castSucc 1 (1 - time) oneUnit reversedUnit
  have lastRead := annularParameters_fan G cap index fan.succ (1 - time) 1 reversedUnit oneUnit
  have shared : outerTriangleParameters first.left first.right 1 (1 - time) =
      outerTriangleParameters last.left last.right (1 - time) 1 :=
    (congrArg (fun middle => outerTriangleParameters middle first.right 1 (1 - time)) common.symm).trans
      (outerTriangleParameters_seam last.left last.right first.right time).symm
  exact firstRead.trans (shared.trans lastRead.symm)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
