module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.RowSeam.OuterQueries
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters.RowSeam
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Observations
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Rat.Fraction

/-! Containment of the original outer row-contact query samples in the retained cap box. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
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
/-- Both original outer samples on a signed row contact lie in the same retained cap square.

Each entry is the actual annular query obtained from its own retained
face and stationary corner. Its original fibre is exactly one, so the
corresponding strip containment theorem applies at every sample stage.
-/
public theorem row_outer_in_cap (queries : CornerQueries G cap)
    (index : Fin G.collar.count) (firstStage lastStage : Nat) :
    let outer := rowOuterQueries G cap queries index
    overlaps.cap.box.Contains (outer.1.2.2.input.sample firstStage) ∧
      overlaps.cap.box.Contains (outer.2.2.2.input.sample lastStage) := by
  let outer := rowOuterQueries G cap queries index
  let positive := G.polygon.joinedReadings_pos.trans_eq G.collar.count_eq.symm
  let next := Successor.cyclicSuccessor positive index
  let zero : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1 := ⟨by decide, by decide⟩
  let one : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1 := ⟨by decide, by decide⟩
  have firstClocks : outer.1.1.val.val = (1, 1) :=
    (congrArg Subtype.val outer.1.1.property).trans (AnnularQuery.second_target_corner_parameters G cap index zero)
  have lastClocks : outer.2.1.val.val = (0, 1) :=
    (congrArg Subtype.val outer.2.1.property).trans
      (AnnularQuery.final_fan_source_corner_parameters G cap next zero one)
  exact ⟨outer.1.2.2.outer_inside (congrArg Prod.snd firstClocks) firstStage,
    outer.2.2.2.outer_inside (congrArg Prod.snd lastClocks) lastStage⟩

end FaceQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
