module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters.RowSeam
import Purelib.Data.Fin.Cyclic.Successor
public import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Data.Rat.Fraction

/-! Native contact of the two original retained outer row parameters. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Geometry.Rational.Polygon
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

/-- Closed statement that saved outer annular queries meet at the same native row join with equal fibre. -/
@[expose] public def RowContactParametersStatement : Prop :=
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
    (index : Fin G.collar.count)
    (zero : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (one : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1)
    (first : AnnularQuery G cap ⟨index, Fin.last (cap.interior + 1)⟩ 0 0 zero zero)
    (last :
      let positive := G.polygon.joinedReadings_pos.trans_eq
        G.collar.count_eq.symm
      AnnularQuery G cap ⟨Successor.cyclicSuccessor positive index, (Fin.last cap.interior).castSucc⟩
        1 0 one zero),
    let polygon := G.polygon
    let collar := G.collar
    let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
    let next := Successor.cyclicSuccessor positive index
    Boundary.Contact polygon.joinedReadings_pos
      (Fin.cast collar.count_eq index) (Fin.cast collar.count_eq next) first.1.val.val.1 last.1.val.val.1 ∧
      first.1.val.val.2 = last.1.val.val.2

set_option cleanup.letToHave false in
/-- The actual saved outer annular queries meet at the same native row join and have equal fibre.

The original outgoing second face reaches time one, and the cyclic
successor's final fan starts at time zero. Their unchanged fibres are one.
-/
public theorem row_contact_parameters : RowContactParametersStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap index zero one first last
  let polygon := G.polygon
  let collar := G.collar
  let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  let next := Successor.cyclicSuccessor positive index
  let firstIndex := Fin.cast collar.count_eq index
  let lastIndex := Fin.cast collar.count_eq next
  have castNext {m n : Nat} (same : m = n) (posM : 0 < m) (posN : 0 < n) (i : Fin m) :
      Fin.cast same (Successor.cyclicSuccessor posM i) =
        Successor.cyclicSuccessor posN (Fin.cast same i) := by
    cases same
    rfl
  have consecutive : Successor.cyclicSuccessor polygon.joinedReadings_pos firstIndex = lastIndex :=
    (castNext collar.count_eq positive polygon.joinedReadings_pos index).symm
  have firstClocks : first.1.val.val = (1, 1) :=
    (congrArg Subtype.val first.1.property).trans (second_target_corner_parameters G cap index zero)
  have lastClocks : last.1.val.val = (0, 1) :=
    (congrArg Subtype.val last.1.property).trans (final_fan_source_corner_parameters G cap next zero one)
  exact ⟨.inr (.inl ⟨consecutive, congrArg Prod.fst firstClocks, congrArg Prod.fst lastClocks⟩),
    (congrArg Prod.snd firstClocks).trans (congrArg Prod.snd lastClocks).symm⟩

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
