module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.AnnularReadback
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FaceQueries

/-! The native annular sample of an already stored stationary corner query. -/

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

set_option cleanup.letToHave false in
/-- A stored annular corner samples the original query at its exact stationary clocks.

The equality preserves the corner bank's actual annular occurrence and
identifies its recorded query with the original builder's pointwise value.
-/
public theorem chartParameter_annular (bank : CornerBank G cap)
    (index : Fin G.collar.count) (face : Fin (cap.interior + 2))
    (corner : Fin 3) (sampleStage : Nat) :
    let clocks := SourceEdge.cornerClocks corner corner 0
    let units := SourceEdge.cornerClocks_unit corner corner
      (show 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩)
    chartParameter G cap (queries G cap bank (cap.annularIndex index face) corner) sampleStage =
      (prepareAnnular G cap ⟨index, face⟩ clocks.1 clocks.2 units.1 units.2).2.2.input.sample sampleStage := by
  intro clocks units
  let native := cap.annularIndex index face
  let query := queries G cap bank native corner
  let read (input : FaceQuery G cap native clocks.1 clocks.2 units.1 units.2) :=
    (annular G cap index face clocks.1 clocks.2 units.1 units.2 input).2.2.input.sample sampleStage
  have nativeRead := FaceQuery.chartParameter_annular G cap index face clocks.1 clocks.2 units.1 units.2
    query sampleStage
  have savedRead := congrArg read (queries_eq_prepareFace G cap bank native corner)
  have canonical := annular_prepareFace G cap index face clocks.1 clocks.2 units.1 units.2
  have sample := congrArg (fun input : AnnularQuery G cap ⟨index, face⟩ clocks.1 clocks.2 units.1 units.2 =>
    input.2.2.input.sample sampleStage) canonical
  exact nativeRead.trans (savedRead.trans sample)

end CornerBank

end FaceQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
