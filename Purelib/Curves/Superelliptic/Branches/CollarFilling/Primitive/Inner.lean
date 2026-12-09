module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Sample
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Geometry.Rational.Polygon.Collar.Strip.Parameters
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Fraction

/-! The exact inner boundary samples of the unchanged second annular face. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon.Collar
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

/-- Closed statement that the second annular face's inner side reads the exact original inner boundary. -/
@[expose] public def SecondInnerSampleStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count) (inner : Fraction.Rational)
    (oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1)
    (unit : 0 ≤ inner ∧ inner ≤ 1)
    (query : AnnularQuery G cap ⟨index, Fin.last (cap.interior + 1)⟩ 1 inner oneUnit unit)
    (stage : Nat),
    query.2.2.input.sample stage =
      Collar.innerPoint G.polygon G.collar
        (Fin.cast G.collar.count_eq index) inner

set_option cleanup.letToHave false in
/-- The unchanged second face's inner side reads the exact original inner boundary at every stage.

Fibre zero removes the outer packet sample. The other retained scalar
clock is the same original time on the inner side of this row.
-/
public theorem second_inner_sample : SecondInnerSampleStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap index inner oneUnit unit
    query stage
  let polygon := G.polygon
  let collar := G.collar
  let position := Fin.cast collar.count_eq index
  let start := Collar.innerPoint polygon collar position query.1.val.val.1
  let direction :=
    (query.2.1.readings.overlap (BoundaryCurve.row polygon position)).input.sample stage - start
  have original : query.1.val.val = (inner, 0) :=
    (congrArg (fun pair : {pair : Fraction.Rational × Fraction.Rational //
      (0 ≤ pair.1 ∧ pair.1 ≤ 1) ∧ (0 ≤ pair.2 ∧ pair.2 ≤ 1)} => pair.val) query.1.property).trans
      ((annularParameters_second G cap index 1 inner oneUnit unit).trans (stripParameters_inner inner))
  have first : start = Collar.innerPoint polygon collar position inner :=
    congrArg (Collar.innerPoint polygon collar position) (congrArg Prod.fst original)
  have second : query.1.val.val.2 = 0 := congrArg Prod.snd original
  exact (query.2.2.sample stage).trans
    ((congrArg (Affine.line start direction) second).trans ((Affine.line_zero start direction).trans first))

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
