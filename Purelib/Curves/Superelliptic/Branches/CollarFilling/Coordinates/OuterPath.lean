module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries
public import Purelib.Geometry.Rational.Polygon.Collar.Strip.Parameters.OuterPath

/-! # Native annular readings along the route to a selected outside fan -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational.Polygon.Collar
open Purelib.Polynomial
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable {cycle : lifted.Cycle base} {start : Nat} {overlaps : BranchOverlaps cycle start}
  {requested : Fraction.Rational} {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

namespace AnnularQuery

/-- The first part uses the unchanged second face and the remaining parts use the same chosen fan. -/
@[expose] def innerToOuterFace {interior : Nat} (fan : Fin (interior + 1)) (part : Fin 3) :
    Fin (interior + 2) :=
  Fin.cases (Fin.last (interior + 1)) (fun _ => fan.castSucc) part

/-- A query along the three original strip pieces retains its row, native face and two clocks.

The same selected row owns every strip realization. The final segment uses
the original positive outer side of the chosen fan, at the supplied clock.
-/
@[expose] def InnerToOuterQuery
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (row : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (inward outward : {time : Fraction.Rational // 0 ≤ time ∧ time ≤ 1})
    (part : Fin 3) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) : Type 2 :=
  let clocks := innerToOuterClocks inward.val outward.val part time
  let bounds := innerToOuterClocks_unit inward.property outward.property part unit
  AnnularQuery G cap ⟨row, innerToOuterFace fan part⟩ clocks.1 clocks.2 bounds.1 bounds.2

/-- Prepare the actual annular query at a unit clock of the chosen part. -/
def prepareInnerToOuter
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (row : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (inward outward : {time : Fraction.Rational // 0 ≤ time ∧ time ≤ 1})
    (part : Fin 3) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    InnerToOuterQuery G cap row fan inward outward part time unit :=
  let clocks := innerToOuterClocks inward.val outward.val part time
  let bounds := innerToOuterClocks_unit inward.property outward.property part unit
  prepareAnnular G cap ⟨row, innerToOuterFace fan part⟩ clocks.1 clocks.2 bounds.1 bounds.2

end AnnularQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
