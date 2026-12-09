module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.OuterPath.Clocks
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.OuterPath

/-! # Native starting and finishing queries of the original annular route -/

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

/-- Read the actual route start on its original unchanged face at the inward clock. -/
def innerToOuterStart
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (row : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (inward outward : {time : Fraction.Rational // 0 ≤ time ∧ time ≤ 1})
    (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1)
    (query : InnerToOuterQuery G cap row fan inward outward 0 0 zeroUnit) :
    AnnularQuery G cap ⟨row, Fin.last (cap.interior + 1)⟩ 1 inward.val oneUnit inward.property :=
  atClocks G cap ⟨row, Fin.last (cap.interior + 1)⟩
    (innerToOuterClocks_start inward.val outward.val)
    (initialUnit := innerToOuterClocks_unit inward.property outward.property 0 zeroUnit)
    (finalUnit := ⟨oneUnit, inward.property⟩) query

/-- Read the actual route finish on its selected positive outer side at the requested clock. -/
def innerToOuterFinish
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (row : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (inward outward : {time : Fraction.Rational // 0 ≤ time ∧ time ≤ 1})
    (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1)
    (query : InnerToOuterQuery G cap row fan inward outward 2 1 oneUnit) :
    AnnularQuery G cap ⟨row, fan.castSucc⟩ outward.val 0 outward.property zeroUnit :=
  atClocks G cap ⟨row, fan.castSucc⟩
    (innerToOuterClocks_finish inward.val outward.val)
    (initialUnit := innerToOuterClocks_unit inward.property outward.property 2 oneUnit)
    (finalUnit := ⟨outward.property, zeroUnit⟩) query

end AnnularQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
