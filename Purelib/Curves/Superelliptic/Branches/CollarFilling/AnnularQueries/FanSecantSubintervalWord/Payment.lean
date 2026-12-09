module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecantSubinterval.Word
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Select the shared secant floor of one directed outer fan word -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Product
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Geometry.Rational.Polygon.Collar
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces
open Purelib.Approximation.Rational

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Riemann.Branches.ClearSheetContinuation

open Fraction.Order.Arithmetic (sub_pos_direct pow_pos_direct mul_pos_direct)
open Fraction.Order.Field (div_pos_direct)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_pos)

/-- The actual chord span and the original word width pay a positive secant tolerance. -/
private theorem secantAllowance_pos {span width : Fraction.Rational}
    (spanPositive : 0 < span) (widthPositive : 0 < width) (depth : Nat) :
    0 < ((span ^ 2 * quarterRadius (width ^ 2) depth) ^ 2) / 2 :=
  div_pos_direct (pow_pos_direct (mul_pos_direct (pow_pos_direct spanPositive 2)
    (quarterRadius_pos (pow_pos_direct widthPositive 2) depth)) 2) (by decide)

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
/-- Choose the one secant stage of the original retained word from its actual physical fan span. -/
public def prepareFanWordSecant
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    {depth : Nat} {left right : Subdivision.Endpoint} (_word : Subdivision.EndpointWord depth left right)
    (directed : left.parameter < right.parameter) :
    let entry := fanEntry G cap index fan
    let row := Fin.cast G.collar.count_eq index
    let chord := BoundaryCurve.chord G.polygon row
    let length := chord.parameter entry.right - chord.parameter entry.left
    let square := quarterRadius ((right.parameter - left.parameter) ^ 2) depth
    Geometric.Search.Selection 1 G.retainedPath.sampling.stage (((length ^ 2 * square) ^ 2) / 2) := by
  intro entry row chord length square
  have signed : BoundaryCurve.parameter G.polygon row entry.left <
      BoundaryCurve.parameter G.polygon row entry.right :=
    BoundaryCurve.parameter_strict_mono G.polygon row entry.bounds.2.2.1
  have physical : chord.parameter entry.left < chord.parameter entry.right :=
    (BoundaryCurve.parameter_read G.polygon row entry.left).symm.trans_lt
      (signed.trans_eq (BoundaryCurve.parameter_read G.polygon row entry.right))
  exact Geometric.Search.Selection.build 1 (by decide) G.retainedPath.sampling.stage _
    (secantAllowance_pos (sub_pos_direct physical) (sub_pos_direct directed) depth)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
