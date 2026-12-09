module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Input
import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Integration.Program.Gaussian.Observation
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Stage variation of the original annular and inner cap queries -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_nonneg)
open Purelib.Integration.Program.Gaussian (ParameterObservation)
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
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1}
    {innerUnit : 0 ≤ inner ∧ inner ≤ 1}

/-- Transport the actual original stream's error scale through exact per-stage readbacks. -/
private def streamObservation (actual : GeometricApproximation) (reading : Nat → Canonical)
    (read : ∀ stage, reading stage = actual.sample stage) : ParameterObservation reading :=
  ⟨actual.errorScale, actual.errorScale_nonneg, fun earlier later ordered => by
    rw [read earlier, read later]
    exact actual.later_close ordered⟩

/-- An exact inner point pays zero geometric variation at its constant reading. -/
private def exactObservation (actual : Canonical) (reading : Nat → Canonical)
    (read : ∀ stage, reading stage = actual) : ParameterObservation reading :=
  ⟨0, Fraction.Order.Basic.le_refl _, fun earlier later _ordered => by
    rw [read earlier, read later, Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero]
    exact quarterRadius_nonneg (Fraction.Order.Basic.le_refl _) _⟩

namespace QueryAt

set_option cleanup.letToHave false in
/-- Read the actual annular stream's allowance or the exact inner point's constant reading. -/
private def parameterObservation {position : PreparedCapAt.FacePosition cap}
    (query : QueryAt G cap position outer inner outerUnit innerUnit) :
    ParameterObservation (chartParameter G cap query) := by
  cases position with
  | inl index =>
    change AnnularQuery G cap index outer inner outerUnit innerUnit at query
    exact streamObservation query.2.2.input _
      (chartParameter_annular G cap index query)
  | inr face =>
    exact exactObservation _ _
      (chartParameter_inner G cap face query.down)

end QueryAt

namespace FaceQuery

/-- Read the exact two-stage allowance of the original saved face query.

The same bounded face kind supplies either its retained annular stream
or its exact inner parameter. The result retains a nonnegative scale and
the associated certificate at every ordered pair of clocks.
-/
public def parameterObservation {index : Fin cap.triangles.length}
    (query : FaceQuery G cap index outer inner outerUnit innerUnit) :
    ParameterObservation (chartParameter G cap query) :=
  QueryAt.parameterObservation G cap (position := query.1.val) query.2

end FaceQuery
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
