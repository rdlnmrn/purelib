module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Support
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Support.Annular
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Support.Inner
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Input

/-! # The exact retained face samples of the original cap in the named support -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Geometry.Rational (Box)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace QueryAt

set_option cleanup.letToHave false in
/-- Statement that the support of an actual query is read from its retained native annular or inner face position. -/
private def parameter_in_supportStatement : Prop :=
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
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1}
    {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (position : PreparedCapAt.FacePosition cap)
    (query : QueryAt G cap position outer inner outerUnit innerUnit) {support : Box},
    overlaps.cap.box.StrictInterior support →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support →
    ∀ (stage : Nat), support.Contains (chartParameter G cap query stage)

set_option cleanup.letToHave false in
/-- Read the support of an actual query by its retained native annular or inner face position. -/
private theorem parameter_in_support : parameter_in_supportStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap outer inner outerUnit innerUnit
    position query support strict gap stage
  cases position with
  | inl position =>
    exact annular_in_support G cap (outer := outer) (inner := inner)
      (outerUnit := outerUnit) (innerUnit := innerUnit) position query strict gap stage
  | inr face =>
    exact inner_in_support G cap (outer := outer) (inner := inner)
      (outerUnit := outerUnit) (innerUnit := innerUnit) face query.down strict gap stage

end QueryAt

namespace FaceQuery

set_option cleanup.letToHave false in
/-- Statement that the original saved face parameter belongs to the same narrow named support. -/
@[expose] public def chartParameter_inside_supportStatement : Prop :=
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
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1}
    {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    {index : Fin cap.triangles.length}
    (query : FaceQuery G cap index outer inner outerUnit innerUnit) {support : Box},
    overlaps.cap.box.StrictInterior support →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support →
    ∀ (stage : Nat), support.Contains (chartParameter G cap query stage)

set_option cleanup.letToHave false in
/-- The original saved face parameter belongs to the same narrow named support.

The annular query retains its actual sampled strip interpolation and the
inner query retains its exact filling point. The proof reads the original
bounded case and both unchanged clocks, without preparing another query.
-/
public theorem chartParameter_inside_support : chartParameter_inside_supportStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap outer inner outerUnit innerUnit
    index query support strict gap stage
  exact QueryAt.parameter_in_support G cap (outer := outer) (inner := inner) (outerUnit := outerUnit)
    (innerUnit := innerUnit) query.1.val query.2 strict gap stage

end FaceQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
