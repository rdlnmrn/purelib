module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Support
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Input
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.Support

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
/-- Statement that the actual inner branch uses the same exact filling point and support. -/
@[expose] public def inner_in_supportStatement : Prop :=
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
    (face : Fin (G.collar.count - 3 + 1))
    (query : InnerQuery G cap face outer inner)
    {support : Box}, overlaps.cap.box.StrictInterior support →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support →
    ∀ (stage : Nat),
      support.Contains (chartParameter G cap (position := .inr face)
        (outer := outer) (inner := inner) (outerUnit := outerUnit) (innerUnit := innerUnit) (ULift.up query) stage)

set_option cleanup.letToHave false in
/-- The actual inner branch uses the same exact filling point and support. -/
public theorem inner_in_support : inner_in_supportStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap outer inner outerUnit innerUnit
    face query support strict gap stage
  have inside := SeparatedBalancedPreparation.inner_face_in_support G strict gap
    cap.subdivisionTail.fillingTail.inner.2 face
    (outer := outer) (inner := inner) outerUnit innerUnit
  have read := chartParameter_inner G cap (outer := outer) (inner := inner)
    (outerUnit := outerUnit) (innerUnit := innerUnit) face query stage
  exact (congrArg support.Contains read).mpr inside

end QueryAt

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
