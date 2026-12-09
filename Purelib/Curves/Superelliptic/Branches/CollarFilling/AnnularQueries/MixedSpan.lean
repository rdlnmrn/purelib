module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.MixedSpan
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Sample
import Purelib.Geometry.Rational.Affine

/-! # Mixed spans of the retained annular strip samples -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Geometry.Rational
open Purelib.Approximation.Rational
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
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    (G : SeparatedBalancedPreparation cycle overlaps requested)

namespace AnnularQuery.AtParameters

/-- The supplied annular fibre-one sample stays within its retained inner-start span.

The stored unit pair identifies the outer fibre, and the supplied strip
query reads the same outer sample at the same later observation stage.
-/
public theorem outer_inner_start_normSq
    (index : Fin G.polygon.joinedReadings.length)
    {expected : {pair : Fraction.Rational × Fraction.Rational //
      (0 ≤ pair.1 ∧ pair.1 ≤ 1) ∧ (0 ≤ pair.2 ∧ pair.2 ≤ 1)}}
    (query : AtParameters G index expected) (outer : expected.val.2 = 1)
    (stage : Nat) (later : G.retainedPath.sampling.stage ≤ stage) :
    let polygon := G.polygon
    let collar := G.collar
    Gaussian.Norm.Basic.normSq (query.2.2.input.sample stage - Collar.innerPoint polygon collar index 0) ≤
      G.mixedSecantScale ^ 2 := by
  intro polygon collar
  let row := BoundaryCurve.row polygon index
  let endpoint := (query.2.1.readings.overlap row).input.sample stage
  let inner := Collar.innerPoint polygon collar index query.1.val.val.1
  have fibre : query.1.val.val.2 = 1 :=
    (congrArg (fun pair => pair.val.2) query.1.property).trans outer
  have sample : query.2.2.input.sample stage = endpoint :=
    (query.2.2.sample stage).trans
      ((congrArg (Affine.line inner (endpoint - inner)) fibre).trans (Affine.line_one inner endpoint))
  have distance := congrArg (fun point =>
    Gaussian.Norm.Basic.normSq (point - Collar.innerPoint polygon collar index 0)) sample
  exact distance.trans_le (G.outer_inner_start_normSq query.2.1 stage later)

end AnnularQuery.AtParameters
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
