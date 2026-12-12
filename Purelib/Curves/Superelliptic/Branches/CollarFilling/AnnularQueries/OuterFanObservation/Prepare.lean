module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFan.Observation
import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFan.BasePayment
import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFanHost.Observation
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.PaidBase.Payment
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.Primitive.Observation
public import Purelib.Curves.Superelliptic.Branches.OuterWall.FineSamples
import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFan.FineImages
public import Purelib.Roots.Power.Mesh.Edges.Coordinates
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Image

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Numerical observations of one native outer fan contact -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data.Fin.Product
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

open BoundaryCurve
open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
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
    {cycle : lifted.Cycle base} {start : Nat} {requested : Rational}
    {square : Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

variable {meshes : fineIdentified.Meshes}

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafRefinements LeafPrimitives)

variable {coordinates : CellMeshes.Refinement.Coordinates fine}
  {savedPolynomial : CoefficientPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceiling : {value : Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
  {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling} {current modelStart : Nat}
  {models : CellMeshes.Refinement.Coordinates.LeafModels coordinates sources current modelStart}
  {tolerance : Rational} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients}

set_option cleanup.letToHave false in
/-- Select both stages from the two names of the same native cap and fine host queries. -/
public def prepareOuterFanPayment
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) (zero : (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1)
    (capQuery : OuterFanPoint G cap index fan time unit zero)
    (assembly : Incidence meshes)
    (ordinary : OuterFanHostPoint G cap index fan coordinates assembly (1 - time)
      (EdgeBank.Entry.orientedTime_inside true unit))
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models tolerance)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (inputStart hostStart reciprocalStart : Nat) (baseTarget reciprocalTarget : Rational)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (fineSamples : PreparedCap.FanSamples G cap index fan (1 - time)
      (EdgeBank.Entry.orientedTime_inside true unit))
    (ordered : sources.depth ≤ cells.depth + common)
    (basePositive : 0 < baseTarget) (reciprocalPositive : 0 < reciprocalTarget) :
    OuterFanPayment G cap index fan time unit zero capQuery assembly ordinary paid primitives
      inputStart hostStart reciprocalStart baseTarget reciprocalTarget :=
  let names := @compareOuterFanFineImages sheets DegreeShape curve neighborhoods higher original domains faces frames
    edges cells refined exteriors neighbors hole sewing vertices identified boundary continuations lifted base
    common fine fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap index fan time unit zero
    capQuery.2.2.image capQuery rfl retains fineSamples.1 fineSamples.2
  let basePayment := prepareOuterFanBasePayment G cap index fan time unit zero capQuery
    inputStart hostStart baseTarget basePositive names.1
  let remote := capQuery.2.2.input
  let same := names.2.transport capQuery.2.2.parameter_name rfl
  let reciprocal := prepareOuterFanReciprocal G cap index fan time unit assembly ordinary paid primitives
    remote reciprocalStart reciprocalTarget fineSamples ordered reciprocalPositive same
  ⟨basePayment, reciprocal⟩

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
