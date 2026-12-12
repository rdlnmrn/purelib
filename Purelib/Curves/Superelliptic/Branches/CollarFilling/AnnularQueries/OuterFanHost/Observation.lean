module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFan.Host
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.Primitive.Observation
public import Purelib.Curves.Superelliptic.Branches.OuterWall.FineSamples
public import Purelib.Roots.Power.Mesh.Edges.Coordinates

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # The original reciprocal observation at a native fan’s complementary host clock -/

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
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open ParameterPath.SpatialRefinement (FineWords)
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
/-- Select the original reciprocal observations using the native fine host of this fan.

The remote stream is the already named cap parameter. The same native
ordinary query and reflected fine sample identify its saved local leaf.
-/
public def prepareOuterFanReciprocal
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (assembly : Incidence meshes)
    (ordinary : OuterFanHostPoint G cap index fan coordinates assembly (1 - time)
      (EdgeBank.Entry.orientedTime_inside true unit))
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models tolerance)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (remote : GeometricApproximation) (reciprocalStart : Nat) (reciprocalTarget : Rational)
    (fineSamples : PreparedCap.FanSamples G cap index fan (1 - time)
      (EdgeBank.Entry.orientedTime_inside true unit))
    (ordered : sources.depth ≤ cells.depth + common)
    (reciprocalPositive : 0 < reciprocalTarget) :
    let polygon := G.polygon
    let collar := G.collar
    let outer := cap.subdivisionTail
    let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      outer.indexed.val outer.indexed.property (Code.encode index fan.rev)
    let spatial := outer.spatial
    let words := outer.words
    let reverseUnit := EdgeBank.Entry.orientedTime_inside true unit
    NamedEquivalent remote.toApproximation.toNamed
      (entry.fineValue fine spatial words fineSamples.1 (1 - time) reverseUnit fineSamples.2).name →
    entry.HostReciprocalAtClock spatial words paid primitives assembly (1 - time) reverseUnit
      ordinary remote reciprocalStart reciprocalTarget := by
  intro polygon collar outer entry spatial words reverseUnit rootMatch
  exact entry.prepareFineHostReciprocal spatial words paid primitives assembly (1 - time) reverseUnit
    ordinary fineSamples.1 fineSamples.2 ordered remote rootMatch reciprocalStart reciprocalTarget reciprocalPositive

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
