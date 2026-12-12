module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.FineSamples
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFan.Observation
import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFanObservation.Prepare
public import Purelib.Data.Vector.Dependent
public import Purelib.Polynomial.ClearSheetContinuation.Subdivision.EndpointWord

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Retained numerical payments on the original outer fan word -/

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

open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open ParameterPath.SpatialRefinement (FineWords)
open PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafRefinements LeafPrimitives)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Data.Vector (DependentVector)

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
/-- A materialized numerical payment at every retained point of one original outer fan word. -/
@[expose] public def OuterFanPayments
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    {depth : Nat} {first last : Subdivision.Endpoint} (word : Subdivision.EndpointWord depth first last)
    (zero : (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1)
    (queries : DependentVector (fun i : Fin word.val.length =>
      OuterFanPoint G cap index fan (word.get i).parameter (word.get i).inside zero))
    (assembly : Incidence meshes)
    (ordinary : DependentVector (fun i : Fin word.val.length =>
      OuterFanHostPoint G cap index fan coordinates assembly (1 - (word.get i).parameter)
        (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models tolerance)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (inputStart hostStart reciprocalStart : Nat) (baseTarget reciprocalTarget : Rational) : Type 1 :=
  DependentVector (fun i : Fin word.val.length =>
    OuterFanPayment G cap index fan (word.get i).parameter (word.get i).inside zero
      (queries.get i) assembly (ordinary.get i) paid primitives
      inputStart hostStart reciprocalStart baseTarget reciprocalTarget)

set_option cleanup.letToHave false in
/-- Pay both comparisons once at each bounded point using the same fine samples. -/
public def prepareOuterFanPayments
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    {depth : Nat} {first last : Subdivision.Endpoint} (word : Subdivision.EndpointWord depth first last)
    (zero : (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1)
    (queries : DependentVector (fun i : Fin word.val.length =>
      OuterFanPoint G cap index fan (word.get i).parameter (word.get i).inside zero))
    (assembly : Incidence meshes)
    (ordinary : DependentVector (fun i : Fin word.val.length =>
      OuterFanHostPoint G cap index fan coordinates assembly (1 - (word.get i).parameter)
        (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models tolerance)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (inputStart hostStart reciprocalStart : Nat) (baseTarget reciprocalTarget : Rational)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (samples : DependentVector (fun i : Fin word.val.length =>
      PreparedCap.FanSamples G cap index fan (1 - (word.get i).parameter)
        (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
    (ordered : sources.depth ≤ cells.depth + common)
    (basePositive : 0 < baseTarget) (reciprocalPositive : 0 < reciprocalTarget) :
    OuterFanPayments G cap index fan word zero queries assembly ordinary paid primitives
      inputStart hostStart reciprocalStart baseTarget reciprocalTarget :=
  DependentVector.ofFn fun i =>
    prepareOuterFanPayment G cap index fan (word.get i).parameter (word.get i).inside zero
      (queries.get i) assembly (ordinary.get i) paid primitives inputStart hostStart reciprocalStart
      baseTarget reciprocalTarget retains (samples.get i) ordered basePositive reciprocalPositive

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
