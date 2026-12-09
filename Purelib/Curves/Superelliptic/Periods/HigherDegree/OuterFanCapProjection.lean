module

import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanCapStage
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanCapContract

/-! # Opaque plain-`Nat` stage and contract projections for `prepareOuterFanCapStage` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed (ChartDomains)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces (CellMeshes)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafRefinements LeafPrimitives)
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle (BranchOverlaps)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open ParameterPath.Polygon.Collar (SeparatedBalancedPreparation)
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

section Projection

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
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

variable {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}
  {cycle : lifted.Cycle base} {start : Nat} {requested : Rational}
  {square : Box} {overlaps : BranchOverlaps cycle start square}
  {fineIdentified : fineSewing.Vertices fineVertices}

variable {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  (G : SeparatedBalancedPreparation cycle overlaps requested)
  {blockSize_eq : G.collar.count = blockSizes block.val}
  (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
  {meshes : fineIdentified.Meshes}

variable {coordinates : CellMeshes.Refinement.Coordinates fine}
  {savedPolynomial : CoefficientPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceiling : {value : Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
  {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current modelStart : Nat}
  {models : CellMeshes.Refinement.Coordinates.LeafModels coordinates sources current modelStart}

set_option cleanup.letToHave false in
/-- Observation stage required for one outer-fan edge of a prepared cap, returning a plain `Nat`. -/
public def outerFanCapStage
    (assembly : Incidence meshes) (retains : CellMeshes.Refinement.Retains refined fine)
    (ordered : sources.depth ≤ cells.depth + common)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (bank : FaceQuery.CornerBank G cap)
    (index : Fin G.collar.count)
    (fan : Fin (cap.interior + 1))
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (radiusBound : overlaps.cap.radius * 2 ≤ support.cap.radius)
    (allowance : Rational) (allowancePos : 0 < allowance)
    (sourceBound radBound slopeBound : Rational)
    {ordTol : Rational}
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (ordTolPos : 0 < ordTol)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (capDepth : Nat) : Nat :=
  (@prepareOuterFanCapStage
    sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap meshes coordinates
    savedPolynomial constants ceiling sources current modelStart models assembly retains ordered
    coefficients rows bank index fan branchSource support radiusBound allowance allowancePos
    sourceBound radBound slopeBound ordTol paid ordTolPos primitives capDepth).val

end Projection

set_option cleanup.letToHave false in
/-- Closed proposition statement for the opaque contract witness of `outerFanCapStage`. -/
@[expose] public def OuterFanCapStageContract : Prop :=
  ∀ {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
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
    {meshes : fineIdentified.Meshes}
    {coordinates : CellMeshes.Refinement.Coordinates fine}
    {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
    {current modelStart : Nat}
    {models : CellMeshes.Refinement.Coordinates.LeafModels coordinates sources current modelStart}
    (assembly : Incidence meshes) (retains : CellMeshes.Refinement.Retains refined fine)
    (ordered : sources.depth ≤ cells.depth + common)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (bank : FaceQuery.CornerBank G cap)
    (index : Fin G.collar.count)
    (fan : Fin (cap.interior + 1))
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (radiusBound : overlaps.cap.radius * 2 ≤ support.cap.radius)
    (allowance : Rational) (allowancePos : 0 < allowance)
    (sourceBound radBound slopeBound : Rational)
    {ordTol : Rational}
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (ordTolPos : 0 < ordTol)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (capDepth : Nat),
    @OuterFanCapContract
      sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
      exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
      fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap meshes coordinates
      savedPolynomial constants ceiling sources current modelStart models assembly
      coefficients rows bank index fan branchSource support allowance allowancePos
      sourceBound radBound slopeBound ordTol paid.stage primitives capDepth
      (@outerFanCapStage
        sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
        exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
        fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap meshes coordinates
        savedPolynomial constants ceiling sources current modelStart models assembly retains ordered
        coefficients rows bank index fan branchSource support radiusBound allowance allowancePos
        sourceBound radBound slopeBound ordTol paid ordTolPos primitives capDepth)

set_option cleanup.letToHave false in
/-- Opaque contract witness for `outerFanCapStage`, keeping `OuterFanCapContract` completely unreduced. -/
public theorem outerFanCapStage_contract : OuterFanCapStageContract := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap meshes coordinates
    savedPolynomial constants ceiling sources current modelStart models assembly retains ordered
    coefficients rows bank index fan branchSource support radiusBound allowance allowancePos
    sourceBound radBound slopeBound ordTol paid ordTolPos primitives capDepth
  exact (@prepareOuterFanCapStage
    sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap meshes coordinates
    savedPolynomial constants ceiling sources current modelStart models assembly retains ordered
    coefficients rows bank index fan branchSource support radiusBound allowance allowancePos
    sourceBound radBound slopeBound ordTol paid ordTolPos primitives capDepth).property

end Purelib.Curves.Superelliptic.Periods.HigherDegree
