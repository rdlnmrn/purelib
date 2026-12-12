module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanCapContract
import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanCapData
import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanCapDataValid

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Certified single-cap outer-fan observation stage on free `(G, cap, models)` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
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
open ParameterPath.Polygon.BoundaryCurve.Preparation (StripCoordinate)
open ParameterPath.Polygon.Collar (SeparatedBalancedPreparation)
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

attribute [local irreducible] prepareOuterFanCapData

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
/-- Prepare the certified observation stage for one outer-fan edge of a prepared cap. -/
public def prepareOuterFanCapStage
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
    (capDepth : Nat) :
    { stage : Nat //
      @OuterFanCapContract
        sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
        exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
        fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap meshes coordinates
        savedPolynomial constants ceiling sources current modelStart models assembly
        coefficients rows bank index fan branchSource support allowance allowancePos
        sourceBound radBound slopeBound ordTol paid.stage primitives capDepth stage } :=
  let entry := AnnularQuery.fanEntry G cap index fan
  let outer := cap.subdivisionTail
  let row := Fin.cast G.collar.count_eq index
  let widthScale : Rational := StripCoordinate.outerSecantScale G row * (entry.right - entry.left)
  let raw := prepareEntryStageFromCap (domains := domains) entry outer.spatial outer.words rows paid ordTolPos
    primitives ordered assembly support capDepth widthScale sourceBound radBound slopeBound
    allowance allowancePos
    (fun word samples baseTarget basePos =>
      prepareOuterFanCapData G cap bank index fan word retains samples baseTarget basePos)
    (outerFanCapEval G cap bank index fan)
    (fun word samples baseTarget basePos =>
      prepareOuterFanCapData_valid G cap bank index fan support radiusBound word retains samples
        baseTarget basePos)
  ⟨raw.val, @OuterFanCapContract.mk
    sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap meshes coordinates
    savedPolynomial constants ceiling sources current modelStart models assembly
    coefficients rows bank index fan branchSource support allowance allowancePos
    sourceBound radBound slopeBound ordTol paid.stage primitives capDepth raw.val
    (fun sampleStage stageGe bounds =>
      let capPrim := (support.prepareCornerPrimitive rows capDepth).1
      let evalEq := outerFanCapEval_eq G cap bank index fan sampleStage (fun z => capPrim.value.eval z)
      (congrArg (fun v : Canonical =>
        normSq ((entry.hostSource outer.spatial outer.words assembly).increment
          (LeafPrimitives.cornerValues primitives assembly) + v)) evalEq.symm).trans_le
        (raw.property sampleStage stageGe bounds))⟩

end Purelib.Curves.Superelliptic.Periods.HigherDegree
