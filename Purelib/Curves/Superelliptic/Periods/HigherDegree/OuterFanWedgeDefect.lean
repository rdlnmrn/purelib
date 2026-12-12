module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters.FanClock
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.OuterFan
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanWedgeEntry
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Integration.Polynomial.Gaussian.Pullback.SubdividedWedge

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Opaque single-cap outer-fan dyadic wedge defect predicates and unpacking -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive (dyadicEdgeWedge)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid
open BranchGrid.Framed (ChartDomains)
open BranchGrid.PuncturedFaces (CellMeshes)
open BranchGrid.PuncturedFaces.CellMeshes
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors VertexBank)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafPrimitives LeafRefinements)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
  (BranchOverlaps)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open ParameterPath.Polygon.Collar (SeparatedBalancedPreparation)
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (AnnularQuery FaceQuery PreparedCap PreparedCapAt)
open ParameterPath.SpatialRefinement (FineWords)

attribute [local irreducible]
  SeparatedBalancedPreparation.localPreparation
  PreparedCapAt.triangles
  PreparedCapAt.indexed
  PreparedCapAt.interior
  PreparedCapAt.annularIndex
  PreparedCapAt.subdivisionTail
  FaceQuery
  FaceQuery.CornerBank
  FaceQuery.chartParameter
  LeafPrimitives
  LeafRefinements

/-- Pure scalar cross-chart dyadic wedge norm-squared inequality for two pairs of primitive polynomials
and two oriented edges. -/
@[expose] public def outerFanWedgeDefectIneq
    (capL capR ordL ordR : CoefficientPolynomial)
    (tStart tEnd oStart oEnd : Canonical) (d : Nat) (target : Rational) : Prop :=
  let pairS (z : Canonical) : PrimitivePoint := ⟨capL.eval z, capR.eval z⟩
  let pairO (z : Canonical) : PrimitivePoint := ⟨ordL.eval z, ordR.eval z⟩
  normSq (dyadicEdgeWedge (fun z => (pairS z).sub (pairS tStart)) tStart tEnd d +
    dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d) ≤ target

attribute [local irreducible] dyadicEdgeWedge

section OuterFanWedgeDefectShared

variable {sheets : Nat}
  {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : Exteriors fine} {fineSewing : fineExteriors.Sewing}
  {fineVertices : VertexBank fine}
  {cycle : lifted.Cycle base} {start : Nat} {requested : Rational}
  {square : Box} {overlaps : BranchOverlaps cycle start square}

section RefinedEntryUnpack

variable {path : ParameterPath overlaps requested} {polygon : ParameterPath.Polygon path}
  {commonSaved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
      BoundaryCurve.subdivision polygon index)).reverse}}
  {coordinates : Coordinates fine} {savedPolynomial : CoefficientPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceiling : {value : Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
  {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current modelStart : Nat}

set_option cleanup.letToHave false in
/-- Exposed unpacked form of `refinedEntry_outerFan_defectBound` on a plain `RefinedEntry`,
factored outside the `PreparedCap` telescope to avoid nested proof-abstraction blowup. -/
@[expose] public def refinedEntryOuterFanDefectUnpacked
    {models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) coordinates sources current modelStart}
    (entry : BoundaryCurve.RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    {ordStage : Nat}
    (firstPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows models ordStage)
    (lastPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows models ordStage)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth : Nat) (tStart tEnd : Canonical) (d : Nat) (target : Rational) : Prop :=
  let selected := words.get (BoundaryCurve.row polygon entry.parent.index)
  let globalPos := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
  let cell := (boundary.occurrence selected.source.position).face
  let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPos)
  let oStart := (fine.mesh cell).vertices.coordinate host.edge.start
  let oEnd := (fine.mesh cell).vertices.coordinate host.edge.finish
  let capPrimL := (support.prepareCornerPrimitive firstRows capDepth).1
  let capPrimR := (support.prepareCornerPrimitive lastRows capDepth).1
  outerFanWedgeDefectIneq capPrimL.value capPrimR.value
    (firstPrim.atHost cell host).primitive.value (lastPrim.atHost cell host).primitive.value
    tStart tEnd oStart oEnd d target

end RefinedEntryUnpack

section OuterFanWedgeDefectDefs

variable {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  (G : SeparatedBalancedPreparation cycle overlaps requested)
  {blockSize_eq : G.collar.count = blockSizes block.val}
  (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

include cap

set_option cleanup.letToHave false in
/-- Opaque dyadic cross-chart wedge defect bound for one outer-fan edge on a plain `PreparedCap`. -/
public def PreparedCapOuterFanDefect
    {coordinates : Coordinates fine} {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) coordinates sources current modelStart)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (bank : FaceQuery.CornerBank G cap)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    {ordStage : Nat}
    (firstPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows models ordStage)
    (lastPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows models ordStage)
    (capDepth sampleStage d : Nat) (target : Rational) : Prop :=
  let face := cap.annularIndex index fan.castSucc
  let tStart := FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap bank face 0) sampleStage
  let tEnd := FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap bank face 1) sampleStage
  let entry := AnnularQuery.fanEntry G cap index fan
  let outer := cap.subdivisionTail
  refinedEntry_outerFan_defectBound (domains := domains) entry outer.spatial outer.words
    firstRows lastRows firstPrim lastPrim support capDepth tStart tEnd d target

set_option cleanup.letToHave false in
/-- Package an existential `refinedEntry_outerFan_defectBound` depth witness into
`PreparedCapOuterFanDefect`. -/
public theorem PreparedCapOuterFanDefect.of_exists_refinedEntry
    {coordinates : Coordinates fine} {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) coordinates sources current modelStart)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (bank : FaceQuery.CornerBank G cap)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    {ordStage : Nat}
    (firstPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows models ordStage)
    (lastPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows models ordStage)
    (capDepth sampleStage : Nat) (target : Rational)
    (h : ∃ d0 : Nat, ∀ d, d0 ≤ d →
      let face := cap.annularIndex index fan.castSucc
      let tStart := FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap bank face 0) sampleStage
      let tEnd := FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap bank face 1) sampleStage
      let entry := AnnularQuery.fanEntry G cap index fan
      let outer := cap.subdivisionTail
      refinedEntry_outerFan_defectBound (domains := domains) entry outer.spatial outer.words
        firstRows lastRows firstPrim lastPrim support capDepth tStart tEnd d target) :
    ∃ d0 : Nat, ∀ d, d0 ≤ d →
      PreparedCapOuterFanDefect G cap models firstRows lastRows bank index fan support
        firstPrim lastPrim capDepth sampleStage d target :=
  h

set_option cleanup.letToHave false in
/-- Unpack `PreparedCapOuterFanDefect` into the explicit `normSq (dyadicEdgeWedge ...)` inequality. -/
public theorem PreparedCapOuterFanDefect.unpack
    {coordinates : Coordinates fine} {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) coordinates sources current modelStart)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (bank : FaceQuery.CornerBank G cap)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    {ordStage : Nat}
    (firstPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows models ordStage)
    (lastPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows models ordStage)
    (capDepth sampleStage d : Nat) (target : Rational)
    (h : PreparedCapOuterFanDefect G cap models firstRows lastRows bank index fan support
      firstPrim lastPrim capDepth sampleStage d target) :
    let face := cap.annularIndex index fan.castSucc
    let tStart := FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap bank face 0) sampleStage
    let tEnd := FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap bank face 1) sampleStage
    let entry := AnnularQuery.fanEntry G cap index fan
    let outer := cap.subdivisionTail
    refinedEntryOuterFanDefectUnpacked (domains := domains) entry outer.spatial outer.words
      firstRows lastRows firstPrim lastPrim support capDepth tStart tEnd d target := by
  intro face tStart tEnd entry outer
  exact refinedEntry_outerFan_defectBound_unpack (domains := domains) entry outer.spatial outer.words
    firstRows lastRows firstPrim lastPrim support capDepth tStart tEnd d target h

end OuterFanWedgeDefectDefs

end OuterFanWedgeDefectShared

end Purelib.Curves.Superelliptic.Periods.HigherDegree
