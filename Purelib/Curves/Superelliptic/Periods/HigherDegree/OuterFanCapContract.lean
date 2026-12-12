module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters.FanClock
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanBound

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Opaque single-cap outer-fan payment contract on free `(G, cap, models)` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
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
  (LeafPrimitives)
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle (BranchOverlaps)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open ParameterPath.Polygon.BoundaryCurve.Preparation (StripCoordinate)
open ParameterPath.Polygon.Collar (SeparatedBalancedPreparation)
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

section Contract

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
/-- Opaque payment contract for one outer-fan edge stage of a prepared cap. -/
public def OuterFanCapContract
    (assembly : Incidence meshes)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (bank : FaceQuery.CornerBank G cap)
    (index : Fin G.collar.count)
    (fan : Fin (cap.interior + 1))
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (allowance : Rational) (allowancePos : 0 < allowance)
    (sourceBound radBound slopeBound ordTol : Rational)
    {ordStage : Nat}
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models ordStage)
    (capDepth stage : Nat) : Prop :=
  let entry := AnnularQuery.fanEntry G cap index fan
  let outer := cap.subdivisionTail
  let row := Fin.cast G.collar.count_eq index
  let widthScale : Rational := StripCoordinate.outerSecantScale G row * (entry.right - entry.left)
  let host := entry.hostSource outer.spatial outer.words assembly
  ∀ (sampleStage : Nat), stage ≤ sampleStage →
    EntryFanBounds (domains := domains) rows models support capDepth sampleStage
      ordTol widthScale sourceBound radBound slopeBound allowance allowancePos →
    let capPrim := (support.prepareCornerPrimitive rows capDepth).1
    let face := cap.annularIndex index fan.castSucc
    let capInc :=
      capPrim.value.eval (FaceQuery.chartParameter G cap
        (FaceQuery.CornerBank.queries G cap bank face 1) sampleStage) -
      capPrim.value.eval (FaceQuery.chartParameter G cap
        (FaceQuery.CornerBank.queries G cap bank face 0) sampleStage)
    normSq (host.increment (LeafPrimitives.cornerValues primitives assembly) + capInc) ≤ allowance

end Contract

set_option cleanup.letToHave false in
/-- Closed proposition statement for constructing `OuterFanCapContract`. -/
@[expose] public def OuterFanCapContractMk : Prop :=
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
    (assembly : Incidence meshes)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (bank : FaceQuery.CornerBank G cap)
    (index : Fin G.collar.count)
    (fan : Fin (cap.interior + 1))
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (allowance : Rational) (allowancePos : 0 < allowance)
    (sourceBound radBound slopeBound ordTol : Rational)
    {ordStage : Nat}
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models ordStage)
    (capDepth stage : Nat),
    (let entry := AnnularQuery.fanEntry G cap index fan
     let outer := cap.subdivisionTail
     let row := Fin.cast G.collar.count_eq index
     let widthScale : Rational := StripCoordinate.outerSecantScale G row * (entry.right - entry.left)
     let host := entry.hostSource outer.spatial outer.words assembly
     ∀ (sampleStage : Nat), stage ≤ sampleStage →
       EntryFanBounds (domains := domains) rows models support capDepth sampleStage
         ordTol widthScale sourceBound radBound slopeBound allowance allowancePos →
       let capPrim := (support.prepareCornerPrimitive rows capDepth).1
       let face := cap.annularIndex index fan.castSucc
       let capInc :=
         capPrim.value.eval (FaceQuery.chartParameter G cap
           (FaceQuery.CornerBank.queries G cap bank face 1) sampleStage) -
         capPrim.value.eval (FaceQuery.chartParameter G cap
           (FaceQuery.CornerBank.queries G cap bank face 0) sampleStage)
       normSq (host.increment (LeafPrimitives.cornerValues primitives assembly) + capInc) ≤ allowance) →
    @OuterFanCapContract
      sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
      exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
      fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap meshes coordinates
      savedPolynomial constants ceiling sources current modelStart models assembly
      coefficients rows bank index fan branchSource support allowance allowancePos
      sourceBound radBound slopeBound ordTol ordStage primitives capDepth stage

set_option cleanup.letToHave false in
/-- Construct an opaque `OuterFanCapContract` from its pointwise stage bound. -/
public theorem OuterFanCapContract.mk : OuterFanCapContractMk := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  exact h

set_option cleanup.letToHave false in
/-- Closed proposition statement for eliminating `OuterFanCapContract`. -/
@[expose] public def OuterFanCapContractApply : Prop :=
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
    (assembly : Incidence meshes)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (bank : FaceQuery.CornerBank G cap)
    (index : Fin G.collar.count)
    (fan : Fin (cap.interior + 1))
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (allowance : Rational) (allowancePos : 0 < allowance)
    (sourceBound radBound slopeBound ordTol : Rational)
    {ordStage : Nat}
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models ordStage)
    (capDepth stage : Nat),
    @OuterFanCapContract
      sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
      exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
      fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap meshes coordinates
      savedPolynomial constants ceiling sources current modelStart models assembly
      coefficients rows bank index fan branchSource support allowance allowancePos
      sourceBound radBound slopeBound ordTol ordStage primitives capDepth stage →
    ∀ (sampleStage : Nat), stage ≤ sampleStage →
      let entry := AnnularQuery.fanEntry G cap index fan
      let outer := cap.subdivisionTail
      let row := Fin.cast G.collar.count_eq index
      let widthScale : Rational := StripCoordinate.outerSecantScale G row * (entry.right - entry.left)
      let host := entry.hostSource outer.spatial outer.words assembly
      EntryFanBounds (domains := domains) rows models support capDepth sampleStage
        ordTol widthScale sourceBound radBound slopeBound allowance allowancePos →
      let capPrim := (support.prepareCornerPrimitive rows capDepth).1
      let face := cap.annularIndex index fan.castSucc
      let capInc :=
        capPrim.value.eval (FaceQuery.chartParameter G cap
          (FaceQuery.CornerBank.queries G cap bank face 1) sampleStage) -
        capPrim.value.eval (FaceQuery.chartParameter G cap
          (FaceQuery.CornerBank.queries G cap bank face 0) sampleStage)
      normSq (host.increment (LeafPrimitives.cornerValues primitives assembly) + capInc) ≤ allowance

set_option cleanup.letToHave false in
/-- Eliminate an opaque `OuterFanCapContract` at any stage at or above its threshold. -/
public theorem OuterFanCapContract.apply : OuterFanCapContractApply := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h sampleStage stageGe
  exact h sampleStage stageGe

end Purelib.Curves.Superelliptic.Periods.HigherDegree
