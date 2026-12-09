module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope.Selection
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanCapStage
import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanBudget
public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Budget.Fan
import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanCapProjection
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanRequirements
import Purelib.Data.Vector.Dependent

/-! # Outer-fan sample stage selection and payment theorem across all fixed-slope caps -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed (FixedSlopeFrame)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafRefinements LeafPrimitives)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars
  (Caps)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.BoundaryCurve.Preparation (StripCoordinate)
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

section Schedule

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {frame : FixedSlopeFrame original}
  {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}
  {coordinates : PuncturedFaces.CellMeshes.Refinement.Coordinates fine.2.val}
  {savedPolynomial : CoefficientPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceiling : {value : Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
  {inverse : PuncturedFaces.CellMeshes.InverseSources prepared.cells savedPolynomial constants ceiling}
  {current ordinaryStart : Nat}
  {models : Coordinates.LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    coordinates inverse current ordinaryStart}

set_option cleanup.letToHave false in
/-- Observation stage required for one outer-fan edge of a fixed-slope cap family. -/
private def outerFanEdgeStageAt
    (radiusBound : FixedSlopeSupportRadii frame saved)
    (attached : AttachmentPreparation fineRealized caps)
    (ordered : inverse.depth ≤ prepared.cells.depth + fine.1)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (banks : caps.CornerBanks)
    (allowance : Rational) (allowancePos : 0 < allowance)
    {ordTol : Rational}
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (ordTolPos : 0 < ordTol)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (capDepth : Nat)
    (capFamily : Fin caps.counts.count)
    (index :
      Fin (saved.2.2.get (Fin.cast caps.counts.count_eq capFamily)).geometry.collar.count)
    (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1)) : Nat :=
  let hole := Fin.cast caps.counts.count_eq capFamily
  let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
  @outerFanCapStage
    sheets DegreeShape curve neighborhoods higher original frame.domains prepared.faces prepared.frames prepared.edges
    prepared.cells prepared.refined realized.sewn.1 saved.1 hole realized.sewn.2 realized.vertices
    realized.identified (saved.2.1.get hole) (saved.2.2.get hole).continuations (saved.2.2.get hole).lift
    (saved.2.2.get hole).packet.1 fine.1 fine.2.val fineRealized.sewn.1 fineRealized.sewn.2 fineRealized.vertices
    (saved.2.2.get hole).packet.2 start requested (squareAt hole) (saved.2.2.get hole).overlaps fineRealized.identified
    caps.counts.count caps.counts.sizes caps.counts.total caps.counts.total_eq
    (Fin.cast caps.counts.count_eq.symm hole) (saved.2.2.get hole).geometry (caps.counts.size_eq hole).symm
    (caps.get hole) fineRealized.meshes coordinates savedPolynomial constants ceiling inverse current ordinaryStart
    models attached.assembly fine.2.property.1 ordered coefficients rows (banks.get hole) index fan
    (frame.get branch).1.val (frame.get branch).support (radiusBound hole) allowance allowancePos
    (maxOuterSecantSq saved) (maxLeafRadius models) (maxBranchSlopeBound frame) ordTol paid ordTolPos
    primitives capDepth

set_option cleanup.letToHave false in
/-- Select one common observation stage paying every outer-fan mixed contact across all fixed-slope caps. -/
public def prepareOuterFanSampleStage
    (radiusBound : FixedSlopeSupportRadii frame saved)
    (attached : AttachmentPreparation fineRealized caps)
    (ordered : inverse.depth ≤ prepared.cells.depth + fine.1)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (banks : caps.CornerBanks)
    (allowance : Rational) (allowancePos : 0 < allowance)
    {ordTol : Rational}
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (ordTolPos : 0 < ordTol)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (capDepth : Nat) : Nat :=
  finMaxNat3
    (n1 := caps.counts.count)
    (n2 := fun capFamily =>
      (saved.2.2.get (Fin.cast caps.counts.count_eq capFamily)).geometry.collar.count)
    (n3 := fun capFamily _ => (caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1)
    capDepth
    (outerFanEdgeStageAt radiusBound attached ordered rows banks allowance allowancePos paid ordTolPos
      primitives capDepth)

end Schedule

set_option cleanup.letToHave false in
/-- Closed proposition statement for the fixed-slope outer-fan payment theorem. -/
@[expose] public def OuterFanSampleStagePaid : Prop :=
  ∀ {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {frame : FixedSlopeFrame original}
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps saved fine fineRealized}
    {coordinates : PuncturedFaces.CellMeshes.Refinement.Coordinates fine.2.val}
    {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {inverse : PuncturedFaces.CellMeshes.InverseSources prepared.cells savedPolynomial constants ceiling}
    {current ordinaryStart : Nat}
    {models : Coordinates.LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      coordinates inverse current ordinaryStart}
    (radiusBound : FixedSlopeSupportRadii frame saved)
    (attached : AttachmentPreparation fineRealized caps)
    (ordered : inverse.depth ≤ prepared.cells.depth + fine.1)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (banks : caps.CornerBanks)
    (allowance : Rational) (allowancePos : 0 < allowance)
    {ordTol : Rational}
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (ordTolPos : 0 < ordTol)
    (_ordPaid : ordTol ≤ (prepareOuterFanRequirements frame saved models rows allowance allowancePos).ordTol)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (capDepth : Nat)
    (_depthPaid : (prepareOuterFanRequirements frame saved models rows allowance allowancePos).capDepthFloor ≤
      capDepth)
    (sampleStage : Nat)
    (_stageGe : prepareOuterFanSampleStage radiusBound attached ordered rows banks allowance allowancePos
      paid ordTolPos primitives capDepth ≤ sampleStage)
    (_capDepthGe : capDepth ≤ sampleStage)
    (entries : DependentVector (FixedSlopeRow frame banks rows sampleStage capDepth))
    (_primEq : ∀ hole : Fin prepared.faces.holes.length,
      (entries.get hole).2.primitive =
        ((frame.get (prepared.faces.holes[hole.val]'hole.isLt).index).support.prepareCornerPrimitive rows capDepth).1)
    (capFamily : Fin caps.counts.count)
    (index :
      Fin (saved.2.2.get (Fin.cast caps.counts.count_eq capFamily)).geometry.collar.count)
    (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1)),
    let tables : FixedSlopeTables frame caps rows sampleStage capDepth := ⟨banks, entries⟩
    OuterFanBudget attached (LeafPrimitives.cornerValues primitives attached.assembly)
      (fun row face => tables.primitiveTables.get row face) capFamily index fan allowance

set_option cleanup.letToHave false in
/-- Every observation stage at or above `prepareOuterFanSampleStage` pays `OuterFanBudget` on every fan edge. -/
public theorem outerFanSampleStage_paid : OuterFanSampleStagePaid := by
  intro sheets DegreeShape curve neighborhoods higher original frame prepared realized start requested
    squareAt saved fine fineRealized caps coordinates savedPolynomial constants ceiling inverse current
    ordinaryStart models radiusBound attached ordered coefficients rows banks allowance allowancePos
    ordTol paid ordTolPos ordPaid primitives capDepth depthPaid sampleStage stageGe capDepthGe
    entries primEq capFamily index fan tables
  let hole := Fin.cast caps.counts.count_eq capFamily
  let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
  let G := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let entry := AnnularQuery.fanEntry G cap index fan
  let row := Fin.cast G.collar.count_eq index
  have singleGe : outerFanEdgeStageAt radiusBound attached ordered rows banks allowance allowancePos
      paid ordTolPos primitives capDepth capFamily index fan ≤ sampleStage :=
    (le_finMaxNat3
      (n1 := caps.counts.count)
      (n2 := fun c =>
        (saved.2.2.get (Fin.cast caps.counts.count_eq c)).geometry.collar.count)
      (n3 := fun c _ => (caps.get (Fin.cast caps.counts.count_eq c)).interior + 1)
      capDepth
      (outerFanEdgeStageAt radiusBound attached ordered rows banks allowance allowancePos paid ordTolPos
        primitives capDepth)
      capFamily index fan).trans stageGe
  have ordPaid' := ordPaid.trans_eq
    (prepareOuterFanRequirements_ordTol_eq frame saved models rows allowance allowancePos)
  have contract := @outerFanCapStage_contract
    sheets DegreeShape curve neighborhoods higher original frame.domains prepared.faces prepared.frames prepared.edges
    prepared.cells prepared.refined realized.sewn.1 saved.1 hole realized.sewn.2 realized.vertices
    realized.identified (saved.2.1.get hole) (saved.2.2.get hole).continuations (saved.2.2.get hole).lift
    (saved.2.2.get hole).packet.1 fine.1 fine.2.val fineRealized.sewn.1 fineRealized.sewn.2 fineRealized.vertices
    (saved.2.2.get hole).packet.2 start requested (squareAt hole) (saved.2.2.get hole).overlaps fineRealized.identified
    caps.counts.count caps.counts.sizes caps.counts.total caps.counts.total_eq
    (Fin.cast caps.counts.count_eq.symm hole) (saved.2.2.get hole).geometry (caps.counts.size_eq hole).symm
    (caps.get hole) fineRealized.meshes coordinates savedPolynomial constants ceiling inverse current ordinaryStart
    models attached.assembly fine.2.property.1 ordered coefficients rows (banks.get hole) index fan
    (frame.get branch).1.val (frame.get branch).support (radiusBound hole) allowance allowancePos
    (maxOuterSecantSq saved) (maxLeafRadius models) (maxBranchSlopeBound frame) ordTol paid ordTolPos
    primitives capDepth
  have measured := @OuterFanCapContract.apply
    sheets DegreeShape curve neighborhoods higher original frame.domains prepared.faces prepared.frames prepared.edges
    prepared.cells prepared.refined realized.sewn.1 saved.1 hole realized.sewn.2 realized.vertices
    realized.identified (saved.2.1.get hole) (saved.2.2.get hole).continuations (saved.2.2.get hole).lift
    (saved.2.2.get hole).packet.1 fine.1 fine.2.val fineRealized.sewn.1 fineRealized.sewn.2 fineRealized.vertices
    (saved.2.2.get hole).packet.2 start requested (squareAt hole) (saved.2.2.get hole).overlaps fineRealized.identified
    caps.counts.count caps.counts.sizes caps.counts.total caps.counts.total_eq
    (Fin.cast caps.counts.count_eq.symm hole) (saved.2.2.get hole).geometry (caps.counts.size_eq hole).symm
    (caps.get hole) fineRealized.meshes coordinates savedPolynomial constants ceiling inverse current ordinaryStart
    models attached.assembly coefficients rows (banks.get hole) index fan
    (frame.get branch).1.val (frame.get branch).support allowance allowancePos
    (maxOuterSecantSq saved) (maxLeafRadius models) (maxBranchSlopeBound frame) ordTol paid.stage
    primitives capDepth _ contract sampleStage singleGe
    ⟨fun cell r s => leafRadius_le_maxLeafRadius models cell r s,
      (scaled_subinterval_sq_le (StripCoordinate.outerSecantScale_positive G row).le
        entry.bounds.1.1 entry.bounds.2.1.2 entry.bounds.2.2.1.le).trans
        (outerSecantSq_le_maxOuterSecantSq saved hole _),
      branchSlopeBound_le_maxBranchSlopeBound frame branch, ordPaid',
      outerFanRequirements_widthError_le frame saved models rows allowance allowancePos branch depthPaid capDepthGe⟩
  exact outerFanBudget_of_host_increment attached rows capDepth sampleStage tables
    (LeafPrimitives.cornerValues primitives attached.assembly) capFamily index fan _ allowance
    (primEq hole) rfl measured

end Purelib.Curves.Superelliptic.Periods.HigherDegree
