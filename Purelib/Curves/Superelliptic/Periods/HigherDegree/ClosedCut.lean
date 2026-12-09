module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual.FixedSlope
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.BaseFrame
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Linearity
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.UniformOrdinary
import Purelib.Curves.Superelliptic.Branches.Attachment.Cut
public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame
public import Purelib.Curves.Superelliptic.Branches.Closure
import Purelib.Curves.Superelliptic.Branches.Closure.Cut.Word.Cycles
public import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend
public import Purelib.Curves.Superelliptic.Branches.Collars.Paid.FixedSlope.Uniform
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams
import Purelib.Curves.Superelliptic.Infinity.CapFrame.Genus.Contacts
public import Purelib.Topology.Surface.Cut.ClosedCycles
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.SpatialAngularDepth.Original
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Cut.Reserve
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Preparation
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-! # Uniform energy floors and spanning cut cycles for a higher-degree closed surface -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.Framed (ChartDomains FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars
  (Caps ModelScalars prepareModelScalars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
  (FrameAttachment prepareCut)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Exteriors)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments (OrdinaryRealization prepareOriginalRimAngularDepth)

/-- Project an ordinary realization to its framed mesh owner locally for direct reduction. -/
private def meshOwnerLocal {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    (ordinary : OrdinaryRealization neighborhoods higher) :
    (owner : FrameOwner neighborhoods higher) × BoundaryGrid.Meshes owner.2 :=
  ⟨ordinary.1, ordinary.2.1⟩

set_option genInjectivity false in
/-- Uniform ordinary and depth-independent infinity-disk energy floors on direct base owners. -/
public structure UniformFloors {sheets : Nat} {curve : Curve sheets}
    {higher : 1 < curve.polynomial.natDegree}
    {neighborhoods : Neighborhoods curve} {products : RootProducts curve}
    {charts : ComponentCoordinates products} {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (refRetained : ReciprocalPreparation charts refRows 3)
    (source : BoundaryGrid.Source neighborhoods higher)
    (fixedFrame : FixedSlopeFrame source)
    (frameFibres : FrameFibres refRetained source fixedFrame.domains)
    (ordinary : (meshes : BoundaryGrid.Meshes fixedFrame.domains.val) × BoundaryGrid.Realized meshes) : Type 1 where
  /-- Model scalars on the ordinary mesh. -/
  scalars : ModelScalars ordinary.1
  /-- Uniform ordinary energy floor on the ordinary mesh. -/
  uniformOrdinary : UniformOrdinaryFloor ordinary.1 scalars
  /-- Maximal infinity-disk chord compatible with the closed energy reserve. -/
  diskChordMax : {maximum : Rational // 0 < maximum ∧
    2 * uniformDiskSlope charts * maximum *
      ((sheets : Rational) * 1024 + 1) < closedEnergyReserve uniformOrdinary.ordinaryFloor}
  /-- Uniform depth dominating both ordinary and infinity-disk floors. -/
  depth : {depth : Nat //
    uniformOrdinary.minimumDepth ≤ depth ∧
    (prepareOriginalRimAngularDepth frameFibres.1.val diskChordMax.val diskChordMax.property.1
      uniformOrdinary.minimumDepth).val ≤ depth}

section ClosedCutBody

variable {sheets : Nat} {curve : Curve sheets}
  {higher : 1 < curve.polynomial.natDegree}
  {neighborhoods : Neighborhoods curve} {source : BoundaryGrid.Source neighborhoods higher}
  {domains : ChartDomains source}
  {prepared : BoundaryGrid.Meshes domains.val}
  {realized : BoundaryGrid.Realized prepared}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : realized.Collars 3 1 squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized}

/-- Fine ordinary contact tables of a closed cut body. -/
@[expose] public def ClosedCutContacts
    (coordinates : fine.2.val.Coordinates) : Type _ :=
  coordinates.InternalContacts ×
    (fineLocations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 coordinates) ×
    Exteriors.Sewing.Contacts fineRealized.sewn.2 coordinates fineLocations

/-- Fine ordinary contacts, spanning cuts, and normalized handle cycles on an already-closed geometry. -/
@[expose] public def ClosedCutBody
    (coordinates : fine.2.val.Coordinates)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter)
    (closed : perimeter.Closure) : Type 3 :=
  ClosedCutContacts (fineRealized := fineRealized) coordinates ×
    (finiteCut : (forest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces) ×
      SinglePolygon forest) ×
    ((closedCut : {cut : (forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces) ×
        SinglePolygon forest //
      cut = perimeter.prepareClosedCut closed coordinates finiteCut.2}) ×
      {cycles : ClosedCutWord.CyclePreparation closedCut.val.2.patch.cut.vertexLabels
          closedCut.val.2.patch.cut.boundary closedCut.val.2.patch.cut.anchor //
        cycles.2.1.2.pivots.length = curve.differentialDimension})

namespace ClosedCutBody

variable {coordinates : fine.2.val.Coordinates}
  {attached : FrameAttachment fineRealized caps}
  {perimeter : attached.Perimeter} {closed : perimeter.Closure}

/-- Read internal contacts on the fine coordinates. -/
@[expose] public def fineInternal
    (cutBody : ClosedCutBody coordinates attached perimeter closed) :
    coordinates.InternalContacts :=
  cutBody.1.1

/-- Read sewing locations of the fine coordinates on the exterior mesh. -/
@[expose] public def fineLocations
    (cutBody : ClosedCutBody coordinates attached perimeter closed) :
    Exteriors.Sewing.Coordinates fineRealized.sewn.2 coordinates :=
  cutBody.1.2.1

/-- Read exterior sewing contacts for the fine locations. -/
@[expose] public def fineContacts
    (cutBody : ClosedCutBody coordinates attached perimeter closed) :
    Exteriors.Sewing.Contacts fineRealized.sewn.2 coordinates cutBody.fineLocations :=
  cutBody.1.2.2

/-- Read finite spanning forest and single polygon on the attached mesh. -/
@[expose] public def finiteCut
    (cutBody : ClosedCutBody coordinates attached perimeter closed) :
    (forest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces) ×
      SinglePolygon forest :=
  cutBody.2.1

/-- Read closed spanning forest and single polygon certified equal to `prepareClosedCut`. -/
@[expose] public def closedCut
    (cutBody : ClosedCutBody coordinates attached perimeter closed) :
    {cut : (forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces) ×
        SinglePolygon forest //
      cut = perimeter.prepareClosedCut closed coordinates cutBody.finiteCut.2} :=
  cutBody.2.2.1

/-- Read normalized handle cycles with pivot count matching the curve differential dimension. -/
@[expose] public def cycles
    (cutBody : ClosedCutBody coordinates attached perimeter closed) :
    {cycles : ClosedCutWord.CyclePreparation cutBody.closedCut.val.2.patch.cut.vertexLabels
        cutBody.closedCut.val.2.patch.cut.boundary cutBody.closedCut.val.2.patch.cut.anchor //
      cycles.2.1.2.pivots.length = curve.differentialDimension} :=
  cutBody.2.2.2

end ClosedCutBody

end ClosedCutBody

/-- The handle pair count of the closed cut equals the curve's holomorphic differential dimension. -/
private theorem closedCut_handles_eq {sheets : Nat} {curve : Curve sheets}
    {higher : 1 < curve.polynomial.natDegree}
    {neighborhoods : Neighborhoods curve} {products : RootProducts curve}
    {charts : ComponentCoordinates products} {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    {refRetained : ReciprocalPreparation charts refRows 3}
    {source : BoundaryGrid.Source neighborhoods higher}
    {domains : ChartDomains source}
    {saved : BoundaryGrid refRetained neighborhoods higher 7}
    {prepared : BoundaryGrid.Meshes domains.val}
    {realized : BoundaryGrid.Realized prepared}
    (sameOrdinary : SameOrdinary saved source domains ⟨prepared, realized⟩)
    {squareAt : Fin prepared.faces.holes.length → Box}
    {collars : realized.Collars 3 1 squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    (coordinates : fine.2.val.Coordinates)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter)
    (closed : perimeter.Closure)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (fineInternal : coordinates.InternalContacts)
    {fineLocations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 coordinates}
    (fineContacts : Exteriors.Sewing.Contacts fineRealized.sewn.2 coordinates fineLocations)
    {closedForest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (closedPolygon : SinglePolygon closedForest)
    (cycles : ClosedCutWord.CyclePreparation closedPolygon.patch.cut.vertexLabels
      closedPolygon.patch.cut.boundary closedPolygon.patch.cut.anchor) :
    cycles.2.1.2.pivots.length = curve.differentialDimension :=
  BoundaryGrid.SourcePayments.closedCutCycles_handles_eq_differentialDimension closed
    payments (congrArg meshOwnerLocal sameOrdinary) coordinates fineInternal fineContacts
    closedPolygon cycles

set_option cleanup.letToHave false in
/-- Complete fine contacts, spanning cuts, and handle cycles given the already-closed surface geometry. -/
public def prepareCutBody {sheets : Nat} {curve : Curve sheets}
    {higher : 1 < curve.polynomial.natDegree}
    {neighborhoods : Neighborhoods curve} {products : RootProducts curve}
    {charts : ComponentCoordinates products} {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    {refRetained : ReciprocalPreparation charts refRows 3}
    {source : BoundaryGrid.Source neighborhoods higher}
    {domains : ChartDomains source}
    {saved : BoundaryGrid refRetained neighborhoods higher 7}
    {prepared : BoundaryGrid.Meshes domains.val}
    {realized : BoundaryGrid.Realized prepared}
    (sameOrdinary : SameOrdinary saved source domains ⟨prepared, realized⟩)
    {squareAt : Fin prepared.faces.holes.length → Box}
    {collars : realized.Collars 3 1 squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    (coordinates : fine.2.val.Coordinates)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter)
    (closed : perimeter.Closure)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11) :
    ClosedCutBody coordinates attached perimeter closed :=
  let fineInternal :=
    BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates.prepareInternalContacts prepared.cells
      fine.2.val coordinates
  let fineLocations := Exteriors.Sewing.prepareCoordinates prepared.cells
    fine.2.val fineRealized.sewn.1 fineRealized.sewn.2 coordinates
  let fineContacts := fineRealized.sewn.2.prepareContacts coordinates fineLocations
  let finiteCut := prepareCut attached.1.val coordinates fineInternal fineLocations fineContacts
  let closedCut := perimeter.prepareClosedCut closed coordinates finiteCut.2
  let cycles := perimeter.prepareCutCycles closed coordinates closedCut.2
  ⟨⟨fineInternal, fineLocations, fineContacts⟩, finiteCut, ⟨closedCut, rfl⟩,
    ⟨cycles, closedCut_handles_eq sameOrdinary coordinates attached perimeter closed payments
      fineInternal fineContacts closedCut.2 cycles⟩⟩

set_option cleanup.letToHave false in
/-- Prepare uniform ordinary and infinity-disk energy floors from direct base owners. -/
public def prepareFloors {sheets : Nat} {curve : Curve sheets}
    (atLeastTwo : 2 ≤ sheets) {higher : 1 < curve.polynomial.natDegree}
    (positiveDim : 0 < curve.differentialDimension)
    {neighborhoods : Neighborhoods curve} {products : RootProducts curve}
    {charts : ComponentCoordinates products} {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (refRetained : ReciprocalPreparation charts refRows 3)
    (source : BoundaryGrid.Source neighborhoods higher)
    (fixedFrame : FixedSlopeFrame source)
    (frameFibres : FrameFibres refRetained source fixedFrame.domains)
    (ordinary : (meshes : BoundaryGrid.Meshes fixedFrame.domains.val) × BoundaryGrid.Realized meshes) :
    UniformFloors refRetained source fixedFrame frameFibres ordinary :=
  let scalars := prepareModelScalars ordinary.1 curve.polynomial rfl
  let uniformOrdinary := prepareUniformOrdinary ordinary.1 scalars atLeastTwo positiveDim
  let diskReserve := closedEnergyReserve uniformOrdinary.ordinaryFloor
  let diskReservePos : 0 < diskReserve := closedEnergyReserve_positive uniformOrdinary.ordinaryFloor_pos
  let rimLength := (sheets : Rational) * 1024 + 1
  have rimLengthNonneg : 0 ≤ rimLength :=
    (Data.Rat.Fraction.Order.Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Data.Rat.Fraction.Order.Arithmetic.mul_nonneg_direct
        (Data.Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le sheets)) (by decide +kernel))
      (by decide)).le
  let weight := 2 * uniformDiskSlope charts * rimLength
  have weightNonneg : 0 ≤ weight :=
    Data.Rat.Fraction.Order.Arithmetic.mul_nonneg_direct
      (Data.Rat.Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) (uniformDiskSlope_nonnegative charts))
      rimLengthNonneg
  let maximum := Approximation.Rational.Budget.Weighted.allowance diskReserve weight
  have maxPos : 0 < maximum :=
    Approximation.Rational.Budget.Weighted.allowance_positive diskReservePos weightNonneg
  have maxLt : 2 * uniformDiskSlope charts * maximum * rimLength < diskReserve :=
    (show 2 * uniformDiskSlope charts * maximum * rimLength = weight * maximum by
      dsimp only [weight]; ring1).trans_lt
      (Approximation.Rational.Budget.Weighted.mul_allowance_lt diskReservePos weightNonneg)
  let diskChordMax : {maximum : Rational // 0 < maximum ∧
      2 * uniformDiskSlope charts * maximum * rimLength < diskReserve} :=
    ⟨maximum, maxPos, maxLt⟩
  let diskDepth := prepareOriginalRimAngularDepth frameFibres.1.val diskChordMax.val
    diskChordMax.property.1 uniformOrdinary.minimumDepth
  ⟨scalars, uniformOrdinary, diskChordMax,
    ⟨max uniformOrdinary.minimumDepth diskDepth.val,
      Data.Nat.Order.le_max_left _ _, Data.Nat.Order.le_max_right _ _⟩⟩

end Purelib.Curves.Superelliptic.Periods.HigherDegree
