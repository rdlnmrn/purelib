module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClockBounds
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClockProofs
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanWedgeClocks
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimVal
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimWedgeSchedule
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeCapContacts
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeFaces
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SurfaceCuts
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Proof-free wedge stage selectors and clock floor/monotonicity pack for higher-degree periods -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars EnergyCollars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps ModelScalars fixedSlope_radius_bound)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeSupportRadii FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments

/-- Maximum of seven natural numbers. -/
@[expose] public def max7 (a b c d e f g : Nat) : Nat :=
  max a (max b (max c (max d (max e (max f g)))))

/-- First component bound for `max7`. -/
public theorem le_max7_1 (a b c d e f g : Nat) : a ≤ max7 a b c d e f g :=
  Data.Nat.Order.le_max_left _ _

/-- Second component bound for `max7`. -/
private theorem le_max7_2 (a b c d e f g : Nat) : b ≤ max7 a b c d e f g :=
  (Data.Nat.Order.le_max_left _ _).trans (Data.Nat.Order.le_max_right _ _)

/-- Third component bound for `max7`. -/
private theorem le_max7_3 (a b c d e f g : Nat) : c ≤ max7 a b c d e f g :=
  ((Data.Nat.Order.le_max_left _ _).trans (Data.Nat.Order.le_max_right _ _)).trans (Data.Nat.Order.le_max_right _ _)

/-- Fourth component bound for `max7`. -/
private theorem le_max7_4 (a b c d e f g : Nat) : d ≤ max7 a b c d e f g :=
  (((Data.Nat.Order.le_max_left _ _).trans (Data.Nat.Order.le_max_right _ _)).trans
    (Data.Nat.Order.le_max_right _ _)).trans (Data.Nat.Order.le_max_right _ _)

/-- Fifth component bound for `max7`. -/
private theorem le_max7_5 (a b c d e f g : Nat) : e ≤ max7 a b c d e f g :=
  ((((Data.Nat.Order.le_max_left _ _).trans (Data.Nat.Order.le_max_right _ _)).trans
    (Data.Nat.Order.le_max_right _ _)).trans (Data.Nat.Order.le_max_right _ _)).trans
    (Data.Nat.Order.le_max_right _ _)

/-- Sixth component bound for `max7`. -/
private theorem le_max7_6 (a b c d e f g : Nat) : f ≤ max7 a b c d e f g :=
  (((((Data.Nat.Order.le_max_left _ _).trans (Data.Nat.Order.le_max_right _ _)).trans
    (Data.Nat.Order.le_max_right _ _)).trans (Data.Nat.Order.le_max_right _ _)).trans
    (Data.Nat.Order.le_max_right _ _)).trans (Data.Nat.Order.le_max_right _ _)

/-- Seventh component bound for `max7`. -/
private theorem le_max7_7 (a b c d e f g : Nat) : g ≤ max7 a b c d e f g :=
  (((((Data.Nat.Order.le_max_right _ _).trans (Data.Nat.Order.le_max_right _ _)).trans
    (Data.Nat.Order.le_max_right _ _)).trans (Data.Nat.Order.le_max_right _ _)).trans
    (Data.Nat.Order.le_max_right _ _)).trans (Data.Nat.Order.le_max_right _ _)

set_option cleanup.letToHave false in
/-- Pure `Nat` selector for the synchronized source-wedge stage of a basis pair `(first, last)`. -/
@[expose] public def selectWedgeStage {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    (frame : FixedSlopeFrame saved.source)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Box}
    (collars : Collars (domains := frame.domains) realized 3 1 squareAt)
    {fine : collars.Refinement}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources prepared.cells ordinaryPolynomial constants ceiling}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords sources 0 0)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter)
    (fineInternal : fineCoords.InternalContacts)
    {fineLocations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 fineCoords}
    (fineContacts : Exteriors.Sewing.Contacts fineRealized.sewn.2 fineCoords fineLocations)
    (banks : caps.CornerBanks)
    (chartAt : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (rimProg : (j : Fin curve.differentialDimension) →
      (c : Fin perimeter.decomposition.components.length) → Fin (perimeter.componentWordAt c).length →
      GeometricApproximation)
    (first last : Fin curve.differentialDimension) (t : Rational) (htPos : 0 < t) (floor : Nat) : Nat :=
  let firstRows := basisRows curve first
  let lastRows := basisRows curve last
  let ordContactReq := ordContactTolerance (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    models firstRows lastRows attached.1.val.assembly fineInternal fineContacts t htPos
  let fanSch := prepareOuterFanWedgeSchedule frame collars caps models firstRows lastRows banks t htPos
  let rimSch := prepareRimWedgeSchedule charts saved models firstRows lastRows
    perimeter.decomposition.components.length (fun comp => (perimeter.componentWordAt comp).length)
    chartAt (rimProg first) t htPos
  let capRef := capRefDepth frame firstRows lastRows t htPos
  let capGap := capRowGapStage frame caps banks firstRows lastRows t htPos
  let ordReq := min ordContactReq.val (min fanSch.ordTol rimSch.ordTol)
  let ordReqPos : 0 < ordReq :=
    Basic.lt_min ordContactReq.property (Basic.lt_min fanSch.ordTolPos rimSch.ordTolPos)
  let ordSel := Selection.build 1 (by decide) floor ordReq ordReqPos
  max7 ordSel.stage capRef fanSch.capDepth fanSch.endStage capGap rimSch.diskModelFloor rimSch.diskObsStage

set_option cleanup.letToHave false in
/-- `selectWedgeStage` always exceeds the requested `floor`. -/
public theorem selectWedgeStage_ge_floor {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    (frame : FixedSlopeFrame saved.source)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Box}
    (collars : Collars (domains := frame.domains) realized 3 1 squareAt)
    {fine : collars.Refinement}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources prepared.cells ordinaryPolynomial constants ceiling}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords sources 0 0)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter)
    (fineInternal : fineCoords.InternalContacts)
    {fineLocations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 fineCoords}
    (fineContacts : Exteriors.Sewing.Contacts fineRealized.sewn.2 fineCoords fineLocations)
    (banks : caps.CornerBanks)
    (chartAt : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (rimProg : (j : Fin curve.differentialDimension) →
      (c : Fin perimeter.decomposition.components.length) → Fin (perimeter.componentWordAt c).length →
      GeometricApproximation)
    (first last : Fin curve.differentialDimension) (t : Rational) (htPos : 0 < t) (floor : Nat) :
    floor ≤ selectWedgeStage charts saved frame collars models attached perimeter
      fineInternal fineContacts banks chartAt rimProg first last t htPos floor := by
  unfold selectWedgeStage
  exact (Selection.build 1 (by decide) floor _ _).lower.trans (le_max7_1 _ _ _ _ _ _ _)

set_option cleanup.letToHave false in
/-- All nine scalar schedule inequalities satisfied by `selectWedgeStage`. -/
public theorem selectWedgeStage_bounds {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    (frame : FixedSlopeFrame saved.source)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Box}
    (collars : Collars (domains := frame.domains) realized 3 1 squareAt)
    {fine : collars.Refinement}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources prepared.cells ordinaryPolynomial constants ceiling}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords sources 0 0)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter)
    (fineInternal : fineCoords.InternalContacts)
    {fineLocations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 fineCoords}
    (fineContacts : Exteriors.Sewing.Contacts fineRealized.sewn.2 fineCoords fineLocations)
    (banks : caps.CornerBanks)
    (ordTol : Nat → Rational) (hOrdQuarter : ∀ s, ordTol s ≤ quarterRadius 1 s)
    (capSample capDepth diskObs diskModel : Nat → Nat)
    (hCapSampleGe : ∀ s, s ≤ capSample s) (hCapDepthGe : ∀ s, s ≤ capDepth s)
    (hDiskObsGe : ∀ s, s ≤ diskObs s) (hDiskModelGe : ∀ s, s ≤ diskModel s)
    (chartAt : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (rimProg : (j : Fin curve.differentialDimension) →
      (c : Fin perimeter.decomposition.components.length) → Fin (perimeter.componentWordAt c).length →
      GeometricApproximation)
    (first last : Fin curve.differentialDimension) (t : Rational) (htPos : 0 < t) (floor : Nat) :
    let stage := selectWedgeStage charts saved frame collars models attached perimeter
      fineInternal fineContacts banks chartAt rimProg first last t htPos floor
    let firstRows := basisRows curve first
    let lastRows := basisRows curve last
    let fanSch := prepareOuterFanWedgeSchedule frame collars caps models firstRows lastRows banks t htPos
    let rimSch := prepareRimWedgeSchedule charts saved models firstRows lastRows
      perimeter.decomposition.components.length (fun comp => (perimeter.componentWordAt comp).length)
      chartAt (rimProg first) t htPos
    ordTol stage ≤ (ordContactTolerance (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      models firstRows lastRows attached.1.val.assembly fineInternal fineContacts t htPos).val ∧
    ordTol stage ≤ fanSch.ordTol ∧
    capRefDepth frame firstRows lastRows t htPos ≤ capDepth stage ∧
    fanSch.capDepth ≤ capDepth stage ∧
    fanSch.endStage ≤ capSample stage ∧
    capRowGapStage frame caps banks firstRows lastRows t htPos ≤ capSample stage ∧
    ordTol stage ≤ rimSch.ordTol ∧
    rimSch.diskModelFloor ≤ diskModel stage ∧
    rimSch.diskObsStage ≤ diskObs stage := by
  dsimp only [selectWedgeStage]
  let firstRows := basisRows curve first
  let lastRows := basisRows curve last
  let ordContactReq := ordContactTolerance (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    models firstRows lastRows attached.1.val.assembly fineInternal fineContacts t htPos
  let fanSch := prepareOuterFanWedgeSchedule frame collars caps models firstRows lastRows banks t htPos
  let rimSch := prepareRimWedgeSchedule charts saved models firstRows lastRows
    perimeter.decomposition.components.length (fun comp => (perimeter.componentWordAt comp).length)
    chartAt (rimProg first) t htPos
  let capRef := capRefDepth frame firstRows lastRows t htPos
  let capGap := capRowGapStage frame caps banks firstRows lastRows t htPos
  let ordReq := min ordContactReq.val (min fanSch.ordTol rimSch.ordTol)
  let ordReqPos : 0 < ordReq :=
    Basic.lt_min ordContactReq.property (Basic.lt_min fanSch.ordTolPos rimSch.ordTolPos)
  let ordSel := Selection.build 1 (by decide) floor ordReq ordReqPos
  let stage := max7 ordSel.stage capRef fanSch.capDepth fanSch.endStage capGap
    rimSch.diskModelFloor rimSch.diskObsStage
  have hOrdLeReq : ordTol stage ≤ ordReq :=
    (hOrdQuarter stage).trans
      ((quarterRadius_antitone (by decide) (le_max7_1 _ _ _ _ _ _ _)).trans ordSel.accurate.le)
  exact ⟨hOrdLeReq.trans (Basic.min_le_left _ _),
    (hOrdLeReq.trans (Basic.min_le_right _ _)).trans (Basic.min_le_left _ _),
    (le_max7_2 _ _ _ _ _ _ _).trans (hCapDepthGe stage),
    (le_max7_3 _ _ _ _ _ _ _).trans (hCapDepthGe stage),
    (le_max7_4 _ _ _ _ _ _ _).trans (hCapSampleGe stage),
    (le_max7_5 _ _ _ _ _ _ _).trans (hCapSampleGe stage),
    (hOrdLeReq.trans (Basic.min_le_right _ _)).trans (Basic.min_le_right _ _),
    (le_max7_6 _ _ _ _ _ _ _).trans (hDiskModelGe stage),
    (le_max7_7 _ _ _ _ _ _ _).trans (hDiskObsGe stage)⟩

/-- Pure `Prop` bundle of all monotonicity and floor bounds on the six higher-degree clocks. -/
public structure ClockBoundsPack (uniformTol : Rational) (annularFloor rimMoveFloor : Nat)
    (ordTol : Nat → Rational) (capSample capDepth diskObs diskModel : Nat → Nat) : Prop where
  /-- Positivity of `ordTol`. -/
  ordTolPos : ∀ s, 0 < ordTol s
  /-- Quarter-radius bound on `ordTol`. -/
  hOrdQuarter : ∀ s, ordTol s ≤ quarterRadius 1 s
  /-- Uniform ordinary tolerance bound on `ordTol`. -/
  hOrdUniform : ∀ s, ordTol s ≤ uniformTol
  /-- Self-lower bound on `capSample`. -/
  hCapSampleSelf : ∀ s, s ≤ capSample s
  /-- Self-lower bound on `capDepth`. -/
  hCapDepthSelf : ∀ s, s ≤ capDepth s
  /-- Self-lower bound on `diskObs`. -/
  hDiskObsSelf : ∀ s, s ≤ diskObs s
  /-- Self-lower bound on `diskModel`. -/
  hDiskModelSelf : ∀ s, s ≤ diskModel s
  /-- Monotonicity of `diskObs`. -/
  hDiskObsMono : ∀ {a b}, a ≤ b → diskObs a ≤ diskObs b
  /-- Annular secant floor bound on `capSample`. -/
  hAnnularGe : ∀ s, annularFloor ≤ capSample s
  /-- Rim movement floor bound on `diskObs`. -/
  hMoveGe : ∀ s, rimMoveFloor ≤ diskObs s

set_option cleanup.letToHave false in
/-- Prove all ten clock floor and monotonicity bounds in a dedicated theorem budget. -/
public theorem freeCut_clockBounds {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    (frame : FixedSlopeFrame saved.source)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {scalars : ModelScalars prepared}
    (uniformOrdinary : UniformOrdinaryFloor prepared scalars)
    {slope reserve : Fin curve.polynomial.natDegree → Rational}
    (energyCollars : EnergyCollars (domains := frame.domains) realized frame.paidAt 3 1 slope reserve)
    {fine : energyCollars.val.Refinement}
    (fineOrdered : scalars.2.2.depth ≤ prepared.cells.depth + fine.1)
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps energyCollars.val fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords scalars.2.2 0 0)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source frame.domains ⟨prepared, realized⟩)
    (fineInternal : fineCoords.InternalContacts)
    {fineLocations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 fineCoords}
    (fineContacts : Exteriors.Sewing.Contacts fineRealized.sewn.2 fineCoords fineLocations)
    (banks : caps.CornerBanks)
    (al : Nat → Rational) (alPos : ∀ k, 0 < al k)
    (annularFloor rimMoveFloor : Nat) :
    let sameMesh := congrArg meshOwnerAt sameOrdinary
    let radiusBound : FixedSlopeSupportRadii frame energyCollars.val :=
      fun hole => fixedSlope_radius_bound (frame := frame) energyCollars hole
    let ordTol := basisOrdTol charts saved frame energyCollars.val models
      fineInternal fineContacts al alPos uniformOrdinary.tolerance
    let ordTolPos := basisOrdTol_pos charts saved frame energyCollars.val models
      fineInternal fineContacts al alPos uniformOrdinary.tolerance uniformOrdinary.tolerance_pos
    let ordPaid := basisOrdPaid charts saved frame energyCollars.val models
      fineInternal fineContacts al alPos uniformOrdinary.tolerance uniformOrdinary.tolerance_pos
    let capDepth := basisCapDepthClock frame energyCollars.val models al alPos
    let capSample := basisCapSampleClock radiusBound attached models fineOrdered banks al alPos
      ordTol ordTolPos ordPaid capDepth annularFloor
    let diskModel := basisDiskModelClock charts saved frame energyCollars.val models al alPos
    let diskObs := basisDiskObsClock (sourceFloor := 7) charts refRows saved attached
      payments sameOrdinary sameMesh perimeter al alPos diskModel rimMoveFloor
    ClockBoundsPack uniformOrdinary.tolerance annularFloor rimMoveFloor
      ordTol capSample capDepth diskObs diskModel := by
  intro sameMesh radiusBound ordTol ordTolPos ordPaid capDepth capSample diskModel diskObs
  refine ⟨ordTolPos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun s => basisOrdTol_le_quarter charts saved frame energyCollars.val models
      fineInternal fineContacts al alPos uniformOrdinary.tolerance s
  · exact basisOrdTol_le_uniform charts saved frame energyCollars.val models
      fineInternal fineContacts al alPos uniformOrdinary.tolerance
  · exact basisCapSampleClock_ge_self radiusBound attached models fineOrdered banks al alPos
      ordTol ordTolPos ordPaid capDepth annularFloor
  · exact self_le_makeMonotone _
  · exact self_le_makeMonotone _
  · exact self_le_makeMonotone _
  · exact fun h => makeMonotone_mono _ h
  · exact basisCapSampleClock_ge_annular radiusBound attached models fineOrdered banks al alPos
      ordTol ordTolPos ordPaid capDepth annularFloor
  · exact basisDiskObsClock_ge_move charts saved attached payments sameOrdinary sameMesh
      perimeter al alPos diskModel rimMoveFloor

/-- Reflexive equality on `dyadicEdges` factored to a 1-parameter theorem so `abstract nested proofs` never
captures a 25-parameter telescope. -/
public theorem dyadicEdges_rfl (n : Nat) :
    Subdivision.dyadicEdges n .first .last = Subdivision.dyadicEdges n .first .last := rfl

set_option cleanup.letToHave false in
/-- Source-wedge stage chosen for basis pair `(first, last)` and target `t` above `floor`. -/
@[expose] public def freeCutWedgeStage {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    (frame : FixedSlopeFrame saved.source)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    (collars : Collars (domains := frame.domains) realized 3 1 squareAt)
    {fine : collars.Refinement}
    {poly : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {consts : InverseRootComparison.Power.MismatchConstants
      ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceil : {v : Rational //
      v = InverseRootPolynomial.Power.threshold
        ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < v}}
    {sources : InverseSources prepared.cells poly consts ceil}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords sources 0 0)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source frame.domains ⟨prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, frame.domains.val⟩, prepared⟩)
    (fineInternal : fineCoords.InternalContacts)
    {fineLocations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 fineCoords}
    (fineContacts : Exteriors.Sewing.Contacts fineRealized.sewn.2 fineCoords fineLocations)
    (banks : caps.CornerBanks)
    (first last : Fin curve.differentialDimension) (t : Rational) (ht : 0 < t) (floor : Nat) : Nat :=
  selectWedgeStage charts saved frame collars models attached perimeter
    fineInternal fineContacts banks
    (attachedComponentBijection payments sameMesh perimeter).val.forward
    (fun j row pos =>
      let orig := cappedRimParameters (sourceFloor := 7) payments sameOrdinary sameMesh
        perimeter row pos (Subdivision.dyadicEdges fine.1 .first .last) (dyadicEdges_rfl fine.1)
      (transportChildRim refRows (basisRows curve j) orig.2.2).2.1.val)
    first last t ht floor

end Purelib.Curves.Superelliptic.Periods.HigherDegree
