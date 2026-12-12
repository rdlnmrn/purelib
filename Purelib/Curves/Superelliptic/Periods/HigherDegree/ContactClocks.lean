module

import Purelib.Data.Nat.Order
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope.Payments
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutRequest
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Payment
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.BaseFrame
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClockHelpers
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FixedSlopeSources
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanPaid
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimRequirements
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimSchedule
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Minimal-binder basis clock schedules for ordinary, branch-cap, and infinity-disk contacts -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_pos)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound denseLipschitzBound_pos)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Roots
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeSupportRadii FrameAttachment OuterFanBudget)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafRefinements prepareLeafPrimitives prepareLeafRefinements prepareOrdinarySeamRequest)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
open BranchOverlaps.ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (FaceQuery)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments

section CoreClocks

variable {sheets : Nat} {curve : Curve sheets}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {products : RootProducts curve} (charts : ComponentCoordinates products)
  {refCoeffs : GaussianVector curve.differentialDimension}
  {refRows : curve.RowPolynomials refCoeffs} {movementStart : Nat}
  (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart)
  {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
  {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation}
  {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  (collars : Collars (domains := frame.domains) realized collarStart collarRequest squareAt)
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {coordinates : Coordinates fine.2.val}
  {ordinaryPolynomial : CoefficientPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceiling : {value : Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
  {sources : InverseSources prepared.cells ordinaryPolynomial constants ceiling}
  {current modelStart : Nat}
  (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    coordinates sources current modelStart)
  (internal : coordinates.InternalContacts)
  {retained : Exteriors.Sewing.Coordinates fineRealized.sewn.2 coordinates}
  (exterior : Exteriors.Sewing.Contacts fineRealized.sewn.2 coordinates retained)

set_option cleanup.letToHave false in
/-- Common ordinary reciprocal tolerance at stage `s` for any positive allowance schedule `al`. -/
public def basisOrdTol (al : Nat → Rational) (alPos : ∀ s, 0 < al s)
    (uniformOrdTol : Rational) (s : Nat) : Rational :=
  min (quarterRadius 1 s) (min uniformOrdTol (finMinRat 1 fun j : Fin curve.differentialDimension =>
    let rows := basisRows curve j
    min (prepareOrdinarySeamRequest (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
          rows models internal exterior (al s) (alPos s)).val
      (min (prepareOuterFanRequirements frame collars models rows (al s) (alPos s)).ordTol
        (prepareRimRequirements charts saved models rows (al s) (alPos s)).ordTol)))

/-- Positivity of `basisOrdTol`. -/
public theorem basisOrdTol_pos (al : Nat → Rational) (alPos : ∀ s, 0 < al s)
    (uniformOrdTol : Rational) (uniformOrdTolPos : 0 < uniformOrdTol) (s : Nat) :
    0 < basisOrdTol charts saved frame collars models internal exterior al alPos uniformOrdTol s := by
  refine Basic.lt_min (quarterRadius_pos (by decide) s) (Basic.lt_min uniformOrdTolPos ?_)
  refine finMinRat_pos (by decide : (0 : Rational) < 1) fun j => ?_
  let rows := basisRows curve j
  exact Basic.lt_min
    (prepareOrdinarySeamRequest (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      rows models internal exterior (al s) (alPos s)).property.1
    (Basic.lt_min (prepareOuterFanRequirements frame collars models rows (al s) (alPos s)).ordTolPos
      (prepareRimRequirements charts saved models rows (al s) (alPos s)).ordTolPos)

/-- `basisOrdTol` is at most `quarterRadius 1 s`. -/
public theorem basisOrdTol_le_quarter (al : Nat → Rational) (alPos : ∀ s, 0 < al s)
    (uniformOrdTol : Rational) (s : Nat) :
    basisOrdTol charts saved frame collars models internal exterior al alPos uniformOrdTol s ≤ quarterRadius 1 s :=
  Basic.min_le_left _ _

/-- `basisOrdTol` is at most `uniformOrdTol`. -/
public theorem basisOrdTol_le_uniform (al : Nat → Rational) (alPos : ∀ s, 0 < al s)
    (uniformOrdTol : Rational) (s : Nat) :
    basisOrdTol charts saved frame collars models internal exterior al alPos uniformOrdTol s ≤ uniformOrdTol :=
  (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)

/-- `basisOrdTol` pays the ordinary seam request of every basis differential `j`. -/
public theorem basisOrdTol_le_seam (al : Nat → Rational) (alPos : ∀ s, 0 < al s)
    (uniformOrdTol : Rational) (s : Nat) (j : Fin curve.differentialDimension) :
    basisOrdTol charts saved frame collars models internal exterior al alPos uniformOrdTol s ≤
      (prepareOrdinarySeamRequest (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        (basisRows curve j) models internal exterior (al s) (alPos s)).val :=
  (Basic.min_le_right _ _).trans ((Basic.min_le_right _ _).trans
    ((finMinRat_le 1 _ j).trans (Basic.min_le_left _ _)))

/-- `basisOrdTol` pays the outer-fan ordinary tolerance of every basis differential `j`. -/
public theorem basisOrdTol_le_fan (al : Nat → Rational) (alPos : ∀ s, 0 < al s)
    (uniformOrdTol : Rational) (s : Nat) (j : Fin curve.differentialDimension) :
    basisOrdTol charts saved frame collars models internal exterior al alPos uniformOrdTol s ≤
      (prepareOuterFanRequirements frame collars models (basisRows curve j) (al s) (alPos s)).ordTol :=
  (Basic.min_le_right _ _).trans ((Basic.min_le_right _ _).trans
    ((finMinRat_le 1 _ j).trans ((Basic.min_le_right _ _).trans (Basic.min_le_left _ _))))

/-- `basisOrdTol` pays the infinity-rim ordinary tolerance of every basis differential `j`. -/
public theorem basisOrdTol_le_rim (al : Nat → Rational) (alPos : ∀ s, 0 < al s)
    (uniformOrdTol : Rational) (s : Nat) (j : Fin curve.differentialDimension) :
    basisOrdTol charts saved frame collars models internal exterior al alPos uniformOrdTol s ≤
      (prepareRimRequirements charts saved models (basisRows curve j) (al s) (alPos s)).ordTol :=
  (Basic.min_le_right _ _).trans ((Basic.min_le_right _ _).trans
    ((finMinRat_le 1 _ j).trans ((Basic.min_le_right _ _).trans (Basic.min_le_right _ _))))

/-- Common ordinary leaf-refinement payment at stage `s`. -/
public def basisOrdPaid (al : Nat → Rational) (alPos : ∀ s, 0 < al s)
    (uniformOrdTol : Rational) (uniformOrdTolPos : 0 < uniformOrdTol) (s : Nat) :
    LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models
      (basisOrdTol charts saved frame collars models internal exterior al alPos uniformOrdTol s) :=
  prepareLeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models
    (basisOrdTol charts saved frame collars models internal exterior al alPos uniformOrdTol s)
    (basisOrdTol_pos charts saved frame collars models internal exterior al alPos uniformOrdTol uniformOrdTolPos s)

/-- Monotone cap model depth clock paying all basis outer-fan requirements. -/
@[expose] public def basisCapDepthClock (al : Nat → Rational) (alPos : ∀ s, 0 < al s) : Nat → Nat :=
  makeMonotone fun s => finMaxNat s fun j : Fin curve.differentialDimension =>
    (prepareOuterFanRequirements frame collars models (basisRows curve j) (al s) (alPos s)).capDepthFloor

/-- Monotone infinity-disk model stage clock paying all basis rim requirements. -/
@[expose] public def basisDiskModelClock (al : Nat → Rational) (alPos : ∀ s, 0 < al s) : Nat → Nat :=
  makeMonotone fun s => finMaxNat s fun j : Fin curve.differentialDimension =>
    (prepareRimRequirements charts saved models (basisRows curve j) (al s) (alPos s)).diskModelFloor

end CoreClocks

section CapClock

variable {sheets : Nat} {curve : Curve sheets}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {original : BranchGrid neighborhoods higher} {frame : FixedSlopeFrame original}
  {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation}
  {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := frame.domains) realized collarStart collarRequest squareAt}
  (radiusBound : FixedSlopeSupportRadii frame collars)
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} (attached : FrameAttachment fineRealized caps)
  {coordinates : Coordinates fine.2.val}
  {ordinaryPolynomial : CoefficientPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceiling : {value : Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
  {sources : InverseSources prepared.cells ordinaryPolynomial constants ceiling}
  {current modelStart : Nat}
  (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    coordinates sources current modelStart)
  (ordered : sources.depth ≤ prepared.cells.depth + fine.1)
  (banks : caps.CornerBanks)

/-- Build the `FixedSlopeOuterPayments` for one hole directly using `prepareCornerPrimitive` and `banks`. -/
@[expose] public def capHoleOuterPayments {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (capDepth : Nat)
    (al : Rational) (alPos : 0 < al) (hole : Fin prepared.faces.holes.length) :
    let geometry := (collars.2.2.get hole).geometry
    let cap := caps.get hole
    let support := (frame.get (prepared.faces.holes[hole.val]'hole.isLt).index).support
    FaceQuery.CornerBank.FixedSlopeOuterPayments geometry cap (banks.get hole) support rows capDepth 0 0 al :=
  let geometry := (collars.2.2.get hole).geometry
  let cap := caps.get hole
  let support := (frame.get (prepared.faces.holes[hole.val]'hole.isLt).index).support
  let cached := support.prepareCornerPrimitive rows capDepth
  let slope := denseLipschitzBound cached.1.value support.cap.box
  ⟨cached, FaceQuery.prepareRowOuterPayments geometry cap (FaceQuery.CornerBank.queries geometry cap (banks.get hole))
    0 0 (al / slope) (by exact Field.div_pos_direct alPos (denseLipschitzBound_pos cached.1.value support.cap.box))⟩

/-- The cap observation stage pays the annulus, cap depth and every differential on the finite basis. -/
@[expose] public def capObservationClock {count : Nat} (annulus : Nat) (depth : Nat → Nat)
    (basis : Nat → Fin count → Nat) : Nat → Nat :=
  makeMonotone fun s => max annulus (max (depth s) (finMaxNat s (basis s)))

/-- A later observation still pays the earlier cap depth and the complete row and fan request for that basis index. -/
private theorem capObservationClock_paid {count : Nat} (annulus : Nat) (depth : Nat → Nat)
    (basis : Nat → Fin count → Nat) {first later : Nat} (ordered : first ≤ later) (j : Fin count) :
    depth first ≤ capObservationClock annulus depth basis later ∧
    basis first j ≤ capObservationClock annulus depth basis later := by
  let raw (s : Nat) := max annulus (max (depth s) (finMaxNat s (basis s)))
  have paid := (raw_le_makeMonotone raw first).trans (makeMonotone_mono raw ordered)
  exact ⟨((Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_right _ _)).trans paid,
    ((le_finMaxNat first _ j).trans ((Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_right _ _))).trans paid⟩

set_option cleanup.letToHave false in
/-- Monotone cap observation stage clock paying annular, outer-row, and outer-fan requirements. -/
@[expose] public def basisCapSampleClock (al : Nat → Rational) (alPos : ∀ s, 0 < al s)
    (tol : Nat → Rational) (tolPos : ∀ s, 0 < tol s)
    (ordPaid : ∀ s, LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models (tol s))
    (capDepth : Nat → Nat) (annularStage : Nat) : Nat → Nat :=
  capObservationClock annularStage capDepth fun s (j : Fin curve.differentialDimension) =>
    let rows := basisRows curve j
    let prim := prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      rows models (ordPaid s).stage
    let fanStage := prepareOuterFanSampleStage radiusBound attached.1.val ordered rows banks (al s) (alPos s)
      (ordPaid s) (tolPos s) prim (capDepth s)
    let rowStage := finMaxNat 0 fun hole : Fin prepared.faces.holes.length =>
      FaceQuery.CornerBank.FixedSlopeOuterPayments.stage (collars.2.2.get hole).geometry (caps.get hole)
        (capHoleOuterPayments banks rows (capDepth s) (al s) (alPos s) hole) 0
    max fanStage rowStage

set_option cleanup.letToHave false in
/-- The same scheduled cap pays its ordinary rows and mixed outer fans at every later observation.
Both comparisons use the original corner banks and the ordinary primitives of the paid leaf models. -/
public theorem basisCapSampleClock_payments (al : Nat → Rational) (alPos : ∀ s, 0 < al s)
    (tol : Nat → Rational) (tolPos : ∀ s, 0 < tol s)
    (paid : ∀ s, LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models (tol s))
    (capDepth : Nat → Nat) (annularStage s : Nat) (j : Fin curve.differentialDimension)
    (ordLeFan : tol s ≤ (prepareOuterFanRequirements frame collars models (basisRows curve j) (al s) (alPos s)).ordTol)
    (capDepthGe : (prepareOuterFanRequirements frame collars models (basisRows curve j)
      (al s) (alPos s)).capDepthFloor ≤ capDepth s)
    (sample : Nat) (ready : basisCapSampleClock radiusBound attached models ordered banks al alPos tol tolPos paid
      capDepth annularStage s ≤ sample) :
    let rows := basisRows curve j
    let ordPrim := prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models (paid s).stage
    let capTbl := prepareFixedSlopeTablesOnBanks frame caps banks radiusBound rows sample (capDepth s)
    (∀ hole : Fin prepared.faces.holes.length, capTbl.OuterRowsPaid hole (al s)) ∧
      ∀ (row : Fin caps.counts.count)
        (index : let hole := Fin.cast caps.counts.count_eq row
          Fin (collars.2.2.get hole).geometry.collar.count)
        (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq row)).interior + 1)),
        OuterFanBudget attached.1.val (ordPrim.cornerValues attached.1.val.assembly)
          (fun r f => capTbl.primitiveTables.get r f) row index fan (al s) := by
  intro rows ordPrim capTbl
  let capEntries := prepareFixedSlopeRowsOnBanks frame caps banks radiusBound rows sample (capDepth s)
  have floors : capDepth s ≤ basisCapSampleClock radiusBound attached models ordered banks al alPos tol tolPos
      paid capDepth annularStage s ∧ _ := capObservationClock_paid annularStage capDepth _ (Nat.le_refl s) j
  have hCapDepthLeSample := floors.1.trans ready
  have hBasisCapLe := floors.2.trans ready
  constructor
  · intro hole index
    let outerPay := capHoleOuterPayments banks rows (capDepth s) (al s) (alPos s) hole
    have hHoleGe :
        FaceQuery.CornerBank.FixedSlopeOuterPayments.stage (collars.2.2.get hole).geometry (caps.get hole)
          outerPay 0 ≤ sample :=
      ((le_finMaxNat 0 _ hole).trans (Nat.Order.le_max_right _ _)).trans hBasisCapLe
    have hSample := FaceQuery.CornerBank.FixedSlopeOuterPayments.samples_lt
      (collars.2.2.get hole).geometry (caps.get hole) outerPay 0 sample hHoleGe index
    have hPrimEq := prepareFixedSlopeRowsOnBanks_primitive frame caps banks radiusBound rows
      sample (capDepth s) hole
    have hValEq : (capTbl.get hole).2.primitive.value = outerPay.1.1.value :=
      congrArg (·.value) hPrimEq
    have hGoalEq :
        al s / denseLipschitzBound (capTbl.get hole).2.primitive.value
            (frame.get (prepared.faces.holes[hole.val]'hole.isLt).index).support.cap.box =
          al s / denseLipschitzBound outerPay.1.1.value
            (frame.get (prepared.faces.holes[hole.val]'hole.isLt).index).support.cap.box :=
      congrArg (fun poly : CoefficientPolynomial => al s / denseLipschitzBound poly
        (frame.get (prepared.faces.holes[hole.val]'hole.isLt).index).support.cap.box) hValEq
    exact hSample.trans_eq hGoalEq.symm
  · intro row index fan
    exact outerFanSampleStage_paid radiusBound attached.1.val ordered rows banks (al s) (alPos s) (paid s) (tolPos s)
      ordLeFan ordPrim (capDepth s) capDepthGe sample
      ((Nat.Order.le_max_left _ _).trans hBasisCapLe)
      hCapDepthLeSample capEntries
      (prepareFixedSlopeRowsOnBanks_primitive frame caps banks radiusBound rows sample (capDepth s))
      row index fan

end CapClock

section DiskClock

variable {sheets : Nat} {curve : Curve sheets}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {products : RootProducts curve} (charts : ComponentCoordinates products)
  {refCoeffs : GaussianVector curve.differentialDimension}
  (refRows : curve.RowPolynomials refCoeffs) {movementStart : Nat}
  (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart)
  {sourceFloor frameRequest : Nat}
  {original : BranchGrid neighborhoods higher} {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation}
  {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} (attached : FrameAttachment fineRealized caps)
  (payments : SourcePayments.{0} saved (Nat.max sourceFloor fine.1) frameRequest)
  (sameOrdinary :
    (⟨⟨saved.source, saved.framed⟩, saved.meshes, saved.realized⟩ : OrdinaryRealization neighborhoods higher) =
      ⟨⟨original, domains.val⟩, prepared, realized⟩)
  (sameMesh :
    let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
      BoundaryGrid.Meshes frame.2
    (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨original, domains.val⟩, prepared⟩)
  (perimeter : attached.Perimeter)

set_option cleanup.letToHave false in
/-- Monotone infinity-disk observation stage clock paying rim movement, orientation, and endpoint requirements. -/
@[expose] public def basisDiskObsClock (al : Nat → Rational) (alPos : ∀ s, 0 < al s)
    (diskModel : Nat → Nat) (rimMovementFloor : Nat) : Nat → Nat :=
  makeMonotone fun s =>
    let intervals := Subdivision.dyadicEdges fine.1 .first .last
    max rimMovementFloor (finMaxNat s fun j : Fin curve.differentialDimension =>
      prepareRimObservationStage (sourceFloor := sourceFloor) payments sameOrdinary sameMesh perimeter intervals rfl
        (basisRows curve j) (diskModel s) (al s) (alPos s))

end DiskClock

section ClockEqsSection

variable {sheets : Nat} {curve : Curve sheets}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {products : RootProducts curve} (charts : ComponentCoordinates products)
  {refRows : curve.RowPolynomials (referenceCoefficients curve)}
  (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
  (frame : FixedSlopeFrame saved.source)
  {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation}
  {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
  (collars : Collars (domains := frame.domains) realized 3 1 squareAt)
  (radiusBound : FixedSlopeSupportRadii frame collars)
  {fine : collars.Refinement}
  {poly : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {consts : InverseRootComparison.Power.MismatchConstants
    ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceil : {v : Rational //
    v = InverseRootPolynomial.Power.threshold
      ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < v}}
  {sources : InverseSources prepared.cells poly consts ceil}
  (fineOrdered : sources.depth ≤ prepared.cells.depth + fine.1)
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
  (al : Nat → Rational) (alPos : ∀ k, 0 < al k)
  (annularStage rimMoveStage : Nat)
  (uniformTol : Rational) (uniformTolPos : 0 < uniformTol)

/-- Pure `Prop` bundle recording the defining equalities of the six opaque clock variables. -/
@[expose] public def ClockEqs
    (ordTol : Nat → Rational) (ordTolPos : ∀ s, 0 < ordTol s)
    (ordPaid : ∀ s, LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models (ordTol s))
    (capDepth capSample diskModel diskObs : Nat → Nat) : Prop :=
  (ordTol = basisOrdTol charts saved frame collars models fineInternal fineContacts al alPos uniformTol) ∧
  (HEq ordPaid
    (basisOrdPaid charts saved frame collars models fineInternal fineContacts al alPos uniformTol uniformTolPos)) ∧
  (capDepth = basisCapDepthClock frame collars models al alPos) ∧
  (capSample = basisCapSampleClock radiusBound attached models fineOrdered banks al alPos
    ordTol ordTolPos ordPaid capDepth annularStage) ∧
  (diskModel = basisDiskModelClock charts saved frame collars models al alPos) ∧
  (diskObs = basisDiskObsClock (sourceFloor := 7) charts refRows saved attached
    payments sameOrdinary sameMesh perimeter al alPos diskModel rimMoveStage)

end ClockEqsSection

end Purelib.Curves.Superelliptic.Periods.HigherDegree
