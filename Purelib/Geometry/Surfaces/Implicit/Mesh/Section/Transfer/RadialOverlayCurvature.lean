module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayComparison
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaAlignmentGridBank
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaAlignmentGridPayment
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Request
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.FiniteSum.Fin

/-! # Compare the original signed mesh readings on the geometric common overlay -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic (abs_nonneg_direct pow_le_pow_direct)
open Bounds.Abs (abs_sq_direct)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (Stage)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Surface.Triangulation (Gluing Incidence)
open FaceLift (ConvexWeights)
open TargetBank (RadialMassBank)

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation} {center : Vector3 Rational}
  {firstSpatial firstExtra lastSpatial lastExtra : Nat} {quarter : QuarterPeriod.Quadrature}
  {firstReading : CurvatureReading first firstSpatial firstExtra quarter}
  {lastReading : CurvatureReading last lastSpatial lastExtra quarter}
  {saved : Boundaries first last center} {images : Images saved}
  {admitted : ∀ face, (images.readings.get face).images.isSome = true}
  {candidate : SewnOverlap.Candidate (pairs images.readings admitted)}
  {gluing : Gluing candidate.owner} {incidence : Incidence gluing}
  {firstTarget : TargetBank (candidate.firstImages incidence)}
  {lastTarget : TargetBank (candidate.lastImages incidence)}
  {firstReady : ∀ child, firstTarget.Located child} {lastReady : ∀ child, lastTarget.Located child}
  {firstCovers : firstTarget.CoverBank firstReady} {lastCovers : lastTarget.CoverBank lastReady}
  {firstCovered : ∀ face, firstCovers.Covered face} {lastCovered : ∀ face, lastCovers.Covered face}

/-- Select the enclosure used for the original signed curvature readings.

The observed mode uses the original charged contributions to each
common child. The geometric mode uses the retagging and frame bounds,
whose certificates relate those observations to common local samples.
-/
public inductive CurvatureEstimate where
  /-- Use the signed original contributions to each common child. -/
  | observed
  /-- Use the evaluated geometric envelope at the same retained leaf tags and crossings. -/
  | geometric

section Child

variable (firstBank : RadialMassBank firstCovers firstCovered firstReading)
  (lastBank : RadialMassBank lastCovers lastCovered lastReading)
  (global : Fin (Stage.start incidence candidate.index.keys.get).faceCount)

/-- The checked payment or original area alignment failure of one retained common triangle.

Both native indices come from the actual covers' occurrence inventories.
The two original placements are recovered from the already accepted paired projections.
-/
public abbrev ChildPayment :=
  let firstFace := (firstTarget.get global).1.index
  let lastFace := (lastTarget.get global).1.index
  let firstSlot := firstCovers.childOccurrence global
  let lastSlot := lastCovers.childOccurrence global
  let placed := images.placementsAt admitted candidate incidence global
  let firstRead := fun corner => ((firstCovers.get firstFace).1.corners_read firstSlot.val corner).trans
    (congrArg (fun row => row.corner corner)
      ((congrArg (candidate.firstImages incidence).get firstSlot.property).trans placed.property.1))
  let lastRead := fun corner => ((lastCovers.get lastFace).1.corners_read lastSlot.val corner).trans
    (congrArg (fun row => row.corner corner)
      ((congrArg (candidate.lastImages incidence).get lastSlot.property).trans placed.property.2))
  PairedCellGrid.Inspection.QuarterPayment
    (firstCover := firstCovers.read firstFace (firstCovered firstFace))
    (lastCover := lastCovers.read lastFace (lastCovered lastFace))
    (firstBank.get firstFace).1 (lastBank.get lastFace).1 firstSlot.val lastSlot.val firstRead lastRead

/-- The barycenter of each common triangle is an admissible leaf tag. -/
private def leafTag : ConvexWeights :=
  ⟨fun _ => 1 / 3, (fun _ => (by decide +kernel : 0 ≤ (1 / 3 : Rational))), by decide +kernel⟩

/-- Check both native area alignments and compute one signed curvature payment for this actual child. -/
public def payChild (estimate : CurvatureEstimate) :
    ChildPayment firstBank lastBank global :=
  let firstFace := (firstTarget.get global).1.index
  let lastFace := (lastTarget.get global).1.index
  let firstSlot := firstCovers.childOccurrence global
  let lastSlot := lastCovers.childOccurrence global
  let placed := images.placementsAt admitted candidate incidence global
  let grid := firstBank.inspectPairedChild lastBank global firstFace lastFace
    firstSlot.val lastSlot.val placed.val.1.val placed.val.2.val
    firstSlot.property lastSlot.property placed.property.1 placed.property.2
  let firstCover := firstCovers.read firstFace (firstCovered firstFace)
  let lastCover := lastCovers.read lastFace (lastCovered lastFace)
  match estimate with
  | .observed => grid.checkObservedQuarterPayment (firstCover := firstCover) (lastCover := lastCover)
  | .geometric =>
    grid.checkQuarterPayment (firstCover := firstCover) (lastCover := lastCover) leafTag

end Child

section Mesh

variable (firstBank : RadialMassBank firstCovers firstCovered firstReading)
  (lastBank : RadialMassBank lastCovers lastCovered lastReading)

/-- The cached attempt at every actual index of the common triangulation. -/
public abbrev ChildPayments :=
  DependentVector fun child => ChildPayment firstBank lastBank child

namespace ChildPayments
variable {firstBank lastBank}

/-- This original common child has a paid signed-quarter difference. -/
@[expose] public def Paid (payments : ChildPayments firstBank lastBank)
    (child : Fin (Stage.start incidence candidate.index.keys.get).faceCount) : Prop :=
  (payments.get child).fee.isSome = true

/-- Check every cached child attempt, reporting the first unresolved original occurrence. -/
public def verify (payments : ChildPayments firstBank lastBank) : Check payments.Paid :=
  letI : DecidablePred payments.Paid := fun child =>
    inferInstanceAs (Decidable ((payments.get child).fee.isSome = true))
  Check.check payments.Paid

/-- Recover the exact native payment for the same global child index in both original readings. -/
public def read (payments : ChildPayments firstBank lastBank)
    (child : Fin (Stage.start incidence candidate.index.keys.get).faceCount) (paid : payments.Paid child) :
    {fee : Rational // Fraction.abs (lastBank.childQuarter child - firstBank.childQuarter child) ≤ fee} := by
  let fee := (payments.get child).fee.get paid
  refine ⟨fee.val, ?_⟩
  rw [firstBank.childQuarter_eq_ownerQuarter, lastBank.childQuarter_eq_ownerQuarter]
  exact fee.property

end ChildPayments

/-- Read the signed discrepancy charged to the same original child in both verified covers.

The original owners of the two charge entries are recovered directly
from the retained inverse occurrence lists. Exact signed area payment of
each original parent is used by the whole-mesh normalization.
-/
private def observedFee (child : Fin (Stage.start incidence candidate.index.keys.get).faceCount) :
    {fee : Rational // Fraction.abs (lastBank.childQuarter child - firstBank.childQuarter child) ≤ fee} := by
  let firstFace := (firstTarget.get child).1.index
  let lastFace := (lastTarget.get child).1.index
  let firstSlot := firstCovers.childOccurrence child
  let lastSlot := lastCovers.childOccurrence child
  let firstQuarter := (firstBank.get firstFace).1.ownerQuarter firstSlot.val
  let lastQuarter := (lastBank.get lastFace).1.ownerQuarter lastSlot.val
  refine ⟨Fraction.abs (lastQuarter - firstQuarter), ?_⟩
  rw [firstBank.childQuarter_eq_ownerQuarter, lastBank.childQuarter_eq_ownerQuarter]

/-- The original curvature reading discrepancy, bounded in rational full-turn units. -/
public abbrev ReadingBound (firstReading : CurvatureReading first firstSpatial firstExtra quarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra quarter) :=
  {fee : Rational // Fraction.abs (lastReading.value - firstReading.value) ≤ fee}

set_option genInjectivity false in
/-- The checked curvature outcome on an already matched covering stage.

A nonconserving original face or unmatched child retains the actual
finite bank and failing occurrence. The numerical outcome keeps the
computed enclosure even when the squared request exceeds its accuracy.
-/
public inductive CurvaturePayment
    (firstCovers : firstTarget.CoverBank firstReady) (lastCovers : lastTarget.CoverBank lastReady)
    (firstCovered : ∀ face, firstCovers.Covered face) (lastCovered : ∀ face, lastCovers.Covered face)
    (firstReading : CurvatureReading first firstSpatial firstExtra quarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra quarter) (request : Request) where
  /-- The first mesh retained an unconserved original face and its native cell failure. -/
  | firstMass (bank : RadialMassBank firstCovers firstCovered firstReading)
      (face : Fin first.flat.faceCount) (failed : ¬ bank.Paid face)
  /-- The first mesh passed, and the last mesh retained an unconserved original face. -/
  | lastMass (firstBank : RadialMassBank firstCovers firstCovered firstReading)
      (firstPaid : ∀ face, firstBank.Paid face)
      (bank : RadialMassBank lastCovers lastCovered lastReading)
      (face : Fin last.flat.faceCount) (failed : ¬ bank.Paid face)
  /-- Both original area banks passed, with unresolved alignment on the common triangulation. -/
  | child (firstBank : RadialMassBank firstCovers firstCovered firstReading)
      (lastBank : RadialMassBank lastCovers lastCovered lastReading)
      (firstPaid : ∀ face, firstBank.Paid face) (lastPaid : ∀ face, lastBank.Paid face)
      (payments : ChildPayments firstBank lastBank)
      (child : Fin (Stage.start incidence candidate.index.keys.get).faceCount) (failed : ¬ payments.Paid child)
  /-- The exact signed reading difference satisfies the caller's squared-error request. -/
  | paid (bound : ReadingBound firstReading lastReading)
      (within : (lastReading.value - firstReading.value) ^ 2 < request.targetSq)
  /-- The geometric enclosure is available, and its squared bound leaves the request unresolved. -/
  | accuracy (bound : ReadingBound firstReading lastReading) (outside : ¬ bound.val ^ 2 < request.targetSq)

/-- Recover the paid enclosure and its exact squared-error guarantee from a successful comparison. -/
public def CurvaturePayment.paidBound {request : Request}
    (payment : CurvaturePayment firstCovers lastCovers firstCovered lastCovered firstReading lastReading request) :
    Option { _bound : ReadingBound firstReading lastReading //
      (lastReading.value - firstReading.value) ^ 2 < request.targetSq } :=
  match payment with
  | .paid bound within => some ⟨bound, within⟩
  | _ => none

end Mesh

/-- Check and pay the original closed-mesh curvature gap reusing already-inspected radial mass banks. -/
public def checkCurvatureWithBanks
    {firstCovers : firstTarget.CoverBank firstReady} {lastCovers : lastTarget.CoverBank lastReady}
    {firstCovered : ∀ face, firstCovers.Covered face} {lastCovered : ∀ face, lastCovers.Covered face}
    {firstReading : CurvatureReading first firstSpatial firstExtra quarter}
    {lastReading : CurvatureReading last lastSpatial lastExtra quarter}
    (firstBank : RadialMassBank firstCovers firstCovered firstReading)
    (firstPaid : ∀ face, firstBank.Paid face)
    (lastBank : RadialMassBank lastCovers lastCovered lastReading)
    (lastPaid : ∀ face, lastBank.Paid face)
    (request : Request)
    (estimate : CurvatureEstimate := .observed) :
    CurvaturePayment firstCovers lastCovers firstCovered lastCovered firstReading lastReading request :=
  let finish (bound : ReadingBound firstReading lastReading) :
      CurvaturePayment firstCovers lastCovers firstCovered lastCovered firstReading lastReading request :=
    if paid : bound.val ^ 2 < request.targetSq then
      .paid bound (by
        have squared := pow_le_pow_direct (abs_nonneg_direct _) bound.property 2
        rw [abs_sq_direct] at squared
        exact squared.trans_lt paid)
    else .accuracy bound paid
  match estimate with
  | .observed =>
    let fees := DependentVector.ofFn (observedFee firstBank lastBank)
    finish (firstBank.readingsGap lastBank firstPaid lastPaid fees)
  | .geometric =>
    let payments := (curvatureFaces true fun child =>
      payChild firstBank lastBank child .geometric).val
    match ChildPayments.verify payments with
    | .invalid child failed => .child firstBank lastBank firstPaid lastPaid payments child failed
    | .valid complete =>
      let fees := DependentVector.ofFn fun child => ChildPayments.read payments child (complete child)
      finish (firstBank.readingsGap lastBank firstPaid lastPaid fees)

/-- Check and pay the original closed-mesh curvature gap on the already verified common covering stage.

The geometric route builds each child grid once at its original
common index. The observed route reads the same mass payments directly.
Both accepted native areas and signed quarter sums participate
in the returned bound.
-/
public def checkCurvature
    (firstCovers : firstTarget.CoverBank firstReady) (lastCovers : lastTarget.CoverBank lastReady)
    (firstCovered : ∀ face, firstCovers.Covered face) (lastCovered : ∀ face, lastCovers.Covered face)
    (firstReading : CurvatureReading first firstSpatial firstExtra quarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra quarter)
    (request : Request)
    (estimate : CurvatureEstimate := .observed) :
    CurvaturePayment firstCovers lastCovers firstCovered lastCovered firstReading lastReading request :=
  let firstBank := TargetBank.inspectRadialMasses firstCovers firstCovered firstReading
  match firstBank.verify with
  | .invalid face failed => .firstMass firstBank face failed
  | .valid firstPaid =>
    let lastBank := TargetBank.inspectRadialMasses lastCovers lastCovered lastReading
    match lastBank.verify with
    | .invalid face failed => .lastMass firstBank firstPaid lastBank face failed
    | .valid lastPaid =>
      checkCurvatureWithBanks firstBank firstPaid lastBank lastPaid request estimate

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay
