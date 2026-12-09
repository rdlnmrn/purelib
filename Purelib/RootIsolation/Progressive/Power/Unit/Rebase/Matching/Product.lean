module

public import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
public import Purelib.Riemann.RootContinuation.CoherentRoot.Identification
import Purelib.Data.Vector.Dependent

public import Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching.Preparation
public import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Localization
public import Purelib.RootIsolation.Progressive.Power.Unit.Move.Track.Product
public import Purelib.RootIsolation.Progressive.Power.Unit.Owner.Preparation
import Purelib.RootIsolation.Progressive.Power.Unit.Frame.Comparison
import Purelib.RootIsolation.Track.Comparison.Refinement
import Purelib.RootIsolation.Track.Rebase
import Purelib.RootIsolation.Exact.Ownership.Basic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Polynomial.Power.Gaussian.Reference

import Purelib.RootIsolation.Power.Unit.Radius

open Purelib.Polynomial.Dense.Gaussian.Bounds

/-!
# Multiplication indices through the retained unit-root rebase matching

The actual original matching retains its owner index and assignment state.
A comparison through that same state identifies a transported cached root
with the original target owner read from the saved target frame. Multiplying
the same comparison by the retained unit root identifies the canonical target
product with the moved product, so product entry determines its original
stored rebase index without a supplied owner-action equation.
-/

namespace Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching.Preparation

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Polynomial
open Purelib.Polynomial.Power.Gaussian
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

section

variable {source target : Basic.Canonical}
  {sourceUnit : Norm.Basic.normSq source = 1} {targetUnit : Norm.Basic.normSq target = 1}
  {degree : Nat.Positive.RootDegree} {degreeTwo : 2 ≤ degree.value}
  {small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo}
  {index : Fin (reference target degree).degree}

/-- The original matching's stored target index reads its canonical isolated track at the displayed power degree. -/
public theorem Selection.ownerTrack_eq_isolatedTrack
    (selection : Selection sourceUnit targetUnit degree degreeTwo small index) :
    ((Power.Isolation.isolationResult (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit)
        degree degreeTwo).boxes.isolation.tracks.get selection.val.owner) =
      Power.Isolation.Track.isolatedTrack (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeTwo
        (Fin.cast (reference_degree target degree) (selected selection)) := by
  change _ = (Power.Isolation.isolationResult (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit)
    degree degreeTwo).boxes.isolation.tracks.get _
  apply congrArg (fun position =>
    (Power.Isolation.isolationResult (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit)
      degree degreeTwo).boxes.isolation.tracks.get position)
  apply Fin.ext
  rfl

/-- Regard the existing matching as a selection of its same supplied cached transported track.

Only the complete track readback transports the index of the original
OwnerSelection. Its owner index and retained assignment state are unchanged.
-/
private def selectionAtCachedTrack
    (selection : Selection sourceUnit targetUnit degree degreeTwo small index)
    (track : {value : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small index}) :
    Exact.Ownership.Basic.OwnerSelection
      (Power.Isolation.isolationResult (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit)
        degree degreeTwo).boxes.isolation track.val :=
  Eq.mpr (congrArg (fun actual => Exact.Ownership.Basic.OwnerSelection
    (Power.Isolation.isolationResult (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit)
      degree degreeTwo).boxes.isolation actual) track.property) selection.val

/-- Track readback transport preserves the original complete matching's owner index. -/
private theorem selectionAtCachedTrack_owner
    (selection : Selection sourceUnit targetUnit degree degreeTwo small index)
    (track : {value : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small index}) :
    (selectionAtCachedTrack selection track).owner = selection.val.owner := by
  rcases track with ⟨track, same⟩
  cases same
  rfl

set_option cleanup.letToHave false in
/-- Compare the actual transported root cache to its same selected target track in the retained complete frame.

The original matching's stored assignment state is the common strict
refinement. The target track is read once from the actual frame isolation;
neither ownership nor the assignment-radius refinement is recomputed.
The actual CertifiedName supplies the source name and retained cache identity.
-/
public def Selection.cachedProgram_equivalent
    (selection : Selection sourceUnit targetUnit degree degreeTwo small index)
    (targetFrame : Frame.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (track : {value : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small index})
    (program : CoherentRoot.CertifiedName track.val) :
    NamedEquivalent program.value.name
      (CoherentRoot.named (targetFrame.track
        (Fin.cast (reference_degree target degree) (selected selection))).val).name := by
  let assignment := selectionAtCachedTrack selection track
  let owner := (targetFrame.track
    (Fin.cast (reference_degree target degree) (selected selection))).val
  let common := track.val.startingAt assignment.refined
  have ownerReadback :
      (Power.Isolation.isolationResult (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit)
        degree degreeTwo).boxes.isolation.tracks.get assignment.owner = owner :=
    (congrArg (fun position =>
      (Power.Isolation.isolationResult (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit)
        degree degreeTwo).boxes.isolation.tracks.get position) (selectionAtCachedTrack_owner selection track)).trans
      ((Selection.ownerTrack_eq_isolatedTrack selection).trans
        (targetFrame.track
          (Fin.cast (reference_degree target degree) (selected selection))).property.symm)
  have commonBox : common.initial.box = assignment.refined.box :=
    congrArg (fun state : RootIsolation.State.WindingOne.Basic.WindingOneState
      (Power.Gaussian.rootPolynomial target degree)
      (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) =>
        state.box) (track.val.startingAt_initial assignment.refined)
  have sourceStrict : common.initial.box.StrictInterior track.val.initial.box :=
    Eq.mpr (congrArg (fun box : Box => box.StrictInterior track.val.initial.box) commonBox)
      assignment.refined_strict_source
  have refinedOwnerStrict : assignment.refined.box.StrictInterior owner.initial.box :=
    Eq.mp (congrArg (fun actual => assignment.refined.box.StrictInterior actual.initial.box) ownerReadback)
      assignment.refined_strict
  have ownerStrict : common.initial.box.StrictInterior owner.initial.box :=
    Eq.mpr (congrArg (fun box : Box => box.StrictInterior owner.initial.box) commonBox) refinedOwnerStrict
  let localized := targetFrame.localization
  let first := RootIsolation.Track.Comparison.namedEquivalent_of_initial_strict
    (Power.Isolation.isolationInput (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    localized.elimination (.canonical localized.elimination) track.val common sourceStrict
  let second := RootIsolation.Track.Comparison.namedEquivalent_of_initial_strict
    (Power.Isolation.isolationInput (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    localized.elimination (.canonical localized.elimination) owner common ownerStrict
  exact NamedEquivalent.transport (congrArg CoherentNamed.name program.value_eq.symm) rfl
    (first.trans second.symm)

/-- A retained canonical target output agrees with the actual transported output selected by the same matching.

Both CertifiedNames and outputs are supplied actual values. The canonical
track's complete identity is the saved target frame lookup; the original
matching and its stored state construct the comparison internally.
-/
public def Selection.outputs_equivalent
    (selection : Selection sourceUnit targetUnit degree degreeTwo small index)
    (targetFrame : Frame.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (track : {value : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small index})
    (program : CoherentRoot.CertifiedName track.val)
    (output : {value : GeometricApproximation // value = program.geometric})
    (canonicalTrack : {value : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = (targetFrame.track
        (Fin.cast (reference_degree target degree) (selected selection))).val})
    (canonicalProgram : CoherentRoot.CertifiedName canonicalTrack.val)
    (canonicalOutput : {value : GeometricApproximation // value = canonicalProgram.geometric}) :
    NamedEquivalent canonicalOutput.val.toApproximation.toNamed output.val.toApproximation.toNamed := by
  let original := Selection.cachedProgram_equivalent selection targetFrame track program
  have canonicalName : canonicalProgram.value = CoherentRoot.named (targetFrame.track
      (Fin.cast (reference_degree target degree) (selected selection))).val :=
    canonicalProgram.value_eq.trans (congrArg CoherentRoot.named canonicalTrack.property)
  let toCanonical := NamedEquivalent.transport rfl (congrArg CoherentNamed.name canonicalName.symm) original
  let first := canonicalProgram.geometric_agreesWith canonicalOutput.val (fun stage =>
    congrArg (fun value : GeometricApproximation => value.sample stage) canonicalOutput.property)
  let last := program.geometric_agreesWith output.val (fun stage =>
    congrArg (fun value : GeometricApproximation => value.sample stage) output.property)
  exact first.symm.trans (toCanonical.symm.trans last)

end

/-- Product and stored target comparisons determine the same original rebase owner.

Both public parameter-step cases construct the moved-product comparison
internally. This shared proof transports it through the same original
matching and retains all actual target programs and product selections.
-/
private theorem ownerIndex_of_product_equivalent
    (source target : Basic.Canonical)
    (sourceUnit : Norm.Basic.normSq source = 1) (targetUnit : Norm.Basic.normSq target = 1)
    (degree : Nat.Positive.RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : Fin (reference target degree).degree)
    (targetFrame : Frame.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (movedTrack : {value : Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small index})
    (movedProgram : CoherentRoot.CertifiedName movedTrack.val)
    (movedOutput : {value : GeometricApproximation // value = movedProgram.geometric})
    (matching : Selection sourceUnit targetUnit degree degreeTwo small index)
    (canonicalTrack : {value : Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = (targetFrame.track
        (Fin.cast (reference_degree target degree) (selected matching))).val})
    (canonicalProgram : CoherentRoot.CertifiedName canonicalTrack.val)
    (canonicalOutput : {value : GeometricApproximation // value = canonicalProgram.geometric})
    (factor : GeometricApproximation)
    (movedProduct : {value : GeometricApproximation // value = movedOutput.val.mul factor})
    (canonicalProduct : {value : GeometricApproximation // value = canonicalOutput.val.mul factor})
    (targetSelection : targetFrame.localization.RootSelection canonicalProduct.val)
    (actionIndex : Fin (reference target degree).degree)
    (actionTrack : {value : Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small actionIndex})
    (actionProgram : CoherentRoot.CertifiedName actionTrack.val)
    (actionMatching : Selection sourceUnit targetUnit degree degreeTwo small actionIndex)
    (movedAction : NamedEquivalent movedProduct.val.toApproximation.toNamed actionProgram.value.name) :
    Power.Localization.ownerIndex targetSelection =
      Fin.cast (reference_degree target degree)
        (unitRebaseMap sourceUnit targetUnit degree degreeTwo small actionIndex) := by
  let roots := Selection.outputs_equivalent matching targetFrame movedTrack movedProgram movedOutput
    canonicalTrack canonicalProgram canonicalOutput
  let products := Congruence.pointwiseMul_respects canonicalOutput.val.toApproximation movedOutput.val.toApproximation
    factor.toApproximation canonicalProduct.val.toApproximation movedProduct.val.toApproximation roots
    (fun stage => (congrArg (fun value : GeometricApproximation => value.sample stage)
      canonicalProduct.property).trans (GeometricApproximation.mul_sample canonicalOutput.val factor stage))
    (fun stage => (congrArg (fun value : GeometricApproximation => value.sample stage)
      movedProduct.property).trans (GeometricApproximation.mul_sample movedOutput.val factor stage))
  let actionOwner := Selection.cachedProgram_equivalent actionMatching targetFrame actionTrack actionProgram
  let same := products.trans (movedAction.trans actionOwner)
  let targetIndex := Fin.cast (reference_degree target degree) (selected actionMatching)
  have canonical : NamedEquivalent canonicalProduct.val.toApproximation.toNamed
      (CoherentRoot.named (Power.Isolation.Track.isolatedTrack (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit)
        degree degreeTwo targetIndex)).name :=
    Eq.mp (congrArg (fun track => NamedEquivalent canonicalProduct.val.toApproximation.toNamed
      (CoherentRoot.named track).name) (targetFrame.track targetIndex).property) same
  exact (Power.Localization.ownerIndex_eq_of_named_equivalent targetSelection targetIndex canonical).trans
    (congrArg (Fin.cast (reference_degree target degree)) (selected_eq actionMatching))

/-- Multiplication by the same retained unit root commutes with the original stored rebase index on a circuit step.

The source and canonical target products retain their original selectProduct
RootSelections. The canonical target cache is the saved owner selected by the
original i-matching. Product entry identifies its multiplication owner with
the original matching at D_v(i); both matching records and all input programs
are actual retained values, without a supplied comparison or action premise.
-/
public theorem product_ownerIndex
    (source target : Basic.Canonical)
    (sourceUnit : Norm.Basic.normSq source = 1) (targetUnit : Norm.Basic.normSq target = 1)
    (degree : Nat.Positive.RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : Fin (reference target degree).degree)
    (sourceFrame : Frame.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) degree degreeTwo)
    (targetFrame : Frame.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    {sourceAmbient : Box}
    (sourceTrack : Track.Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial source degree) sourceAmbient)
    (source_eq : sourceTrack.initial.box =
      Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree degreeTwo (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index))
    (sourceProgram : CoherentRoot.CertifiedName sourceTrack)
    (sourceOutput : {value : GeometricApproximation // value = sourceProgram.geometric})
    (movedTrack : {value : Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small index})
    (movedProgram : CoherentRoot.CertifiedName movedTrack.val)
    (movedOutput : {value : GeometricApproximation // value = movedProgram.geometric})
    (matching : Selection sourceUnit targetUnit degree degreeTwo small index)
    (canonicalTrack : {value : Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = (targetFrame.track
        (Fin.cast (reference_degree target degree) (selected matching))).val})
    (canonicalProgram : CoherentRoot.CertifiedName canonicalTrack.val)
    (canonicalOutput : {value : GeometricApproximation // value = canonicalProgram.geometric})
    {family : Owner.Family.Basic.OwnerFamily (Power.Gaussian.rootPolynomial 1 degree) degree.value}
    (phase : Power.Unit.Nonidentity degree family)
    (factor : {value : GeometricApproximation // value = phase.geometric})
    (unit : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation factor.val.toApproximation) degree.value 1)
    (sourceProduct : {value : GeometricApproximation // value = sourceOutput.val.mul factor.val})
    (sourceSelection : sourceFrame.localization.RootSelection sourceProduct.val)
    (movedProduct : {value : GeometricApproximation // value = movedOutput.val.mul factor.val})
    (canonicalProduct : {value : GeometricApproximation // value = canonicalOutput.val.mul factor.val})
    (targetSelection : targetFrame.localization.RootSelection canonicalProduct.val)
    (actionTrack : {value : Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small
        (Fin.cast (reference_degree target degree).symm
          (Power.Localization.ownerIndex sourceSelection))})
    (actionProgram : CoherentRoot.CertifiedName actionTrack.val)
    (actionOutput : {value : GeometricApproximation // value = actionProgram.geometric})
    (actionMatching : Selection sourceUnit targetUnit degree degreeTwo small
      (Fin.cast (reference_degree target degree).symm
        (Power.Localization.ownerIndex sourceSelection)))
    (quarter : UnitCircuitQuarter) (position : Nat)
    (source_point : source = Power.Unit.Circuit.Point.unitCircuitPoint quarter degree degreeTwo position)
    (target_point : target = Power.Unit.Circuit.Point.unitCircuitPoint quarter degree degreeTwo (position + 1)) :
    Power.Localization.ownerIndex targetSelection =
      Fin.cast (reference_degree target degree)
        (unitRebaseMap sourceUnit targetUnit degree degreeTwo small
          (Fin.cast (reference_degree target degree).symm
            (Power.Localization.ownerIndex sourceSelection))) := by
  let actionIndex := Fin.cast (reference_degree target degree).symm
    (Power.Localization.ownerIndex sourceSelection)
  have actionIndexReadback : Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo actionIndex =
      Power.Localization.ownerIndex sourceSelection := by
    apply Fin.ext
    rfl
  have actionTrackReadback : actionTrack.val = Move.Track.unitTransportedIsolatedTrack
      sourceUnit targetUnit degree degreeTwo small (Power.Localization.ownerIndex sourceSelection) :=
    actionTrack.property.trans (congrArg
      (Move.Track.unitTransportedIsolatedTrack sourceUnit targetUnit degree degreeTwo small) actionIndexReadback)
  let moved : {value : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedIsolatedTrack sourceUnit targetUnit degree degreeTwo small
        (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index)} :=
    ⟨movedTrack.val, movedTrack.property⟩
  let action : {value : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedIsolatedTrack sourceUnit targetUnit degree degreeTwo small
        (Power.Localization.ownerIndex sourceSelection)} := ⟨actionTrack.val, actionTrackReadback⟩
  let movedAction := Move.Track.circuit_product_equivalent source target sourceUnit targetUnit degree degreeTwo small
    (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index) sourceTrack source_eq
    sourceProgram sourceOutput moved movedProgram movedOutput phase factor sourceFrame.localization sourceProduct
    sourceSelection movedProduct quarter position source_point target_point unit action actionProgram actionOutput
  exact ownerIndex_of_product_equivalent source target sourceUnit targetUnit degree degreeTwo small index
    targetFrame movedTrack movedProgram movedOutput matching canonicalTrack canonicalProgram canonicalOutput factor.val
    movedProduct canonicalProduct targetSelection actionIndex actionTrack actionProgram actionMatching movedAction

/-- The original stored rebase indices preserve multiplication across an exact stationary unit join.

The exact parameter equality supplies the zero-step product law. The same
source and canonical target product selections, cached transported tracks,
and original two matching records determine the target index internally.
-/
public theorem stationary_product_ownerIndex
    (source target : Basic.Canonical)
    (sourceUnit : Norm.Basic.normSq source = 1) (targetUnit : Norm.Basic.normSq target = 1)
    (degree : Nat.Positive.RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : Fin (reference target degree).degree)
    (sourceFrame : Frame.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) degree degreeTwo)
    (targetFrame : Frame.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    {sourceAmbient : Box}
    (sourceTrack : Track.Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial source degree) sourceAmbient)
    (source_eq : sourceTrack.initial.box =
      Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree degreeTwo (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index))
    (sourceProgram : CoherentRoot.CertifiedName sourceTrack)
    (sourceOutput : {value : GeometricApproximation // value = sourceProgram.geometric})
    (movedTrack : {value : Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small index})
    (movedProgram : CoherentRoot.CertifiedName movedTrack.val)
    (movedOutput : {value : GeometricApproximation // value = movedProgram.geometric})
    (matching : Selection sourceUnit targetUnit degree degreeTwo small index)
    (canonicalTrack : {value : Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = (targetFrame.track
        (Fin.cast (reference_degree target degree) (selected matching))).val})
    (canonicalProgram : CoherentRoot.CertifiedName canonicalTrack.val)
    (canonicalOutput : {value : GeometricApproximation // value = canonicalProgram.geometric})
    {family : Owner.Family.Basic.OwnerFamily (Power.Gaussian.rootPolynomial 1 degree) degree.value}
    (phase : Power.Unit.Nonidentity degree family)
    (factor : {value : GeometricApproximation // value = phase.geometric})
    (unit : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation factor.val.toApproximation) degree.value 1)
    (sourceProduct : {value : GeometricApproximation // value = sourceOutput.val.mul factor.val})
    (sourceSelection : sourceFrame.localization.RootSelection sourceProduct.val)
    (movedProduct : {value : GeometricApproximation // value = movedOutput.val.mul factor.val})
    (canonicalProduct : {value : GeometricApproximation // value = canonicalOutput.val.mul factor.val})
    (targetSelection : targetFrame.localization.RootSelection canonicalProduct.val)
    (actionTrack : {value : Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small
        (Fin.cast (reference_degree target degree).symm
          (Power.Localization.ownerIndex sourceSelection))})
    (actionProgram : CoherentRoot.CertifiedName actionTrack.val)
    (actionOutput : {value : GeometricApproximation // value = actionProgram.geometric})
    (actionMatching : Selection sourceUnit targetUnit degree degreeTwo small
      (Fin.cast (reference_degree target degree).symm
        (Power.Localization.ownerIndex sourceSelection)))
    (same : source = target) :
    Power.Localization.ownerIndex targetSelection =
      Fin.cast (reference_degree target degree)
        (unitRebaseMap sourceUnit targetUnit degree degreeTwo small
          (Fin.cast (reference_degree target degree).symm
            (Power.Localization.ownerIndex sourceSelection))) := by
  let actionIndex := Fin.cast (reference_degree target degree).symm
    (Power.Localization.ownerIndex sourceSelection)
  have actionIndexReadback : Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo actionIndex =
      Power.Localization.ownerIndex sourceSelection := by
    apply Fin.ext
    rfl
  have actionTrackReadback : actionTrack.val = Move.Track.unitTransportedIsolatedTrack
      sourceUnit targetUnit degree degreeTwo small (Power.Localization.ownerIndex sourceSelection) :=
    actionTrack.property.trans (congrArg
      (Move.Track.unitTransportedIsolatedTrack sourceUnit targetUnit degree degreeTwo small) actionIndexReadback)
  let moved : {value : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedIsolatedTrack sourceUnit targetUnit degree degreeTwo small
        (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index)} :=
    ⟨movedTrack.val, movedTrack.property⟩
  let action : {value : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedIsolatedTrack sourceUnit targetUnit degree degreeTwo small
        (Power.Localization.ownerIndex sourceSelection)} := ⟨actionTrack.val, actionTrackReadback⟩
  let movedAction := Move.Track.stationary_product_equivalent source target sourceUnit targetUnit degree degreeTwo small
    (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index) sourceTrack source_eq
    sourceProgram sourceOutput moved movedProgram movedOutput phase factor sourceFrame.localization sourceProduct
    sourceSelection movedProduct same unit action actionProgram actionOutput
  exact ownerIndex_of_product_equivalent source target sourceUnit targetUnit degree degreeTwo small index
    targetFrame movedTrack movedProgram movedOutput matching canonicalTrack canonicalProgram canonicalOutput factor.val
    movedProduct canonicalProduct targetSelection actionIndex actionTrack actionProgram actionMatching movedAction

/-- The actual original rebase matching preserves the common canonical per-vertex product index.

The source normalization uses its same saved robust source state. The
circuit or stationary product-entry law supplies the transported action,
then scalar index transport replaces the robust product selection by the
same vertex's canonical selection. All input programs and matchings remain
actual retained values; no action equation or containment is supplied.
-/
public theorem normalized_product_ownerIndex
    (source target : Basic.Canonical)
    (sourceUnit : Norm.Basic.normSq source = 1) (targetUnit : Norm.Basic.normSq target = 1)
    (degree : Nat.Positive.RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : Fin (reference target degree).degree)
    (sourceFrame : Frame.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) degree degreeTwo)
    (targetFrame : Frame.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    {sourceAmbient : Box}
    (sourceTrack : Track.Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial source degree) sourceAmbient)
    (source_eq : sourceTrack.initial.box =
      Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree degreeTwo (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index))
    (sourceProgram : CoherentRoot.CertifiedName sourceTrack)
    (sourceOutput : {value : GeometricApproximation // value = sourceProgram.geometric})
    (movedTrack : {value : Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small index})
    (movedProgram : CoherentRoot.CertifiedName movedTrack.val)
    (movedOutput : {value : GeometricApproximation // value = movedProgram.geometric})
    (matching : Selection sourceUnit targetUnit degree degreeTwo small index)
    (canonicalTrack : {value : Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = (targetFrame.track
        (Fin.cast (reference_degree target degree) (selected matching))).val})
    (canonicalProgram : CoherentRoot.CertifiedName canonicalTrack.val)
    (canonicalOutput : {value : GeometricApproximation // value = canonicalProgram.geometric})
    {family : Owner.Family.Basic.OwnerFamily (Power.Gaussian.rootPolynomial 1 degree) degree.value}
    (phase : Power.Unit.Nonidentity degree family)
    (factor : {value : GeometricApproximation // value = phase.geometric})
    (unit : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation factor.val.toApproximation) degree.value 1)
    (sourceProduct : {value : GeometricApproximation // value = sourceOutput.val.mul factor.val})
    (sourceSelection : sourceFrame.localization.RootSelection sourceProduct.val)
    (sourceOwner : Unit.Owner.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeTwo (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index))
    (canonicalSourceTrack : {value : Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial source degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial source degree)) //
      value = (sourceFrame.track
        (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index)).val})
    (canonicalSourceProgram : CoherentRoot.CertifiedName canonicalSourceTrack.val)
    (canonicalSourceOutput : {value : GeometricApproximation // value = canonicalSourceProgram.geometric})
    (canonicalSourceProduct : {value : GeometricApproximation // value = canonicalSourceOutput.val.mul factor.val})
    (canonicalSourceSelection : sourceFrame.localization.RootSelection canonicalSourceProduct.val)
    (movedProduct : {value : GeometricApproximation // value = movedOutput.val.mul factor.val})
    (canonicalProduct : {value : GeometricApproximation // value = canonicalOutput.val.mul factor.val})
    (targetSelection : targetFrame.localization.RootSelection canonicalProduct.val)
    (actionTrack : {value : Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small
        (Fin.cast (reference_degree target degree).symm
          (Power.Localization.ownerIndex sourceSelection))})
    (actionProgram : CoherentRoot.CertifiedName actionTrack.val)
    (actionOutput : {value : GeometricApproximation // value = actionProgram.geometric})
    (actionMatching : Selection sourceUnit targetUnit degree degreeTwo small
      (Fin.cast (reference_degree target degree).symm
        (Power.Localization.ownerIndex sourceSelection)))
    (quarter : UnitCircuitQuarter) (position : Nat)
    (source_point : source = Power.Unit.Circuit.Point.unitCircuitPoint quarter degree degreeTwo position)
    (target_point : target = Power.Unit.Circuit.Point.unitCircuitPoint quarter degree degreeTwo (position + 1)) :
    Power.Localization.ownerIndex targetSelection =
      Fin.cast (reference_degree target degree)
        (unitRebaseMap sourceUnit targetUnit degree degreeTwo small
          (Fin.cast (reference_degree target degree).symm
            (Power.Localization.ownerIndex canonicalSourceSelection))) := by
  have sourceInitial : sourceTrack.initial.box = sourceOwner.owner.owner.box :=
    source_eq.trans (congrArg (fun owner : Owner.Local.Basic.LocalOwner
      (Power.Gaussian.rootPolynomial source degree) => owner.box) sourceOwner.owner.owner_eq).symm
  have normalized := Unit.Frame.product_ownerIndex sourceFrame sourceOwner sourceTrack sourceInitial
    sourceProgram sourceOutput canonicalSourceTrack.val canonicalSourceTrack.property canonicalSourceProgram
    canonicalSourceOutput factor.val sourceProduct canonicalSourceProduct sourceSelection canonicalSourceSelection
  have moved := product_ownerIndex source target sourceUnit targetUnit degree degreeTwo small index
    sourceFrame targetFrame
    sourceTrack source_eq sourceProgram sourceOutput movedTrack movedProgram movedOutput matching canonicalTrack
    canonicalProgram canonicalOutput phase factor unit sourceProduct sourceSelection movedProduct canonicalProduct
    targetSelection actionTrack actionProgram actionOutput actionMatching quarter position
    source_point target_point
  exact moved.trans (congrArg (fun position : Fin degree.value =>
    Fin.cast (reference_degree target degree)
      (unitRebaseMap sourceUnit targetUnit degree degreeTwo small
        (Fin.cast (reference_degree target degree).symm position))) normalized)

/-- The actual original rebase matching preserves the common canonical per-vertex product index.

The source normalization uses its same saved robust source state. The
circuit or stationary product-entry law supplies the transported action,
then scalar index transport replaces the robust product selection by the
same vertex's canonical selection. All input programs and matchings remain
actual retained values; no action equation or containment is supplied.
-/
public theorem stationary_normalized_product_ownerIndex
    (source target : Basic.Canonical)
    (sourceUnit : Norm.Basic.normSq source = 1) (targetUnit : Norm.Basic.normSq target = 1)
    (degree : Nat.Positive.RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : Fin (reference target degree).degree)
    (sourceFrame : Frame.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) degree degreeTwo)
    (targetFrame : Frame.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    {sourceAmbient : Box}
    (sourceTrack : Track.Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial source degree) sourceAmbient)
    (source_eq : sourceTrack.initial.box =
      Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree degreeTwo (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index))
    (sourceProgram : CoherentRoot.CertifiedName sourceTrack)
    (sourceOutput : {value : GeometricApproximation // value = sourceProgram.geometric})
    (movedTrack : {value : Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small index})
    (movedProgram : CoherentRoot.CertifiedName movedTrack.val)
    (movedOutput : {value : GeometricApproximation // value = movedProgram.geometric})
    (matching : Selection sourceUnit targetUnit degree degreeTwo small index)
    (canonicalTrack : {value : Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = (targetFrame.track
        (Fin.cast (reference_degree target degree) (selected matching))).val})
    (canonicalProgram : CoherentRoot.CertifiedName canonicalTrack.val)
    (canonicalOutput : {value : GeometricApproximation // value = canonicalProgram.geometric})
    {family : Owner.Family.Basic.OwnerFamily (Power.Gaussian.rootPolynomial 1 degree) degree.value}
    (phase : Power.Unit.Nonidentity degree family)
    (factor : {value : GeometricApproximation // value = phase.geometric})
    (unit : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation factor.val.toApproximation) degree.value 1)
    (sourceProduct : {value : GeometricApproximation // value = sourceOutput.val.mul factor.val})
    (sourceSelection : sourceFrame.localization.RootSelection sourceProduct.val)
    (sourceOwner : Unit.Owner.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeTwo (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index))
    (canonicalSourceTrack : {value : Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial source degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial source degree)) //
      value = (sourceFrame.track
        (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index)).val})
    (canonicalSourceProgram : CoherentRoot.CertifiedName canonicalSourceTrack.val)
    (canonicalSourceOutput : {value : GeometricApproximation // value = canonicalSourceProgram.geometric})
    (canonicalSourceProduct : {value : GeometricApproximation // value = canonicalSourceOutput.val.mul factor.val})
    (canonicalSourceSelection : sourceFrame.localization.RootSelection canonicalSourceProduct.val)
    (movedProduct : {value : GeometricApproximation // value = movedOutput.val.mul factor.val})
    (canonicalProduct : {value : GeometricApproximation // value = canonicalOutput.val.mul factor.val})
    (targetSelection : targetFrame.localization.RootSelection canonicalProduct.val)
    (actionTrack : {value : Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small
        (Fin.cast (reference_degree target degree).symm
          (Power.Localization.ownerIndex sourceSelection))})
    (actionProgram : CoherentRoot.CertifiedName actionTrack.val)
    (actionOutput : {value : GeometricApproximation // value = actionProgram.geometric})
    (actionMatching : Selection sourceUnit targetUnit degree degreeTwo small
      (Fin.cast (reference_degree target degree).symm
        (Power.Localization.ownerIndex sourceSelection)))
    (same : source = target) :
    Power.Localization.ownerIndex targetSelection =
      Fin.cast (reference_degree target degree)
        (unitRebaseMap sourceUnit targetUnit degree degreeTwo small
          (Fin.cast (reference_degree target degree).symm
            (Power.Localization.ownerIndex canonicalSourceSelection))) := by
  have sourceInitial : sourceTrack.initial.box = sourceOwner.owner.owner.box :=
    source_eq.trans (congrArg (fun owner : Owner.Local.Basic.LocalOwner
      (Power.Gaussian.rootPolynomial source degree) => owner.box) sourceOwner.owner.owner_eq).symm
  have normalized := Unit.Frame.product_ownerIndex sourceFrame sourceOwner sourceTrack sourceInitial
    sourceProgram sourceOutput canonicalSourceTrack.val canonicalSourceTrack.property canonicalSourceProgram
    canonicalSourceOutput factor.val sourceProduct canonicalSourceProduct sourceSelection canonicalSourceSelection
  have moved := stationary_product_ownerIndex source target sourceUnit targetUnit degree degreeTwo small index
    sourceFrame targetFrame
    sourceTrack source_eq sourceProgram sourceOutput movedTrack movedProgram movedOutput matching canonicalTrack
    canonicalProgram canonicalOutput phase factor unit sourceProduct sourceSelection movedProduct canonicalProduct
    targetSelection actionTrack actionProgram actionOutput actionMatching same
  exact moved.trans (congrArg (fun position : Fin degree.value =>
    Fin.cast (reference_degree target degree)
      (unitRebaseMap sourceUnit targetUnit degree degreeTwo small
        (Fin.cast (reference_degree target degree).symm position))) normalized)

/-- Transport the complete saved selection to its actual target frame and actual transported track.

The two original whole-record readbacks change only the certificate indices.
The actual owner index and complete refined state remain those already stored
in the same selection; no locator, refiner or root producer is evaluated.
-/
public def Selection.atFrame
    {source target : Basic.Canonical}
    {sourceUnit : Norm.Basic.normSq source = 1} {targetUnit : Norm.Basic.normSq target = 1}
    {degree : Nat.Positive.RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo}
    {index : Fin (reference target degree).degree}
    (selection : Selection sourceUnit targetUnit degree degreeTwo small index)
    (targetFrame : Frame.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (track : {value : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small index}) :
    Exact.Ownership.Basic.OwnerSelection targetFrame.isolation track.val :=
  let original := selectionAtCachedTrack selection track
  Eq.mpr (congrArg (fun output => Exact.Ownership.Basic.OwnerSelection output track.val)
    targetFrame.isolation_eq) original

/-- Target-frame transport retains the same original selected occurrence. -/
public theorem Selection.atFrame_owner
    {source target : Basic.Canonical}
    {sourceUnit : Norm.Basic.normSq source = 1} {targetUnit : Norm.Basic.normSq target = 1}
    {degree : Nat.Positive.RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo}
    {index : Fin (reference target degree).degree}
    (selection : Selection sourceUnit targetUnit degree degreeTwo small index)
    (targetFrame : Frame.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (track : {value : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small index}) :
    (selection.atFrame targetFrame track).owner =
      Fin.cast (congrArg (fun output => output.tracks.length) targetFrame.isolation_eq).symm selection.val.owner := by
  have transported_owner
      {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
      {ambient : Box} {count : Nat} {first last : Exact.Basic.Output polynomial ambient count}
      (actual : Track.Basic.WindingOneTrack polynomial ambient)
      (same : first = last) (original : Exact.Ownership.Basic.OwnerSelection last actual) :
      (Eq.mpr (congrArg (fun output => Exact.Ownership.Basic.OwnerSelection output actual) same) original).owner =
        Fin.cast (congrArg (fun output : Exact.Basic.Output polynomial ambient count => output.tracks.length)
          same).symm original.owner := by
    cases same
    rfl
  have transported := transported_owner (first := targetFrame.isolation)
    track.val targetFrame.isolation_eq (selectionAtCachedTrack selection track)
  have originalOwner := selectionAtCachedTrack_owner selection track
  have lengthRead := congrArg (fun output => output.tracks.length) targetFrame.isolation_eq
  have castOwner := congrArg (Fin.cast lengthRead.symm) originalOwner
  exact transported.trans castOwner

/-- Target-frame transport retains the complete saved state without another assignment-radius refinement. -/
public theorem Selection.atFrame_refined
    {source target : Basic.Canonical}
    {sourceUnit : Norm.Basic.normSq source = 1} {targetUnit : Norm.Basic.normSq target = 1}
    {degree : Nat.Positive.RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo}
    {index : Fin (reference target degree).degree}
    (selection : Selection sourceUnit targetUnit degree degreeTwo small index)
    (targetFrame : Frame.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (track : {value : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small index}) :
    (selection.atFrame targetFrame track).refined = selection.val.refined := by
  rcases targetFrame with ⟨frame, isolation, input, elimination, ⟨frameEq, isolationEq, inputEq, eliminationEq⟩⟩
  cases isolationEq
  rcases track with ⟨track, same⟩
  cases same
  rfl

namespace Transported

section

variable {source target : Basic.Canonical}
    {sourceUnit : Norm.Basic.normSq source = 1} {targetUnit : Norm.Basic.normSq target = 1}
    {degree : Nat.Positive.RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo}
    {index : Fin (reference target degree).degree}
    {targetFrame : Frame.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeTwo}

/-- One actual transported root/output and its original assignment into the saved target Family.

The existing nominal Assignment owns its same intermediate root and both
comparisons. Scalar readbacks retain the numerical matching's selected
occurrence and complete refined state; no parallel root owner is introduced.
-/
@[expose] public def Root
    (entry : Transported sourceUnit targetUnit degree degreeTwo small index targetFrame)
    (roots : CoherentRoot.Family targetFrame.isolation.tracks) :=
  (program : CoherentRoot.CertifiedName entry.track.val) ×
    (_output : {value : GeometricApproximation // value = program.geometric}) ×
    {assigned : CoherentRoot.Assignment targetFrame.isolation roots program //
      assigned.selection.owner = Fin.cast
        (congrArg (fun output => output.tracks.length) targetFrame.isolation_eq).symm entry.selection.val.owner ∧
      assigned.selection.refined = entry.selection.val.refined}

namespace Root

variable {entry : Transported sourceUnit targetUnit degree degreeTwo small index targetFrame}
    {roots : CoherentRoot.Family targetFrame.isolation.tracks}

/-- Read the actual saved CertifiedName and its original root-state cache. -/
@[expose] public def program (root : Root entry roots) : CoherentRoot.CertifiedName entry.track.val := root.1

/-- Read the same stored geometric output of the actual original root certificate. -/
@[expose] public def output (root : Root entry roots) :
    {value : GeometricApproximation // value = root.program.geometric} := root.2.1

/-- Read the original assignment retaining the common state and both actual root comparisons. -/
@[expose] public def assignment (root : Root entry roots) :
    CoherentRoot.Assignment targetFrame.isolation roots root.program := root.2.2.val

/-- The original selected degree index reads the same actual Family entry retained by identification. -/
public theorem canonicalIndex (root : Root entry roots) :
    targetFrame.isolation.trackIndex (Fin.cast (Power.Gaussian.rootPolynomial_degree target degree).symm
      (Fin.cast (reference_degree target degree) (selected entry.selection))) =
        root.assignment.selection.owner := by
  apply Fin.ext
  exact (congrArg Fin.val root.2.2.property.1).symm

/-- The actual assignment retains the same complete state as its original numerical selection. -/
public theorem assignment_refined (root : Root entry roots) :
    root.assignment.selection.refined = entry.selection.val.refined := root.2.2.property.2

/-- Compare the supplied canonical Family output with the same saved transported output.

The actual assignment's two retained comparisons connect both original
CertifiedNames. Only a bounded Family-index equality transports its target;
neither default root names nor geometric outputs are constructed here.
-/
public def outputs_equivalent (root : Root entry roots)
    (canonicalOutput : {value : GeometricApproximation // value =
      (targetFrame.root roots
        (Fin.cast (reference_degree target degree) (selected entry.selection))).geometric}) :
    NamedEquivalent canonicalOutput.val.toApproximation.toNamed root.output.val.toApproximation.toNamed := by
  have nameReadback : (roots.get root.assignment.selection.owner).value.name =
      (targetFrame.root roots
        (Fin.cast (reference_degree target degree) (selected entry.selection))).value.name :=
    congrArg (fun position => (roots.get position).value.name) root.canonicalIndex.symm
  let original := NamedEquivalent.transport rfl nameReadback root.assignment.equivalent
  let first := (targetFrame.root roots
    (Fin.cast (reference_degree target degree) (selected entry.selection))).geometric_agreesWith
      canonicalOutput.val (fun stage => congrArg (fun value : GeometricApproximation => value.sample stage)
        canonicalOutput.property)
  let last := root.program.geometric_agreesWith root.output.val (fun stage =>
    congrArg (fun value : GeometricApproximation => value.sample stage) root.output.property)
  exact first.symm.trans (original.symm.trans last)

/-- One retained product of the same transported output with the supplied common unit-root factor. -/
public abbrev Product (root : Root entry roots) (factor : GeometricApproximation) :=
  (product : {value : GeometricApproximation // value = root.output.val.mul factor}) ×
    Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation product.val.toApproximation) degree.value target

namespace Product

variable {root : Root entry roots} {factor : GeometricApproximation}

/-- Read the same stored multiplication output with its complete original operand readback. -/
@[expose] public def value (product : Product root factor) :
    {value : GeometricApproximation // value = root.output.val.mul factor} := product.1

/-- Read the original power equation of that actual retained transported product. -/
@[expose] public def equation (product : Product root factor) :
    Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation product.value.val.toApproximation) degree.value target := product.2

end Product
/-- Compare the supplied canonical product with the same retained transported product and common factor.

The stored Assignment compares both actual root channels. The original
pointwise multiplication congruence transports that comparison to the
two supplied product programs without constructing another multiplication.
-/
public def products_equivalent
    (root : Root entry roots)
    (canonicalOutput : {value : GeometricApproximation // value =
      (targetFrame.root roots
        (Fin.cast (reference_degree target degree) (selected entry.selection))).geometric})
    (factor : GeometricApproximation)
    (canonicalProduct : {value : GeometricApproximation // value = canonicalOutput.val.mul factor})
    (product : Product root factor) :
    NamedEquivalent canonicalProduct.val.toApproximation.toNamed product.value.val.toApproximation.toNamed :=
  Congruence.pointwiseMul_respects canonicalOutput.val.toApproximation root.output.val.toApproximation
    factor.toApproximation canonicalProduct.val.toApproximation product.value.val.toApproximation
    (root.outputs_equivalent canonicalOutput)
    (fun stage => (congrArg (fun value : GeometricApproximation => value.sample stage)
      canonicalProduct.property).trans (GeometricApproximation.mul_sample canonicalOutput.val factor stage))
    (fun stage => (congrArg (fun value : GeometricApproximation => value.sample stage)
      product.value.property).trans (GeometricApproximation.mul_sample root.output.val factor stage))

end Root

end
end Transported

/-- Materialize the actual root/output and its original assignment using shared polynomial and ambient values. -/
private def prepareProgram (polynomial : CoherentRoot.GaussianPolynomial) (ambient : Box)
    (input : FTA.Squarefree.Input polynomial) {count : Nat} (output : Exact.Basic.Output polynomial ambient count)
    (roots : CoherentRoot.Family output.tracks) (track : Track.Basic.WindingOneTrack polynomial ambient)
    (selection : Exact.Ownership.Basic.OwnerSelection output track) :=
  let program := CoherentRoot.certifiedName (polynomial := polynomial) (ambient := ambient) track input.degreePositive
  let value := program.geometric
  let assigned := CoherentRoot.Assignment.ofSelection (polynomial := polynomial) (ambient := ambient)
    input output roots program selection
  (⟨program, ⟨value, rfl⟩, assigned⟩ :
    (program : CoherentRoot.CertifiedName track) ×
      (_value : {value : GeometricApproximation // value = program.geometric}) ×
        CoherentRoot.Assignment output roots program)

/-- Prepare each actual transported root/output and original Family assignment once from saved edge entries.

The polynomial and ambient are bound outside the structural callback.
Each callback consumes its actual track, saved target selection and the
same supplied target Family; no isolation, owner search or raw extraction
is repeated to connect the original root channels.
-/
public def prepareRoots
    {source target : Basic.Canonical}
    {sourceUnit : Norm.Basic.normSq source = 1} {targetUnit : Norm.Basic.normSq target = 1}
    (degree : Nat.Positive.RootDegree) (degreeTwo : 2 ≤ degree.value)
    {small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo}
    (targetFrame : Frame.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (roots : CoherentRoot.Family targetFrame.isolation.tracks)
    (entries : Data.Vector.DependentVector (fun index : Fin degree.value =>
      Transported sourceUnit targetUnit degree degreeTwo small
        (Fin.cast (reference_degree target degree).symm index) targetFrame)) :
    Data.Vector.DependentVector (fun index : Fin degree.value => Transported.Root (entries.get index) roots) :=
  let polynomial := Power.Gaussian.rootPolynomial target degree
  let ambient := RootRadius.Box.largeSquareBox polynomial
  Data.Vector.DependentVector.ofFn (fun index : Fin degree.value =>
    let entry := entries.get index
    let actualSelection := entry.selection.atFrame targetFrame entry.track
    let actual := prepareProgram polynomial ambient targetFrame.input targetFrame.isolation roots
      entry.track.val actualSelection
    ⟨actual.1, actual.2.1, actual.2.2,
      Selection.atFrame_owner entry.selection targetFrame entry.track,
      Selection.atFrame_refined entry.selection targetFrame entry.track⟩)

/-- Build one product from the actual track, root output and shared ambient value. -/
private def prepareProductAtTrack (target : Basic.Canonical) (degree : Nat.Positive.RootDegree)
    (ambient : Box)
    (track : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial target degree) ambient)
    (program : CoherentRoot.CertifiedName track)
    (output : {value : GeometricApproximation // value = program.geometric})
    (factor : GeometricApproximation)
    (unit : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1) :=
  let product := output.val.mul factor
  let actual : {value : GeometricApproximation // value = output.val.mul factor} := ⟨product, rfl⟩
  (⟨actual, Power.Localization.productEquation program output factor unit actual⟩ :
    (product : {value : GeometricApproximation // value = output.val.mul factor}) ×
      Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation product.val.toApproximation) degree.value target)

/-- Retain one product and power equation per actual transported output with the same supplied factor.

The saved original CertifiedName and geometric output are only read.
The common factor/unit equation is passed unchanged to the original product
equation. Existing per-vertex selections remain the action parents; this
stage performs no additional selectRoot or selectProduct call.
-/
public def prepareProducts
    {source target : Basic.Canonical}
    {sourceUnit : Norm.Basic.normSq source = 1} {targetUnit : Norm.Basic.normSq target = 1}
    (degree : Nat.Positive.RootDegree) (degreeTwo : 2 ≤ degree.value)
    {small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo}
    {targetFrame : Frame.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeTwo}
    {roots : CoherentRoot.Family targetFrame.isolation.tracks}
    {entries : Data.Vector.DependentVector (fun index : Fin degree.value =>
      Transported sourceUnit targetUnit degree degreeTwo small
        (Fin.cast (reference_degree target degree).symm index) targetFrame)}
    (prepared : Data.Vector.DependentVector (fun index : Fin degree.value =>
      Transported.Root (entries.get index) roots))
    (factor : GeometricApproximation)
    (unit : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1) :
    Data.Vector.DependentVector (fun index : Fin degree.value =>
      Transported.Root.Product (prepared.get index) factor) :=
  let polynomial := Power.Gaussian.rootPolynomial target degree
  let ambient := RootRadius.Box.largeSquareBox polynomial
  Data.Vector.DependentVector.ofFn (fun index : Fin degree.value =>
    let root := prepared.get index
    prepareProductAtTrack target degree ambient (entries.get index).track.val root.program root.output factor unit)

namespace Transported.Root

section

variable {source target : Basic.Canonical}
    {sourceUnit : Norm.Basic.normSq source = 1} {targetUnit : Norm.Basic.normSq target = 1}
    {degree : Nat.Positive.RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo}
    {index : Fin (reference target degree).degree}
    {targetFrame : Frame.Preparation.Prepared (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree degreeTwo}
    {entry : Transported sourceUnit targetUnit degree degreeTwo small index targetFrame}
    {roots : CoherentRoot.Family targetFrame.isolation.tracks}

/-- Compare the same saved moved product with the actual target Family output selected by its source product.

The original shared paid comparator uses the supplied source root, product
and original selection. Its target and action channels are the two actual
transported roots and their original Assignments into the saved Family.
The same scalar payment covers a displayed quarter move or stationary join;
neither case reconstructs a default target name or root output.
-/
public def product_action
    (root : Root entry roots)
    {sourceAmbient : Box}
    (sourceTrack : Track.Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial source degree) sourceAmbient)
    (sourceEq : sourceTrack.initial.box =
      Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree degreeTwo
        (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index))
    (sourceProgram : CoherentRoot.CertifiedName sourceTrack)
    (sourceOutput : {value : GeometricApproximation // value = sourceProgram.geometric})
    {family : Owner.Family.Basic.OwnerFamily (Power.Gaussian.rootPolynomial 1 degree) degree.value}
    (phase : Power.Unit.Nonidentity degree family)
    (factor : {value : GeometricApproximation // value = phase.geometric})
    (localized : Residual.Global.Assignment.Preparation
      (Power.Isolation.isolationInput (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) degree degreeTwo))
    (sourceProduct : {value : GeometricApproximation // value = sourceOutput.val.mul factor.val})
    (sourceSelection : localized.RootSelection sourceProduct.val)
    (product : Product root factor.val)
    (paid : Norm.Basic.normSq (target - source) <
      Power.Unit.Radius.unitRobustRadius sourceUnit degree degreeTwo ^ 2 / (512 * 128 * 4))
    (unit : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation factor.val.toApproximation) degree.value 1)
    (actionEntry : Transported sourceUnit targetUnit degree degreeTwo small
      (Fin.cast (reference_degree target degree).symm
        (Power.Localization.ownerIndex sourceSelection)) targetFrame)
    (actionRoot : Root actionEntry roots)
    (actionOutput : {value : GeometricApproximation // value =
      (targetFrame.root roots
        (Fin.cast (reference_degree target degree)
          (selected actionEntry.selection))).geometric}) :
    NamedEquivalent product.value.val.toApproximation.toNamed actionOutput.val.toApproximation.toNamed := by
  have actionIndex : Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo
      (Fin.cast (reference_degree target degree).symm
        (Power.Localization.ownerIndex sourceSelection)) = Power.Localization.ownerIndex sourceSelection := by
    apply Fin.ext
    rfl
  let moved : {value : Track.Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial target degree)
      (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
    value = Move.Track.unitTransportedIsolatedTrack sourceUnit targetUnit degree degreeTwo small
      (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index)} :=
    ⟨entry.track.val, entry.track.property⟩
  let action : {value : Track.Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial target degree)
      (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
    value = Move.Track.unitTransportedIsolatedTrack sourceUnit targetUnit degree degreeTwo small
      (Power.Localization.ownerIndex sourceSelection)} :=
    ⟨actionEntry.track.val, actionEntry.track.property.trans
      (congrArg (Move.Track.unitTransportedIsolatedTrack sourceUnit targetUnit degree degreeTwo small) actionIndex)⟩
  let original := Move.Track.product_equivalent_of_paid source target sourceUnit targetUnit degree degreeTwo small
    (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index)
    sourceTrack sourceEq sourceProgram sourceOutput moved root.program root.output phase factor localized
    sourceProduct sourceSelection product.value paid unit action actionRoot.program actionRoot.output
  let actionAgreement := actionRoot.program.geometric_agreesWith actionRoot.output.val (fun stage =>
    congrArg (fun value : GeometricApproximation => value.sample stage) actionRoot.output.property)
  exact original.trans (actionAgreement.trans (actionRoot.outputs_equivalent actionOutput).symm)

end

end Transported.Root

end Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching.Preparation
