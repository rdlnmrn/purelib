module
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Power.Gaussian.Squarefree
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Gaussian.Norm.Separation
public import Purelib.Data.Gaussian.Norm.SquareResidual
import Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot
import Purelib.Roots.SquareRoot.Continuation.SquareRootDegree
import Purelib.Roots.SquareRoot.Continuation.SquareRootReconditioning
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent.Apart
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Geometry.Rational.Box.Separation.Certificate
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuation
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.State.WindingOne.Basic
import Purelib.Roots.Track.Basic
public import Purelib.Roots.Track.Comparison

import Purelib.Roots.SquareRoot.Clearance.QuadraticAxisElimination
import Purelib.Roots.SquareRoot.Clearance.QuadraticLineClearance
public import Purelib.Roots.SquareRoot.Continuation.RobustSquareRootPreparation
public import Purelib.Roots.Continuation.UniformSquareRootPreparation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Approximation.Gaussian.Sequence.Name
import Purelib.Polynomial.ClearSheetContinuation
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Roots.Newton.Restart.Separated.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Roots.Owner.Local.Track
public import Purelib.Roots.SquareRoot.Owner.Transport
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic
import Purelib.Tactic.Ring
import Purelib.Data.Nat.Order

open Purelib.Roots.Coherent
open Purelib.Roots.Continuation

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Geometry.Rational.Box.Refinement

/-!
# Operational equivalence from finite winding-one overlap

The reconditioning bridge is topological data.  This module turns that data
into the analytic statement needed by integration: two shrinking square-root
tracks joined by a strictly nested winding-one box name the same operational
CCL value.  The proof is entirely finite.  If two sufficiently small boxes
were separated inside one winding-one owner, finite winding additivity would
force winding at least two in that owner, contradicting its displayed winding
one certificate.  A rational overlap point then bounds the two displayed
anchors by the sum of their box diagonals.
-/

variable {mode : Purelib.Polynomial.Geometry.ClearPath.ClearSegment.Mode}

namespace Purelib.Roots.SquareRoot.Continuation.SquareRootTrackEquivalence

open Purelib.Roots.Track
open Purelib.Data.Rat.Fraction.Order

open Purelib.Data

open Purelib.Data.Rat in
/-- The exact rational coordinate carrier. -/
public abbrev Coordinate := Fraction.Rational
open Purelib.Data.Gaussian in
/-- The canonical Gaussian rational carrier. -/
public abbrev Gaussian := Basic.Canonical
/-- The original rational box type with retained coordinate bounds. -/
public abbrev Box := Geometry.Rational.Box
/-- The original winding-one state indexed by its polynomial and ambient box. -/
public abbrev WindingOneState := Roots.State.WindingOne.Basic.WindingOneState
/-- The original executable winding-one root track. -/
public abbrev WindingOneTrack := Roots.Track.Basic.WindingOneTrack
/-- Operational equivalence of the two original Gaussian names. -/
public abbrev NamedEquivalent := Approximation.Gaussian.Equivalence.NamedEquivalent

open Purelib.Data.Gaussian.Basic.Canonical

open Purelib.Roots in
open Purelib.Roots.SquareRoot.Clearance in
/-- Extract a winding-one state supported in the exact outer box from the retained inner state.

The inner box refines the outer box, and its original clearance and winding witness feed the same quadratic extraction
with explicit axis elimination. -/
@[expose] public def supportedInside {parameter : Gaussian} (parameterNonzero : parameter ≠ 0)
    {outerAmbient innerAmbient : Box}
    (outer : WindingOneState
      (SquareRootReconditioning.rootPolynomial parameter)
      outerAmbient)
    (inner : WindingOneState
      (SquareRootReconditioning.rootPolynomial parameter)
      innerAmbient)
    (refines : inner.box.Refines outer.box) :
    WindingOneState
      (SquareRootReconditioning.rootPolynomial parameter)
      outer.box :=
  State.WindingOne.supportedInside
    (SquareRootReconditioning.isolationInput parameterNonzero)
    (QuadraticAxisElimination.quadraticAxisElimination parameter)
    (QuadraticLineClearance.Owner.quadraticAxisClearances parameter)
    outer inner refines

open Purelib.Geometry.Rational in
open Purelib.Roots in
open Purelib.Roots.SquareRoot.Clearance in
/-- The extracted supported state refines the exact supplied inner box. -/
public theorem supportedInside_refines_inner {parameter : Gaussian}
    (parameterNonzero : parameter ≠ 0)
    {outerAmbient innerAmbient : Box}
    (outer : WindingOneState
      (SquareRootReconditioning.rootPolynomial parameter)
      outerAmbient)
    (inner : WindingOneState
      (SquareRootReconditioning.rootPolynomial parameter)
      innerAmbient)
    (refines : inner.box.Refines outer.box) :
    (supportedInside parameterNonzero outer inner refines).box.Refines
      inner.box :=
  State.WindingOne.supportedInside_refines_inner
    (SquareRootReconditioning.isolationInput parameterNonzero)
    (QuadraticAxisElimination.quadraticAxisElimination parameter)
    (QuadraticLineClearance.Owner.quadraticAxisClearances parameter)
    outer inner refines

open Purelib.Approximation.Gaussian in
open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Geometry.Rational in
open Purelib.Roots in
/-- Compare the original tailed root approximations when their initial boxes are strictly nested.

Both requested starting indices are respected. Later boxes overlap, and their retained quarter-target diagonal bounds
give the exact requested sample-distance estimate. -/
@[expose] public def approximationEquivalent_of_initial_strict
    {parameter : Gaussian} (parameterNonzero : parameter ≠ 0)
    {outerAmbient innerAmbient : Box}
    (outer : WindingOneTrack
      (SquareRootReconditioning.rootPolynomial parameter)
      outerAmbient)
    (inner : WindingOneTrack
      (SquareRootReconditioning.rootPolynomial parameter)
      innerAmbient)
    (innerStrict : inner.initial.box.StrictInterior outer.initial.box) :
    Equivalence.Equivalent
      (CertifiedSquareRoot.approximation outer)
      (CertifiedSquareRoot.approximation inner) :=
  Comparison.approximationEquivalent_of_initial_strict
    (SquareRootReconditioning.isolationInput parameterNonzero)
    (Roots.SquareRoot.Clearance.QuadraticAxisElimination.quadraticAxisElimination parameter)
    (Roots.SquareRoot.Clearance.QuadraticLineClearance.Owner.quadraticAxisClearances parameter)
    outer inner innerStrict (CertifiedSquareRoot.baseIndex outer) (CertifiedSquareRoot.baseIndex inner)

section
open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian
open Purelib.Data.Rat

/-- A retained root approximation stays near one fixed reference beyond its actual self-comparison floors.

The comparison and both index bounds belong to the same original numerical
channel. The supplied squared norm is retained data rather than a newly
computed norm of the fixed reference.
-/
@[expose] public def NearReference (approximation : Sequence.ApproximationData) (reference : Gaussian)
    (referenceNorm : Coordinate) : Prop :=
  ∀ {leftStart rightStart : Nat}
    (comparison : Equivalence.Comparison approximation approximation leftStart rightStart (referenceNorm / 64))
    (index : Nat), comparison.leftIndex ≤ index → comparison.rightIndex ≤ index →
      normSq (approximation.sample index - reference) ≤ referenceNorm / 4

/-- Compare two original root tracks whose sampled tails stay near the same fixed nonzero reading.

The procedure retains both input tracks and starts. It pays their original
self-comparisons and square residuals at the reference-relative targets;
the shared reference fixes a positive sum floor without selecting a root
owner or assuming that the two roots have already been identified.
-/
@[expose] public def approximationEquivalent_of_near_reference
    {parameter : Gaussian} {firstAmbient secondAmbient : Box}
    (first : WindingOneTrack (SquareRootReconditioning.rootPolynomial parameter) firstAmbient)
    (second : WindingOneTrack (SquareRootReconditioning.rootPolynomial parameter) secondAmbient)
    (reference : Gaussian) (referenceNorm : Coordinate) (normEq : referenceNorm = normSq reference)
    (positive : 0 < referenceNorm)
    (firstNear : NearReference (CertifiedSquareRoot.approximation first) reference referenceNorm)
    (secondNear : NearReference (CertifiedSquareRoot.approximation second) reference referenceNorm) :
    Equivalence.Equivalent (CertifiedSquareRoot.approximation first) (CertifiedSquareRoot.approximation second) := by
  unfold NearReference at firstNear secondNear
  refine ⟨?_⟩
  intro leftStart rightStart tolerance tolerancePositive
  let firstSelf := (Equivalence.Equivalent.refl (CertifiedSquareRoot.approximation first)).compare
    leftStart leftStart (referenceNorm / 64)
      (Fraction.Order.Field.div_pos_direct positive (by decide +kernel))
  let secondSelf := (Equivalence.Equivalent.refl (CertifiedSquareRoot.approximation second)).compare
    rightStart rightStart (referenceNorm / 64)
      (Fraction.Order.Field.div_pos_direct positive (by decide +kernel))
  let firstFloor := max firstSelf.leftIndex firstSelf.rightIndex
  let secondFloor := max secondSelf.leftIndex secondSelf.rightIndex
  have firstLeft : firstSelf.leftIndex ≤ firstFloor := by
    change firstSelf.leftIndex ≤ max firstSelf.leftIndex firstSelf.rightIndex
    rewrite [Data.Nat.Order.max_eq_natMax]
    exact Data.Nat.Order.le_max_left _ _
  have firstRight : firstSelf.rightIndex ≤ firstFloor := by
    change firstSelf.rightIndex ≤ max firstSelf.leftIndex firstSelf.rightIndex
    rewrite [Data.Nat.Order.max_eq_natMax]
    exact Data.Nat.Order.le_max_right _ _
  have secondLeft : secondSelf.leftIndex ≤ secondFloor := by
    change secondSelf.leftIndex ≤ max secondSelf.leftIndex secondSelf.rightIndex
    rewrite [Data.Nat.Order.max_eq_natMax]
    exact Data.Nat.Order.le_max_left _ _
  have secondRight : secondSelf.rightIndex ≤ secondFloor := by
    change secondSelf.rightIndex ≤ max secondSelf.leftIndex secondSelf.rightIndex
    rewrite [Data.Nat.Order.max_eq_natMax]
    exact Data.Nat.Order.le_max_right _ _
  let residualTarget := tolerance * referenceNorm / 8
  have residualPositive : 0 < residualTarget := Fraction.Order.Field.div_pos_direct
    (Arithmetic.mul_pos_direct tolerancePositive positive) (by decide +kernel)
  let firstResidual := (CertifiedSquareRoot.squareApproximation_equivalent_parameter first).compare
    firstFloor 0 residualTarget residualPositive
  let secondResidual := (CertifiedSquareRoot.squareApproximation_equivalent_parameter second).compare
    secondFloor 0 residualTarget residualPositive
  refine
    { leftIndex := firstResidual.leftIndex
      rightIndex := secondResidual.leftIndex
      left_ge := firstSelf.left_ge.trans (firstLeft.trans firstResidual.left_ge)
      right_ge := secondSelf.left_ge.trans (secondLeft.trans secondResidual.left_ge)
      close := ?_ }
  intro leftLater rightLater leftOrder rightOrder
  have firstNearReference := firstNear firstSelf leftLater
    (firstLeft.trans (firstResidual.left_ge.trans leftOrder))
    (firstRight.trans (firstResidual.left_ge.trans leftOrder))
  have secondNearReference := secondNear secondSelf rightLater
    (secondLeft.trans (secondResidual.left_ge.trans rightOrder))
    (secondRight.trans (secondResidual.left_ge.trans rightOrder))
  let left := (CertifiedSquareRoot.approximation first).sample leftLater
  let right := (CertifiedSquareRoot.approximation second).sample rightLater
  have reverseLeft : normSq (reference - left) = normSq (left - reference) := by
    rewrite [show reference - left = -(left - reference) by ring1, Basic.Canonical.normSq_neg]
    rfl
  have reverseRight : normSq (reference - right) = normSq (right - reference) := by
    rewrite [show reference - right = -(right - reference) by ring1, Basic.Canonical.normSq_neg]
    rfl
  have doubled : Norm.Basic.normSq (reference + reference) / 4 = referenceNorm := by
    rewrite [Norm.Basic.normSq_double, Norm.Basic.normSq_eq_canonical, ← normEq]
    calc
      _ = ((4 : Fraction.Rational) * (4 : Fraction.Rational)⁻¹) * referenceNorm := by
        rewrite [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = 1 * referenceNorm := congrArg (fun coefficient : Fraction.Rational => coefficient * referenceNorm)
        (by decide +kernel)
      _ = _ := Fraction.Field.one_mul _
  have sumClose : Norm.Basic.normSq ((reference + reference) - (left + right)) ≤
      Norm.Basic.normSq (reference + reference) / 4 := by
    rewrite [show (reference + reference) - (left + right) =
      (reference - left) + (reference - right) by ring1, doubled]
    have triangle := Norm.Bounds.normSq_add_le_two (reference - left) (reference - right)
    simp only [Norm.Basic.normSq_eq_canonical] at triangle
    rewrite [reverseLeft, reverseRight] at triangle
    rewrite [Norm.Basic.normSq_eq_canonical]
    calc
      _ ≤ 2 * (normSq (left - reference) + normSq (right - reference)) := triangle
      _ ≤ 2 * (referenceNorm / 4 + referenceNorm / 4) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct firstNearReference secondNearReference) (by decide +kernel)
      _ = (4 * (4 : Fraction.Rational)⁻¹) * referenceNorm := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = 1 * referenceNorm := congrArg (fun coefficient : Fraction.Rational => coefficient * referenceNorm)
        (by decide +kernel)
      _ = _ := Fraction.Field.one_mul _
  have sumLower := Norm.Bounds.quarter_normSq_le_of_close
    (reference + reference) (left + right) sumClose
  rewrite [doubled] at sumLower
  have firstSmall := firstResidual.close leftOrder (Nat.le_refl firstResidual.rightIndex)
  have secondSmall := secondResidual.close rightOrder (Nat.le_refl secondResidual.rightIndex)
  change Norm.Basic.normSq (left * left - parameter) < residualTarget at firstSmall
  change Norm.Basic.normSq (right * right - parameter) < residualTarget at secondSmall
  have strictDifference : Norm.Basic.normSq (left - right) * referenceNorm < tolerance * referenceNorm := by
    have residualBound := Arithmetic.mul_lt_mul_of_pos_left_direct
      (by decide +kernel : (0 : Fraction.Rational) < 4)
      (Arithmetic.add_lt_add_direct firstSmall secondSmall)
    have exactDifference := Norm.SquareResidual.distance_mul_le
      (first := left) (last := right)
      (firstParameter := parameter) (lastParameter := parameter)
      (firstResidual := Norm.Basic.normSq (left * left - parameter))
      (lastResidual := Norm.Basic.normSq (right * right - parameter))
      (parameterMovement := 0) (sumFloor := referenceNorm)
      sumLower (Fraction.Order.Basic.le_refl _) (Fraction.Order.Basic.le_refl _)
      (by rewrite [Basic.sub_self, Norm.Basic.normSq_zero]; exact Fraction.Order.Basic.le_refl _)
    rewrite [Fraction.Field.mul_zero_direct, Fraction.Field.add_comm _ 0, Fraction.Field.zero_add] at exactDifference
    calc
      _ ≤ _ := exactDifference
      _ < 4 * (residualTarget + residualTarget) := residualBound
      _ = tolerance * referenceNorm := by
        change 4 * (tolerance * referenceNorm / 8 + tolerance * referenceNorm / 8) = _
        calc
          _ = (tolerance * referenceNorm / 8) * 8 := by ring1
          _ = _ := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
  exact Arithmetic.lt_of_mul_lt_mul_right_direct strictDifference positive

end

section
open Purelib.Approximation.Gaussian
/-- Original apartness-prepared root names inherit the supplied comparison of their unchanged raw track approximations.

Both input tracks and their exact apartness preparations remain retained.
The operation transports only through their original raw-name and
apartification comparisons; no new isolation owner is selected.
-/
@[expose] public def rootEquivalent_of_approximationEquivalent
    {parameter : Gaussian} (parameterNonzero : parameter ≠ 0)
    {outerAmbient innerAmbient : Box}
    (outer : WindingOneTrack (SquareRootReconditioning.rootPolynomial parameter) outerAmbient)
    (inner : WindingOneTrack (SquareRootReconditioning.rootPolynomial parameter) innerAmbient)
    (equivalent : Equivalence.Equivalent
      (CertifiedSquareRoot.approximation outer) (CertifiedSquareRoot.approximation inner)) :
    NamedEquivalent
      (CertifiedSquareRoot.root parameterNonzero outer).name
      (CertifiedSquareRoot.root parameterNonzero inner).name := by
  let outerRaw := CertifiedSquareRoot.rawRoot outer
  let innerRaw := CertifiedSquareRoot.rawRoot inner
  have rawEquivalent : NamedEquivalent outerRaw.name innerRaw.name :=
    Sequence.Name.Equivalence.approximationEquivalent_toNamed
      equivalent
  exact Equivalence.NamedEquivalent.trans
    (Equivalence.NamedEquivalent.symm
      (Name.Coherent.CoherentNamed.apartifyEquivalent outerRaw
        (CertifiedSquareRoot.possibleApart parameterNonzero outer)))
    (Equivalence.NamedEquivalent.trans rawEquivalent
      (Name.Coherent.CoherentNamed.apartifyEquivalent innerRaw
        (CertifiedSquareRoot.possibleApart parameterNonzero
          inner)))

/-- Strict initial-box containment gives equivalence of the two original apartness-prepared root names.

The finite overlap comparison retains both approximation owners and their
requested starting indices; their apartness preparation preserves that equivalence. -/
@[expose] public def rootEquivalent_of_initial_strict
    {parameter : Gaussian} (parameterNonzero : parameter ≠ 0)
    {outerAmbient innerAmbient : Box}
    (outer : WindingOneTrack
      (SquareRootReconditioning.rootPolynomial parameter)
      outerAmbient)
    (inner : WindingOneTrack
      (SquareRootReconditioning.rootPolynomial parameter)
      innerAmbient)
    (innerStrict : inner.initial.box.StrictInterior outer.initial.box) :
    NamedEquivalent
      (CertifiedSquareRoot.root parameterNonzero outer).name
      (CertifiedSquareRoot.root parameterNonzero inner).name :=
  rootEquivalent_of_approximationEquivalent parameterNonzero outer inner
    (approximationEquivalent_of_initial_strict parameterNonzero outer inner innerStrict)

open Purelib.Approximation.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Roots in
/-- Construct root-name equivalence from refinement between the original quadratic tracks' initial boxes.

A positive-index refinement of the inner track provides a common strict interior witness. The two original names are
compared through that retained tail without replacing their owners. -/
@[expose] public def rootEquivalent_of_initial_refines {parameter : Gaussian} (nonzero : parameter ≠ 0)
    {outerAmbient innerAmbient : Box}
    (outer : Track.Basic.WindingOneTrack (SquareRootReconditioning.rootPolynomial parameter) outerAmbient)
    (inner : Track.Basic.WindingOneTrack (SquareRootReconditioning.rootPolynomial parameter) innerAmbient)
    (refines : inner.initial.box.Refines outer.initial.box) :
    NamedEquivalent (CertifiedSquareRoot.root nonzero outer).name (CertifiedSquareRoot.root nonzero inner).name := by
  let owner : SquareRootContinuationChain.Owner parameter := ⟨nonzero, innerAmbient, inner⟩
  let tail := owner.refineAt 1
  have strict : tail.track.initial.box.StrictInterior inner.initial.box :=
    Comparison.state_strict_initial_of_pos inner (by decide)
  have outerToTail := SquareRootTrackEquivalence.rootEquivalent_of_initial_strict nonzero outer tail.track
    (Geometry.Rational.Box.Refinement.StrictInterior.Boxes.trans_refines strict refines)
  have innerToTail := SquareRootTrackEquivalence.rootEquivalent_of_initial_strict nonzero inner tail.track strict
  exact Equivalence.NamedEquivalent.trans outerToTail innerToTail.symm

/-- Recover equivalence of the original tailed approximations from their prepared root-name equivalence.

Each root name retains its original approximation and apartness certificate.
The supplied name equivalence transports through those exact retained preparations. -/
@[expose] public def approximationEquivalent_of_rootEquivalent
    {parameter : Gaussian} (parameterNonzero : parameter ≠ 0)
    {firstAmbient secondAmbient : Box}
    (first : WindingOneTrack
      (SquareRootReconditioning.rootPolynomial parameter)
      firstAmbient)
    (second : WindingOneTrack
      (SquareRootReconditioning.rootPolynomial parameter)
      secondAmbient)
    (equivalent : NamedEquivalent
      (CertifiedSquareRoot.root parameterNonzero first).name
      (CertifiedSquareRoot.root parameterNonzero second).name) :
    Equivalence.Equivalent
      (CertifiedSquareRoot.approximation first)
      (CertifiedSquareRoot.approximation second) := by
  let firstApprox := CertifiedSquareRoot.approximation first
  let secondApprox := CertifiedSquareRoot.approximation second
  let firstRaw := CertifiedSquareRoot.rawRoot first
  let secondRaw := CertifiedSquareRoot.rawRoot second
  have firstRawToRoot : NamedEquivalent firstRaw.name
      (CertifiedSquareRoot.root parameterNonzero first).name :=
    Name.Coherent.CoherentNamed.apartifyEquivalent firstRaw
      (CertifiedSquareRoot.possibleApart parameterNonzero first)
  have secondRawToRoot : NamedEquivalent secondRaw.name
      (CertifiedSquareRoot.root parameterNonzero second).name :=
    Name.Coherent.CoherentNamed.apartifyEquivalent secondRaw
      (CertifiedSquareRoot.possibleApart parameterNonzero second)
  have rawEquivalent : NamedEquivalent firstRaw.name secondRaw.name :=
    Equivalence.NamedEquivalent.trans firstRawToRoot
      (Equivalence.NamedEquivalent.trans equivalent
        secondRawToRoot.symm)
  exact Equivalence.Equivalent.trans
    (Equivalence.Equivalent.symm
      (Equivalence.Equivalent.toNamed_sampling firstApprox))
    (Equivalence.Equivalent.trans rawEquivalent
      (Equivalence.Equivalent.toNamed_sampling secondApprox))

end

open Purelib.Data.Rat in
open Purelib.Geometry.Rational in
/-- Equivalent certified roots from the two canonical isolated owners have the same sheet index.

Different indices have retained separated initial boxes; their exact positive gap contradicts the operational sample
comparison at that squared gap. -/
public theorem canonicalOwner_index_eq_of_rootEquivalent
    {parameter : Gaussian} (parameterNonzero : parameter ≠ 0)
    (firstIndex secondIndex : Fin 2)
    (equivalent : NamedEquivalent
      ((SquareRootReconditioning.canonicalOwner parameterNonzero
        firstIndex).certificate parameterNonzero).value.name
      ((SquareRootReconditioning.canonicalOwner parameterNonzero
        secondIndex).certificate parameterNonzero).value.name) :
    firstIndex = secondIndex := by
  by_cases equal : firstIndex = secondIndex
  · exact equal
  · let first := SquareRootReconditioning.canonicalOwner
      parameterNonzero firstIndex
    let second := SquareRootReconditioning.canonicalOwner
      parameterNonzero secondIndex
    have separated : first.track.initial.box.Separated
        second.track.initial.box := by
      let output := (SquareRootReconditioning.isolationInput
        parameterNonzero).isolation
      have firstCast : output.trackIndex firstIndex = firstIndex :=
        Fin.ext (output.trackIndex_val firstIndex)
      have secondCast : output.trackIndex secondIndex = secondIndex :=
        Fin.ext (output.trackIndex_val secondIndex)
      have separatedCast := output.trackAt_pairwiseSeparated firstIndex
        secondIndex equal
      rw [show output.trackAt firstIndex = output.tracks.get
          (output.trackIndex firstIndex) from rfl,
        show output.trackAt secondIndex = output.tracks.get
          (output.trackIndex secondIndex) from rfl,
        firstCast, secondCast] at separatedCast
      exact separatedCast
    let separation := Box.separationCertificate separated
    let approximationEquivalent := approximationEquivalent_of_rootEquivalent
      parameterNonzero first.track second.track equivalent
    let comparison := approximationEquivalent.compare 0 0 (separation.gap ^ 2)
      (Arithmetic.pow_pos_direct separation.positive 2)
    have firstInside : first.track.initial.box.Contains
        ((CertifiedSquareRoot.approximation first.track).sample
          comparison.leftIndex) := by
      rw [CertifiedSquareRoot.approximation_sample]
      exact (CoherentRoot.state_refines_of_le first.track
        (Nat.zero_le _)).contains
          (CoherentRoot.state first.track _).box.contains_anchor
    have secondInside : second.track.initial.box.Contains
        ((CertifiedSquareRoot.approximation second.track).sample
          comparison.rightIndex) := by
      rw [CertifiedSquareRoot.approximation_sample]
      exact (CoherentRoot.state_refines_of_le second.track
        (Nat.zero_le _)).contains
          (CoherentRoot.state second.track _).box.contains_anchor
    have lower := separation.lower firstInside secondInside
    have close := comparison.close (Nat.le_refl comparison.leftIndex)
      (Nat.le_refl comparison.rightIndex)
    exact ((not_lt_of_ge lower) close).elim

open Purelib.Data.Gaussian in
open Purelib.Polynomial.Power in
/-- Read the transported source owner as a target-quadratic track supported on the exact source initial box.

The original displacement certificate pays the source clearance, while the
nonzero target supplies the same quadratic degree and squarefree witnesses. -/
@[expose] public def transportedTrack {source target : Gaussian} {ambient : Box}
    (targetNonzero : target ≠ 0)
    (sourceTrack : WindingOneTrack
      (SquareRootReconditioning.rootPolynomial source) ambient)
    (small : Norm.Basic.normSq (source - target) <
      sourceTrack.initial.clearance.bound) :
    WindingOneTrack
      (SquareRootReconditioning.rootPolynomial target)
      sourceTrack.initial.box :=
  (SquareRootContinuation.transportedOwner
      sourceTrack.initial small).track
    (by
      rw [Gaussian.rootPolynomial_degree]
      exact SquareRootDegree.degreeTwo_atLeastTwo)
    (Gaussian.Squarefree.squarefree targetNonzero
      SquareRootDegree.degreeTwo)

open Purelib.Data.Gaussian in
/-- The transported track retains the exact source initial box. -/
@[simp] public theorem transportedTrack_initial_box {source target : Gaussian}
    {ambient : Box} (targetNonzero : target ≠ 0)
    (sourceTrack : WindingOneTrack
      (SquareRootReconditioning.rootPolynomial source) ambient)
    (small : Norm.Basic.normSq (source - target) <
      sourceTrack.initial.clearance.bound) :
    (transportedTrack targetNonzero sourceTrack small).initial.box =
      sourceTrack.initial.box := rfl

open Purelib.Approximation.Gaussian in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
/-- Continuation preserves comparison through a common source track strictly inside both original owners.

The target is nonzero, and its displacement satisfies the separate clearance bounds of both source tracks and the common
track. -/
@[expose] public def rootEquivalent_continued_of_common_source
    {source target : Gaussian} (targetNonzero : target ≠ 0)
    {firstAmbient secondAmbient commonAmbient : Box}
    (first : WindingOneTrack
      (SquareRootReconditioning.rootPolynomial source)
      firstAmbient)
    (second : WindingOneTrack
      (SquareRootReconditioning.rootPolynomial source)
      secondAmbient)
    (common : WindingOneTrack
      (SquareRootReconditioning.rootPolynomial source)
      commonAmbient)
    (commonStrictFirst : common.initial.box.StrictInterior first.initial.box)
    (commonStrictSecond : common.initial.box.StrictInterior second.initial.box)
    (firstSmall : Norm.Basic.normSq (source - target) <
      first.initial.clearance.bound)
    (secondSmall : Norm.Basic.normSq (source - target) <
      second.initial.clearance.bound)
    (commonSmall : Norm.Basic.normSq (source - target) <
      common.initial.clearance.bound) :
    NamedEquivalent
      (CertifiedSquareRoot.root targetNonzero
        (SquareRootContinuation.continuedTrack targetNonzero
          first.initial firstSmall)).name
      (CertifiedSquareRoot.root targetNonzero
        (SquareRootContinuation.continuedTrack targetNonzero
          second.initial secondSmall)).name := by
  let firstTarget := SquareRootContinuation.continuedTrack
    targetNonzero first.initial firstSmall
  let secondTarget := SquareRootContinuation.continuedTrack
    targetNonzero second.initial secondSmall
  let commonTarget := SquareRootContinuation.continuedTrack
    targetNonzero common.initial commonSmall
  let firstOuter := transportedTrack targetNonzero first firstSmall
  let secondOuter := transportedTrack targetNonzero second secondSmall
  have firstTargetStrict : firstTarget.initial.box.StrictInterior
      firstOuter.initial.box := by
    change firstTarget.initial.box.StrictInterior first.initial.box
    exact SquareRootContinuation.continuedTrack_initial_strict_source
      targetNonzero first.initial firstSmall
  have secondTargetStrict : secondTarget.initial.box.StrictInterior
      secondOuter.initial.box := by
    change secondTarget.initial.box.StrictInterior second.initial.box
    exact SquareRootContinuation.continuedTrack_initial_strict_source
      targetNonzero second.initial secondSmall
  have commonTargetRefines : commonTarget.initial.box.Refines
      common.initial.box :=
    SquareRootContinuation.continuedTrack_initial_refines_source
      targetNonzero common.initial commonSmall
  have commonTargetStrictFirst : commonTarget.initial.box.StrictInterior
      firstOuter.initial.box := by
    change commonTarget.initial.box.StrictInterior first.initial.box
    exact (StrictInterior.of_refines commonStrictFirst) commonTargetRefines
  have commonTargetStrictSecond : commonTarget.initial.box.StrictInterior
      secondOuter.initial.box := by
    change commonTarget.initial.box.StrictInterior second.initial.box
    exact (StrictInterior.of_refines commonStrictSecond) commonTargetRefines
  have firstOuterToFirst := rootEquivalent_of_initial_strict targetNonzero
    firstOuter firstTarget firstTargetStrict
  have firstOuterToCommon := rootEquivalent_of_initial_strict targetNonzero
    firstOuter commonTarget commonTargetStrictFirst
  have secondOuterToSecond := rootEquivalent_of_initial_strict targetNonzero
    secondOuter secondTarget secondTargetStrict
  have secondOuterToCommon := rootEquivalent_of_initial_strict targetNonzero
    secondOuter commonTarget commonTargetStrictSecond
  exact Equivalence.NamedEquivalent.trans firstOuterToFirst.symm
    (Equivalence.NamedEquivalent.trans firstOuterToCommon
      (Equivalence.NamedEquivalent.trans
        secondOuterToCommon.symm secondOuterToSecond))

open Purelib.Data.Gaussian in
/-- The two advanced owners have equivalent root names under their retained common-source clearance certificates.

Both continuation operations use the same target and the retained common
source track, with separate clearance payments for each original owner. -/
@[expose] public def rootEquivalent_advance_of_common_source
    {source target : Gaussian} (targetNonzero : target ≠ 0)
    (first second common :
      SquareRootContinuationChain.Owner source)
    (commonStrictFirst :
      common.track.initial.box.StrictInterior first.track.initial.box)
    (commonStrictSecond :
      common.track.initial.box.StrictInterior second.track.initial.box)
    (firstSmall : Norm.Basic.normSq (source - target) <
      first.track.initial.clearance.bound)
    (secondSmall : Norm.Basic.normSq (source - target) <
      second.track.initial.clearance.bound)
    (commonSmall : Norm.Basic.normSq (source - target) <
      common.track.initial.clearance.bound) :
    NamedEquivalent
      ((first.advance targetNonzero firstSmall).certificate
        targetNonzero).value.name
      ((second.advance targetNonzero secondSmall).certificate
        targetNonzero).value.name :=
  rootEquivalent_continued_of_common_source targetNonzero first.track
    second.track common.track commonStrictFirst commonStrictSecond firstSmall
      secondSmall commonSmall

open Purelib.Approximation.Gaussian in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
/-- Direct and two-stage continuation from the same original owner give equivalent target root names.

The intermediate and target parameters are nonzero; the supplied direct and staged displacement bounds refer to the
exact retained source and intermediate states. -/
@[expose] public def rootEquivalent_continued_compose
    {source middle target : Gaussian}
    (middleNonzero : middle ≠ 0) (targetNonzero : target ≠ 0)
    {sourceAmbient : Box}
    (sourceTrack : WindingOneTrack
      (SquareRootReconditioning.rootPolynomial source)
      sourceAmbient)
    (sourceMiddleSmall : normSq (source - middle) <
      sourceTrack.initial.clearance.bound)
    (sourceTargetSmall : normSq (source - target) <
      sourceTrack.initial.clearance.bound)
    (middleTargetSmall : normSq (middle - target) <
      (SquareRootContinuation.continuedTrack middleNonzero
        sourceTrack.initial (by
            simpa only [Norm.Basic.normSq_eq_canonical]
              using sourceMiddleSmall)).initial.clearance.bound) :
    NamedEquivalent
      (CertifiedSquareRoot.root targetNonzero
        (SquareRootContinuation.continuedTrack targetNonzero
          sourceTrack.initial (by simpa only [Norm.Basic.normSq_eq_canonical] using sourceTargetSmall))).name
      (CertifiedSquareRoot.root targetNonzero
        (SquareRootContinuation.continuedTrack targetNonzero
          (SquareRootContinuation.continuedTrack middleNonzero
            sourceTrack.initial (by simpa only [Norm.Basic.normSq_eq_canonical] using sourceMiddleSmall)).initial
          (by simpa only [Norm.Basic.normSq_eq_canonical] using middleTargetSmall))).name := by
  let middleTrack := SquareRootContinuation.continuedTrack
    middleNonzero sourceTrack.initial (by simpa only [Norm.Basic.normSq_eq_canonical] using sourceMiddleSmall)
  let directTrack := SquareRootContinuation.continuedTrack
    targetNonzero sourceTrack.initial (by simpa only [Norm.Basic.normSq_eq_canonical] using sourceTargetSmall)
  let stagedTrack := SquareRootContinuation.continuedTrack
    targetNonzero middleTrack.initial (by simpa only [Norm.Basic.normSq_eq_canonical] using middleTargetSmall)
  let outer := transportedTrack targetNonzero sourceTrack (by
      simpa only [Norm.Basic.normSq_eq_canonical]
        using sourceTargetSmall)
  have directStrict : directTrack.initial.box.StrictInterior
      outer.initial.box := by
    change directTrack.initial.box.StrictInterior sourceTrack.initial.box
    exact SquareRootContinuation.continuedTrack_initial_strict_source
      targetNonzero sourceTrack.initial (by simpa only [Norm.Basic.normSq_eq_canonical] using sourceTargetSmall)
  have middleStrict : middleTrack.initial.box.StrictInterior
      sourceTrack.initial.box :=
    SquareRootContinuation.continuedTrack_initial_strict_source
      middleNonzero sourceTrack.initial (by simpa only [Norm.Basic.normSq_eq_canonical] using sourceMiddleSmall)
  have stagedRefinesMiddle : stagedTrack.initial.box.Refines
      middleTrack.initial.box :=
    SquareRootContinuation.continuedTrack_initial_refines_source
      targetNonzero middleTrack.initial (by simpa only [Norm.Basic.normSq_eq_canonical] using middleTargetSmall)
  have stagedStrict : stagedTrack.initial.box.StrictInterior
      outer.initial.box := by
    change stagedTrack.initial.box.StrictInterior sourceTrack.initial.box
    exact (StrictInterior.of_refines middleStrict) stagedRefinesMiddle
  have outerToDirect := rootEquivalent_of_initial_strict targetNonzero outer
    directTrack directStrict
  have outerToStaged := rootEquivalent_of_initial_strict targetNonzero outer
    stagedTrack stagedStrict
  exact Equivalence.NamedEquivalent.trans outerToDirect.symm
    outerToStaged

section
open Purelib.Approximation.Gaussian
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
/-- The robustly prepared owner has the same operational root as the original owner.

The retained robust bridge and its strict initial containments give a finite
common-track comparison without replacing either source owner. -/
@[expose] public def rootEquivalent_robustPrepare
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment
      polynomial ambient start finish mode)
    (parameter : Coordinate)
    (inside : (0 : Coordinate) ≤ parameter ∧ parameter ≤ 1)
    (owner : SquareRootContinuationChain.Owner
      (polynomial.eval (segment.pointAt parameter)))
    {rootDiameter : Coordinate} (rootDiameterPositive : 0 < rootDiameter) :
    NamedEquivalent
      (owner.certificate
        (segment.pointAt_eval_ne_zero parameter inside)).value.name
      ((RobustSquareRootPreparation.prepared
          segment parameter inside owner rootDiameter
          rootDiameterPositive).certificate
        (segment.pointAt_eval_ne_zero parameter inside)).value.name := by
  let common := RobustSquareRootPreparation.bridgeTrack
    segment parameter inside owner rootDiameter rootDiameterPositive
  let robust := RobustSquareRootPreparation.prepared
    segment parameter inside owner rootDiameter rootDiameterPositive
  have oldToCommon := rootEquivalent_of_initial_strict
    (segment.pointAt_eval_ne_zero parameter inside) owner.track common
    (RobustSquareRootPreparation.bridgeTrack_initial_strict_owner
      segment parameter inside owner rootDiameterPositive)
  have robustToCommon := rootEquivalent_of_initial_strict
    (segment.pointAt_eval_ne_zero parameter inside) robust.track common
    (RobustSquareRootPreparation.bridgeTrack_initial_strict_prepared
      segment parameter inside owner rootDiameterPositive)
  exact Equivalence.NamedEquivalent.trans oldToCommon
    (Equivalence.NamedEquivalent.symm robustToCommon)

/-- The uniformly prepared owner has the same operational root as the original owner.

Uniform preparation retains its common bridge and strict source containment;
that exact finite relation supplies the comparison of root names. -/
@[expose] public def rootEquivalent_uniformPrepare
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment
      polynomial ambient start finish mode)
    (parameter : Coordinate)
    (inside : (0 : Coordinate) <= parameter ∧ parameter <= 1)
    (owner : SquareRootContinuationChain.Owner
      (polynomial.eval (segment.pointAt parameter)))
    {rootDiameter : Coordinate} (rootDiameterPositive : 0 < rootDiameter) :
    NamedEquivalent
      (owner.certificate
        (segment.pointAt_eval_ne_zero parameter inside)).value.name
      ((UniformSquareRootPreparation.prepared
          segment parameter inside owner rootDiameter
          rootDiameterPositive).certificate
        (segment.pointAt_eval_ne_zero parameter inside)).value.name := by
  let common := UniformSquareRootPreparation.bridgeTrack
    segment parameter inside owner rootDiameter rootDiameterPositive
  let uniform := UniformSquareRootPreparation.prepared
    segment parameter inside owner rootDiameter rootDiameterPositive
  have oldToCommon := rootEquivalent_of_initial_strict
    (segment.pointAt_eval_ne_zero parameter inside) owner.track common
    (UniformSquareRootPreparation.bridgeTrack_initial_strict_owner
      segment parameter inside owner rootDiameterPositive)
  have uniformToCommon := rootEquivalent_of_initial_strict
    (segment.pointAt_eval_ne_zero parameter inside) uniform.track common
    (UniformSquareRootPreparation.bridgeTrack_initial_strict_prepared
      segment parameter inside owner rootDiameterPositive)
  exact Equivalence.NamedEquivalent.trans oldToCommon
    (Equivalence.NamedEquivalent.symm uniformToCommon)

end

/-- Restarting the original track at its positive preparation index preserves its operational root.

The original positive-index state is strictly inside the initial owner,
and the restarted track retains the same refinement operation and certificates. -/
@[expose] public def rootEquivalent_prepare {parameter : Gaussian}
    (parameterNonzero : parameter ≠ 0)
    (owner : SquareRootContinuationChain.Owner parameter)
    (target : Coordinate) (positive : 0 < target) :
    NamedEquivalent
      (owner.certificate parameterNonzero).value.name
      ((owner.prepare target positive).certificate parameterNonzero).value.name := by
  exact rootEquivalent_of_initial_strict parameterNonzero owner.track
    (owner.prepare target positive).track
    (by
      change
        (CoherentRoot.state owner.track
          (SquareRootContinuationChain.Owner.preparationIndex
            owner target positive)).box.StrictInterior owner.track.initial.box
      exact Comparison.state_strict_initial_of_pos owner.track
        (SquareRootContinuationChain.Owner.preparationIndex_positive
          owner target positive))

/-- Quantitative Newton preparation preserves the original owner's operational root.

The retained preparation state remains strictly inside its source owner,
so their finite overlap comparison relates the original and prepared names. -/
@[expose] public def rootEquivalent_quantitativePrepare {parameter : Gaussian}
    (parameterNonzero : parameter ≠ 0)
    (owner : SquareRootContinuationChain.Owner parameter)
    (target : Coordinate) (positive : 0 < target) :
    NamedEquivalent
      (owner.certificate parameterNonzero).value.name
      ((owner.quantitativePrepare parameterNonzero target positive).certificate
        parameterNonzero).value.name := by
  exact rootEquivalent_of_initial_strict parameterNonzero owner.track
    (owner.quantitativePrepare parameterNonzero target positive).track
    (owner.quantitativePrepare_initial_strict parameterNonzero target positive)

open Purelib.Data.Gaussian in
/-- Continuation at an unchanged nonzero parameter preserves the original operational root.

The zero displacement meets the retained clearance bound, and the original
preparation relation compares the resulting target name with its source. -/
@[expose] public def rootEquivalent_advance_same {parameter : Gaussian}
    (parameterNonzero : parameter ≠ 0)
    (owner : SquareRootContinuationChain.Owner parameter)
    (small : normSq (parameter - parameter) <
      owner.track.initial.clearance.bound) :
    NamedEquivalent
      (owner.certificate parameterNonzero).value.name
      ((owner.advance parameterNonzero (by simpa only [Norm.Basic.normSq_eq_canonical] using small)).certificate
        parameterNonzero).value.name := by
  exact rootEquivalent_of_initial_strict parameterNonzero owner.track
    (owner.advance parameterNonzero (by simpa only [Norm.Basic.normSq_eq_canonical] using small)).track
    (SquareRootContinuation.continuedTrack_initial_strict_source
      parameterNonzero owner.track.initial (by simpa only [Norm.Basic.normSq_eq_canonical] using small))

open Purelib.Polynomial.Dense.Gaussian in
/-- Restart the original track at the supplied state while retaining its refinement operation and certificates.

Only the initial state changes; the original refine, strict and diagonal
certificates are retained with the same polynomial and ambient box. -/
@[expose] public def restart {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} (track : WindingOneTrack polynomial ambient)
    (initial : WindingOneState polynomial ambient) :
    WindingOneTrack polynomial ambient where
  initial := initial
  refine := track.refine
  nested := track.nested
  strict := track.strict
  accurate := track.accurate

open Purelib.Approximation.Gaussian in
/-- Compare two root tracks using a retained common track and its exact radius refinement.

The common initial box lies strictly in the old box; the retained refined state is exactly the common refinement and
lies strictly in the fresh box. -/
@[expose] public def rootEquivalent_of_common_bridge {parameter : Gaussian}
    (parameterNonzero : parameter ≠ 0)
    {oldAmbient commonAmbient freshAmbient : Box}
    (old : WindingOneTrack
      (SquareRootReconditioning.rootPolynomial parameter)
      oldAmbient)
    (common : WindingOneTrack
      (SquareRootReconditioning.rootPolynomial parameter)
      commonAmbient)
    (fresh : WindingOneTrack
      (SquareRootReconditioning.rootPolynomial parameter)
      freshAmbient)
    (commonStrictOld : common.initial.box.StrictInterior old.initial.box)
    (refinementRadius : Coordinate) (refinementPositive : 0 < refinementRadius)
    (refined : WindingOneState
      (SquareRootReconditioning.rootPolynomial parameter)
      commonAmbient)
    (refined_eq : refined = common.refine common.initial refinementRadius
      refinementPositive)
    (refinedStrictFresh : refined.box.StrictInterior fresh.initial.box) :
    NamedEquivalent
      (CertifiedSquareRoot.root parameterNonzero old).name
      (CertifiedSquareRoot.root parameterNonzero fresh).name := by
  let commonTail := restart common refined
  have commonTailStrictCommon :
      commonTail.initial.box.StrictInterior common.initial.box := by
    rw [show commonTail.initial = refined from rfl, refined_eq]
    exact common.strict _ _ _
  have oldToCommon := rootEquivalent_of_initial_strict parameterNonzero
    old common commonStrictOld
  have commonToTail := rootEquivalent_of_initial_strict parameterNonzero
    common commonTail commonTailStrictCommon
  have freshToTail := rootEquivalent_of_initial_strict parameterNonzero
    fresh commonTail refinedStrictFresh
  exact Equivalence.NamedEquivalent.trans oldToCommon
    (Equivalence.NamedEquivalent.trans commonToTail
      (Equivalence.NamedEquivalent.symm freshToTail))

/-- Read the retained reconditioning bridge as equivalence between the original and assigned fresh root names.

The bridge retains a common track, strict source containment and exact
radius refinement into the independently assigned fresh owner. -/
@[expose] public def rootEquivalent_of_bridge {parameter : Gaussian}
    (parameterNonzero : parameter ≠ 0)
    (owner : SquareRootContinuationChain.Owner parameter)
    (reset : SquareRootReconditioning.Bridge parameterNonzero
      owner) :
    NamedEquivalent
      (owner.certificate parameterNonzero).value.name
      ((SquareRootReconditioning.freshOwner parameterNonzero
        owner).certificate parameterNonzero).value.name := by
  exact rootEquivalent_of_common_bridge parameterNonzero owner.track
    reset.common
    (SquareRootReconditioning.freshOwner parameterNonzero
      owner).track
    reset.commonInitialStrictOwner reset.refinementRadius
    reset.refinementRadiusPositive reset.refined reset.refined_eq
    reset.refinedStrictFresh

section
open Purelib.Polynomial.Dense.Gaussian
/-- Restart the retained bridge's common track at its exact stored refined state.

The stored state and refinement equation come from the same bridge, and
the restarted track keeps its original refinement functions and certificates. -/
@[expose] public def commonTailOfBridge {parameter : Gaussian}
    {parameterNonzero : parameter ≠ 0}
    {owner : SquareRootContinuationChain.Owner parameter}
    (reset : SquareRootReconditioning.Bridge parameterNonzero
      owner) :
    WindingOneTrack
      (SquareRootReconditioning.rootPolynomial parameter)
      (Bounds.RootRadius.Box.largeSquareBox
        (SquareRootReconditioning.rootPolynomial parameter)) :=
  restart reset.common reset.refined

/-- Package the exact common-tail track as a square-root owner in its original global box.

The nonzero radicand, coefficient-computed ambient and retained bridge tail
remain the original data defining this common owner. -/
@[expose] public def commonOwnerOfBridge {parameter : Gaussian}
    (parameterNonzero : parameter ≠ 0)
    {owner : SquareRootContinuationChain.Owner parameter}
    (reset : SquareRootReconditioning.Bridge parameterNonzero
      owner) : SquareRootContinuationChain.Owner parameter where
  parameterNonzero := parameterNonzero
  ambient := Bounds.RootRadius.Box.largeSquareBox
    (SquareRootReconditioning.rootPolynomial parameter)
  track := commonTailOfBridge reset

end

/-- The common bridge owner retains exactly the common-tail track. -/
@[simp] public theorem commonOwnerOfBridge_track {parameter : Gaussian}
    (parameterNonzero : parameter ≠ 0)
    {owner : SquareRootContinuationChain.Owner parameter}
    (reset : SquareRootReconditioning.Bridge parameterNonzero
      owner) :
    (commonOwnerOfBridge parameterNonzero reset).track =
      commonTailOfBridge reset := rfl

open Purelib.Geometry.Rational in
/-- The retained common-tail initial box lies strictly inside the original owner's initial box. -/
public theorem commonTailOfBridge_initial_strict_owner {parameter : Gaussian}
    {parameterNonzero : parameter ≠ 0}
    {owner : SquareRootContinuationChain.Owner parameter}
    (reset : SquareRootReconditioning.Bridge parameterNonzero
      owner) :
    (commonTailOfBridge reset).initial.box.StrictInterior
      owner.track.initial.box := by
  apply (StrictInterior.of_refines reset.commonInitialStrictOwner)
  change reset.refined.box.Refines reset.common.initial.box
  rw [reset.refined_eq]
  exact StrictInterior.refines (reset.common.strict _ _ _)

/-- The retained common-tail initial box lies strictly inside the exact assigned fresh owner's initial box. -/
public theorem commonTailOfBridge_initial_strict_fresh {parameter : Gaussian}
    {parameterNonzero : parameter ≠ 0}
    {owner : SquareRootContinuationChain.Owner parameter}
    (reset : SquareRootReconditioning.Bridge parameterNonzero
      owner) :
    (commonTailOfBridge reset).initial.box.StrictInterior
      (SquareRootReconditioning.freshOwner parameterNonzero
        owner).track.initial.box := by
  exact reset.refinedStrictFresh

open Purelib.Approximation.Gaussian in
/-- Equivalent original root owners select exactly the same independently isolated fresh owner.

Their retained reconditioning bridges identify both root names with canonical isolated names, forcing equality of the
exact selected sheet indices. -/
public theorem freshOwner_eq_of_rootEquivalent {parameter : Gaussian}
    (parameterNonzero : parameter ≠ 0)
    (first second :
      SquareRootContinuationChain.Owner parameter)
    (equivalent : NamedEquivalent
      (first.certificate parameterNonzero).value.name
      (second.certificate parameterNonzero).value.name) :
    SquareRootReconditioning.freshOwner parameterNonzero first =
      SquareRootReconditioning.freshOwner parameterNonzero
        second := by
  let firstReset := SquareRootReconditioning.bridge
    parameterNonzero first
  let secondReset := SquareRootReconditioning.bridge
    parameterNonzero second
  have firstToFresh := rootEquivalent_of_bridge parameterNonzero first
    firstReset
  have secondToFresh := rootEquivalent_of_bridge parameterNonzero second
    secondReset
  have freshEquivalent := Equivalence.NamedEquivalent.trans
    firstToFresh.symm
      (Equivalence.NamedEquivalent.trans equivalent
        secondToFresh)
  let firstIndex : Fin 2 :=
    (SquareRootReconditioning.assignment parameterNonzero
      first).owner.owner
  let secondIndex : Fin 2 :=
    (SquareRootReconditioning.assignment parameterNonzero
      second).owner.owner
  have indexEqual : firstIndex = secondIndex :=
    canonicalOwner_index_eq_of_rootEquivalent parameterNonzero firstIndex
      secondIndex (by
        simpa only [firstIndex, secondIndex,
          SquareRootReconditioning.freshOwner_eq_canonicalOwner]
          using freshEquivalent)
  rw [SquareRootReconditioning.freshOwner_eq_canonicalOwner,
    SquareRootReconditioning.freshOwner_eq_canonicalOwner]
  exact congrArg
    (SquareRootReconditioning.canonicalOwner parameterNonzero)
    indexEqual

section
/-- The actual initial clearance of the fresh owner assigned to the original source owner. -/
public abbrev freshSourceClearance {source : Gaussian} (sourceNonzero : source ≠ 0)
    (owner : SquareRootContinuationChain.Owner source) :
    Coordinate :=
  (SquareRootReconditioning.freshOwner sourceNonzero owner).track
    |>.initial.clearance.bound

/-- The actual initial clearance of the exact common tail in the original owner's reconditioning bridge. -/
public abbrev bridgeTailClearance {source : Gaussian} (sourceNonzero : source ≠ 0)
    (owner : SquareRootContinuationChain.Owner source) :
    Coordinate :=
  (commonTailOfBridge
    (SquareRootReconditioning.bridge sourceNonzero owner)).initial
      |>.clearance.bound

/-- The actual clearance after one refinement of the assigned fresh source owner. -/
public abbrev freshCommonClearance {source : Gaussian} (sourceNonzero : source ≠ 0)
    (owner : SquareRootContinuationChain.Owner source) :
    Coordinate :=
  ((SquareRootReconditioning.freshOwner sourceNonzero owner).refineAt
      1).track.initial.clearance.bound

end

section
/-- Displacement bounds supporting continuation of one source owner through its fresh and bridge-tail clearances. -/
public structure ContinuationCongruenceSide {source : Gaussian}
    (sourceNonzero : source ≠ 0)
    (owner : SquareRootContinuationChain.Owner source)
    (target : Gaussian) : Prop where
  /-- The exact source-to-target displacement is below the original owner's clearance. -/
  small : normSq (source - target) < owner.track.initial.clearance.bound
  /-- The displacement is below the owner's assigned fresh clearance. -/
  fresh : normSq (source - target) < freshSourceClearance sourceNonzero owner
  /-- The displacement is below the owner's exact common-tail clearance. -/
  bridge : normSq (source - target) < bridgeTailClearance sourceNonzero owner

/-- Seven exact displacement bounds supporting continuation of two equivalent source owners.

The original, fresh and bridge clearances remain separate for both inputs; a final bound concerns the first fresh
owner's retained one-step refinement. -/
public structure ContinuationCongruenceSmall {source : Gaussian}
    (sourceNonzero : source ≠ 0)
    (first second : SquareRootContinuationChain.Owner source)
    (target : Gaussian) : Prop where
  /-- The displacement bounds for the first original source owner. -/
  firstSide : ContinuationCongruenceSide sourceNonzero first target
  /-- The displacement bounds for the second original source owner. -/
  secondSide : ContinuationCongruenceSide sourceNonzero second target
  /-- The displacement is below the clearance of the first fresh owner's retained one-step refinement. -/
  freshCommon : normSq (source - target) < freshCommonClearance sourceNonzero first

namespace ContinuationCongruenceSmall

/-- The exact source-to-target displacement is below the first original owner's clearance. -/
public theorem firstSmall {source : Gaussian} {sourceNonzero : source ≠ 0}
    {first second : SquareRootContinuationChain.Owner source} {target : Gaussian}
    (small : ContinuationCongruenceSmall sourceNonzero first second target) :
    normSq (source - target) < first.track.initial.clearance.bound :=
  small.firstSide.small

/-- The exact source-to-target displacement is below the second original owner's clearance. -/
public theorem secondSmall {source : Gaussian} {sourceNonzero : source ≠ 0}
    {first second : SquareRootContinuationChain.Owner source} {target : Gaussian}
    (small : ContinuationCongruenceSmall sourceNonzero first second target) :
    normSq (source - target) < second.track.initial.clearance.bound :=
  small.secondSide.small

/-- The displacement is below the first owner's assigned fresh clearance. -/
public theorem firstFresh {source : Gaussian} {sourceNonzero : source ≠ 0}
    {first second : SquareRootContinuationChain.Owner source} {target : Gaussian}
    (small : ContinuationCongruenceSmall sourceNonzero first second target) :
    normSq (source - target) < freshSourceClearance sourceNonzero first :=
  small.firstSide.fresh

/-- The displacement is below the second owner's assigned fresh clearance. -/
public theorem secondFresh {source : Gaussian} {sourceNonzero : source ≠ 0}
    {first second : SquareRootContinuationChain.Owner source} {target : Gaussian}
    (small : ContinuationCongruenceSmall sourceNonzero first second target) :
    normSq (source - target) < freshSourceClearance sourceNonzero second :=
  small.secondSide.fresh

/-- The displacement is below the first owner's exact common-tail clearance. -/
public theorem firstBridge {source : Gaussian} {sourceNonzero : source ≠ 0}
    {first second : SquareRootContinuationChain.Owner source} {target : Gaussian}
    (small : ContinuationCongruenceSmall sourceNonzero first second target) :
    normSq (source - target) < bridgeTailClearance sourceNonzero first :=
  small.firstSide.bridge

/-- The displacement is below the second owner's exact common-tail clearance. -/
public theorem secondBridge {source : Gaussian} {sourceNonzero : source ≠ 0}
    {first second : SquareRootContinuationChain.Owner source} {target : Gaussian}
    (small : ContinuationCongruenceSmall sourceNonzero first second target) :
    normSq (source - target) < bridgeTailClearance sourceNonzero second :=
  small.secondSide.bridge

end ContinuationCongruenceSmall

/-- Decide all seven retained rational displacement-to-clearance comparisons.

The original nested comparisons select success with all seven witnesses,
or the first failing comparison with its exact obstruction proof. -/
public instance continuationCongruenceSmallDecidable {source : Gaussian}
    (sourceNonzero : source ≠ 0)
    (first second : SquareRootContinuationChain.Owner source)
    (target : Gaussian) :
    Decidable (ContinuationCongruenceSmall sourceNonzero first second target) := by
  by_cases firstSmall : normSq (source - target) <
      first.track.initial.clearance.bound
  · by_cases secondSmall : normSq (source - target) <
        second.track.initial.clearance.bound
    · by_cases firstFresh : normSq (source - target) <
          freshSourceClearance sourceNonzero first
      · by_cases secondFresh : normSq (source - target) <
            freshSourceClearance sourceNonzero second
        · by_cases firstBridge : normSq (source - target) <
              bridgeTailClearance sourceNonzero first
          · by_cases secondBridge : normSq (source - target) <
                bridgeTailClearance sourceNonzero second
            · by_cases freshCommon : normSq (source - target) <
                  freshCommonClearance sourceNonzero first
              · exact isTrue
                  { firstSide := { small := firstSmall, fresh := firstFresh, bridge := firstBridge }
                    secondSide := { small := secondSmall, fresh := secondFresh, bridge := secondBridge }
                    freshCommon := freshCommon }
              · exact isFalse (fun small => freshCommon small.freshCommon)
            · exact isFalse (fun small => secondBridge small.secondBridge)
          · exact isFalse (fun small => firstBridge small.firstBridge)
        · exact isFalse (fun small => secondFresh small.secondFresh)
      · exact isFalse (fun small => firstFresh small.firstFresh)
    · exact isFalse (fun small => secondSmall small.secondSmall)
  · exact isFalse (fun small => firstSmall small.firstSmall)

end

open Purelib.Approximation.Gaussian in
open Purelib.Data.Gaussian in
/-- Read the certified root name of the exact owner continued to the supplied nonzero target.

The retained displacement certificate controls the continuation of the same
source initial state; the target certificate reads that exact continued track. -/
@[expose] public def continuedRootName {source target : Gaussian}
    (targetNonzero : target ≠ 0)
    (owner : SquareRootContinuationChain.Owner source)
    (small : normSq (source - target) <
      owner.track.initial.clearance.bound) : Name.Basic.Named :=
  (CertifiedSquareRoot.root targetNonzero
    (SquareRootContinuation.continuedTrack targetNonzero
      owner.track.initial (by simpa only [Norm.Basic.normSq_eq_canonical] using small))).name

open Purelib.Approximation.Gaussian in
/-- Read the certified operational root name of the original nonzero source owner.

The original owner certificate supplies its retained value and name without
constructing a new track or selecting another finite isolation. -/
@[expose] public def ownerRootName {source : Gaussian} (sourceNonzero : source ≠ 0)
    (owner : SquareRootContinuationChain.Owner source) :
    Name.Basic.Named :=
  (owner.certificate sourceNonzero).value.name

open Purelib.Roots in
/-- Exact parameter reindexing preserves the original retained owner's root name.

The complete original owner is transported along the displayed parameter
equality. Its certificate reads the same track and original named state.
-/
public theorem ownerRootName_castOwnerParameter {source target : Gaussian}
    (equal : source = target) (owner : SquareRootContinuationChain.Owner source) :
    ownerRootName (SquareRoot.Owner.Transport.castOwnerParameter equal owner).parameterNonzero
      (SquareRoot.Owner.Transport.castOwnerParameter equal owner) = ownerRootName owner.parameterNonzero owner := by
  cases equal
  rfl

section
open Purelib.Data.Gaussian
/-- Continue an original owner and its assigned fresh owner through their retained common bridge tail.

Separate displacement witnesses pay the original, fresh and bridge clearances at the same nonzero target. -/
@[expose] public def rootEquivalent_continued_to_bridgeFresh
    {source target : Gaussian} {sourceNonzero : source ≠ 0}
    (targetNonzero : target ≠ 0)
    {owner : SquareRootContinuationChain.Owner source}
    (reset : SquareRootReconditioning.Bridge sourceNonzero owner)
    (ownerSmall : normSq (source - target) <
      owner.track.initial.clearance.bound)
    (freshSmall : normSq (source - target) <
      (SquareRootReconditioning.freshOwner sourceNonzero
        owner).track.initial.clearance.bound)
    (bridgeSmall : normSq (source - target) <
      (commonTailOfBridge reset).initial.clearance.bound) :
    NamedEquivalent
      (continuedRootName targetNonzero owner ownerSmall)
      (continuedRootName targetNonzero
        (SquareRootReconditioning.freshOwner sourceNonzero owner)
        freshSmall) := by
  exact rootEquivalent_continued_of_common_source targetNonzero owner.track
    (SquareRootReconditioning.freshOwner sourceNonzero owner).track
      (commonTailOfBridge reset)
      (commonTailOfBridge_initial_strict_owner reset)
      (commonTailOfBridge_initial_strict_fresh reset)
      (by simpa only [Norm.Basic.normSq_eq_canonical] using ownerSmall) (by
          simpa only [Norm.Basic.normSq_eq_canonical]
            using freshSmall) (by simpa only [Norm.Basic.normSq_eq_canonical] using bridgeSmall)

/-- Equal source owners yield equivalent continued root names under the retained one-step common-refinement bound.

The same original one-step refinement lies strictly in both identified source
owners, and all three clearance bounds pay the common-target continuation. -/
@[expose] public def rootEquivalent_continued_of_owner_eq
    {source target : Gaussian}
    (targetNonzero : target ≠ 0)
    (first second : SquareRootContinuationChain.Owner source)
    (equal : first = second)
    (firstSmall : normSq (source - target) <
      first.track.initial.clearance.bound)
    (secondSmall : normSq (source - target) <
      second.track.initial.clearance.bound)
    (commonSmall : normSq (source - target) <
      (first.refineAt 1).track.initial.clearance.bound) :
    NamedEquivalent
      (continuedRootName targetNonzero first firstSmall)
      (continuedRootName targetNonzero second secondSmall) := by
  have commonStrictFirst : (first.refineAt 1).track.initial.box.StrictInterior
      first.track.initial.box := by
    change (CoherentRoot.state first.track 1).box.StrictInterior
      first.track.initial.box
    exact Comparison.state_strict_initial_of_pos first.track (by decide)
  have commonStrictSecond : (first.refineAt 1).track.initial.box.StrictInterior
      second.track.initial.box := by
    rw [← equal]
    exact commonStrictFirst
  exact rootEquivalent_continued_of_common_source targetNonzero
    first.track second.track (first.refineAt 1).track commonStrictFirst
      commonStrictSecond (by simpa only [Norm.Basic.normSq_eq_canonical] using firstSmall) (by
          simpa only [Norm.Basic.normSq_eq_canonical]
            using secondSmall) (by
            simpa only [Norm.Basic.normSq_eq_canonical]
              using commonSmall)

end

open Purelib.Approximation.Gaussian in
/-- Continue the two equivalent original root owners using all seven retained clearance comparisons.

Their independently assigned fresh owners are exactly equal; the two original bridges and common fresh refinement
compose the target-name equivalence. -/
@[expose] public def rootEquivalent_continued_of_rootEquivalent
    {source target : Gaussian} (sourceNonzero : source ≠ 0)
    (targetNonzero : target ≠ 0)
    (first second : SquareRootContinuationChain.Owner source)
    (sourceEquivalent : NamedEquivalent
      (ownerRootName sourceNonzero first)
      (ownerRootName sourceNonzero second))
    (small : ContinuationCongruenceSmall sourceNonzero first second target) :
    NamedEquivalent
      (continuedRootName targetNonzero first small.firstSmall)
      (continuedRootName targetNonzero second small.secondSmall) := by
  have firstToFresh := rootEquivalent_continued_to_bridgeFresh targetNonzero
    (SquareRootReconditioning.bridge sourceNonzero first)
      small.firstSmall small.firstFresh small.firstBridge
  have freshEqual := freshOwner_eq_of_rootEquivalent sourceNonzero first second
    sourceEquivalent
  have freshToFresh := rootEquivalent_continued_of_owner_eq targetNonzero
    (SquareRootReconditioning.freshOwner sourceNonzero first)
    (SquareRootReconditioning.freshOwner sourceNonzero second)
      freshEqual small.firstFresh small.secondFresh small.freshCommon
  have secondToFresh := rootEquivalent_continued_to_bridgeFresh targetNonzero
    (SquareRootReconditioning.bridge sourceNonzero second)
      small.secondSmall small.secondFresh small.secondBridge
  exact Equivalence.NamedEquivalent.trans firstToFresh
    (Equivalence.NamedEquivalent.trans freshToFresh
      secondToFresh.symm)

open Purelib.Approximation.Gaussian in
open Purelib.Data.Gaussian in
/-- Compare two original root owners refining the same transported source box at the exact target parameter.

The source-to-target movement is strictly below the original contour clearance; both owner names are related through the
retained transported outer track. -/
@[expose] public def ownersEquivalent_in_transportedBox {source target : Gaussian}
    (sourceOwner : SquareRootContinuationChain.Owner source) (nonzero : target ≠ 0)
    (small : normSq (source - target) < sourceOwner.track.initial.clearance.bound)
    (first second : SquareRootContinuationChain.Owner target)
    (firstRefines : first.track.initial.box.Refines sourceOwner.track.initial.box)
    (secondRefines : second.track.initial.box.Refines sourceOwner.track.initial.box) :
    NamedEquivalent (SquareRootTrackEquivalence.ownerRootName nonzero first)
      (SquareRootTrackEquivalence.ownerRootName nonzero second) := by
  let outer := SquareRootTrackEquivalence.transportedTrack nonzero sourceOwner.track (by
      simpa only [Norm.Basic.normSq_eq_canonical]
        using small)
  have firstEquivalent := rootEquivalent_of_initial_refines nonzero outer first.track firstRefines
  have secondEquivalent := rootEquivalent_of_initial_refines nonzero outer second.track secondRefines
  exact Equivalence.NamedEquivalent.trans firstEquivalent.symm secondEquivalent

end Purelib.Roots.SquareRoot.Continuation.SquareRootTrackEquivalence
