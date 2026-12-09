module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.RootIsolation.Exact.Basic
import Purelib.RootIsolation.Exact.Ownership.Radius
import Purelib.RootIsolation.Exact.Ownership.Prepare
import Purelib.RootIsolation.FTA.Squarefree.Basic
import Purelib.RootIsolation.FTA.Squarefree.Prepare
import Purelib.RootIsolation.SquareRoot.Clearance.QuadraticAxisElimination
import Purelib.RootIsolation.Track.Accelerated
import Purelib.RootIsolation.Newton.Restart.Anchored.Seed
import Purelib.RootIsolation.Newton.Restart.Uniform.Anchored
import Purelib.RootIsolation.Residual.Global.Assignment
import Purelib.Geometry.Rational.Box.Separation.Certificate
import Purelib.Riemann.RootContinuation.CertifiedSquareRoot
import Purelib.Data.Rat.Fraction.Order.Arithmetic

import Purelib.Riemann.Topology.SquareRootContinuationChain
public import Purelib.Riemann.Paths.OwnerTraceReadings
import Purelib.Riemann.RootContinuation.SquareRootReconditioning

public section

/-!
# Cached complete two-owner frames at regular base points

A frame retains two distinct actual root occurrences and a total finite
classification procedure.  Its semantic interface does not require its
owners to equal one canonical isolation result.  The canonical constructor
shares the isolated endpoint owners and assignment radius, and each new
classification retains one assigned common track and one refinement.
-/

namespace Purelib.Riemann.RootContinuation.RootOwnerFrames

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open _root_.Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients renaming CoefficientPolynomial -> Dense

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Riemann.Topology.SquareRootContinuationChain (Owner)
open Purelib.Riemann.Paths.OwnerTraceReadings (ownerName)
open Purelib.Polynomial.Dense.Gaussian.Bounds

open Purelib.Approximation in
set_option genInjectivity false in
/-- A checked index and name equivalence to a retained finite name bank.

The original queried name is equivalent to the name at the retained bounded index. -/
structure NameSelection {count : Nat} (names : Fin count → Gaussian.Name.Basic.Named)
    (name : Gaussian.Name.Basic.Named) where
  /-- The selected original name-bank index. -/ index : Fin count
  /-- The queried name is equivalent to the retained name at that index. -/ equivalent :
    Gaussian.Equivalence.NamedEquivalent name (names index)

constructive_injectivity NameSelection

open Purelib.Data in
/-- A checked owner index with operational equivalence to that actual retained occurrence. -/
abbrev OwnerSelection {parameter : Gaussian.Basic.Canonical}
    (owners : Data.Vector (Owner parameter) 2) (owner : Owner parameter) :=
  NameSelection (fun index => ownerName (owners index)) (ownerName owner)

open Purelib.Approximation in
open Purelib.Data in
set_option genInjectivity false in
/-- A finite retained occurrence family with distinguishable names and total certified classification.

The name map relates each query to a retained occurrence, and equivalence between retained names forces equal indices.
-/
structure OccurrenceFrame (Occurrence : Type) (name : Occurrence → Gaussian.Name.Basic.Named)
    (count : Nat := 2) where
  /-- The actual retained occurrences in their original finite index order. -/ owners : Data.Vector Occurrence count
  /-- Equivalent retained occurrence names have the same original index. -/ distinguish : ∀ first second,
    Gaussian.Equivalence.NamedEquivalent (name (owners first)) (name (owners second)) → first = second
  /-- Classify each occurrence by a retained index and name-equivalence certificate. -/ select : ∀ owner : Occurrence,
    NameSelection (fun index => name (owners index)) (name owner)

constructive_injectivity OccurrenceFrame

namespace OccurrenceFrame

/-- Classifying a retained original occurrence recovers its same original finite frame index. -/
theorem select_self {Occurrence : Type} {name : Occurrence → Purelib.Approximation.Gaussian.Name.Basic.Named}
    {count : Nat} (frame : OccurrenceFrame Occurrence name count) (index : Fin count) :
    (frame.select (frame.owners index)).index = index :=
  (frame.distinguish index _ (frame.select (frame.owners index)).equivalent).symm

end OccurrenceFrame

open Purelib.Data in
/-- A complete distinguishable frame of two actual square-root owners at one parameter. -/
abbrev OwnerFrame (parameter : Gaussian.Basic.Canonical) := OccurrenceFrame (Owner parameter) ownerName

namespace OwnerFrame

variable {parameter : Purelib.Data.Gaussian.Basic.Canonical}

open Purelib.Data in
open Purelib.Polynomial in
open Purelib.RootIsolation in
/-- Retain the two original root tracks from one exact isolation output.

Both owners use that output's indexed tracks and retain the same parameter and ambient box. -/
@[expose] def ownersOfIsolation (nonzero : parameter ≠ 0)
    (output : Exact.Basic.Output (SquareRootReconditioning.rootPolynomial parameter)
      (RootRadius.Box.largeSquareBox (SquareRootReconditioning.rootPolynomial parameter)) 2) :
    Data.Vector (Owner parameter) 2 :=
  Vector.Basic.vectorOfFn fun index =>
    { parameterNonzero := nonzero
      ambient := RootRadius.Box.largeSquareBox (SquareRootReconditioning.rootPolynomial parameter)
      track := output.trackAt index }

open Purelib.Data in
open Purelib.RootIsolation in
/-- The owner selected at an index starts in the original indexed track's box. -/
theorem ownersOfIsolation_initialBox (nonzero : parameter ≠ 0)
    (output : Exact.Basic.Output (SquareRootReconditioning.rootPolynomial parameter)
      (RootRadius.Box.largeSquareBox (SquareRootReconditioning.rootPolynomial parameter)) 2)
    (index : Fin 2) :
    (ownersOfIsolation nonzero output index).track.initial.box = (output.trackAt index).initial.box := by
  let makeOwner : Fin 2 → Owner parameter := fun i =>
    { parameterNonzero := nonzero
      ambient := RootRadius.Box.largeSquareBox (SquareRootReconditioning.rootPolynomial parameter)
      track := output.trackAt i }
  change ((Vector.Basic.vectorOfFn makeOwner).get index).track.initial.box = _
  exact congrArg (fun owner : Owner parameter => owner.track.initial.box)
    (Vector.Basic.vectorOfFn_apply makeOwner index)

open Purelib.Data in
/-- The owners retained from the canonical isolation are its canonical indexed owners.

Each bounded index selects the original track of the same retained isolation output. -/
theorem canonicalOwners_eq (nonzero : parameter ≠ 0) (index : Fin 2) :
    ownersOfIsolation nonzero (SquareRootReconditioning.isolationInput nonzero).isolation index =
      SquareRootReconditioning.canonicalOwner nonzero index :=
  Vector.Basic.vectorOfFn_apply _ index

open Purelib.Polynomial in
open Purelib.RootIsolation in
/-- Isolate the square-root polynomial with its explicit quadratic eliminants.

The resulting box bank retains the single isolation and uses its same
quadratic certificate for every supported ownership query. -/
@[expose] def quadraticBoxes (nonzero : parameter ≠ 0) :
    FTA.Squarefree.BoxResult (SquareRootReconditioning.rootPolynomial parameter) := by
  let input := SquareRootReconditioning.isolationInput nonzero
  let elimination := SquareRoot.Clearance.QuadraticAxisElimination.quadraticAxisElimination parameter
  let output := Exact.LargeSquare.isolateLargeSquare input.degreeAtLeastTwo input.squarefree elimination
  exact
    { eliminationDegree := 4
      elimination := fun _ => elimination
      isolation := output
      ownership := fun track supported =>
        Exact.Ownership.Prepare.selectOutputOwner input.degreeAtLeastTwo input.squarefree
          elimination output track supported
      maximality := input.familyCardLe }

open Purelib.Polynomial in
open Purelib.RootIsolation in
/-- The quadratic isolation covers its original coefficient-computed square. -/
theorem quadraticBoxes_support (nonzero : parameter ≠ 0) :
    (quadraticBoxes nonzero).isolation.support =
      RootRadius.Box.largeSquareBox
        (SquareRootReconditioning.rootPolynomial parameter) := rfl

open Purelib.Data in
open Purelib.Geometry.Rational in
open Purelib.Data.Rat.Fraction.Order in
open Purelib.Riemann.RootContinuation in
open Purelib.Polynomial in
open Purelib.RootIsolation in
/-- Equivalent names among the isolated square-root owners have equal indices.

Different indices have separated initial boxes, whose positive gap contradicts
the operational comparison of their original shrinking approximations. -/
theorem ownersOfIsolation_distinguish (nonzero : parameter ≠ 0)
    (output : Exact.Basic.Output (SquareRootReconditioning.rootPolynomial parameter)
      (RootRadius.Box.largeSquareBox (SquareRootReconditioning.rootPolynomial parameter)) 2)
    (firstIndex secondIndex : Fin 2)
    (equivalent : NamedEquivalent (ownerName (ownersOfIsolation nonzero output firstIndex))
      (ownerName (ownersOfIsolation nonzero output secondIndex))) :
    firstIndex = secondIndex := by
  by_cases equal : firstIndex = secondIndex
  · exact equal
  · let first := ownersOfIsolation nonzero output firstIndex
    let second := ownersOfIsolation nonzero output secondIndex
    have separated : first.track.initial.box.Separated second.track.initial.box := by
      change (ownersOfIsolation nonzero output firstIndex).track.initial.box.Separated
        (ownersOfIsolation nonzero output secondIndex).track.initial.box
      rw [ownersOfIsolation_initialBox, ownersOfIsolation_initialBox]
      exact output.trackAt_pairwiseSeparated firstIndex secondIndex equal
    let separation := Box.separationCertificate separated
    let approximationEquivalent := SquareRootTrackEquivalence.approximationEquivalent_of_rootEquivalent
      nonzero first.track second.track equivalent
    let comparison := approximationEquivalent.compare 0 0 (separation.gap ^ 2)
      (Arithmetic.pow_pos_direct separation.positive 2)
    have firstInside : first.track.initial.box.Contains
        ((CertifiedSquareRoot.approximation first.track).sample comparison.leftIndex) := by
      rw [CertifiedSquareRoot.approximation_sample]
      exact (CoherentRoot.state_refines_of_le first.track (Nat.zero_le _)).contains
        (CoherentRoot.state first.track _).box.contains_anchor
    have secondInside : second.track.initial.box.Contains
        ((CertifiedSquareRoot.approximation second.track).sample comparison.rightIndex) := by
      rw [CertifiedSquareRoot.approximation_sample]
      exact (CoherentRoot.state_refines_of_le second.track (Nat.zero_le _)).contains
        (CoherentRoot.state second.track _).box.contains_anchor
    have lower := separation.lower firstInside secondInside
    have close := comparison.close (Nat.le_refl comparison.leftIndex) (Nat.le_refl comparison.rightIndex)
    exact ((not_lt_of_ge lower) close).elim

open Purelib.Data in
open Purelib.Polynomial in
open Purelib.RootIsolation in
/-- Build a complete owner frame from a full-square isolation bank.

Each queried original owner is localized and assigned using the bank's own
eliminant and ownership procedure. The resulting common track supplies the
operational equivalence to the selected stored owner. -/
@[expose] def ofBoxes (nonzero : parameter ≠ 0)
    (boxes : FTA.Squarefree.BoxResult (SquareRootReconditioning.rootPolynomial parameter))
    (support : boxes.isolation.support = RootRadius.Box.largeSquareBox
      (SquareRootReconditioning.rootPolynomial parameter)) : OwnerFrame parameter := by
  let input := SquareRootReconditioning.isolationInput nonzero
  let owners := ownersOfIsolation nonzero boxes.isolation
  refine ⟨owners, ownersOfIsolation_distinguish nonzero boxes.isolation, ?_⟩
  intro owner
  let assigned := Residual.Global.Assignment.assignInsideWithElimination input
    (boxes.elimination input.degreePositive) boxes support
    (SquareRootReconditioning.sample nonzero owner)
    (SquareRootReconditioning.sample_inside_largeSquare nonzero owner)
    (SquareRootReconditioning.requestedRadius_positive owner)
    (by simpa only [Data.Gaussian.Norm.Basic.normSq_eq_canonical] using
      SquareRootReconditioning.sample_residual_lt_insideTarget nonzero owner)
  have lengthTwo : boxes.isolation.tracks.length = 2 := by
    rw [boxes.isolation.tracks_length]
    exact Power.Gaussian.rootPolynomial_degree parameter SquareRootDegree.degreeTwo
  let index : Fin 2 := ⟨assigned.owner.owner.val, by
    simpa only [lengthTwo] using assigned.owner.owner.isLt⟩
  let radius := Exact.Ownership.Radius.assignmentRadius _ _ boxes.isolation
  have positive : 0 < radius := Exact.Ownership.Radius.assignmentRadius_pos _ _ _
  let refined := assigned.owner.refined
  have commonStrict : assigned.track.initial.box.StrictInterior owner.track.initial.box := by
    rw [assigned.trackInitial]
    exact SquareRootReconditioning.assigned_state_strict_owner nonzero owner assigned
  have freshStrict : refined.box.StrictInterior (owners index).track.initial.box := by
    have targetBox : (owners index).track.initial.box =
        (boxes.isolation.tracks.get assigned.owner.owner).initial.box := by
      change (ownersOfIsolation nonzero boxes.isolation index).track.initial.box = _
      refine (ownersOfIsolation_initialBox nonzero boxes.isolation index).trans ?_
      have sameIndex : boxes.isolation.trackIndex index = assigned.owner.owner := by
        apply Fin.ext
        rfl
      change (boxes.isolation.tracks.get (boxes.isolation.trackIndex index)).initial.box = _
      rw [sameIndex]
    rw [targetBox]
    rw [show refined = assigned.track.refine assigned.track.initial radius positive from
      assigned.owner.refined_eq]
    exact assigned.owner.strict
  exact ⟨index, SquareRootTrackEquivalence.rootEquivalent_of_common_bridge nonzero
    owner.track assigned.track (owners index).track commonStrict radius positive refined
      assigned.owner.refined_eq freshStrict⟩

/-- Construct a complete owner frame with the explicit quadratic elimination bank. -/
@[expose] def quadratic (nonzero : parameter ≠ 0) : OwnerFrame parameter :=
  ofBoxes nonzero (quadraticBoxes nonzero) (quadraticBoxes_support nonzero)

open Purelib.Data in
open Purelib.Polynomial in
open Purelib.RootIsolation in
/-- Classify using a checked dyadic refiner on the actual residual seed.

The source sample, anchored seed and isolated output are retained. Finite
proposal failure uses the original seed track at the same ownership request. -/
@[expose] def ofBoxesDyadic (nonzero : parameter ≠ 0)
    (boxes : FTA.Squarefree.BoxResult (SquareRootReconditioning.rootPolynomial parameter))
    (support : boxes.isolation.support = RootRadius.Box.largeSquareBox
      (SquareRootReconditioning.rootPolynomial parameter)) : OwnerFrame parameter := by
  let input := SquareRootReconditioning.isolationInput nonzero
  let owners := ownersOfIsolation nonzero boxes.isolation
  refine ⟨owners, ownersOfIsolation_distinguish nonzero boxes.isolation, ?_⟩
  intro owner
  let elimination := boxes.elimination input.degreePositive
  let sample := SquareRootReconditioning.sample nonzero owner
  let parent := Residual.Global.Assignment.largeSquareProtectedAmbient input.degreePositive
  have inside := SquareRootReconditioning.sample_inside_largeSquare nonzero owner
  have positive := SquareRootReconditioning.requestedRadius_positive owner
  have residual := SquareRootReconditioning.sample_residual_lt_insideTarget nonzero owner
  have localized := Newton.Restart.Uniform.Anchored.uniform_residual_strict_and_anchored
    input.squarefree parent sample inside positive (by
      change Data.Gaussian.Norm.Basic.normSq ((SquareRootReconditioning.rootPolynomial parameter).eval sample) <
        Residual.Global.Assignment.insideResidualTarget input (SquareRootReconditioning.requestedRadius owner)
      simpa only [Data.Gaussian.Norm.Basic.normSq_eq_canonical] using residual)
  let seed := Newton.Restart.Anchored.Seed.seedOfResidual input.squarefree elimination
    parent sample localized.1 positive localized.2
  let state := seed.state input.degreeAtLeastTwo
  let track := Track.Accelerated.fromDyadic elimination (seed.track input.degreeAtLeastTwo)
  have supported : track.initial.box.Refines boxes.isolation.support := by
    rw [support]
    exact state.refinesAmbient
  let selected := boxes.ownership track supported
  have lengthTwo : boxes.isolation.tracks.length = 2 := by
    rw [boxes.isolation.tracks_length]
    exact Power.Gaussian.rootPolynomial_degree parameter SquareRootDegree.degreeTwo
  let index : Fin 2 := ⟨selected.owner.val, by simpa only [lengthTwo] using selected.owner.isLt⟩
  have commonStrict : track.initial.box.StrictInterior owner.track.initial.box := by
    change (Residual.Global.Assignment.assignInsideWithElimination input elimination boxes support sample
      inside positive (by
        simpa only [Data.Gaussian.Norm.Basic.normSq_eq_canonical] using residual)).state.box.StrictInterior _
    exact SquareRootReconditioning.assigned_state_strict_owner nonzero owner _
  have freshStrict : selected.refined.box.StrictInterior (owners index).track.initial.box := by
    have targetBox : (owners index).track.initial.box =
        (boxes.isolation.tracks.get selected.owner).initial.box := by
      change (ownersOfIsolation nonzero boxes.isolation index).track.initial.box = _
      refine (ownersOfIsolation_initialBox nonzero boxes.isolation index).trans ?_
      have sameIndex : boxes.isolation.trackIndex index = selected.owner := by
        apply Fin.ext
        rfl
      change (boxes.isolation.tracks.get (boxes.isolation.trackIndex index)).initial.box = _
      rw [sameIndex]
    rw [targetBox, selected.refined_eq]
    exact selected.strict
  exact ⟨index, SquareRootTrackEquivalence.rootEquivalent_of_common_bridge nonzero
    owner.track track (owners index).track commonStrict _ _ selected.refined selected.refined_eq freshStrict⟩

open Purelib.RootIsolation in
/-- Retain an owner's initial state while trying checked dyadic refinements.

The original track supplies the total fallback on the same polynomial,
ambient box and positive request whenever a finite proposal is inconclusive. -/
@[expose] def dyadicOwner (owner : Owner parameter) : Owner parameter where
  parameterNonzero := owner.parameterNonzero
  ambient := owner.ambient
  track := Track.Accelerated.fromDyadic
    (SquareRoot.Clearance.QuadraticAxisElimination.quadraticAxisElimination parameter) owner.track

open Purelib.RootIsolation in
/-- The dyadic view names the original owner's root.

One strict refinement of the dyadic track is a common nested track for both
original initial boxes. The comparison retains the two distinct root names. -/
@[expose] def dyadicOwner_equivalent (owner : Owner parameter) :
    NamedEquivalent (ownerName owner) (ownerName (dyadicOwner owner)) := by
  let fast := (dyadicOwner owner).track
  let common := SquareRootTrackEquivalence.restart fast
    (fast.refine fast.initial 1 (by decide))
  have fastStrict : common.initial.box.StrictInterior fast.initial.box := fast.strict _ _ _
  have oldStrict : common.initial.box.StrictInterior owner.track.initial.box := fastStrict
  exact NamedEquivalent.trans
    (SquareRootTrackEquivalence.rootEquivalent_of_initial_strict owner.parameterNonzero
      owner.track common oldStrict)
    (NamedEquivalent.symm (SquareRootTrackEquivalence.rootEquivalent_of_initial_strict
      owner.parameterNonzero fast common fastStrict))

/-- Classify original owners through their checked dyadic views.

The stored frame entries remain unchanged. Each query retains its original
owner and receives the composed operational name comparison to its selected entry. -/
@[expose] def withDyadicQueries (frame : OwnerFrame parameter) : OwnerFrame parameter where
  owners := frame.owners
  distinguish := frame.distinguish
  select owner :=
    let result := frame.select (dyadicOwner owner)
    ⟨result.index, NamedEquivalent.trans (dyadicOwner_equivalent owner) result.equivalent⟩

open Purelib.Data in
open Purelib.Polynomial in
open Purelib.RootIsolation in
/-- Classify an owner against cached canonical endpoints and their retained assignment radius.

One assignment and one refinement supply a common-track bridge to the selected original occurrence. -/
@[expose] def selectFromCache (nonzero : parameter ≠ 0)
    (owners : Data.Vector (Owner parameter) 2)
    (canonical : ∀ index, owners index = SquareRootReconditioning.canonicalOwner nonzero index)
    (radius : Rat.Fraction.Rational) (positive : 0 < radius)
    (radius_eq : radius = Exact.Ownership.Radius.assignmentRadius (SquareRootReconditioning.rootPolynomial parameter)
      (RootRadius.Box.largeSquareBox (SquareRootReconditioning.rootPolynomial parameter))
      (SquareRootReconditioning.isolationInput nonzero).isolation)
    (owner : Owner parameter) : OwnerSelection owners owner := by
  let assigned := SquareRootReconditioning.assignment nonzero owner
  let index : Fin 2 := assigned.owner.owner
  let refined := assigned.track.refine assigned.track.initial radius positive
  have commonStrict : assigned.track.initial.box.StrictInterior owner.track.initial.box := by
    rw [assigned.trackInitial]
    exact SquareRootReconditioning.assignment_state_strict_owner nonzero owner
  have freshStrict : refined.box.StrictInterior (owners index).track.initial.box := by
    rw [canonical index]
    change (assigned.track.refine assigned.track.initial radius positive).box.StrictInterior _
    subst radius
    exact assigned.owner.strict
  exact ⟨index, SquareRootTrackEquivalence.rootEquivalent_of_common_bridge nonzero
    owner.track assigned.track (owners index).track commonStrict radius positive refined rfl freshStrict⟩

open Purelib.Polynomial in
open Purelib.RootIsolation in
/-- Isolate and retain two square-root owners and their assignment radius once.

Classification reuses those endpoints and bridges through the finite assignment's actual common track to certify
operational equivalence. -/
@[expose] def build (nonzero : parameter ≠ 0) : OwnerFrame parameter := by
  let output := (SquareRootReconditioning.isolationInput nonzero).isolation
  let owners := ownersOfIsolation nonzero output
  let radius := Exact.Ownership.Radius.assignmentRadius (SquareRootReconditioning.rootPolynomial parameter)
    (RootRadius.Box.largeSquareBox (SquareRootReconditioning.rootPolynomial parameter))
    output
  have positive : 0 < radius := Exact.Ownership.Radius.assignmentRadius_pos _ _ _
  refine ⟨owners, ?_, ?_⟩
  · intro first second equivalent
    rw [canonicalOwners_eq nonzero first, canonicalOwners_eq nonzero second] at equivalent
    exact SquareRootTrackEquivalence.canonicalOwner_index_eq_of_rootEquivalent nonzero first second equivalent
  · exact selectFromCache nonzero owners (canonicalOwners_eq nonzero) radius positive rfl

/-- Classifying a retained owner returns its original frame index. -/
theorem select_self (frame : OwnerFrame parameter) (index : Fin 2) :
    (frame.select (frame.owners index)).index = index :=
  OccurrenceFrame.select_self frame index

end OwnerFrame

end Purelib.Riemann.RootContinuation.RootOwnerFrames
