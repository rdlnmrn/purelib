module

public import Purelib.Riemann.RootContinuation.CoherentRoot.Reambient
import Purelib.Geometry.Rational.Box.Refinement
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Cross-ambient assignment of an isolated root family

Each source owner is checked against the actual target partition. A failed
band fit or support test remains an explicit outcome. Successful assignments
retain the source cache and are injective on a separated source family.
-/

public section

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Reambient

open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Equivalence

set_option genInjectivity false in
/-- The actual outcome of fitting and assigning one source root.

A successful result retains the original preparation, the fitted state and
root cache, and the computed target assignment. Failure preserves the exact
band and the failed finite fit or support test.
-/
inductive FamilyAttempt {polynomial : GaussianPolynomial} {ambient target : Box}
    (input : FTA.Squarefree.Input polynomial) {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) {count : Nat} (output : Exact.Basic.Output polynomial target count)
    (cache : Family output.tracks) {epsilon : Rat.Fraction.Rational} (positive : 0 < epsilon) where
  /-- The original band did not fit the target ambient. -/
  | notFitted (prepared : Newton.Band.Reambient.Preparation input.degreeAtLeastTwo input.squarefree
        input.elimination track.initial.raw epsilon positive target)
      (failure : ¬ prepared.original.box.Refines target)
  /-- The fitted band did not fit the actual target partition support. -/
  | unsupported (prepared : Newton.Band.Reambient.Preparation input.degreeAtLeastTwo input.squarefree
        input.elimination track.initial.raw epsilon positive target)
      (fitted : State.WindingOne.Basic.WindingOneState polynomial target)
      (same : fitted.box = prepared.original.box) (failure : ¬ fitted.box.Refines output.support)
  /-- The computed assignment uses the same fitted root cache as the comparison. -/
  | assigned (prepared : Newton.Band.Reambient.Preparation input.degreeAtLeastTwo input.squarefree
        input.elimination track.initial.raw epsilon positive target)
      (fitted : State.WindingOne.Basic.WindingOneState polynomial target)
      (same : fitted.box = prepared.original.box)
      (fittedRoot : CertifiedName (fittedTrack input fitted))
      (assignment : Assignment input root fitted fittedRoot output cache)

constructive_injectivity FamilyAttempt

/-- Check one actual source root against the original target output and cache. -/
@[expose] def attemptFamilyOwner {polynomial : GaussianPolynomial} {ambient target : Box}
    (input : FTA.Squarefree.Input polynomial) {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) {count : Nat} (output : Exact.Basic.Output polynomial target count)
    (cache : Family output.tracks) {epsilon : Rat.Fraction.Rational} (positive : 0 < epsilon) :
    FamilyAttempt input root output cache positive :=
  let prepared := Newton.Band.Reambient.prepare input.degreeAtLeastTwo input.squarefree input.elimination
    track.initial.raw positive target
  match prepared.outcome with
  | .notFitted failure => .notFitted prepared failure
  | .fitted fitted same =>
    letI := Box.refinesDecidable fitted.box output.support
    if supported : fitted.box.Refines output.support then
      let targetRoot := fittedRoot input fitted
      .assigned prepared fitted same targetRoot
        (assign input input.elimination root prepared fitted targetRoot same output cache supported)
    else .unsupported prepared fitted same supported

/-- Every source-track index receives its own actual finite assignment attempt. -/
@[expose] def attemptFamily {polynomial : GaussianPolynomial} {ambient target : Box}
    (input : FTA.Squarefree.Input polynomial) {sourceCount targetCount : Nat}
    (source : Exact.Basic.Output polynomial ambient sourceCount) (sourceCache : Family source.tracks)
    (output : Exact.Basic.Output polynomial target targetCount) (cache : Family output.tracks)
    {epsilon : Rat.Fraction.Rational} (positive : 0 < epsilon) :
    (index : Fin source.tracks.length) → FamilyAttempt input (sourceCache.get index) output cache positive :=
  fun index => attemptFamilyOwner input (sourceCache.get index) output cache positive

set_option genInjectivity false in
/-- Computed assignment outcomes along the exact original root-cache spine.

Each head is computed for the retained head root, while the tail retains the
original tail cache. Reading an entry does not rerun its assignment attempt.
-/
inductive AttemptCache {polynomial : GaussianPolynomial} {ambient target : Box}
    (input : FTA.Squarefree.Input polynomial) {count : Nat} (output : Exact.Basic.Output polynomial target count)
    (cache : Family output.tracks) {epsilon : Rat.Fraction.Rational} (positive : 0 < epsilon) :
    {tracks : List (WindingOneTrack polynomial ambient)} → Family tracks → Type 1 where
  /-- The empty source cache has no assignment outcomes. -/
  | nil : AttemptCache input output cache positive Family.nil
  /-- The original head outcome and the computed outcomes of the original tail. -/
  | cons {head : WindingOneTrack polynomial ambient} {tail : List (WindingOneTrack polynomial ambient)}
      {root : CertifiedName head} {roots : Family tail}
      (first : FamilyAttempt input root output cache positive) (rest : AttemptCache input output cache positive roots) :
      AttemptCache input output cache positive (Family.cons root roots)

constructive_injectivity AttemptCache

namespace AttemptCache

/-- Compute and retain one assignment attempt for every original cached root. -/
@[expose] def prepare {polynomial : GaussianPolynomial} {ambient target : Box}
    (input : FTA.Squarefree.Input polynomial) {count : Nat} (output : Exact.Basic.Output polynomial target count)
    (cache : Family output.tracks) {epsilon : Rat.Fraction.Rational} (positive : 0 < epsilon) :
    {tracks : List (WindingOneTrack polynomial ambient)} → (roots : Family tracks) →
      AttemptCache input output cache positive roots
  | _, .nil => .nil
  | _, .cons root roots => .cons (attemptFamilyOwner input root output cache positive)
      (prepare input output cache positive roots)

/-- Read an actual retained attempt at its original bounded source index. -/
@[expose] def get {polynomial : GaussianPolynomial} {ambient target : Box}
    {input : FTA.Squarefree.Input polynomial} {count : Nat} {output : Exact.Basic.Output polynomial target count}
    {cache : Family output.tracks} {epsilon : Rat.Fraction.Rational} {positive : 0 < epsilon} :
    {tracks : List (WindingOneTrack polynomial ambient)} → {roots : Family tracks} →
      AttemptCache input output cache positive roots → (index : Fin tracks.length) →
        FamilyAttempt input (roots.get index) output cache positive
  | [], _, .nil, index => Fin.elim0 index
  | _ :: _, _, .cons first _, ⟨0, _⟩ => first
  | _ :: _, _, .cons _ rest, ⟨index + 1, bound⟩ =>
      rest.get ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Reading a prepared cache returns the original attempt at the same source index. -/
theorem get_prepare {polynomial : GaussianPolynomial} {ambient target : Box}
    (input : FTA.Squarefree.Input polynomial) {count : Nat} (output : Exact.Basic.Output polynomial target count)
    (cache : Family output.tracks) {epsilon : Rat.Fraction.Rational} (positive : 0 < epsilon) :
    {tracks : List (WindingOneTrack polynomial ambient)} → (roots : Family tracks) →
      (index : Fin tracks.length) → (prepare input output cache positive roots).get index =
        attemptFamilyOwner input (roots.get index) output cache positive
  | [], .nil, index => Fin.elim0 index
  | _ :: _, .cons _ _, ⟨0, _⟩ => rfl
  | _ :: _, .cons _ roots, ⟨index + 1, bound⟩ =>
      get_prepare input output cache positive roots ⟨index, Nat.lt_of_succ_lt_succ bound⟩

end AttemptCache

set_option genInjectivity false in
/-- A target assignment constructed from a retained strict source refinement.

The intermediate root keeps the original refiner and the fitted root keeps
the same selected Newton band. The comparison links the original source cache
to the actual target partition owner.
-/
structure RefinedAssignment {polynomial : GaussianPolynomial} {ambient target : Box}
    (input : FTA.Squarefree.Input polynomial) {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (current : State.WindingOne.Basic.WindingOneState polynomial ambient)
    {count : Nat} (output : Exact.Basic.Output polynomial target count) (cache : Family output.tracks)
    {epsilon : Rat.Fraction.Rational} (positive : 0 < epsilon) where
  /-- The retained source refinement, restarted with the original refiner, has this cached root. -/
  restarted : CertifiedName (track.atState current)
  /-- The selected Newton geometry and actual fit attempt at the retained source refinement. -/
  prepared : Newton.Band.Reambient.Preparation input.degreeAtLeastTwo input.squarefree input.elimination
    current.raw epsilon positive target
  /-- The fitted winding-one state on the target ambient. -/
  fitted : State.WindingOne.Basic.WindingOneState polynomial target
  /-- The fitted state uses the exact retained Newton band. -/
  same : fitted.box = prepared.original.box
  /-- The actual fitted-root cache shared by comparison and target assignment. -/
  fittedRoot : CertifiedName (fittedTrack input fitted)
  /-- The computed assignment to the target partition. -/
  assignment : Assignment input restarted fitted fittedRoot output cache
  /-- The original source cache agrees with the actual selected target owner. -/
  equivalent : NamedEquivalent root.value.name (cache.get assignment.selected.selection.owner).value.name

constructive_injectivity RefinedAssignment

/-- Assign an original cached root after a retained strict refinement fits the target support.

The support inclusion proves both required fit tests for the same computed
band. The source-to-restart comparison is derived from strict nesting, and no
target owner or comparison is supplied by the caller.
-/
@[expose] def assignRefined {polynomial : GaussianPolynomial} {ambient target : Box}
    (input : FTA.Squarefree.Input polynomial) {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (current : State.WindingOne.Basic.WindingOneState polynomial ambient)
    (nested : current.box.StrictInterior track.initial.box)
    {count : Nat} (output : Exact.Basic.Output polynomial target count) (cache : Family output.tracks)
    (supported : current.box.Refines output.support) {epsilon : Rat.Fraction.Rational} (positive : 0 < epsilon) :
    RefinedAssignment input root current output cache positive := by
  let restarted := certifiedName (track.atState current) input.degreePositive
  let prepared := Newton.Band.Reambient.prepare input.degreeAtLeastTwo input.squarefree input.elimination
    current.raw positive target
  have supportBand : prepared.original.box.Refines output.support :=
    (Box.Refinement.StrictInterior.refines prepared.original.strictCurrent).trans supported
  have fits : prepared.original.box.Refines target := supportBand.trans output.support_refinesAmbient
  cases outcome : prepared.outcome with
  | notFitted failure => exact False.elim (failure fits)
  | fitted fitted same =>
    have fittedSupport : fitted.box.Refines output.support := by rw [same]; exact supportBand
    let fittedRoot := Reambient.fittedRoot input fitted
    let assigned := assign input input.elimination restarted prepared fitted fittedRoot same output cache fittedSupport
    exact ⟨restarted, prepared, fitted, same, fittedRoot, assigned,
      (root.equivalent_nested input restarted nested).trans assigned.original_equivalent⟩

/-- An original source already compared to a target cache selects that same target index. -/
theorem RefinedAssignment.selected_eq_of_cached {polynomial : GaussianPolynomial} {ambient target : Box}
    {input : FTA.Squarefree.Input polynomial} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {current : State.WindingOne.Basic.WindingOneState polynomial ambient}
    {count : Nat} {output : Exact.Basic.Output polynomial target count} {cache : Family output.tracks}
    {epsilon : Rat.Fraction.Rational} {positive : 0 < epsilon}
    (assigned : RefinedAssignment input root current output cache positive) (index : Fin output.tracks.length)
    (source : NamedEquivalent (cache.get index).value.name root.value.name) :
    assigned.assignment.selected.selection.owner = index := by
  by_cases same : index = assigned.assignment.selected.selection.owner
  · exact same.symm
  · have separation := Box.separationCertificate (output.tracks_get_separated index _ same)
    exact False.elim ((cache.get index).not_equivalent_of_separation
      (cache.get assigned.assignment.selected.selection.owner) separation (source.trans assigned.equivalent))

/-- Assign an original cached root whose actual stage is strictly inside the target support.

One further original-track refinement works also at stage zero. Its strict
nesting connects the original root to the restarted track, and its support
containment discharges the cross-ambient fit without a new root assumption.
-/
@[expose] def assignInside {polynomial : GaussianPolynomial} {ambient target : Box}
    (input : FTA.Squarefree.Input polynomial) {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) {count : Nat} (output : Exact.Basic.Output polynomial target count)
    (cache : Family output.tracks) (stage : Nat) (inside : (root.stateAt stage).box.StrictInterior output.support)
    {epsilon : Rat.Fraction.Rational} (positive : 0 < epsilon) :
    RefinedAssignment input root (track.refine (root.stateAt stage) epsilon positive) output cache positive := by
  have stageNested : (root.stateAt stage).box.Refines track.initial.box := by
    rw [root.stateAt_eq]
    exact state_refines_of_le track (Nat.zero_le stage)
  have nested := Box.Refinement.StrictInterior.Boxes.trans_refines
    (track.strict (root.stateAt stage) epsilon positive) stageNested
  have support := Box.Refinement.StrictInterior.refines
    (Box.Refinement.StrictInterior.of_refines inside (track.nested (root.stateAt stage) epsilon positive))
  exact assignRefined input root _ nested output cache support positive

/-- A forward assignment followed by an actual reverse assignment recovers the original source owner. -/
theorem forward_reverse_owner {polynomial : GaussianPolynomial} {ambient target : Box}
    {input : FTA.Squarefree.Input polynomial} {sourceCount targetCount : Nat}
    {source : Exact.Basic.Output polynomial ambient sourceCount} {sourceCache : Family source.tracks}
    {output : Exact.Basic.Output polynomial target targetCount} {cache : Family output.tracks}
    (index : Fin source.tracks.length) {fitted : State.WindingOne.Basic.WindingOneState polynomial target}
    {fittedRoot : CertifiedName (fittedTrack input fitted)}
    (forward : Assignment input (sourceCache.get index) fitted fittedRoot output cache)
    {current : State.WindingOne.Basic.WindingOneState polynomial target}
    {epsilon : Rat.Fraction.Rational} {positive : 0 < epsilon}
    (reverse : RefinedAssignment input (cache.get forward.selected.selection.owner) current
      source sourceCache positive) : reverse.assignment.selected.selection.owner = index :=
  reverse.selected_eq_of_cached index forward.original_equivalent

/-- A reverse assignment followed by an actual forward assignment recovers the original target owner. -/
theorem reverse_forward_owner {polynomial : GaussianPolynomial} {ambient target : Box}
    {input : FTA.Squarefree.Input polynomial} {sourceCount targetCount : Nat}
    {source : Exact.Basic.Output polynomial ambient sourceCount} {sourceCache : Family source.tracks}
    {output : Exact.Basic.Output polynomial target targetCount} {cache : Family output.tracks}
    (index : Fin output.tracks.length) {current : State.WindingOne.Basic.WindingOneState polynomial target}
    {epsilon : Rat.Fraction.Rational} {positive : 0 < epsilon}
    (reverse : RefinedAssignment input (cache.get index) current source sourceCache positive)
    {fitted : State.WindingOne.Basic.WindingOneState polynomial target}
    {fittedRoot : CertifiedName (fittedTrack input fitted)}
    (forward : Assignment input (sourceCache.get reverse.assignment.selected.selection.owner)
      fitted fittedRoot output cache) : forward.selected.selection.owner = index :=
  forward.selected_eq_of_cached index reverse.equivalent

/-- Successful source assignments with the same target owner come from the same source index.

The proof uses the source output's original separation and the two actual
cached-channel comparisons. It does not assume a target-owner correspondence.
-/
theorem assigned_owner_injective {polynomial : GaussianPolynomial} {ambient target : Box}
    {input : FTA.Squarefree.Input polynomial} {sourceCount targetCount : Nat}
    {source : Exact.Basic.Output polynomial ambient sourceCount} {sourceCache : Family source.tracks}
    {output : Exact.Basic.Output polynomial target targetCount} {cache : Family output.tracks}
    {left right : Fin source.tracks.length}
    {leftFitted rightFitted : State.WindingOne.Basic.WindingOneState polynomial target}
    {leftRoot : CertifiedName (fittedTrack input leftFitted)}
    {rightRoot : CertifiedName (fittedTrack input rightFitted)}
    (leftAssignment : Assignment input (sourceCache.get left) leftFitted leftRoot output cache)
    (rightAssignment : Assignment input (sourceCache.get right) rightFitted rightRoot output cache)
    (same : leftAssignment.selected.selection.owner = rightAssignment.selected.selection.owner) : left = right := by
  by_cases equal : left = right
  · exact equal
  · have separation := Box.separationCertificate (source.tracks_get_separated left right equal)
    have comparison := leftAssignment.original_equivalent
    rw [same] at comparison
    exact False.elim ((sourceCache.get left).not_equivalent_of_separation (sourceCache.get right)
      separation (comparison.trans rightAssignment.original_equivalent.symm))

end Purelib.Riemann.RootContinuation.CoherentRoot.Reambient
