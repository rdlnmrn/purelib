module

public import Purelib.RootIsolation.Exact.Ownership.Prepare
public import Purelib.RootIsolation.FTA.Squarefree.Prepare
public import Purelib.RootIsolation.Newton.Band.Reambient
public import Purelib.Data.Vector.Dependent
import Purelib.RootIsolation.State.WindingOne.Comparison
public import Purelib.RootIsolation.Track.Newton.Build
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Rat.Fraction.Order.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity

/-! Exact partition ownership across different winding-one ambients. -/

public section

namespace Purelib.RootIsolation.Exact.Ownership.Reambient

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational
open Box.Refinement.StrictInterior (refines of_refines)
open Purelib.RootIsolation
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.State.WindingOne.Basic (WindingOneState)

variable {p : CoefficientPolynomial} {ambient target : Box} {count : Nat}
variable (input : FTA.Squarefree.Input p) (output : Exact.Basic.Output p target count)

set_option genInjectivity false in
/-- The original target occurrence and an actual winding-one state inside both owners. -/
structure Assignment (source : Box) where
  /-- The selected occurrence in the retained target partition. -/
  owner : Fin output.tracks.length
  /-- The same state in both original owners, with the target ambient line clearances. -/
  state : WindingOneState p target
  /-- The actual state lies strictly inside the original source. -/
  sourceStrict : state.box.StrictInterior source
  /-- The actual state lies strictly inside the selected original target. -/
  targetStrict : state.box.StrictInterior (output.tracks.get owner).initial.box

constructive_injectivity Assignment

/-- Select the original owner of a fitted band, retaining the actual ownership refinement. -/
@[expose] def assignFitted {source : Box} (band : WindingOneState p target)
    (nested : band.box.StrictInterior source) (supported : band.box.Refines output.support) :
    Assignment output source :=
  let track := Track.Newton.Build.ofInitial input.degreeAtLeastTwo input.squarefree input.elimination band
  let selected := Exact.Ownership.Prepare.selectOutputOwner input.degreeAtLeastTwo input.squarefree input.elimination
    output track supported
  ⟨selected.owner, selected.refined,
    of_refines nested (refines selected.refined_strict_source),
    selected.refined_strict⟩

set_option genInjectivity false in
/-- A bounded fit and assignment attempt on the original source state. -/
inductive Attempt (source : WindingOneState p ambient) {epsilon : Rational} (positive : 0 < epsilon) where
  /-- The selected Newton band failed the target ambient check. -/
  | notFitted
      (band : Newton.Band.Reambient.Preparation input.degreeAtLeastTwo input.squarefree input.elimination
        source.raw epsilon positive target)
      (failure : ¬ band.original.box.Refines target)
  /-- The fitted band failed the actual partition support check. -/
  | unsupported
      (band : Newton.Band.Reambient.Preparation input.degreeAtLeastTwo input.squarefree input.elimination
        source.raw epsilon positive target)
      (fitted : WindingOneState p target) (same : fitted.box = band.original.box)
      (failure : ¬ fitted.box.Refines output.support)
  /-- The fitted band and the actual assignment of the same numerical state. -/
  | assigned
      (band : Newton.Band.Reambient.Preparation input.degreeAtLeastTwo input.squarefree input.elimination
        source.raw epsilon positive target)
      (fitted : WindingOneState p target) (same : fitted.box = band.original.box)
      (supported : fitted.box.Refines output.support)
      (assignment : Assignment output source.box)
      (assignment_eq : assignment = assignFitted input output fitted
        (same.symm ▸ band.original.strictCurrent) supported)

constructive_injectivity Attempt

/-- Compute one fit and select the original target occurrence when the band is supported. -/
@[expose] def attempt (source : WindingOneState p ambient) {epsilon : Rational} (positive : 0 < epsilon) :
    Attempt input output source positive := by
  let band := Newton.Band.Reambient.prepare input.degreeAtLeastTwo input.squarefree input.elimination
    source.raw positive target
  match band.outcome with
  | .notFitted failure => exact .notFitted band failure
  | .fitted fitted same =>
    letI := Box.refinesDecidable fitted.box output.support
    if supported : fitted.box.Refines output.support then
      exact .assigned band fitted same supported
        (assignFitted input output fitted (same.symm ▸ band.original.strictCurrent) supported) rfl
    else exact .unsupported band fitted same supported

/-- Fit a source state already contained in a target ambient box, retaining its strict interior witness. -/
@[expose] def fitInside (state : WindingOneState p ambient) {box : Box} (fits : state.box.Refines box)
    {epsilon : Rational} (positive : 0 < epsilon) :
    {result : WindingOneState p box // result.box.StrictInterior state.box} := by
  let band := Newton.Band.Reambient.prepare input.degreeAtLeastTwo input.squarefree input.elimination
    state.raw positive box
  have inside := band.fits_of_current_refines fits
  match band.outcome with
  | .notFitted failure => exact (failure inside).elim
  | .fitted fitted same => exact ⟨fitted, same.symm ▸ band.original.strictCurrent⟩

/-- Assign a source state already contained in the original target support. -/
@[expose] def assignInside (source : WindingOneState p ambient) (supported : source.box.Refines output.support)
    {epsilon : Rational} (positive : 0 < epsilon) : Assignment output source.box :=
  let fitted := fitInside input source (supported.trans output.support_refinesAmbient) positive
  assignFitted input output fitted.val fitted.property ((refines fitted.property).trans supported)

include input in
/-- Two states strictly inside a common original winding-one owner cannot be separated.

The states may have independent ambient line clearances. Each is restricted by
a finite Newton band fitting the common ambient before applying the winding bound.
-/
theorem not_separated {leftAmbient rightAmbient : Box}
    (common : WindingOneState p ambient) (left : WindingOneState p leftAmbient)
    (right : WindingOneState p rightAmbient) (leftInside : left.box.StrictInterior common.box)
    (rightInside : right.box.StrictInterior common.box) : ¬ left.box.Separated right.box := by
  intro apart
  let first := fitInside input left ((refines leftInside).trans common.refinesAmbient)
    (zero_lt_one : (0 : Rational) < 1)
  let last := fitInside input right ((refines rightInside).trans common.refinesAmbient)
    (zero_lt_one : (0 : Rational) < 1)
  exact State.WindingOne.Comparison.not_separated_inside_winding_one input.degreeAtLeastTwo
    input.squarefree input.elimination common first.val last.val
    (of_refines leftInside (refines first.property))
    (of_refines rightInside (refines last.property))
    (apart.of_refines (refines first.property) (refines last.property))

include input in
/-- Two shared-state assignments out of one winding-one owner select the same target occurrence. -/
theorem Assignment.owner_eq {source : WindingOneState p ambient}
    (first last : Assignment output source.box) : first.owner = last.owner := by
  by_cases same : first.owner = last.owner
  · exact same
  · exact (not_separated input source first.state last.state first.sourceStrict last.sourceStrict
      ((output.tracks_get_separated first.owner last.owner same).of_refines
        (refines first.targetStrict)
        (refines last.targetStrict))).elim

section Family

variable {sourceCount targetCount : Nat}
variable {input : FTA.Squarefree.Input p} {source : Exact.Basic.Output p ambient sourceCount}
variable {output : Exact.Basic.Output p target targetCount} {epsilon : Rational} {positive : 0 < epsilon}

/-- Read the shared-state assignment from a successful original fit. -/
@[expose] def Attempt.assignment? {state : WindingOneState p ambient} :
    Attempt input output state positive → Option (Assignment output state.box)
  | .notFitted _ _ => none
  | .unsupported _ _ _ _ => none
  | .assigned _ _ _ _ selection _ => some selection

/-- Read the selected original target index. -/
@[expose] def Attempt.owner? {state : WindingOneState p ambient}
    (attempt : Attempt input output state positive) : Option (Fin output.tracks.length) :=
  attempt.assignment?.map Assignment.owner

/-- A successful index readback recovers its actual shared-state assignment. -/
def Attempt.assignmentOfOwner {state : WindingOneState p ambient} (attempt : Attempt input output state positive)
    {index : Fin output.tracks.length} (found : attempt.owner? = some index) :
    {assigned : Assignment output state.box // assigned.owner = index} := by
  cases attempt with
  | notFitted _ _ => cases found
  | unsupported _ _ _ _ => cases found
  | assigned _ _ _ _ assignment _ => exact ⟨assignment, Option.some.inj found⟩

/-- The finite row of original local-to-target fit and assignment attempts. -/
abbrev AttemptCache (input : FTA.Squarefree.Input p) (source : Exact.Basic.Output p ambient sourceCount)
    (output : Exact.Basic.Output p target targetCount) {epsilon : Rational} (positive : 0 < epsilon) :=
  DependentVector fun index : Fin source.tracks.length =>
    Attempt input output (source.tracks.get index).initial positive

/-- Compute each exact assignment once at its original source occurrence. -/
@[expose] def AttemptCache.prepare (input : FTA.Squarefree.Input p)
    (source : Exact.Basic.Output p ambient sourceCount) (output : Exact.Basic.Output p target targetCount)
    {epsilon : Rational} (positive : 0 < epsilon) : AttemptCache input source output positive :=
  DependentVector.ofFn fun index => attempt input output (source.tracks.get index).initial positive

set_option genInjectivity false in
/-- A finite table of successful owner readbacks or an original unresolved occurrence. -/
inductive OwnerMapAttempt {size : Nat} (selected : Fin size → Option (Fin output.tracks.length)) where
  /-- Every original source occurrence has a computed owner. -/
  | complete (owner : Fin size → Fin output.tracks.length)
      (readback : ∀ index, selected index = some (owner index))
  /-- An original occurrence with no certified owner. -/
  | unresolved (index : Fin size) (failure : selected index = none)

constructive_injectivity OwnerMapAttempt

/-- Check the original finite table in index order and retain all successful readback equations. -/
@[expose] def ownerMap : {size : Nat} → (selected : Fin size → Option (Fin output.tracks.length)) →
    OwnerMapAttempt selected
  | 0, _ => .complete Fin.elim0 (fun index => Fin.elim0 index)
  | _ + 1, selected => by
    cases first : selected 0 with
    | none => exact .unresolved 0 first
    | some head =>
      match ownerMap (fun index => selected index.succ) with
      | .unresolved index failure => exact .unresolved index.succ failure
      | .complete tail readback =>
        exact .complete (Fin.cases head tail) (Fin.cases first readback)

/-- A forward and reverse shared-state assignment recover the original source occurrence. -/
theorem Assignment.return_owner (input : FTA.Squarefree.Input p) (index : Fin source.tracks.length)
    (forward : Assignment output (source.tracks.get index).initial.box)
    (back : Assignment source (output.tracks.get forward.owner).initial.box) : back.owner = index := by
  by_cases same : index = back.owner
  · exact same.symm
  · exact (not_separated input (output.tracks.get forward.owner).initial forward.state back.state
      forward.targetStrict back.sourceStrict
      ((source.tracks_get_separated index back.owner same).of_refines
        (refines forward.sourceStrict) (refines back.targetStrict))).elim

/-- Read a reverse assignment at the exact target occurrence selected by the forward map. -/
theorem Assignment.return_owner_at (input : FTA.Squarefree.Input p) (index : Fin source.tracks.length)
    (forward : Assignment output (source.tracks.get index).initial.box)
    (original : Fin output.tracks.length) (selected : forward.owner = original)
    (back : Assignment source (output.tracks.get original).initial.box) : back.owner = index := by
  subst original
  exact forward.return_owner input index back

/-- Two separated original source occurrences cannot select the same target owner. -/
theorem AttemptCache.owner_injective (attempts : AttemptCache input source output positive)
    (owner : Fin source.tracks.length → Fin output.tracks.length)
    (readback : ∀ index, (attempts.get index).owner? = some (owner index)) : Function.Injective owner := by
  intro first last same
  by_cases equal : first = last
  · exact equal
  · let left := (attempts.get first).assignmentOfOwner (readback first)
    let right := (attempts.get last).assignmentOfOwner (readback last)
    have rightInside := right.val.targetStrict
    have aligned := right.property.trans (same.symm.trans left.property.symm)
    rw [aligned] at rightInside
    exact (not_separated input (output.tracks.get left.val.owner).initial left.val.state right.val.state
      left.val.targetStrict rightInside ((source.tracks_get_separated first last equal).of_refines
        (refines left.val.sourceStrict) (refines right.val.sourceStrict))).elim

end Family

end Purelib.RootIsolation.Exact.Ownership.Reambient

end
