module

public import Purelib.Approximation.Gaussian.FractionalAction.Integral.Acquisition.Cached
public import Purelib.Approximation.Gaussian.FractionalAction.Integral.Acquisition.Fold.Algebraic
public import Purelib.Approximation.Gaussian.FractionalAction.Integral.Acquisition.Fold.State
public import Purelib.Approximation.Gaussian.FractionalAction.Integral.Acquisition.Fold.Step
public import Purelib.Approximation.Gaussian.FractionalAction.Integral.Algebraic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Provenance.Algebraic
public import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.Approximation.Gaussian.FractionalAction.Integral.Acquisition.AlgebraicFold.Snapshot
public import Purelib.Approximation.Gaussian.FractionalAction.Integral.Words.Fold.Basic
import Purelib.LinearAlgebra.Matrix.Integral.Word

/-!
# Retained combined acquisition

A combined observation retains the actual original search, one finite
inspection and its returned cursor. Continuing either cached head kind keeps
its original child history and uses the observed result without replay.
-/

public section

namespace Purelib.Approximation.Gaussian.FractionalAction.Integral.Acquisition.Fold.Algebraic.Execution

open Purelib.Approximation.Gaussian.FractionalAction
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Provenance
open Purelib.Approximation.Gaussian.FractionalAction.Integral.Words.Fold.Basic (FoldPreparations)
open Purelib.LinearAlgebra
open Matrix.Basic (IntegralMatrix)

/-- The actual head, suffix and search in an original combined cursor. -/
abbrev CombinedPayload (tau : CoherentNamed) (matrix : IntegralMatrix)
    (remaining : List IntegralMatrix) : Type 1 :=
  State.CombinedPayload tau matrix remaining

/-- The actual combined payload is tied to the cached action, suffix and search. -/
private theorem combinedPayload_eq {tau : CoherentNamed} {matrix : IntegralMatrix}
    {remaining : List IntegralMatrix} {preparation : HeadPreparation tau matrix}
    (action : PreparedAction preparation) (tail : FoldPreparations (actionOutput action) remaining)
    (search : Cached.CachedSearch tau (Matrix.Integral.Word.matrixProduct (matrix :: remaining)))
    (payload : CombinedPayload tau matrix remaining)
    (same : State.CursorPayload.combined payload = actionCombined action tail search) :
    payload = ⟨preparation,
      Eq.ndrec (motive := fun channel => FoldPreparations channel remaining) tail action.1.property, search⟩ := by
  exact State.CursorPayload.combined.inj same

/-- The dependent suffix of an equal combined payload retains the original suffix. -/
private theorem combinedPayloadTail {tau : CoherentNamed} {matrix : IntegralMatrix}
    {remaining : List IntegralMatrix} (payload : CombinedPayload tau matrix remaining)
    (head : Step.HeadPreparation tau matrix) (tail : FoldPreparations (Step.tailInput tau matrix head) remaining)
    (search : Cached.CachedSearch tau (Matrix.Integral.Word.matrixProduct (matrix :: remaining)))
    (same : payload = ⟨head, tail, search⟩) :
    Eq.ndrec (motive := fun h => FoldPreparations (Step.tailInput tau matrix h) remaining)
      payload.tail (congrArg State.CombinedPayload.head same) = tail := by
  cases same
  rfl

/-- Reversing and restoring one suffix transport keeps the original preparation. -/
private theorem restoreActualTail {first second : CoherentNamed} {remaining : List IntegralMatrix}
    (same : first = second) (tail : FoldPreparations first remaining) :
    Eq.ndrec (motive := fun channel => FoldPreparations channel remaining)
      (Eq.ndrec (motive := fun channel => FoldPreparations channel remaining) tail same) same.symm = tail := by
  cases same
  rfl

/-- Projected actual suffix transported to the retained action output. -/
private def originalCombinedTail {tau : CoherentNamed} {matrix : IntegralMatrix}
    {remaining : List IntegralMatrix} {preparation : HeadPreparation tau matrix}
    (action : PreparedAction preparation) (tail : FoldPreparations (actionOutput action) remaining)
    (search : Cached.CachedSearch tau (Matrix.Integral.Word.matrixProduct (matrix :: remaining)))
    (payload : CombinedPayload tau matrix remaining)
    (same : State.CursorPayload.combined payload = actionCombined action tail search) :
    FoldPreparations (actionOutput action) remaining :=
  let headEq := congrArg State.CombinedPayload.head (combinedPayload_eq action tail search payload same)
  let tailAtHead := Eq.ndrec (motive := fun head => FoldPreparations (Step.tailInput tau matrix head) remaining)
    payload.tail headEq
  Eq.ndrec (motive := fun channel => FoldPreparations channel remaining) tailAtHead action.1.property.symm

/-- The projected suffix is equal to the suffix indexing its retained cache. -/
private theorem originalCombinedTail_eq {tau : CoherentNamed} {matrix : IntegralMatrix}
    {remaining : List IntegralMatrix} {preparation : HeadPreparation tau matrix}
    (action : PreparedAction preparation) (tail : FoldPreparations (actionOutput action) remaining)
    (search : Cached.CachedSearch tau (Matrix.Integral.Word.matrixProduct (matrix :: remaining)))
    (payload : CombinedPayload tau matrix remaining)
    (same : State.CursorPayload.combined payload = actionCombined action tail search) :
    originalCombinedTail action tail search payload same = tail := by
  let payloadEq := combinedPayload_eq action tail search payload same
  have actualTail := combinedPayloadTail payload preparation
    (Eq.ndrec (motive := fun channel => FoldPreparations channel remaining) tail action.1.property)
    search payloadEq
  change Eq.ndrec (motive := fun channel => FoldPreparations channel remaining)
    (Eq.ndrec (motive := fun head => FoldPreparations (Step.tailInput tau matrix head) remaining)
      payload.tail (congrArg State.CombinedPayload.head payloadEq)) action.1.property.symm = tail
  exact (congrArg (fun value => Eq.ndrec (motive := fun channel => FoldPreparations channel remaining)
    value action.1.property.symm) actualTail).trans (restoreActualTail action.1.property tail)

set_option genInjectivity false in
/-- The actual combined inspection retained with its original cursor and payload. -/
structure CombinedObservation {tau : CoherentNamed} {input : Provenance.Algebraic.Sidecar tau}
    {matrix : IntegralMatrix} {remaining : List IntegralMatrix}
    (cursor : Cursor input (matrix :: remaining)) : Type 1 where
  /-- The retained original fold cursor. -/
  retained : Cursor input (matrix :: remaining)
  /-- The retained cursor is the supplied cursor. -/
  retained_eq : retained = cursor
  /-- The retained combined cursor payload. -/
  payload : CombinedPayload tau matrix remaining
  /-- The retained cursor is at this combined payload. -/
  payload_eq : retained.original = .combined payload
  /-- The actual combined-search transition observed for this payload. -/
  transition : Step.CombinedTransition tau matrix remaining payload.head payload.tail payload.search

/-- Inspect the original combined search once, when that cursor is at its combined stage.

The observation keeps the original cursor and payload together with the single
shared inspection and its actual returned cursor. -/
@[expose, noinline, nospecialize] def observeCombined {tau : CoherentNamed}
    {input : Provenance.Algebraic.Sidecar tau} {matrix : IntegralMatrix} {remaining : List IntegralMatrix}
    (cursor : Cursor input (matrix :: remaining)) : Option (CombinedObservation cursor) := by
  match found : cursor.original with
  | .combined payload =>
      let observed := Step.inspectCombined tau matrix remaining payload.head payload.tail payload.search
      exact some ⟨cursor, rfl, payload, found, observed⟩
  | _ => exact none

/-- Extract the actual suffix and combined preparation from the returned ready cursor. -/
@[noinline] private def extractReadyParts {tau : CoherentNamed} {matrix : IntegralMatrix}
    {remaining : List IntegralMatrix} (head : Step.HeadPreparation tau matrix)
    (tail : FoldPreparations (Step.tailInput tau matrix head) remaining)
    (combined : HeadPreparation tau (Matrix.Integral.Word.matrixProduct (matrix :: remaining)))
    (next : State.Cursor tau (matrix :: remaining)) (isReady : next = .ready ⟨head, tail, combined⟩) :
    Σ actualTail : FoldPreparations (Step.tailInput tau matrix head) remaining,
      { actualCombined : HeadPreparation tau (Matrix.Integral.Word.matrixProduct (matrix :: remaining)) //
        next = .ready ⟨head, actualTail, actualCombined⟩ ∧ actualTail = tail ∧ actualCombined = combined } := by
  cases next with
  | head value => cases isReady
  | tail value => cases isReady
  | combined value => cases isReady
  | ready value =>
      obtain ⟨actualHead, actualTail, actualCombined⟩ := value
      have sameHead : actualHead = head := by cases isReady; rfl
      let retainedTail : FoldPreparations (Step.tailInput tau matrix head) remaining :=
        Eq.ndrec (motive := fun h => FoldPreparations (Step.tailInput tau matrix h) remaining) actualTail sameHead
      refine ⟨retainedTail, ⟨actualCombined, ?_⟩⟩
      cases isReady
      exact ⟨rfl, rfl, rfl⟩

/-- Attach the actual combined result to the retained computed suffix. -/
@[noinline, nospecialize] private def consumeReadyHeadWith {tau : CoherentNamed}
    {input : Provenance.Algebraic.Sidecar tau} {matrix : IntegralMatrix} {remaining : List IntegralMatrix}
    (source : Provenance.Algebraic.Sidecar tau) (source_eq : source = input)
    {preparation : HeadPreparation tau matrix} {rows : Integral.Algebraic.Rows source matrix}
    (head : RetainedHead rows preparation)
    (childSource : Provenance.Algebraic.Sidecar (actionOutput (headAction head)))
    (childSource_eq : childSource = actionEvidence (headAction head))
    (child : State.Cursor (actionOutput (headAction head)) remaining)
    (nested : Cache childSource remaining child)
    (tail : FoldPreparations (actionOutput (headAction head)) remaining)
    (finished : SuffixCompletion (headAction head) child tail)
    (search : Cached.CachedSearch tau (Matrix.Integral.Word.matrixProduct (matrix :: remaining)))
    (payload : CombinedPayload tau matrix remaining)
    (same : State.CursorPayload.combined payload = actionCombined (headAction head) tail search)
    (transition : Step.CombinedTransition tau matrix remaining payload.head payload.tail payload.search)
    (original : State.Cursor tau (matrix :: remaining))
    (next_eq : original = Step.combinedNext tau matrix remaining payload.head payload.tail
      transition.actual transition.result) :
    { result : Cursor input (matrix :: remaining) //
      result.source = source ∧ result.original = original } := by
  let actualTail := originalCombinedTail (headAction head) tail search payload same
  have tail_eq : actualTail = tail := originalCombinedTail_eq (headAction head) tail search payload same
  have finishedActual : SuffixCompletion (headAction head) child actualTail :=
    finished.trans (congrArg some tail_eq.symm)
  match branch : transition.result with
  | .ready ready =>
      let actualSearch := transition.actual
      have isReady : original = .ready ⟨payload.head, payload.tail, searchPreparation actualSearch ready⟩ := by
        rw [branch] at next_eq
        exact next_eq
      let actual := extractReadyParts payload.head payload.tail (searchPreparation actualSearch ready) original isReady
      have payload_eq := combinedPayload_eq (headAction head) tail search payload same
      let head_eq := congrArg State.CombinedPayload.head payload_eq
      let tailAtHead := Eq.ndrec (motive := fun h => FoldPreparations (Step.tailInput tau matrix h) remaining)
        actual.1 head_eq
      let nextTail := Eq.ndrec (motive := fun channel => FoldPreparations channel remaining)
        tailAtHead (headAction head).1.property.symm
      have nextTail_eq : nextTail = tail := by
        have atHead := congrArg
          (fun value => Eq.ndrec (motive := fun h => FoldPreparations (Step.tailInput tau matrix h) remaining)
            value head_eq) actual.2.property.2.1
        have atOutput := congrArg
          (fun value => Eq.ndrec (motive := fun channel => FoldPreparations channel remaining)
            value (headAction head).1.property.symm) atHead
        exact atOutput.trans tail_eq
      have finishedNext : SuffixCompletion (headAction head) child nextTail :=
        finished.trans (congrArg some nextTail_eq.symm)
      let cached : Cache source (matrix :: remaining)
          (actionReady (headAction head) nextTail (searchPreparation actualSearch ready)) :=
        .readyHead head childSource childSource_eq child nested nextTail finishedNext actualSearch ready
      have original_eq :
          actionReady (headAction head) nextTail (searchPreparation actualSearch ready) = original := by
        rw [nextTail_eq]
        rw [branch] at next_eq
        cases payload_eq
        exact next_eq.symm
      exact ⟨⟨source, source_eq, original, original_eq ▸ cached⟩, rfl, rfl⟩
  | .progressed next _ =>
      have isCombined : ∃ nextSearch : Cached.CachedSearch tau
          (Matrix.Integral.Word.matrixProduct (matrix :: remaining)),
          original = .combined ⟨payload.head, payload.tail, nextSearch⟩ := by
        rw [branch] at next_eq
        exact ⟨{ transition.actual with search := next }, next_eq⟩
      let actual := extractCombinedParts payload.head payload.tail original isCombined
      have payload_eq := combinedPayload_eq (headAction head) tail search payload same
      let head_eq := congrArg State.CombinedPayload.head payload_eq
      let tailAtHead := Eq.ndrec (motive := fun h => FoldPreparations (Step.tailInput tau matrix h) remaining)
        actual.1 head_eq
      let nextTail := Eq.ndrec (motive := fun channel => FoldPreparations channel remaining)
        tailAtHead (headAction head).1.property.symm
      have nextTail_eq : nextTail = tail := by
        have atHead := congrArg
          (fun value => Eq.ndrec (motive := fun h => FoldPreparations (Step.tailInput tau matrix h) remaining)
            value head_eq) actual.2.property.2
        have atOutput := congrArg
          (fun value => Eq.ndrec (motive := fun channel => FoldPreparations channel remaining)
            value (headAction head).1.property.symm) atHead
        exact atOutput.trans tail_eq
      have finishedNext : SuffixCompletion (headAction head) child nextTail :=
        finished.trans (congrArg some nextTail_eq.symm)
      have original_eq : actionCombined (headAction head) nextTail actual.2.val = original := by
        rw [nextTail_eq]
        let nextSearch := actual.2.val
        have combined_eq : original = .combined ⟨payload.head, payload.tail, nextSearch⟩ :=
          actual.2.property.1.trans (congrArg
            (fun value : FoldPreparations (Step.tailInput tau matrix payload.head) remaining =>
              (.combined ⟨payload.head, value, nextSearch⟩ : State.Cursor tau (matrix :: remaining)))
            actual.2.property.2)
        cases payload_eq
        exact combined_eq.symm
      let cached : Cache source (matrix :: remaining)
          (actionCombined (headAction head) nextTail actual.2.val) :=
        .combinedHead head childSource childSource_eq child nested nextTail finishedNext actual.2.val
      exact ⟨⟨source, source_eq, original, original_eq ▸ cached⟩, rfl, rfl⟩

/-- Continue a retained computed suffix using its exact observed combined transition.

Both progressed and prepared results retain the original child cache and use
the actual returned cursor and its tail or search without another inspection. -/
@[noinline, nospecialize] def advanceCombinedHead {tau : CoherentNamed}
    {input : Provenance.Algebraic.Sidecar tau} {matrix : IntegralMatrix} {remaining : List IntegralMatrix}
    (source : Provenance.Algebraic.Sidecar tau) (source_eq : source = input)
    {preparation : HeadPreparation tau matrix} {rows : Integral.Algebraic.Rows source matrix}
    (head : RetainedHead rows preparation)
    (childSource : Provenance.Algebraic.Sidecar (actionOutput (headAction head)))
    (childSource_eq : childSource = actionEvidence (headAction head))
    (child : State.Cursor (actionOutput (headAction head)) remaining)
    (nested : Cache childSource remaining child)
    (tail : FoldPreparations (actionOutput (headAction head)) remaining)
    (finished : SuffixCompletion (headAction head) child tail)
    (search : Cached.CachedSearch tau (Matrix.Integral.Word.matrixProduct (matrix :: remaining)))
    (payload : CombinedPayload tau matrix remaining)
    (same : State.CursorPayload.combined payload = actionCombined (headAction head) tail search)
    (transition : Step.CombinedTransition tau matrix remaining payload.head payload.tail payload.search) :
    { result : Cursor input (matrix :: remaining) //
      result.source = source ∧ result.original = transition.next } :=
  consumeReadyHeadWith source source_eq head childSource childSource_eq child nested tail finished search
    payload same transition transition.next transition.next_eq

/-- Attach the actual combined result to the retained supplied-preparation suffix. -/
@[noinline, nospecialize] private def consumeReadyPreparationWith {tau : CoherentNamed}
    {input : Provenance.Algebraic.Sidecar tau} {matrix : IntegralMatrix} {remaining : List IntegralMatrix}
    (source : Provenance.Algebraic.Sidecar tau) (source_eq : source = input)
    {preparation : HeadPreparation tau matrix} (rows : Integral.Algebraic.Rows source matrix)
    (action : PreparedAction preparation) (action_eq : RowActionIdentity rows preparation action)
    (childSource : Provenance.Algebraic.Sidecar (actionOutput action))
    (childSource_eq : childSource = actionEvidence action)
    (child : State.Cursor (actionOutput action) remaining)
    (nested : Cache childSource remaining child)
    (tail : FoldPreparations (actionOutput action) remaining)
    (finished : SuffixCompletion action child tail)
    (search : Cached.CachedSearch tau (Matrix.Integral.Word.matrixProduct (matrix :: remaining)))
    (payload : CombinedPayload tau matrix remaining)
    (same : State.CursorPayload.combined payload = actionCombined action tail search)
    (transition : Step.CombinedTransition tau matrix remaining payload.head payload.tail payload.search)
    (original : State.Cursor tau (matrix :: remaining))
    (next_eq : original = Step.combinedNext tau matrix remaining payload.head payload.tail
      transition.actual transition.result) :
    { result : Cursor input (matrix :: remaining) //
      result.source = source ∧ result.original = original } := by
  let actualTail := originalCombinedTail action tail search payload same
  have tail_eq : actualTail = tail := originalCombinedTail_eq action tail search payload same
  have finishedActual : SuffixCompletion action child actualTail :=
    finished.trans (congrArg some tail_eq.symm)
  match branch : transition.result with
  | .ready ready =>
      let actualSearch := transition.actual
      have isReady : original = .ready ⟨payload.head, payload.tail, searchPreparation actualSearch ready⟩ := by
        rw [branch] at next_eq
        exact next_eq
      let actual := extractReadyParts payload.head payload.tail (searchPreparation actualSearch ready) original isReady
      have payload_eq := combinedPayload_eq action tail search payload same
      let head_eq := congrArg State.CombinedPayload.head payload_eq
      let tailAtHead := Eq.ndrec (motive := fun h => FoldPreparations (Step.tailInput tau matrix h) remaining)
        actual.1 head_eq
      let nextTail := Eq.ndrec (motive := fun channel => FoldPreparations channel remaining)
        tailAtHead action.1.property.symm
      have nextTail_eq : nextTail = tail := by
        have atHead := congrArg
          (fun value => Eq.ndrec (motive := fun h => FoldPreparations (Step.tailInput tau matrix h) remaining)
            value head_eq) actual.2.property.2.1
        have atOutput := congrArg
          (fun value => Eq.ndrec (motive := fun channel => FoldPreparations channel remaining)
            value action.1.property.symm) atHead
        exact atOutput.trans tail_eq
      have finishedNext : SuffixCompletion action child nextTail :=
        finished.trans (congrArg some nextTail_eq.symm)
      let cached : Cache source (matrix :: remaining)
          (actionReady action nextTail (searchPreparation actualSearch ready)) :=
        .readyPrepared rows action action_eq childSource childSource_eq child nested
          nextTail finishedNext ⟨actualSearch, ready⟩
      have original_eq :
          actionReady action nextTail (searchPreparation actualSearch ready) = original := by
        rw [nextTail_eq]
        rw [branch] at next_eq
        cases payload_eq
        exact next_eq.symm
      exact ⟨⟨source, source_eq, original, original_eq ▸ cached⟩, rfl, rfl⟩
  | .progressed next _ =>
      have isCombined : ∃ nextSearch : Cached.CachedSearch tau
          (Matrix.Integral.Word.matrixProduct (matrix :: remaining)),
          original = .combined ⟨payload.head, payload.tail, nextSearch⟩ := by
        rw [branch] at next_eq
        exact ⟨{ transition.actual with search := next }, next_eq⟩
      let actual := extractCombinedParts payload.head payload.tail original isCombined
      have payload_eq := combinedPayload_eq action tail search payload same
      let head_eq := congrArg State.CombinedPayload.head payload_eq
      let tailAtHead := Eq.ndrec (motive := fun h => FoldPreparations (Step.tailInput tau matrix h) remaining)
        actual.1 head_eq
      let nextTail := Eq.ndrec (motive := fun channel => FoldPreparations channel remaining)
        tailAtHead action.1.property.symm
      have nextTail_eq : nextTail = tail := by
        have atHead := congrArg
          (fun value => Eq.ndrec (motive := fun h => FoldPreparations (Step.tailInput tau matrix h) remaining)
            value head_eq) actual.2.property.2
        have atOutput := congrArg
          (fun value => Eq.ndrec (motive := fun channel => FoldPreparations channel remaining)
            value action.1.property.symm) atHead
        exact atOutput.trans tail_eq
      have finishedNext : SuffixCompletion action child nextTail :=
        finished.trans (congrArg some nextTail_eq.symm)
      have original_eq : actionCombined action nextTail actual.2.val = original := by
        rw [nextTail_eq]
        let nextSearch := actual.2.val
        have combined_eq : original = .combined ⟨payload.head, payload.tail, nextSearch⟩ :=
          actual.2.property.1.trans (congrArg
            (fun value : FoldPreparations (Step.tailInput tau matrix payload.head) remaining =>
              (.combined ⟨payload.head, value, nextSearch⟩ : State.Cursor tau (matrix :: remaining)))
            actual.2.property.2)
        cases payload_eq
        exact combined_eq.symm
      let cached : Cache source (matrix :: remaining)
          (actionCombined action nextTail actual.2.val) :=
        .combinedPrepared rows action action_eq childSource childSource_eq child nested
          nextTail finishedNext actual.2.val
      exact ⟨⟨source, source_eq, original, original_eq ▸ cached⟩, rfl, rfl⟩

/-- Continue a retained supplied-preparation suffix using its exact observed combined transition.

Both progressed and prepared results retain the original child cache and use
the actual returned cursor and its tail or search without another inspection. -/
@[noinline, nospecialize] def advanceCombinedPreparation {tau : CoherentNamed}
    {input : Provenance.Algebraic.Sidecar tau} {matrix : IntegralMatrix} {remaining : List IntegralMatrix}
    (source : Provenance.Algebraic.Sidecar tau) (source_eq : source = input)
    {preparation : HeadPreparation tau matrix} (rows : Integral.Algebraic.Rows source matrix)
    (action : PreparedAction preparation) (action_eq : RowActionIdentity rows preparation action)
    (childSource : Provenance.Algebraic.Sidecar (actionOutput action))
    (childSource_eq : childSource = actionEvidence action)
    (child : State.Cursor (actionOutput action) remaining)
    (nested : Cache childSource remaining child)
    (tail : FoldPreparations (actionOutput action) remaining)
    (finished : SuffixCompletion action child tail)
    (search : Cached.CachedSearch tau (Matrix.Integral.Word.matrixProduct (matrix :: remaining)))
    (payload : CombinedPayload tau matrix remaining)
    (same : State.CursorPayload.combined payload = actionCombined action tail search)
    (transition : Step.CombinedTransition tau matrix remaining payload.head payload.tail payload.search) :
    { result : Cursor input (matrix :: remaining) //
      result.source = source ∧ result.original = transition.next } :=
  consumeReadyPreparationWith source source_eq rows action action_eq childSource childSource_eq child nested
    tail finished search payload same transition transition.next transition.next_eq

end Purelib.Approximation.Gaussian.FractionalAction.Integral.Acquisition.Fold.Algebraic.Execution

end
