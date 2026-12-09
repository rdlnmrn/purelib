module

public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.Riemann.RootContinuation.RootOwnerFrames.Comparison
public import Purelib.RootIsolation.Power.Localization
import Purelib.RootIsolation.Power.Localization.Frame
import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.Approximation.Gaussian.Geometric

open Purelib.RootIsolation.Residual

/-!
# Parameter transport between retained endpoint frames

The original source frame supplies the initial preparation. A common
scalar clearance and quadratic parameter variation bound pay the finite
trace, which retains every actual intermediate transport, and its prepared finish
frame is classified in the supplied original target frame. The resulting
endpoint bijection therefore uses the original endpoint indices.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Riemann.Branches
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

variable {lowerBound upperCeiling : Fraction.Rational} {degree : Nat.Positive.RootDegree}
  {parameterAt : Fraction.Rational → Gaussian.Basic.Canonical}
  {parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
    lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time)}
  {budget : Budget lowerBound upperCeiling degree}

namespace FibreAt

variable {parameter : Gaussian.Basic.Canonical} {lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter}

/-- Materialize one original power input, localization and matching budget fibre together.

The same input and localization are retained as values for later root
queries. The fibre uses their exact isolation and elimination caches;
its readback preserves the complete constructed fibre, not just its point.
-/
def prepareLocalized (budget : Budget lowerBound upperCeiling degree) (parameter : Gaussian.Basic.Canonical)
    (lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter)
    (upper : Gaussian.Norm.Basic.normSq parameter ≤ budget.upper) (nonzero : parameter ≠ 0)
    (atLeastTwo : 2 ≤ degree.value) :
    (input : {value : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial parameter degree) //
      value = Power.Isolation.isolationInput nonzero degree atLeastTwo}) ×
      (localized : {value : Global.Assignment.Preparation input.val //
        value = Global.Assignment.Preparation.ofInput input.val}) ×
        {value : FibreAt budget parameter lower //
          value = FibreAt.ofLocalization budget parameter lower upper nonzero atLeastTwo
            input.val input.property localized.val} :=
  let input := Power.Isolation.isolationInput nonzero degree atLeastTwo
  let localized := Global.Assignment.Preparation.ofInput input
  let fibre := FibreAt.ofLocalization budget parameter lower upper nonzero atLeastTwo input rfl localized
  ⟨⟨input, rfl⟩, ⟨localized, rfl⟩, ⟨fibre, rfl⟩⟩

/-- The selected localization occurrence is the original fibre occurrence at the same index.

The supplied original-frame equality identifies the complete frame built from
this canonical preparation. Both the ambient and winding track of the selected
occurrence are preserved.
-/
theorem localizedOriginalOwner
    (fibre : FibreAt budget parameter lower)
    {nonzero : parameter ≠ 0} {atLeastTwo : 2 ≤ degree.value}
    (canonical : Global.Assignment.Preparation
      (Power.Isolation.isolationInput nonzero degree atLeastTwo))
    (originalRead : fibre.original =
      (⟨nonzero, Frame.ofPreparation canonical, Frame.ofPreparation_separated canonical,
        Frame.ofPreparation_supported canonical⟩ : Frame.Realization parameter degree))
    {source : GeometricApproximation} (selected : canonical.RootSelection source) :
    fibre.original.2.val.owners (Power.Localization.ownerIndex selected) =
      (⟨Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox
        (Power.Gaussian.rootPolynomial parameter degree),
        canonical.ownerTrack selected.1.2.owner⟩ : Occurrence parameter degree) := by
  let index := Power.Localization.ownerIndex selected
  let ambient := Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox
    (Power.Gaussian.rootPolynomial parameter degree)
  have frameOwner : fibre.original.2.val.owners index = (Frame.ofPreparation canonical).owners index :=
    congrArg (fun actual : Frame.Realization parameter degree => actual.2.val.owners index) originalRead
  have canonicalOwner : (Frame.ofPreparation canonical).owners index =
      (⟨ambient, Power.Isolation.Track.isolatedTrack nonzero degree atLeastTwo index⟩ :
        Occurrence parameter degree) :=
    (Frame.ofPreparation_owner canonical index).trans (Frame.ownersOfPreparation_eq canonical index)
  have selectedOwner : canonical.ownerTrack selected.1.2.owner =
      Power.Isolation.Track.isolatedTrack nonzero degree atLeastTwo index :=
    Power.Localization.ownerTrack_eq_isolatedTrack selected
  exact frameOwner.trans (canonicalOwner.trans
    (congrArg (fun track : Power.Track parameter degree ambient =>
      (⟨ambient, track⟩ : Occurrence parameter degree)) selectedOwner.symm))

/-- Compare an existing original-root observation with the saved prepared root at the same fibre index.

The supplied complete owner equality connects the observation's occurrence
with the original fibre row. Its retained raw comparison and the saved
original-to-prepared comparison are composed with scalar sample transport.
-/
def originalToPreparedRaw (fibre : FibreAt budget parameter lower)
    (index : Fin degree.value) (original : Occurrence parameter degree)
    (source : CoherentRoot.Approximation)
    (selected : Equivalent source (CoherentRoot.approximation original.2))
    (same : OriginalOwnerAt fibre index original) :
    NamedEquivalent source.toNamed (fibre.preparedCache index).approximation.val.toNamed := by
  have read : OriginalApproximationAt fibre index original :=
    fibre.originalCache_approximation_of_owner index original same
  let sourceAtCached := selected.withSamples source (fibre.originalCache index).approximation.val
    (fun _ => rfl)
    (fun stage => congrArg (fun actual : CoherentRoot.Approximation => actual.sample stage) read)
  exact sourceAtCached.toNamed.trans (fibre.rawComparison index)

section Localization

open Purelib.RootIsolation.Residual.Global

/-- The complete original fibre frame is the frame of this same retained localization. -/
@[expose] def LocalizedOriginalAt (fibre : FibreAt budget parameter lower)
    {nonzero : parameter ≠ 0} {atLeastTwo : 2 ≤ degree.value}
    (canonical : Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo)) : Prop :=
  fibre.original =
    (⟨nonzero, Frame.ofPreparation canonical, Frame.ofPreparation_separated canonical,
      Frame.ofPreparation_supported canonical⟩ : Frame.Realization parameter degree)

/-- An original localization selection and its classification in the same saved prepared raw-root bank. -/
@[expose] def LocalizedRawSelection (fibre : FibreAt budget parameter lower)
    {nonzero : parameter ≠ 0} {atLeastTwo : 2 ≤ degree.value}
    (canonical : Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo))
    (source : GeometricApproximation) : Type :=
  (selected : canonical.RootSelection source) ×
    {classified : RootOwnerFrames.NameSelection
      (fun index => (fibre.preparedCache index).approximation.val.toNamed) source.toApproximation.toNamed //
        classified.index = Power.Localization.ownerIndex selected}

/-- The supplied original input and localization have this same complete original fibre frame. -/
@[expose] def LocalizedInputAt (fibre : FibreAt budget parameter lower)
    {nonzero : parameter ≠ 0} {atLeastTwo : 2 ≤ degree.value}
    (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial parameter degree))
    (inputEq : input = Power.Isolation.isolationInput nonzero degree atLeastTwo)
    (localized : Assignment.Preparation input) : Prop :=
  let canonical := Eq.mp (congrArg (fun actual : FTA.Squarefree.Input
    (Power.Gaussian.rootPolynomial parameter degree) => Assignment.Preparation actual) inputEq) localized
  LocalizedOriginalAt fibre canonical

/-- The same raw selection type transported through the supplied original input identity. -/
@[expose] def LocalizedInputSelection (fibre : FibreAt budget parameter lower)
    {nonzero : parameter ≠ 0} {atLeastTwo : 2 ≤ degree.value}
    (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial parameter degree))
    (inputEq : input = Power.Isolation.isolationInput nonzero degree atLeastTwo)
    (localized : Assignment.Preparation input) (source : GeometricApproximation) : Type :=
  let canonical := Eq.mp (congrArg (fun actual : FTA.Squarefree.Input
    (Power.Gaussian.rootPolynomial parameter degree) => Assignment.Preparation actual) inputEq) localized
  LocalizedRawSelection fibre canonical source

/-- The saved original approximation is the complete approximation of this same selected localization owner. -/
@[expose] def LocalizedApproximationRead : Prop :=
  ∀ {lowerBound upperCeiling : Fraction.Rational} {degree : Nat.Positive.RootDegree}
    {budget : Budget lowerBound upperCeiling degree} {parameter : Gaussian.Basic.Canonical}
    {lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter}
    (fibre : FibreAt budget parameter lower) {nonzero : parameter ≠ 0} {atLeastTwo : 2 ≤ degree.value}
    (canonical : Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo)),
    LocalizedOriginalAt fibre canonical →
    ∀ {source : GeometricApproximation} (selected : canonical.RootSelection source),
    (fibre.originalCache (Power.Localization.ownerIndex selected)).approximation.val =
      CoherentRoot.approximation (canonical.ownerTrack selected.1.2.owner)

/-- Read the same cached original approximation from the complete selected occurrence identity. -/
theorem localizedApproximation : LocalizedApproximationRead := by
  intro lowerBound upperCeiling degree budget parameter lower fibre nonzero atLeastTwo
    canonical originalRead source selected
  let index := Power.Localization.ownerIndex selected
  let ambient := Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox
    (Power.Gaussian.rootPolynomial parameter degree)
  exact fibre.originalCache_approximation_of_owner index
    (⟨ambient, canonical.ownerTrack selected.1.2.owner⟩ : Occurrence parameter degree)
    (fibre.localizedOriginalOwner canonical originalRead selected)

/-- The complete callable type for comparison with an existing selected prepared raw root. -/
@[expose] def LocalizedRawComparison : Type 1 :=
  ∀ {lowerBound upperCeiling : Fraction.Rational} {degree : Nat.Positive.RootDegree}
    {budget : Budget lowerBound upperCeiling degree} {parameter : Gaussian.Basic.Canonical}
    {lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter}
    (fibre : FibreAt budget parameter lower) {nonzero : parameter ≠ 0} {atLeastTwo : 2 ≤ degree.value}
    (canonical : Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo)),
    LocalizedOriginalAt fibre canonical →
    ∀ {source : GeometricApproximation} (selected : canonical.RootSelection source),
    NamedEquivalent source.toApproximation.toNamed
      (fibre.preparedCache (Power.Localization.ownerIndex selected)).approximation.val.toNamed

/-- Compare an existing localization selection with its same saved prepared raw root.

The complete original occurrence identity reads the same saved approximation.
Its exact scalar equality transports the original comparison directly to
that value before composition with the retained original-to-prepared row.
-/
def localizedRawComparison : LocalizedRawComparison := by
  intro lowerBound upperCeiling degree budget parameter lower fibre nonzero atLeastTwo
    canonical originalRead source selected
  let index := Power.Localization.ownerIndex selected
  let retained := (fibre.originalCache index).approximation.val
  have read : retained = CoherentRoot.approximation (canonical.ownerTrack selected.1.2.owner) :=
    fibre.localizedApproximation canonical originalRead selected
  let atOriginal : Equivalent source.toApproximation retained :=
    Eq.mpr (congrArg (fun target : CoherentRoot.Approximation => Equivalent source.toApproximation target)
      read) selected.2
  exact atOriginal.toNamed.trans (fibre.rawComparison index)

/-- The complete callable type for reading the saved approximation of a supplied original localized owner. -/
private def RetainedLocalizedOwner : Type 1 :=
  ∀ {lowerBound upperCeiling : Fraction.Rational} {degree : Nat.Positive.RootDegree}
    {budget : Budget lowerBound upperCeiling degree} {parameter : Gaussian.Basic.Canonical}
    {lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter}
    (fibre : FibreAt budget parameter lower) {nonzero : parameter ≠ 0} {atLeastTwo : 2 ≤ degree.value}
    (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial parameter degree))
    (inputEq : input = Power.Isolation.isolationInput nonzero degree atLeastTwo)
    (localized : Assignment.Preparation input),
    LocalizedInputAt fibre input inputEq localized →
    ∀ {source : GeometricApproximation} (seed : localized.RootSelection source),
    {value : CoherentRoot.Approximation //
      value = CoherentRoot.approximation (localized.ownerTrack seed.1.2.owner)}

/-- Read the exact saved original approximation at a supplied localization's retained owner.

Only the selection type is transported to read its canonical bounded
index. The supplied selection and its original input remain unchanged;
the complete owner-track readback transports the saved scalar identity.
-/
private def retainedLocalizedOwner : RetainedLocalizedOwner := by
  intro lowerBound upperCeiling degree budget parameter lower fibre nonzero atLeastTwo
    input inputEq localized originalRead source seed
  let canonical := Eq.mp (congrArg (fun actual : FTA.Squarefree.Input
    (Power.Gaussian.rootPolynomial parameter degree) => Assignment.Preparation actual) inputEq) localized
  let canonicalSeed : canonical.RootSelection source := seed.castInput inputEq
  let index := Power.Localization.ownerIndex canonicalSeed
  let retained := (fibre.originalCache index).approximation.val
  have read : retained = CoherentRoot.approximation (canonical.ownerTrack canonicalSeed.1.2.owner) :=
    fibre.localizedApproximation canonical originalRead canonicalSeed
  have trackRead : localized.ownerTrack seed.1.2.owner = canonical.ownerTrack canonicalSeed.1.2.owner :=
    seed.castInput_ownerTrack inputEq
  exact ⟨retained, read.trans (congrArg (fun track => CoherentRoot.approximation track) trackRead).symm⟩

/-- The complete callable type for cached root selection using the supplied original input. -/
private def SelectLocalizedRoot : Type 1 :=
  ∀ {lowerBound upperCeiling : Fraction.Rational} {degree : Nat.Positive.RootDegree}
    {budget : Budget lowerBound upperCeiling degree} {parameter : Gaussian.Basic.Canonical}
    {lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter}
    (fibre : FibreAt budget parameter lower) {nonzero : parameter ≠ 0} {atLeastTwo : 2 ≤ degree.value}
    (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial parameter degree))
    (inputEq : input = Power.Isolation.isolationInput nonzero degree atLeastTwo)
    (localized : Assignment.Preparation input),
    LocalizedInputAt fibre input inputEq localized →
    ∀ (source : GeometricApproximation),
    Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation source.toApproximation) degree.value parameter →
    let canonical := Eq.mp (congrArg (fun actual : FTA.Squarefree.Input
      (Power.Gaussian.rootPolynomial parameter degree) => Assignment.Preparation actual) inputEq) localized
    canonical.RootSelection source

/-- Prepare the cached comparison procedure at the initial localization's same original owner.

Both makers consume the supplied input and localization values. The
original saved approximation is captured by the new procedure; only the
result's type is transported for the canonical owner APIs.
-/
private def selectLocalizedRoot : SelectLocalizedRoot := by
  intro lowerBound upperCeiling degree budget parameter lower fibre nonzero atLeastTwo
    input inputEq localized originalRead source equation
  let zero := Power.Localization.residualEquivalent parameter degree source equation
  let seed := localized.selectRoot source zero
  let retained := retainedLocalizedOwner fibre input inputEq localized originalRead seed
  let selected := localized.selectRoot_of_owner_value source zero seed.1 retained
  exact selected.castInput inputEq

/-- The complete callable type for a raw selection using the supplied original input and localization. -/
@[expose] def SelectLocalizedRaw : Type 1 :=
  ∀ {lowerBound upperCeiling : Fraction.Rational} {degree : Nat.Positive.RootDegree}
    {budget : Budget lowerBound upperCeiling degree} {parameter : Gaussian.Basic.Canonical}
    {lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter}
    (fibre : FibreAt budget parameter lower) {nonzero : parameter ≠ 0} {atLeastTwo : 2 ≤ degree.value}
    (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial parameter degree))
    (inputEq : input = Power.Isolation.isolationInput nonzero degree atLeastTwo)
    (localized : Assignment.Preparation input),
    LocalizedInputAt fibre input inputEq localized →
    ∀ (source : GeometricApproximation),
    Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation source.toApproximation) degree.value parameter →
    LocalizedInputSelection fibre input inputEq localized source

/-- Select an original root using the supplied input and its same saved original and prepared caches.

Both localization makers consume the supplied input and localization values.
Their selections are transported only for the canonical owner readbacks.
One zero relation and initial anchor are shared; the prepared raw-root bank
classification uses the same retained original cache and row comparison.
-/
def selectLocalizedRaw : SelectLocalizedRaw := by
  intro lowerBound upperCeiling degree budget parameter lower fibre nonzero atLeastTwo
    input inputEq localized originalRead source equation
  let canonical := Eq.mp (congrArg (fun actual : FTA.Squarefree.Input
    (Power.Gaussian.rootPolynomial parameter degree) => Assignment.Preparation actual) inputEq) localized
  change LocalizedRawSelection fibre canonical source
  let selected : canonical.RootSelection source :=
    selectLocalizedRoot fibre input inputEq localized originalRead source equation
  let index := Power.Localization.ownerIndex selected
  let classified : RootOwnerFrames.NameSelection
      (fun label => (fibre.preparedCache label).approximation.val.toNamed) source.toApproximation.toNamed :=
    ⟨index, fibre.localizedRawComparison canonical originalRead selected⟩
  exact ⟨selected, ⟨classified, rfl⟩⟩

/-- Every returned prepared raw-root index is the same original localization owner index. -/
@[expose] def LocalizedRawSelectionIndex : Prop :=
  ∀ {lowerBound upperCeiling : Fraction.Rational} {degree : Nat.Positive.RootDegree}
    {budget : Budget lowerBound upperCeiling degree} {parameter : Gaussian.Basic.Canonical}
    {lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter}
    (fibre : FibreAt budget parameter lower) {nonzero : parameter ≠ 0} {atLeastTwo : 2 ≤ degree.value}
    (canonical : Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo))
    (source : GeometricApproximation) (selected : LocalizedRawSelection fibre canonical source),
    selected.2.val.index = Power.Localization.ownerIndex selected.1

/-- Read the same original owner index from the retained classification certificate. -/
theorem localizedRawSelection_index : LocalizedRawSelectionIndex := by
  intro lowerBound upperCeiling degree budget parameter lower fibre nonzero atLeastTwo canonical source selected
  exact selected.2.property

end Localization

/-- Select one exact power-root reading in this same retained prepared fibre frame.

The supplied original input and localization are reused for the single
root selection. Its original occurrence is then classified in the fibre's
actual prepared frame, retaining both selections and the whole-program
comparison at the resulting original finite index.
-/
def selectPower (fibre : FibreAt budget parameter lower) (atLeastTwo : 2 ≤ degree.value)
    (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial parameter degree))
    (inputEq : input = Power.Isolation.isolationInput fibre.original.1 degree atLeastTwo)
    (localized : Global.Assignment.Preparation input) (source : GeometricApproximation)
    (equation : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation source.toApproximation)
      degree.value parameter) :
    let canonical := Eq.mp (congrArg (fun value : FTA.Squarefree.Input
      (Power.Gaussian.rootPolynomial parameter degree) =>
        Global.Assignment.Preparation value) inputEq) localized
    (_selected : canonical.RootSelection source) ×
      RootOwnerFrames.NameSelection
        (fun index => ((fibre.frame.owners index).value fibre.original.1).name) source.toApproximation.toNamed := by
  let canonical := Eq.mp (congrArg (fun value : FTA.Squarefree.Input
    (Power.Gaussian.rootPolynomial parameter degree) =>
      Global.Assignment.Preparation value) inputEq) localized
  let selected := Power.Localization.selectRoot fibre.original.1 degree atLeastTwo canonical source equation
  let classified := Power.Localization.selectFrame canonical selected rfl fibre.frame
  exact ⟨selected, classified⟩

end FibreAt

/-- An original source frame, its finite trace and the actual classification in an original target frame.

The source preparation preserves its original sheet order. The trace's
terminal parameter is the requested target parameter, and every prepared
terminal root is compared with its actual supplied target occurrence.
-/
@[expose] def Transport (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (first : Frame.Realization (parameterAt left.parameter) degree)
    (last : Frame.Realization (parameterAt right.parameter) degree) : Type 1 :=
  (source : {fibre : Fibre budget parameterAt parameterLower left // fibre.original = first}) ×
    (trace : {value : Trace budget parameterAt parameterLower left source.val // value.endpoint = right}) ×
      {_comparison : RootOwnerFrames.OccurrenceFrame.Comparison
        (trace.val.fibreAt right trace.property).frame last.2.val //
          (trace.val.fibreAt right trace.property).original = last}

namespace Transport

variable {left right : ClearSheetContinuation.Subdivision.Endpoint}
  {first : Frame.Realization (parameterAt left.parameter) degree}
  {last : Frame.Realization (parameterAt right.parameter) degree}

/-- Read the prepared fibre of the same supplied original source frame. -/
@[expose] def source (transport : Transport budget parameterAt parameterLower left right first last) : Fibre
    budget parameterAt parameterLower left := transport.1.val

/-- The retained source preparation uses the same supplied original frame and indices. -/
theorem source_original (transport : Transport budget parameterAt parameterLower left right first last) :
    transport.source.original = first :=
  transport.1.property

/-- Each original source label agrees with its same prepared source occurrence through the retained preparation row. -/
def source_equivalent (transport : Transport budget parameterAt parameterLower left right first last) (index :
    Fin degree.value) :
    NamedEquivalent (((first.2.val.owners index).value first.1).name)
      (((transport.source.frame.owners index).value first.1).name) := by
  have retained := transport.source.original_equivalent index
  change NamedEquivalent
    (((transport.source.original.2.val.owners index).value transport.source.original.1).name)
    (((transport.source.frame.owners index).value first.1).name) at retained
  rewrite [transport.source_original] at retained
  exact retained

/-- Read the stored complete finite chain of actual subedge transports. -/
@[expose] def trace (transport : Transport budget parameterAt parameterLower left right first last) : Trace
    budget parameterAt parameterLower left transport.source :=
  transport.2.1.val

/-- Read the binary length of the same retained trace without another numerical subdivision search. -/
@[expose] def binaryDepth (transport : Transport budget parameterAt parameterLower left right first last) :
    Nat := transport.trace.binaryDepth

/-- The stored finite trace reaches the original requested target parameter. -/
theorem endpoint (transport : Transport budget parameterAt parameterLower left right first last) :
    transport.trace.endpoint = right :=
  transport.2.1.property

/-- Read the same stored terminal prepared fibre at the original requested target parameter. -/
@[expose] def terminal (transport : Transport budget parameterAt parameterLower left right first last) : Fibre
    budget parameterAt parameterLower right :=
  transport.trace.fibreAt right transport.endpoint

/-- The retained terminal preparation uses the same supplied original target frame and indices. -/
theorem terminal_original (transport : Transport budget parameterAt parameterLower left right first last) :
    transport.terminal.original = last :=
  transport.2.2.property

/-- Read the materialized classifications in the same supplied original target frame. -/
@[expose] def comparison (transport : Transport budget parameterAt parameterLower left right first last) :
    RootOwnerFrames.OccurrenceFrame.Comparison transport.terminal.frame last.2.val := transport.2.2.val

/-- Compose the stored subedge matchings with their retained original-target classification. -/
@[expose] def matching (transport : Transport budget parameterAt parameterLower left right first last) :
    Fin.Bijection degree.value degree.value :=
  Fin.Bijection.comp transport.comparison.matching transport.trace.matching

/-- The final endpoint map is the actual terminal classification of the stored trace's selected label. -/
theorem matching_forward (transport : Transport budget parameterAt parameterLower left right first last)
    (index : Fin degree.value) :
    transport.matching.forward index = transport.comparison.target (transport.trace.matching.forward index) := rfl

/-- The retained terminal classification preserves every original final-frame index.

The terminal fibre stores that same original final frame. Its cached
same-index root-name comparison and the final frame's distinguishability
identify the already stored classification target without another selection.
-/
theorem comparison_target (transport : Transport budget parameterAt parameterLower left right first last)
    (index : Fin degree.value) : transport.comparison.target index = index := by
  have originalRead :
      (((transport.terminal.original.2.val.owners index).value transport.terminal.original.1).name) =
        (((last.2.val.owners index).value last.1).name) :=
    congrArg (fun original : Frame.Realization (parameterAt right.parameter) degree =>
      ((original.2.val.owners index).value original.1).name) transport.terminal_original
  have prepared : NamedEquivalent
      (((last.2.val.owners index).value last.1).name)
      (((transport.terminal.frame.owners index).value last.1).name) :=
    (transport.terminal.original_equivalent index).transport originalRead rfl
  exact (last.2.val.distinguish index (transport.comparison.target index)
    (prepared.trans (transport.comparison.equivalent index))).symm

/-- The complete endpoint matching reads the same native index as its retained trace.

The final classification uses the same original target frame and its
same-index prepared occurrences. Thus the complete matching adds no
permutation to the stored trace's actual ordered continuation.
-/
theorem matching_trace (transport : Transport budget parameterAt parameterLower left right first last)
    (index : Fin degree.value) :
    transport.matching.forward index = transport.trace.matching.forward index :=
  (transport.matching_forward index).trans
    (transport.comparison_target (transport.trace.matching.forward index))

/-- The terminal root selected along the trace agrees with its occurrence in the original target frame. -/
def terminal_equivalent (transport : Transport budget parameterAt parameterLower left right first last) (index
    : Fin degree.value) :
    NamedEquivalent
      (((transport.terminal.frame.owners (transport.trace.matching.forward index)).value last.1).name)
      (((last.2.val.owners (transport.matching.forward index)).value last.1).name) :=
  transport.comparison.equivalent (transport.trace.matching.forward index)

/-- Classify one retained trace's terminal frame in the supplied original target frame.

The source fibre, complete trace and original target realization are actual
values. Their displayed identities retain the same original endpoint
frames. One final comparison is stored with those unchanged values; no
root isolation, fibre preparation or target-word construction is performed.
-/
def ofTrace (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (first : Frame.Realization (parameterAt left.parameter) degree)
    (last : Frame.Realization (parameterAt right.parameter) degree)
    (source : Fibre budget parameterAt parameterLower left) (source_eq : source.original = first)
    (trace : Trace budget parameterAt parameterLower left source) (endpoint : trace.endpoint = right)
    (terminal_eq : (trace.fibreAt right endpoint).original = last) :
    Transport budget parameterAt parameterLower left right first last :=
  let terminal := trace.fibreAt right endpoint
  let comparison := RootOwnerFrames.OccurrenceFrame.Comparison.ofFrames terminal.frame last.2.val
  ⟨⟨source, source_eq⟩, ⟨trace, endpoint⟩, ⟨comparison, terminal_eq⟩⟩

section TraceConstruction

variable (budget : Budget lowerBound upperCeiling degree)
  (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
  (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
    lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
  (left right : ClearSheetContinuation.Subdivision.Endpoint)
  (first : Frame.Realization (parameterAt left.parameter) degree)
  (last : Frame.Realization (parameterAt right.parameter) degree)
  (source : Fibre budget parameterAt parameterLower left) (source_eq : source.original = first)
  (trace : Trace budget parameterAt parameterLower left source) (endpoint : trace.endpoint = right)
  (terminal_eq : (trace.fibreAt right endpoint).original = last)

/-- Constructing transport from a retained trace stores the supplied source fibre. -/
theorem ofTrace_source :
    (ofTrace budget parameterAt parameterLower left right first last source source_eq trace endpoint
      terminal_eq).source = source := by rfl

/-- Constructing transport from a retained trace preserves its complete ordered target word. -/
theorem ofTrace_targets :
    (ofTrace budget parameterAt parameterLower left right first last source source_eq trace endpoint
      terminal_eq).trace.targets = trace.targets := by rfl

/-- Constructing transport from an actual trace preserves that trace's native-index map. -/
theorem ofTrace_trace_matching (index : Fin degree.value) :
    (ofTrace budget parameterAt parameterLower left right first last source source_eq trace endpoint
      terminal_eq).trace.matching.forward index = trace.matching.forward index := by rfl

end TraceConstruction

/-- Construct the automatic finite transport from two supplied original complete endpoint frames.

Both original endpoint frames are prepared once. The supplied minimum and
original variation depth select one common maximum before building the
intermediate fibres. The exact finish reuses the stored target preparation;
classification uses the same supplied target frame.
-/
def ofFrames (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      Gaussian.Norm.Basic.normSq (parameterAt time) ≤ budget.upper)
    (coefficient : Fraction.Rational) (nonnegative : 0 ≤ coefficient)
    (variation : ∀ first last, (0 ≤ first ∧ first ≤ 1) → (0 ≤ last ∧ last ≤ 1) →
      Gaussian.Norm.Basic.normSq (parameterAt first - parameterAt last) ≤ coefficient * (first - last) ^ 2)
        (atLeastTwo : 2 ≤ degree.value)
    (left right : ClearSheetContinuation.Subdivision.Endpoint) (ordered : left.parameter ≤ right.parameter)
    (first : Frame.Realization (parameterAt left.parameter) degree)
    (last : Frame.Realization (parameterAt right.parameter) degree) (minimumDepth : Nat := 0) :
    Transport budget parameterAt parameterLower left right first last :=
  let source := Fibre.ofOriginal budget parameterAt parameterLower parameterUpper atLeastTwo left first
  let target := Fibre.ofOriginal budget parameterAt parameterLower parameterUpper atLeastTwo right last
  let make := Fibre.withEndpoint right target (Fibre.ofEndpoint budget parameterAt parameterLower
    parameterUpper atLeastTwo)
  let trace := budget.traceOfQuadratic parameterAt parameterLower parameterUpper coefficient nonnegative
    variation atLeastTwo left right ordered source make minimumDepth
  have endpoint := budget.traceOfQuadratic_endpoint parameterAt parameterLower parameterUpper coefficient
    nonnegative variation atLeastTwo left right ordered source make minimumDepth
  let terminal := trace.fibreAt right endpoint
  have terminalSame : terminal = target :=
    (budget.traceOfQuadratic_terminal parameterAt parameterLower parameterUpper coefficient nonnegative
      variation atLeastTwo left right ordered source make minimumDepth).trans
      (Fibre.withEndpoint_self right target (Fibre.ofEndpoint budget parameterAt parameterLower parameterUpper
        atLeastTwo))
  have originalSame : terminal.original = last := (congrArg Fibre.original terminalSame).trans
    (Fibre.ofOriginal_original budget parameterAt parameterLower parameterUpper atLeastTwo right last)
  ofTrace budget parameterAt parameterLower left right first last source
    (Fibre.ofOriginal_original budget parameterAt parameterLower parameterUpper atLeastTwo left first)
    trace endpoint originalSame

/-- The original automatic endpoint transport retains its selected dyadic sample word. -/
theorem ofFrames_targets (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      Gaussian.Norm.Basic.normSq (parameterAt time) ≤ budget.upper)
    (coefficient : Fraction.Rational) (nonnegative : 0 ≤ coefficient)
    (variation : ∀ first last, (0 ≤ first ∧ first ≤ 1) → (0 ≤ last ∧ last ≤ 1) →
      Gaussian.Norm.Basic.normSq (parameterAt first - parameterAt last) ≤ coefficient * (first - last) ^ 2)
    (atLeastTwo : 2 ≤ degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter)
    (first : Frame.Realization (parameterAt left.parameter) degree)
    (last : Frame.Realization (parameterAt right.parameter) degree) (minimumDepth : Nat := 0) :
    (ofFrames budget parameterAt parameterLower parameterUpper coefficient nonnegative variation atLeastTwo
      left right ordered first last minimumDepth).trace.targets =
      ClearSheetContinuation.Subdivision.dyadicTargets
        (Nat.max minimumDepth (budget.depth coefficient left right)) left right := by
  let source := Fibre.ofOriginal budget parameterAt parameterLower parameterUpper atLeastTwo left first
  let target := Fibre.ofOriginal budget parameterAt parameterLower parameterUpper atLeastTwo right last
  let make := Fibre.withEndpoint right target (Fibre.ofEndpoint budget parameterAt parameterLower
    parameterUpper atLeastTwo)
  change (budget.traceOfQuadratic parameterAt parameterLower parameterUpper coefficient nonnegative variation
    atLeastTwo left right ordered source make minimumDepth).targets = _
  exact budget.traceOfQuadratic_targets parameterAt parameterLower parameterUpper coefficient nonnegative
    variation atLeastTwo left right ordered source make minimumDepth

/-- The original automatic endpoint transport's retained trace length recovers its same selected subdivision depth. -/
theorem ofFrames_binaryDepth (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      Gaussian.Norm.Basic.normSq (parameterAt time) ≤ budget.upper)
    (coefficient : Fraction.Rational) (nonnegative : 0 ≤ coefficient)
    (variation : ∀ first last, (0 ≤ first ∧ first ≤ 1) → (0 ≤ last ∧ last ≤ 1) →
      Gaussian.Norm.Basic.normSq (parameterAt first - parameterAt last) ≤ coefficient * (first - last) ^ 2)
    (atLeastTwo : 2 ≤ degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter)
    (first : Frame.Realization (parameterAt left.parameter) degree)
    (last : Frame.Realization (parameterAt right.parameter) degree) (minimumDepth : Nat := 0) :
    (ofFrames budget parameterAt parameterLower parameterUpper coefficient nonnegative variation atLeastTwo
      left right ordered first last minimumDepth).binaryDepth =
      Nat.max minimumDepth (budget.depth coefficient left right) := by
  let source := Fibre.ofOriginal budget parameterAt parameterLower parameterUpper atLeastTwo left first
  let target := Fibre.ofOriginal budget parameterAt parameterLower parameterUpper atLeastTwo right last
  let make := Fibre.withEndpoint right target (Fibre.ofEndpoint budget parameterAt parameterLower
    parameterUpper atLeastTwo)
  change (budget.traceOfQuadratic parameterAt parameterLower parameterUpper coefficient nonnegative variation
    atLeastTwo left right ordered source make minimumDepth).binaryDepth = _
  exact budget.traceOfQuadratic_binaryDepth parameterAt parameterLower parameterUpper coefficient nonnegative
    variation atLeastTwo left right ordered source make minimumDepth

end Transport

end Purelib.RootIsolation.Power.Frame.Preparation.Budget
