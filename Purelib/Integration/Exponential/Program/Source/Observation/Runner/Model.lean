module

public import Purelib.Integration.Exponential.Program.Source.Observation.Runner
public import Purelib.Integration.Program.Gaussian.CCL.Replay.Observation.Receipt.Cache

/-!
# Original exponential model receipts

A receipt retains the selected Taylor geometry and cached model of its original
retained program. Finite acquisition, ordered occurrence recording and cache
reuse belong to the shared observation receipt cache.
-/

public section

namespace Purelib.Integration.Exponential.Program.Source.Observation.Runner.Model

open Purelib.Computation.Query
open Purelib.Data.Nat.Schedule
open Purelib.Integration.Exponential
open Purelib.Integration.Program.Gaussian
open Purelib.Integration.Program.Gaussian.CCL
open Purelib.Integration.Program.Gaussian.CCL.Replay
open Purelib.Integration.Program.Gaussian.CCL.Replay.Observation
open Purelib.Integration.Program.Gaussian.CCL.Replay.Observation.Receipt
open Purelib.CCL.Progressive.IntegrationReplay

set_option genInjectivity false in
/-- A returned original model together with its exact retained program and requested index. -/
structure Receipt {policy : Geometry.Policy} {schedule : PositiveStride} {extraDepth : Nat}
    (retained : Program.Retained policy schedule extraDepth) where
  /-- The reported original stage index. -/ index : Nat
  /-- The actual selected Taylor geometry. -/ selection : Selection index
  /-- The selection comes from this retained original program. -/ selection_eq :
    selection = retained.selection index
  /-- The actual returned cached model. -/ model : Cached.Basic.CachedModel
  /-- The returned model is the original retained program stage at that index. -/ model_eq :
    model = retained.program.stage index

/-- Read the original selected geometry and its cached model once at the displayed index. -/
@[expose] def originalReply {policy : Geometry.Policy} {schedule : PositiveStride} {extraDepth : Nat}
    (retained : Program.Retained policy schedule extraDepth) (index : Nat) : Receipt retained :=
  let selected := retained.selectedStage index
  ⟨index, selected.selection, selected.selection_eq, selected.model, selected.model_eq⟩

/-- The original program and complete selection-bearing receipts as a certified indexed source. -/
@[expose] def receiptSource {policy : Geometry.Policy} {schedule : PositiveStride} {extraDepth : Nat}
    (retained : Program.Retained policy schedule extraDepth) :
    Program.Certified.Source Cached.Basic.CachedModel (Receipt retained) :=
  ⟨retained.program.stage, Receipt.index, Receipt.model, Receipt.model_eq⟩

/-- Retain the original indexed receipt source with its exact cached-program owner. -/
@[expose] def modelSource {policy : Geometry.Policy} {schedule : PositiveStride} {extraDepth : Nat}
    (retained : Program.Retained policy schedule extraDepth) :
    Purelib.Integration.Program.Gaussian.CCL.Replay.Observation.Receipt.Source
      retained.program (Receipt retained) :=
  ⟨receiptSource retained, rfl⟩

/-- A returned receipt is determined by its original retained stage index. -/
theorem Receipt.eq_of_index {policy : Geometry.Policy} {schedule : PositiveStride} {extraDepth : Nat}
    {retained : Program.Retained policy schedule extraDepth} (first second : Receipt retained)
    (same : first.index = second.index) : first = second := by
  cases first with
  | mk firstIndex firstSelection firstSelectionEq firstModel firstModelEq =>
    cases second with
    | mk secondIndex secondSelection secondSelectionEq secondModel secondModelEq =>
      cases same
      have selectionSame := firstSelectionEq.trans secondSelectionEq.symm
      cases selectionSame
      have modelSame := firstModelEq.trans secondModelEq.symm
      cases modelSame
      rfl

/-- Original model replies complete the finite observation with its actual final read state.

The original receipt factory supplies each missing stage. Successful read
correspondence identifies the observation while retaining the same final
bank and ordered occurrences; no acquisition is repeated for its certificate. -/
theorem computationUsing_run_original {policy : Geometry.Policy} {schedule : PositiveStride} {extraDepth : Nat}
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (retained : Program.Retained policy schedule extraDepth) {initial : List (Receipt retained)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Receipt retained)))
    (request : CertifiedProgram.Request) (count : Nat)
    (state : Cache.ReadState (modelSource retained) initial InnerQuery InnerReply)
    (oracle : OuterQuery → OuterReply)
    (answer : ∀ index, ∃ trace,
      ((forward index).run oracle).value = .ok ⟨some (originalReply retained index), trace⟩) :
    ∃ final, ((Basic.computationUsing (control retained.program) request count
      (Cache.readRecordedUsing (modelSource retained) forward) state).run oracle).value =
        .ok (.ok (Record.record retained.program request count).observation, final) := by
  have total : ∀ (index : Nat) (current : Cache.ReadState (modelSource retained) initial InnerQuery InnerReply),
      ∃ (model : Cached.Basic.CachedModel)
        (next : Cache.ReadState (modelSource retained) initial InnerQuery InnerReply),
        ((Cache.readRecordedUsing (modelSource retained) forward index current).run oracle).value =
          .ok (model, next) := by
    intro index current
    apply Cache.readRecordedUsing_run_total (modelSource retained) forward oracle index current
    obtain ⟨trace, returned⟩ := answer index
    exact ⟨originalReply retained index, trace, rfl, returned⟩
  obtain ⟨value, final, returned⟩ := Cache.observationUsing_run_total (control retained.program)
    (Cache.readRecordedUsing (modelSource retained) forward) oracle total request count state
  have correspondence := Cache.computationUsing_run_corresponds (modelSource retained) forward
    request count state oracle value final returned
  have same := correspondence.1.trans (Record.record retained.program request count).value_eq
  refine ⟨final, ?_⟩
  rw [← same]
  exact returned

end Purelib.Integration.Exponential.Program.Source.Observation.Runner.Model

end
