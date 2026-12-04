module

public import Purelib.Integration.Program.Gaussian.CCL.Replay.Observation.Receipt.Cache.Read
import Purelib.Integration.Program.Gaussian.CCL.Replay.Observation.Basic

/-!
# Agreement of finite cached model executions

Paired readers retain the same actual acquired receipts and read state. The
finite observation follows those shared results through its original control,
including conditional second reads, pending bits and stopping failures.
-/

public section

namespace Purelib.Integration.Program.Gaussian.CCL.Replay.Observation.Receipt.Cache

open Purelib.Computation.Query
open Purelib.Approximation.Gaussian.Process
open Purelib.Approximation.Gaussian.Process.Recipe (Cursor)
open Purelib.Approximation.Gaussian.Enclosure.Ball.Data (BallData)
open Purelib.Data.Rat
open Purelib.Data.CCL.Encoding
open Purelib.Data.CCL.Transducer
open Purelib.Data.CCL.Transducer.Replay (Failure)
open Purelib.Integration.Program.Gaussian
open Purelib.Integration.Program.Gaussian.CCL
open Purelib.Integration.Program.Gaussian.CCL.Replay
open Purelib.Integration.Program.Gaussian.CCL.Replay.Observation
open Purelib.Integration.Program.Gaussian.CCL.Replay.Observation.Basic (computationUsing)
open Purelib.CCL.Progressive.IntegrationReplay

/-- Matching acquired receipts and inner exchanges preserve the actual returned read state.

A hit reuses the same retained receipt. Only a miss needs the supplied
agreement, whose receipt and exchange trace are those returned by both calls. -/
theorem readRecordedUsing_run_pair {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply OtherQuery OtherReply InnerQuery InnerReply Error OtherError : Type}
    (source : Receipt.Source program Item) {initial : List Item}
    (first : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option Item))
    (second : Nat → CheckedRecording OtherQuery OtherReply InnerQuery InnerReply OtherError (Option Item))
    (oracle : OuterQuery → OuterReply) (otherOracle : OtherQuery → OtherReply)
    (index : Nat) (state : ReadState source initial InnerQuery InnerReply)
    (answer : Program.Certified.Cache.find source.val index state.bank = none →
      ∃ receipt trace, source.val.index receipt = index ∧
        ((first index).run oracle).value = .ok ⟨some receipt, trace⟩ ∧
        ((second index).run otherOracle).value = .ok ⟨some receipt, trace⟩) :
    ∃ model next,
      ((readRecordedUsing source first index state).run oracle).value = .ok (model, next) ∧
      ((readRecordedUsing source second index state).run otherOracle).value = .ok (model, next) := by
  have acquired : ∃ acquired trace,
      ((acquireRecordedUsing source state.bank first index).run oracle).value = .ok ⟨.ok acquired, trace⟩ ∧
      ((acquireRecordedUsing source state.bank second index).run otherOracle).value = .ok ⟨.ok acquired, trace⟩ := by
    cases found : Program.Certified.Cache.find source.val index state.bank with
    | some receipt =>
        refine ⟨⟨receipt.val, receipt.property.1, state.bank, ⟨[], rfl⟩, receipt.property.2⟩, [], ?_, ?_⟩
        · exact (acquireRecordedUsing_hit source state.bank first index receipt found oracle).1
        · exact (acquireRecordedUsing_hit source state.bank second index receipt found otherOracle).1
    | none =>
        obtain ⟨receipt, trace, same, returned, otherReturned⟩ := answer found
        refine ⟨⟨receipt, same, receipt :: state.bank, ⟨[receipt], rfl⟩, List.Mem.head state.bank⟩,
          trace, ?_, ?_⟩
        · unfold acquireRecordedUsing
          rw [found, CheckedRecording.map_run_value, returned]
          dsimp only
          rw [dite_eq_left same]
        · unfold acquireRecordedUsing
          rw [found, CheckedRecording.map_run_value, otherReturned]
          dsimp only
          rw [dite_eq_left same]
  obtain ⟨receipt, trace, returned, otherReturned⟩ := acquired
  refine ⟨source.val.model receipt.receipt,
    state.recordAcquired index receipt (state.exchanges ++ trace), ?_, ?_⟩
  · rw [readRecordedUsing, Protocol.map_run_value, returned]
    rfl
  · rw [readRecordedUsing, Protocol.map_run_value, otherReturned]
    rfl

/-- Paired successful model reads give the same cursor observation and actual next state. -/
private theorem cursorObserveUsing_run_pair
    {Question Reply OtherQuestion OtherReply State Error OtherError : Type} (control : Control)
    (first : Nat → State → Protocol Question Reply (Except Error (Cached.Basic.CachedModel × State)))
    (second : Nat → State → Protocol OtherQuestion OtherReply (Except OtherError (Cached.Basic.CachedModel × State)))
    (oracle : Question → Reply) (otherOracle : OtherQuestion → OtherReply)
    (total : ∀ index state, ∃ model next,
      ((first index state).run oracle).value = .ok (model, next) ∧
      ((second index state).run otherOracle).value = .ok (model, next))
    (cursor : Cursor) (target : Fraction.Rational) (state : State) :
    ∃ result next,
      ((Cursor.observeUsing control first cursor target state).run oracle).value = .ok (result, next) ∧
      ((Cursor.observeUsing control second cursor target state).run otherOracle).value = .ok (result, next) := by
  obtain ⟨model, next, returned, otherReturned⟩ := total (cursor.refined control target).index state
  let refined := cursor.refined control target
  let ball := (validate control refined.index model).map fun reading =>
    refined.recipe.transform (BallData.ofBall reading.ball)
  let result : Except Failure (Cursor × BallData) := match ball with
    | .error error => .error (.source error)
    | .ok value => (Replay.Check.checkedBall refined.index target value).map fun checked => (refined, checked)
  refine ⟨result, next, ?_, ?_⟩
  · simp only [Cursor.observeUsing, Recipe.ballUsing, readUsing, Protocol.map_run_value, returned, Except.map]
    rfl
  · simp only [Cursor.observeUsing, Recipe.ballUsing, readUsing, Protocol.map_run_value, otherReturned, Except.map]
    rfl

/-- Paired readers take the same controller branch and any same conditional second read. -/
private theorem controllerUsing_run_pair
    {Question Reply OtherQuestion OtherReply State Error OtherError : Type} (control : Control)
    (first : Nat → State → Protocol Question Reply (Except Error (Cached.Basic.CachedModel × State)))
    (second : Nat → State → Protocol OtherQuestion OtherReply (Except OtherError (Cached.Basic.CachedModel × State)))
    (oracle : Question → Reply) (otherOracle : OtherQuestion → OtherReply)
    (total : ∀ index state, ∃ model next,
      ((first index state).run oracle).value = .ok (model, next) ∧
      ((second index state).run otherOracle).value = .ok (model, next))
    (mode : Replay.Mode) (state : State) :
    ∃ result next,
      ((Replay.Controller.stepUsing control first mode state).run oracle).value = .ok (result, next) ∧
      ((Replay.Controller.stepUsing control second mode state).run otherOracle).value = .ok (result, next) := by
  cases mode with
  | initial cursor =>
      obtain ⟨observed, next, returned, otherReturned⟩ := cursorObserveUsing_run_pair control first second oracle
        otherOracle total cursor Emission.Initial.Budget.initialRadiusSq state
      refine ⟨observed.map (fun (cursor, ball) => Replay.Emission.Step.initialAfter control cursor ball),
        next, ?_, ?_⟩
      · simp only [Replay.Controller.stepUsing, Protocol.map_run_value, returned, Except.map, -eq_self, -iff_self]
        rfl
      · simp only [Replay.Controller.stepUsing, Protocol.map_run_value, otherReturned, Except.map, -eq_self, -iff_self]
        rfl
  | low count cursor =>
      obtain ⟨observed, next, returned, otherReturned⟩ := cursorObserveUsing_run_pair control first second oracle
        otherOracle total cursor Emission.Initial.Budget.initialRadiusSq state
      refine ⟨observed.bind (fun (cursor, ball) => Replay.Emission.Step.lowAfter control count cursor ball),
        next, ?_, ?_⟩
      · simp only [Replay.Controller.stepUsing, Protocol.map_run_value, returned, Except.map, -eq_self, -iff_self]
        rfl
      · simp only [Replay.Controller.stepUsing, Protocol.map_run_value, otherReturned, Except.map, -eq_self, -iff_self]
        rfl
  | loop kind count cursor domain =>
      obtain ⟨observed, next, returned, otherReturned⟩ := cursorObserveUsing_run_pair control first second oracle
        otherOracle total cursor domain.target state
      refine ⟨observed.bind (fun (cursor, ball) => Replay.Emission.Step.loopAfter control kind count cursor ball),
        next, ?_, ?_⟩
      · simp only [Replay.Controller.stepUsing, Protocol.map_run_value, returned, Except.map, -eq_self, -iff_self]
        rfl
      · simp only [Replay.Controller.stepUsing, Protocol.map_run_value, otherReturned, Except.map, -eq_self, -iff_self]
        rfl
  | residual cursor count upper =>
      obtain ⟨observed, next, returned, otherReturned⟩ := cursorObserveUsing_run_pair control first second oracle
        otherOracle total cursor (Padding.Residual.paddingTarget (count + 1) / 6) state
      cases observed with
      | error failure =>
          refine ⟨.error failure, next, ?_, ?_⟩
          · simp only [Replay.Controller.stepUsing, Protocol.bind_run_value, returned, Protocol.pure,
              -eq_self, -iff_self]
            rfl
          · simp only [Replay.Controller.stepUsing, Protocol.bind_run_value, otherReturned, Protocol.pure,
              -eq_self, -iff_self]
            rfl
      | ok pair =>
          obtain ⟨nextCursor, ball⟩ := pair
          cases decision : Replay.Controller.residualDecision control count upper nextCursor ball with
          | inl emission =>
              refine ⟨.ok emission, next, ?_, ?_⟩
              · simp only [Replay.Controller.stepUsing, Protocol.bind_run_value, returned, decision, Protocol.pure,
                  -eq_self, -iff_self]
                rfl
              · simp only [Replay.Controller.stepUsing, Protocol.bind_run_value, otherReturned, decision, Protocol.pure,
                  -eq_self, -iff_self]
                rfl
          | inr pair =>
              obtain ⟨inverse, domain⟩ := pair
              obtain ⟨observed, final, after, otherAfter⟩ := cursorObserveUsing_run_pair control first second oracle
                otherOracle total inverse domain.target next
              refine ⟨observed.bind (fun (cursor, ball) =>
                Replay.Emission.Step.loopAfter control .loop count cursor ball), final, ?_, ?_⟩
              · simp only [Replay.Controller.stepUsing, Protocol.bind_run_value, returned, decision,
                  Protocol.map_run_value, after, Except.map, -eq_self, -iff_self]
                rfl
              · simp only [Replay.Controller.stepUsing, Protocol.bind_run_value, otherReturned, decision,
                  Protocol.map_run_value, otherAfter, Except.map, -eq_self, -iff_self]
                rfl

/-- Paired readers preserve one finite next-bit result, including the shared pending word. -/
private theorem nextBitUsing_run_pair
    {Question Reply OtherQuestion OtherReply State Error OtherError : Type} (control : Control)
    (first : Nat → State → Protocol Question Reply (Except Error (Cached.Basic.CachedModel × State)))
    (second : Nat → State → Protocol OtherQuestion OtherReply (Except OtherError (Cached.Basic.CachedModel × State)))
    (oracle : Question → Reply) (otherOracle : OtherQuestion → OtherReply)
    (total : ∀ index state, ∃ model next,
      ((first index state).run oracle).value = .ok (model, next) ∧
      ((second index state).run otherOracle).value = .ok (model, next))
    (machine : Replay.Machine) (state : State) :
    ∃ result next,
      ((Replay.Machine.nextBitUsing control first machine state).run oracle).value = .ok (result, next) ∧
      ((Replay.Machine.nextBitUsing control second machine state).run otherOracle).value = .ok (result, next) := by
  cases pending : machine.pending with
  | nil =>
      obtain ⟨emission, next, returned, otherReturned⟩ := controllerUsing_run_pair control first second oracle
        otherOracle total machine.mode state
      refine ⟨emission.bind (Replay.Machine.Consume.consume machine.emitted), next, ?_, ?_⟩
      · simp only [Replay.Machine.nextBitUsing, pending, Protocol.map_run_value, returned, Except.map,
          -eq_self, -iff_self]
        rfl
      · simp only [Replay.Machine.nextBitUsing, pending, Protocol.map_run_value, otherReturned, Except.map,
          -eq_self, -iff_self]
        rfl
  | cons bit rest =>
      refine ⟨.ok ⟨machine.mode, machine.emitted ++ [bit], rest⟩, state, ?_, ?_⟩
      · simp only [Replay.Machine.nextBitUsing, pending, Protocol.pure, -eq_self, -iff_self]
        rfl
      · simp only [Replay.Machine.nextBitUsing, pending, Protocol.pure, -eq_self, -iff_self]
        rfl

/-- Natural-number induction preserves paired finite advances and their same actual final state. -/
private theorem advanceUsing_run_pair
    {Question Reply OtherQuestion OtherReply State Error OtherError : Type} (control : Control)
    (first : Nat → State → Protocol Question Reply (Except Error (Cached.Basic.CachedModel × State)))
    (second : Nat → State → Protocol OtherQuestion OtherReply (Except OtherError (Cached.Basic.CachedModel × State)))
    (oracle : Question → Reply) (otherOracle : OtherQuestion → OtherReply)
    (total : ∀ index state, ∃ model next,
      ((first index state).run oracle).value = .ok (model, next) ∧
      ((second index state).run otherOracle).value = .ok (model, next))
    (count : Nat) (machine : Replay.Machine) (state : State) :
    ∃ result next,
      ((Replay.Machine.advanceUsing control first count machine state).run oracle).value = .ok (result, next) ∧
      ((Replay.Machine.advanceUsing control second count machine state).run otherOracle).value =
        .ok (result, next) := by
  induction count generalizing machine state with
  | zero => exact ⟨.ok machine, state, rfl, rfl⟩
  | succ count ih =>
      obtain ⟨result, next, returned, otherReturned⟩ := nextBitUsing_run_pair control first second oracle
        otherOracle total machine state
      cases result with
      | error failure =>
          refine ⟨.error failure, next, ?_, ?_⟩
          · simp only [Replay.Machine.advanceUsing, Protocol.bind_run_value, returned, Protocol.pure,
              -eq_self, -iff_self]
            rfl
          · simp only [Replay.Machine.advanceUsing, Protocol.bind_run_value, otherReturned, Protocol.pure,
              -eq_self, -iff_self]
            rfl
      | ok nextMachine =>
          obtain ⟨result, final, after, otherAfter⟩ := ih nextMachine next
          refine ⟨result, final, ?_, ?_⟩
          · simp only [Replay.Machine.advanceUsing, Protocol.bind_run_value, returned, after, -eq_self, -iff_self]
            rfl
          · simp only [Replay.Machine.advanceUsing, Protocol.bind_run_value, otherReturned, otherAfter,
              -eq_self, -iff_self]
            rfl

/-- Paired correct model reads preserve the complete finite observation result and actual final state.

Both executions follow the same original control and bit count. Their model
acquisitions may use different outer protocols and transport error types;
the premise identifies each actual model and next state, not a rerun used to
manufacture a receipt or bank certificate. -/
theorem computationUsing_run_pair
    {Question Reply OtherQuestion OtherReply State Error OtherError : Type} (control : Control)
    (first : Nat → State → Protocol Question Reply (Except Error (Cached.Basic.CachedModel × State)))
    (second : Nat → State → Protocol OtherQuestion OtherReply (Except OtherError (Cached.Basic.CachedModel × State)))
    (oracle : Question → Reply) (otherOracle : OtherQuestion → OtherReply)
    (total : ∀ index state, ∃ model next,
      ((first index state).run oracle).value = .ok (model, next) ∧
      ((second index state).run otherOracle).value = .ok (model, next))
    (request : CertifiedProgram.Request) (count : Nat) (state : State) :
    ∃ result next,
      ((computationUsing control request count first state).run oracle).value = .ok (result, next) ∧
      ((computationUsing control request count second state).run otherOracle).value = .ok (result, next) := by
  obtain ⟨model, next, returned, otherReturned⟩ := total (selectedIndex control request) state
  cases checked : validate control (selectedIndex control request) model with
  | error invalid =>
      refine ⟨.error (.source invalid), next, ?_, ?_⟩
      · simp only [computationUsing, requestReadingUsing, readUsing, Protocol.bind_run_value, Protocol.map_run_value,
          returned, Except.map, checked, Protocol.pure, -eq_self, -iff_self]
        rfl
      · simp only [computationUsing, requestReadingUsing, readUsing, Protocol.bind_run_value, Protocol.map_run_value,
          otherReturned, Except.map, checked, Protocol.pure, -eq_self, -iff_self]
        rfl
  | ok selected =>
      obtain ⟨machine, final, after, otherAfter⟩ := advanceUsing_run_pair control first second oracle otherOracle total
        count (.initial selected.index) next
      refine ⟨machine.map (fun value => ⟨selected, value⟩), final, ?_, ?_⟩
      · simp only [computationUsing, requestReadingUsing, readUsing, Protocol.bind_run_value, Protocol.map_run_value,
          returned, Except.map, checked, after, -eq_self, -iff_self]
        rfl
      · simp only [computationUsing, requestReadingUsing, readUsing, Protocol.bind_run_value, Protocol.map_run_value,
          otherReturned, Except.map, checked, otherAfter, -eq_self, -iff_self]
        rfl

end Purelib.Integration.Program.Gaussian.CCL.Replay.Observation.Receipt.Cache

end
