module

import Purelib.Data.List.Map
public import Purelib.Integration.Program.Gaussian.CCL.Replay.Observation.Receipt.Cache.Read

/-!
# Finite cached model replay and its actual receipt occurrences

The original cached program controls selected readings and finite replay.
Its checked source view supplies actual indexed receipts. The returned bank,
ordered receipt occurrences and forwarded exchanges are retained by the same
execution; replay supplies its correspondence certificate without reacquisition.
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
open Purelib.Data.List

/-- A successful cursor replay returns the direct observation and its ordered model occurrence.

The actual receipt remains in the extended bank. Projecting its model gives
exactly the direct cursor execution's trace, including the earlier log. -/
theorem cursorObserveUsing_replay_transition {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (retained : Receipt.Source program Item) {initial : List (Item)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Item)))
    (cursor : Cursor) (target : Fraction.Rational)
    (state : ReadState retained initial InnerQuery InnerReply) (input rest : Basic.Trace OuterQuery OuterReply)
    (observed : Except Failure (Cursor × BallData))
    (next : ReadState retained initial InnerQuery InnerReply)
    (success : (Cursor.observeUsing (control program)
      (readRecordedUsing retained forward) cursor target state).replay input = .ok (.ok (observed, next), rest)) :
    ∃ receipt : Item,
      let index := (cursor.refined (control program) target).index
      retained.val.index receipt = index ∧ retained.val.model receipt = program.stage index ∧ receipt ∈ next.bank ∧
        next.occurrences = state.occurrences ++ [⟨index, receipt⟩] ∧
        (∃ added, next.bank = added ++ state.bank) ∧
        (∃ exchanges, next.exchanges = state.exchanges ++ exchanges) ∧
        observed = ((Cursor.observe (control program) cursor target).run program.stage).value ∧
        next.occurrences.map (fun entry => (⟨entry.query, retained.val.model entry.reply⟩ :
          Basic.Exchange Nat Cached.Basic.CachedModel)) =
          state.occurrences.map (fun entry => (⟨entry.query, retained.val.model entry.reply⟩ :
            Basic.Exchange Nat Cached.Basic.CachedModel)) ++
          ((Cursor.observe (control program) cursor target).run program.stage).trace := by
  let index := (cursor.refined (control program) target).index
  simp only [Cursor.observeUsing, Recipe.ballUsing, readUsing,
    Protocol.map, Protocol.bind, Protocol.pure] at success
  cases actual : (readRecordedUsing retained forward index state).replay input with
  | error error => rw [actual] at success; cases success
  | ok pair =>
      cases pair with
      | mk result remaining =>
          cases result with
          | error error => rw [actual] at success; cases success
          | ok pair =>
              cases pair with
              | mk model updated =>
                  rw [actual] at success
                  simp only [Except.map] at success
                  have same := Except.ok.inj (congrArg Prod.fst (Except.ok.inj success))
                  have observedEq := congrArg Prod.fst same
                  have stateEq := congrArg Prod.snd same
                  cases stateEq
                  obtain ⟨receipt, indexEq, modelEq, member, occurrences, stageEq, bank, exchanges⟩ :=
                    readRecordedUsing_replay_success retained forward index state input remaining model next actual
                  refine ⟨receipt, indexEq, modelEq.trans stageEq, member, occurrences, bank, exchanges, ?_, ?_⟩
                  · rw [stageEq] at observedEq
                    exact observedEq.symm
                  · rw [occurrences, Map.map_append]
                    rw [Cursor.observe, Protocol.map_run_trace, Recipe.ball_trace]
                    simp only [List.map_cons, List.map_nil, modelEq, stageEq]
                    rfl

/-- A successful cursor replay extends the incoming state without discarding its retained data. -/
theorem cursorObserveUsing_replay_extends {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (retained : Receipt.Source program Item) {initial : List (Item)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Item)))
    (cursor : Cursor) (target : Fraction.Rational)
    (state : ReadState retained initial InnerQuery InnerReply) (input rest : Basic.Trace OuterQuery OuterReply)
    (observed : Except Failure (Cursor × BallData))
    (next : ReadState retained initial InnerQuery InnerReply)
    (success : (Cursor.observeUsing (control program)
      (readRecordedUsing retained forward) cursor target state).replay input = .ok (.ok (observed, next), rest)) :
    state.Extends next := by
  obtain ⟨receipt, _, _, _, occurrences, bank, exchanges, _, _⟩ :=
    cursorObserveUsing_replay_transition retained forward cursor target state input rest observed next success
  exact ⟨bank, ⟨[⟨(cursor.refined (control program) target).index, receipt⟩], occurrences⟩, exchanges⟩

/-- Mapping a successful replay's value preserves a proved extension of its actual read state. -/
private theorem mapReplayExtends {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error Value Result : Type}
    {retained : Receipt.Source program Item} {initial : List (Item)}
    (state : ReadState retained initial InnerQuery InnerReply)
    (computation : Protocol OuterQuery OuterReply
      (Except Error (Value × ReadState retained initial InnerQuery InnerReply)))
    (transform : Value → Result)
    (preserves : ∀ input rest value next,
      computation.replay input = .ok (.ok (value, next), rest) → state.Extends next)
    (input rest : Basic.Trace OuterQuery OuterReply) (value : Result)
    (next : ReadState retained initial InnerQuery InnerReply)
    (success : (computation.map fun result => result.map fun (value, updated) => (transform value, updated)).replay
      input = .ok (.ok (value, next), rest)) : state.Extends next := by
  simp only [Protocol.map, Protocol.bind, Protocol.pure] at success
  cases actual : computation.replay input with
  | error error => rw [actual] at success; cases success
  | ok pair =>
      cases pair with
      | mk result remaining =>
          cases result with
          | error error => rw [actual] at success; cases success
          | ok pair =>
              cases pair with
              | mk returned updated =>
                  rw [actual] at success
                  simp only [Except.map] at success
                  have same := Except.ok.inj (congrArg Prod.fst (Except.ok.inj success))
                  have stateEq := congrArg Prod.snd same
                  cases stateEq
                  exact preserves input remaining returned next actual

/-- A transformed cursor replay retains its actual incoming bank and ordered logs. -/
private theorem cursorMapReplayExtends {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error Result : Type}
    (retained : Receipt.Source program Item) {initial : List (Item)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Item)))
    (cursor : Cursor) (target : Fraction.Rational) (state : ReadState retained initial InnerQuery InnerReply)
    (transform : Except Failure (Cursor × BallData) → Result)
    (input rest : Basic.Trace OuterQuery OuterReply) (value : Result)
    (next : ReadState retained initial InnerQuery InnerReply)
    (success : ((Cursor.observeUsing (control program) (readRecordedUsing retained forward)
      cursor target state).map fun result => result.map fun (observed, updated) =>
        (transform observed, updated)).replay input = .ok (.ok (value, next), rest)) : state.Extends next := by
  apply mapReplayExtends state _ transform _ input rest value next success
  intro input rest observed next actual
  exact cursorObserveUsing_replay_extends retained forward cursor target state input rest observed next actual

/-- A transformed cursor replay agrees with the direct transformed value and model occurrences. -/
private theorem cursorMapReplayCorresponds {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error Result : Type}
    (retained : Receipt.Source program Item) {initial : List (Item)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Item)))
    (cursor : Cursor) (target : Fraction.Rational) (state : ReadState retained initial InnerQuery InnerReply)
    (transform : Except Failure (Cursor × BallData) → Result)
    (input rest : Basic.Trace OuterQuery OuterReply) (value : Result)
    (next : ReadState retained initial InnerQuery InnerReply)
    (success : ((Cursor.observeUsing (control program) (readRecordedUsing retained forward)
      cursor target state).map fun result => result.map fun (observed, updated) =>
        (transform observed, updated)).replay input = .ok (.ok (value, next), rest)) :
    value = (((Cursor.observe (control program) cursor target).map transform).run
      program.stage).value ∧
    next.occurrences.map (fun entry => (⟨entry.query, retained.val.model entry.reply⟩ :
      Basic.Exchange Nat Cached.Basic.CachedModel)) =
      state.occurrences.map (fun entry => (⟨entry.query, retained.val.model entry.reply⟩ :
        Basic.Exchange Nat Cached.Basic.CachedModel)) ++
      (((Cursor.observe (control program) cursor target).map transform).run program.stage).trace := by
  simp only [Protocol.map, Protocol.bind, Protocol.pure] at success
  cases actual : (Cursor.observeUsing (control program) (readRecordedUsing retained forward)
      cursor target state).replay input with
  | error error => rw [actual] at success; cases success
  | ok pair =>
      cases pair with
      | mk result remaining =>
          cases result with
          | error error => rw [actual] at success; cases success
          | ok pair =>
              cases pair with
              | mk observed updated =>
                  rw [actual] at success
                  simp only [Except.map] at success
                  have same := Except.ok.inj (congrArg Prod.fst (Except.ok.inj success))
                  have valueEq := congrArg Prod.fst same
                  have stateEq := congrArg Prod.snd same
                  cases stateEq
                  obtain ⟨_, _, _, _, _, _, _, observedEq, traceEq⟩ :=
                    cursorObserveUsing_replay_transition retained forward cursor target state input remaining
                      observed next actual
                  constructor
                  · rw [Protocol.map_run_value, ← observedEq]
                    exact valueEq.symm
                  · rw [Protocol.map_run_trace]
                    exact traceEq

/-- A successful controller replay returns the direct value and its ordered model occurrences.

The residual branch retains the first observation and performs its second
observation only when the same direct decision selects the inverse branch. -/
theorem controllerStepUsing_replay_corresponds {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (retained : Receipt.Source program Item) {initial : List (Item)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Item)))
    (mode : Replay.Mode) (state : ReadState retained initial InnerQuery InnerReply)
    (input rest : Basic.Trace OuterQuery OuterReply) (value : Except Failure Replay.Emission)
    (next : ReadState retained initial InnerQuery InnerReply)
    (success : (Replay.Controller.stepUsing (control program) (readRecordedUsing retained forward)
      mode state).replay input = .ok (.ok (value, next), rest)) :
    value = ((Replay.Controller.step (control program) mode).run program.stage).value ∧
    next.occurrences.map (fun entry => (⟨entry.query, retained.val.model entry.reply⟩ :
      Basic.Exchange Nat Cached.Basic.CachedModel)) =
      state.occurrences.map (fun entry => (⟨entry.query, retained.val.model entry.reply⟩ :
        Basic.Exchange Nat Cached.Basic.CachedModel)) ++
      ((Replay.Controller.step (control program) mode).run program.stage).trace := by
  cases mode with
  | initial cursor =>
      change ((Cursor.observeUsing (control program) (readRecordedUsing retained forward) cursor
        Emission.Initial.Budget.initialRadiusSq state).map fun result => result.map fun (observed, updated) =>
          (observed.map fun (cursor, ball) => Replay.Emission.Step.initialAfter (control program) cursor ball,
            updated)).replay input = _ at success
      simpa only [Replay.Controller.step, Replay.Controller.initialStep] using
        cursorMapReplayCorresponds retained forward cursor Emission.Initial.Budget.initialRadiusSq state
          (fun observed => observed.map fun (cursor, ball) =>
            Replay.Emission.Step.initialAfter (control program) cursor ball) input rest value next success
  | low count cursor =>
      change ((Cursor.observeUsing (control program) (readRecordedUsing retained forward) cursor
        Emission.Initial.Budget.initialRadiusSq state).map fun result => result.map fun (observed, updated) =>
          (observed.bind fun (cursor, ball) =>
            Replay.Emission.Step.lowAfter (control program) count cursor ball, updated)).replay
              input = _ at success
      simpa only [Replay.Controller.step, Replay.Controller.lowStep] using
        cursorMapReplayCorresponds retained forward cursor Emission.Initial.Budget.initialRadiusSq state
          (fun observed => observed.bind fun (cursor, ball) =>
            Replay.Emission.Step.lowAfter (control program) count cursor ball) input rest value next success
  | loop kind count cursor domain =>
      change ((Cursor.observeUsing (control program) (readRecordedUsing retained forward) cursor
        domain.target state).map fun result => result.map fun (observed, updated) =>
          (observed.bind fun (cursor, ball) =>
            Replay.Emission.Step.loopAfter (control program) kind count cursor ball, updated)).replay
              input = _ at success
      simpa only [Replay.Controller.step, Replay.Controller.loopStep] using
        cursorMapReplayCorresponds retained forward cursor domain.target state
          (fun observed => observed.bind fun (cursor, ball) =>
            Replay.Emission.Step.loopAfter (control program) kind count cursor ball)
          input rest value next success
  | residual cursor count upper =>
      let target := Padding.Residual.paddingTarget (count + 1) / 6
      let first := Cursor.observeUsing (control program) (readRecordedUsing retained forward)
        cursor target state
      simp only [Replay.Controller.stepUsing, Protocol.bind] at success
      cases firstReplay : first.replay input with
      | error error => rw [firstReplay] at success; cases success
      | ok pair =>
          cases pair with
          | mk result remaining =>
              cases result with
              | error error => rw [firstReplay] at success; cases success
              | ok pair =>
                  cases pair with
                  | mk observed current =>
                      obtain ⟨_, _, _, _, _, _, _, firstValue, firstTrace⟩ :=
                        cursorObserveUsing_replay_transition retained forward cursor target state input remaining
                          observed current firstReplay
                      dsimp only [target] at firstValue firstTrace
                      cases observed with
                      | error failure =>
                          rw [firstReplay] at success
                          simp only [Protocol.pure] at success
                          have same := Except.ok.inj (congrArg Prod.fst (Except.ok.inj success))
                          have valueEq := congrArg Prod.fst same
                          have stateEq := congrArg Prod.snd same
                          cases stateEq
                          constructor
                          · simp only [Replay.Controller.step, Replay.Controller.residualStep,
                              Protocol.bind_run_value, ← firstValue, Protocol.pure]
                            exact valueEq.symm
                          · simp only [Replay.Controller.step, Replay.Controller.residualStep,
                              Protocol.bind_run_trace, ← firstValue, Protocol.pure, Append.append_nil]
                            exact firstTrace
                      | ok pair =>
                          cases pair with
                          | mk nextCursor ball =>
                              rw [firstReplay] at success
                              dsimp only at success
                              cases decision : Replay.Controller.residualDecision (control program) count upper
                                  nextCursor ball with
                              | inl emission =>
                                  rw [decision] at success
                                  simp only [Protocol.pure] at success
                                  have same := Except.ok.inj (congrArg Prod.fst (Except.ok.inj success))
                                  have valueEq := congrArg Prod.fst same
                                  have stateEq := congrArg Prod.snd same
                                  cases stateEq
                                  constructor
                                  · simp only [Replay.Controller.step, Replay.Controller.residualStep,
                                      Protocol.bind_run_value, ← firstValue, Replay.Controller.residualAfter,
                                      decision, Protocol.pure]
                                    exact valueEq.symm
                                  · simp only [Replay.Controller.step, Replay.Controller.residualStep,
                                      Protocol.bind_run_trace, ← firstValue, Replay.Controller.residualAfter,
                                      decision, Protocol.pure, Append.append_nil]
                                    exact firstTrace
                              | inr pair =>
                                  cases pair with
                                  | mk inverse domain =>
                                      rw [decision] at success
                                      have second := cursorMapReplayCorresponds retained forward inverse domain.target
                                        current (fun observed => observed.bind fun (cursor, ball) =>
                                          Replay.Emission.Step.loopAfter (control program) .loop count
                                            cursor ball) remaining rest value next success
                                      constructor
                                      · simpa only [Replay.Controller.step, Replay.Controller.residualStep,
                                          Protocol.bind_run_value, ← firstValue, Replay.Controller.residualAfter,
                                          decision, Replay.Controller.loopStep] using second.1
                                      · simp only [Replay.Controller.step, Replay.Controller.residualStep,
                                          Protocol.bind_run_trace, ← firstValue, Replay.Controller.residualAfter,
                                          decision, Replay.Controller.loopStep]
                                        rw [second.2, firstTrace, Append.append_assoc]

/-- Every successful controller replay retains its incoming model bank and ordered logs.

The residual inverse branch composes the state returned by its first cursor
observation with the actual conditional second observation. -/
theorem controllerStepUsing_replay_extends {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (retained : Receipt.Source program Item) {initial : List (Item)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Item)))
    (mode : Replay.Mode) (state : ReadState retained initial InnerQuery InnerReply)
    (input rest : Basic.Trace OuterQuery OuterReply) (value : Except Failure Replay.Emission)
    (next : ReadState retained initial InnerQuery InnerReply)
    (success : (Replay.Controller.stepUsing (control program) (readRecordedUsing retained forward)
      mode state).replay input = .ok (.ok (value, next), rest)) : state.Extends next := by
  cases mode with
  | initial cursor =>
      change ((Cursor.observeUsing (control program) (readRecordedUsing retained forward) cursor
        Emission.Initial.Budget.initialRadiusSq state).map fun result => result.map fun (observed, updated) =>
          (observed.map fun (cursor, ball) => Replay.Emission.Step.initialAfter (control program) cursor ball,
            updated)).replay input = _ at success
      exact cursorMapReplayExtends retained forward cursor Emission.Initial.Budget.initialRadiusSq state
        (fun observed => observed.map fun (cursor, ball) =>
          Replay.Emission.Step.initialAfter (control program) cursor ball) input rest value next success
  | low count cursor =>
      change ((Cursor.observeUsing (control program) (readRecordedUsing retained forward) cursor
        Emission.Initial.Budget.initialRadiusSq state).map fun result => result.map fun (observed, updated) =>
          (observed.bind fun (cursor, ball) =>
            Replay.Emission.Step.lowAfter (control program) count cursor ball, updated)).replay
              input = _ at success
      exact cursorMapReplayExtends retained forward cursor Emission.Initial.Budget.initialRadiusSq state
        (fun observed => observed.bind fun (cursor, ball) =>
          Replay.Emission.Step.lowAfter (control program) count cursor ball) input rest value next success
  | loop kind count cursor domain =>
      change ((Cursor.observeUsing (control program) (readRecordedUsing retained forward) cursor
        domain.target state).map fun result => result.map fun (observed, updated) =>
          (observed.bind fun (cursor, ball) =>
            Replay.Emission.Step.loopAfter (control program) kind count cursor ball, updated)).replay
              input = _ at success
      exact cursorMapReplayExtends retained forward cursor domain.target state
        (fun observed => observed.bind fun (cursor, ball) =>
          Replay.Emission.Step.loopAfter (control program) kind count cursor ball)
        input rest value next success
  | residual cursor count upper =>
      let target := Padding.Residual.paddingTarget (count + 1) / 6
      let first := Cursor.observeUsing (control program) (readRecordedUsing retained forward)
        cursor target state
      simp only [Replay.Controller.stepUsing, Protocol.bind] at success
      cases firstReplay : first.replay input with
      | error error => rw [firstReplay] at success; cases success
      | ok pair =>
          cases pair with
          | mk result remaining =>
              cases result with
              | error error => rw [firstReplay] at success; cases success
              | ok pair =>
                  cases pair with
                  | mk observed current =>
                      have firstExtends := cursorObserveUsing_replay_extends retained forward cursor target state
                        input remaining observed current firstReplay
                      cases observed with
                      | error failure =>
                          rw [firstReplay] at success
                          simp only [Protocol.pure] at success
                          have same := Except.ok.inj (congrArg Prod.fst (Except.ok.inj success))
                          have stateEq := congrArg Prod.snd same
                          cases stateEq
                          exact firstExtends
                      | ok pair =>
                          cases pair with
                          | mk nextCursor ball =>
                              rw [firstReplay] at success
                              dsimp only at success
                              cases decision : Replay.Controller.residualDecision (control program) count upper
                                  nextCursor ball with
                              | inl emission =>
                                  rw [decision] at success
                                  simp only [Protocol.pure] at success
                                  have same := Except.ok.inj (congrArg Prod.fst (Except.ok.inj success))
                                  have stateEq := congrArg Prod.snd same
                                  cases stateEq
                                  exact firstExtends
                              | inr pair =>
                                  cases pair with
                                  | mk inverse domain =>
                                      rw [decision] at success
                                      have secondExtends := cursorMapReplayExtends retained forward inverse
                                        domain.target
                                        current (fun observed => observed.bind fun (cursor, ball) =>
                                          Replay.Emission.Step.loopAfter (control program) .loop count
                                            cursor ball)
                                        remaining rest value next success
                                      exact firstExtends.trans secondExtends

/-- A successful next-bit replay retains the incoming bank and ordered logs. -/
theorem nextBitUsing_replay_extends {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (retained : Receipt.Source program Item) {initial : List (Item)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Item)))
    (machine : Replay.Machine) (state : ReadState retained initial InnerQuery InnerReply)
    (input rest : Basic.Trace OuterQuery OuterReply) (value : Except Failure Replay.Machine)
    (next : ReadState retained initial InnerQuery InnerReply)
    (success : (Replay.Machine.nextBitUsing (control program) (readRecordedUsing retained forward)
      machine state).replay input = .ok (.ok (value, next), rest)) : state.Extends next := by
  cases pending : machine.pending with
  | nil =>
      simp only [Replay.Machine.nextBitUsing, pending] at success
      apply mapReplayExtends state _
        (fun (emission : Except Failure Replay.Emission) =>
          emission.bind (Replay.Machine.Consume.consume machine.emitted))
        ?_ input rest value next success
      intro input rest emission next actual
      exact controllerStepUsing_replay_extends retained forward machine.mode state input rest emission next actual
  | cons bit remaining =>
      simp only [Replay.Machine.nextBitUsing, pending, Protocol.pure] at success
      have same := Except.ok.inj (congrArg Prod.fst (Except.ok.inj success))
      have stateEq := congrArg Prod.snd same
      cases stateEq
      exact ReadState.Extends.refl state

/-- A successful next-bit replay agrees with the direct value and ordered model occurrences.

Buffered bits make no model request. An empty buffer uses the actual
controller replay, preserving its successful emission or runner failure. -/
theorem nextBitUsing_replay_corresponds {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (retained : Receipt.Source program Item) {initial : List (Item)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Item)))
    (machine : Replay.Machine) (state : ReadState retained initial InnerQuery InnerReply)
    (input rest : Basic.Trace OuterQuery OuterReply) (value : Except Failure Replay.Machine)
    (next : ReadState retained initial InnerQuery InnerReply)
    (success : (Replay.Machine.nextBitUsing (control program) (readRecordedUsing retained forward)
      machine state).replay input = .ok (.ok (value, next), rest)) :
    value = ((Replay.Machine.nextBit (control program) machine).run program.stage).value ∧
    next.occurrences.map (fun entry => (⟨entry.query, retained.val.model entry.reply⟩ :
      Basic.Exchange Nat Cached.Basic.CachedModel)) =
      state.occurrences.map (fun entry => (⟨entry.query, retained.val.model entry.reply⟩ :
        Basic.Exchange Nat Cached.Basic.CachedModel)) ++
      ((Replay.Machine.nextBit (control program) machine).run program.stage).trace := by
  cases pending : machine.pending with
  | nil =>
      simp only [Replay.Machine.nextBitUsing, pending, Protocol.map, Protocol.bind, Protocol.pure] at success
      cases actual : (Replay.Controller.stepUsing (control program) (readRecordedUsing retained forward)
          machine.mode state).replay input with
      | error error => rw [actual] at success; cases success
      | ok pair =>
          cases pair with
          | mk result remaining =>
              cases result with
              | error error => rw [actual] at success; cases success
              | ok pair =>
                  cases pair with
                  | mk emission updated =>
                      rw [actual] at success
                      simp only [Except.map] at success
                      have same := Except.ok.inj (congrArg Prod.fst (Except.ok.inj success))
                      have valueEq := congrArg Prod.fst same
                      have stateEq := congrArg Prod.snd same
                      cases stateEq
                      obtain ⟨emissionEq, traceEq⟩ := controllerStepUsing_replay_corresponds retained forward
                        machine.mode state input remaining emission next actual
                      constructor
                      · simp only [Replay.Machine.nextBit, pending, Protocol.map_run_value, ← emissionEq]
                        exact valueEq.symm
                      · simp only [Replay.Machine.nextBit, pending, Protocol.map_run_trace]
                        exact traceEq
  | cons bit remaining =>
      simp only [Replay.Machine.nextBitUsing, pending, Protocol.pure] at success
      have same := Except.ok.inj (congrArg Prod.fst (Except.ok.inj success))
      have valueEq := congrArg Prod.fst same
      have stateEq := congrArg Prod.snd same
      cases stateEq
      constructor
      · simp only [Replay.Machine.nextBit, pending, Protocol.pure]
        exact valueEq.symm
      · simp only [Replay.Machine.nextBit, pending, Protocol.pure]
        exact (Append.append_nil _).symm

/-- Further direct finite steps retain an earlier runner failure without querying a model. -/
private theorem advanceFailure_run (control : Control) (failure : Failure) (count : Nat)
    (oracle : Nat → Cached.Basic.CachedModel) :
    (Protocol.iterate (fun result : Except Failure Replay.Machine =>
      match result with
      | .error error => Protocol.pure (.error error)
      | .ok machine => Replay.Machine.nextBit control machine) count (.error failure)).run oracle =
      ⟨.error failure, []⟩ := by
  induction count with
  | zero => rfl
  | succ count ih =>
      change (Protocol.iterate (fun result : Except Failure Replay.Machine =>
        match result with
        | .error error => Protocol.pure (.error error)
        | .ok machine => Replay.Machine.nextBit control machine) count (.error failure)).run oracle = _
      exact ih

/-- A successful finite machine replay retains every prior bank and ordered log. -/
theorem advanceUsing_replay_extends {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (retained : Receipt.Source program Item) {initial : List (Item)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Item)))
    (count : Nat) (machine : Replay.Machine) (state : ReadState retained initial InnerQuery InnerReply)
    (input rest : Basic.Trace OuterQuery OuterReply) (value : Except Failure Replay.Machine)
    (next : ReadState retained initial InnerQuery InnerReply)
    (success : (Replay.Machine.advanceUsing (control program) (readRecordedUsing retained forward)
      count machine state).replay input = .ok (.ok (value, next), rest)) : state.Extends next := by
  induction count generalizing machine state input rest value next with
  | zero =>
      simp only [Replay.Machine.advanceUsing, Protocol.pure] at success
      have same := Except.ok.inj (congrArg Prod.fst (Except.ok.inj success))
      have stateEq := congrArg Prod.snd same
      cases stateEq
      exact ReadState.Extends.refl state
  | succ count ih =>
      simp only [Replay.Machine.advanceUsing, Protocol.bind] at success
      cases first : (Replay.Machine.nextBitUsing (control program) (readRecordedUsing retained forward)
          machine state).replay input with
      | error error => rw [first] at success; cases success
      | ok pair =>
          cases pair with
          | mk result remaining =>
              cases result with
              | error error => rw [first] at success; cases success
              | ok pair =>
                  cases pair with
                  | mk result current =>
                      have before := nextBitUsing_replay_extends retained forward machine state input remaining
                        result current first
                      cases result with
                      | error failure =>
                          rw [first] at success
                          simp only [Protocol.pure] at success
                          have same := Except.ok.inj (congrArg Prod.fst (Except.ok.inj success))
                          have stateEq := congrArg Prod.snd same
                          cases stateEq
                          exact before
                      | ok machine =>
                          rw [first] at success
                          exact before.trans (ih machine current remaining rest value next success)

/-- A successful finite machine replay agrees with its direct value and ordered model occurrences.

Each step receives the actual preceding state. A runner failure stops the
stateful replay and remains unchanged through all remaining direct steps. -/
theorem advanceUsing_replay_corresponds {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (retained : Receipt.Source program Item) {initial : List (Item)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Item)))
    (count : Nat) (machine : Replay.Machine) (state : ReadState retained initial InnerQuery InnerReply)
    (input rest : Basic.Trace OuterQuery OuterReply) (value : Except Failure Replay.Machine)
    (next : ReadState retained initial InnerQuery InnerReply)
    (success : (Replay.Machine.advanceUsing (control program) (readRecordedUsing retained forward)
      count machine state).replay input = .ok (.ok (value, next), rest)) :
    value = ((Replay.Machine.advance (control program) machine count).run program.stage).value ∧
    next.occurrences.map (fun entry => (⟨entry.query, retained.val.model entry.reply⟩ :
      Basic.Exchange Nat Cached.Basic.CachedModel)) =
      state.occurrences.map (fun entry => (⟨entry.query, retained.val.model entry.reply⟩ :
        Basic.Exchange Nat Cached.Basic.CachedModel)) ++
      ((Replay.Machine.advance (control program) machine count).run program.stage).trace := by
  induction count generalizing machine state input rest value next with
  | zero =>
      simp only [Replay.Machine.advanceUsing, Protocol.pure] at success
      have same := Except.ok.inj (congrArg Prod.fst (Except.ok.inj success))
      have valueEq := congrArg Prod.fst same
      have stateEq := congrArg Prod.snd same
      cases stateEq
      constructor
      · simp only [Replay.Machine.advance, Protocol.iterate, Protocol.pure]
        exact valueEq.symm
      · change _ = _ ++ []
        exact (Append.append_nil _).symm
  | succ count ih =>
      simp only [Replay.Machine.advanceUsing, Protocol.bind] at success
      cases first : (Replay.Machine.nextBitUsing (control program) (readRecordedUsing retained forward)
          machine state).replay input with
      | error error => rw [first] at success; cases success
      | ok pair =>
          cases pair with
          | mk result remaining =>
              cases result with
              | error error => rw [first] at success; cases success
              | ok pair =>
                  cases pair with
                  | mk result current =>
                      obtain ⟨firstValue, firstTrace⟩ := nextBitUsing_replay_corresponds retained forward
                        machine state input remaining result current first
                      cases result with
                      | error failure =>
                          rw [first] at success
                          simp only [Protocol.pure] at success
                          have same := Except.ok.inj (congrArg Prod.fst (Except.ok.inj success))
                          have valueEq := congrArg Prod.fst same
                          have stateEq := congrArg Prod.snd same
                          cases stateEq
                          have sticky := advanceFailure_run (control program) failure count
                            program.stage
                          have stickyValue := congrArg (fun execution => execution.value) sticky
                          have stickyTrace := congrArg (fun execution => execution.trace) sticky
                          constructor
                          · simp only [Replay.Machine.advance, Protocol.iterate, Protocol.bind_run_value,
                              ← firstValue]
                            exact valueEq.symm.trans stickyValue.symm
                          · simp only [Replay.Machine.advance, Protocol.iterate, Protocol.bind_run_trace,
                              ← firstValue]
                            have appendNil := congrArg (fun tail : Basic.Trace Nat Cached.Basic.CachedModel =>
                              state.occurrences.map (fun entry => (⟨entry.query, retained.val.model entry.reply⟩ :
                                Basic.Exchange Nat Cached.Basic.CachedModel)) ++ tail)
                              (Append.append_nil
                                ((Replay.Machine.nextBit (control program) machine).run
                                  program.stage).trace).symm
                            have appendSticky := congrArg (fun tail : Basic.Trace Nat Cached.Basic.CachedModel =>
                              state.occurrences.map (fun entry => (⟨entry.query, retained.val.model entry.reply⟩ :
                                Basic.Exchange Nat Cached.Basic.CachedModel)) ++
                              (((Replay.Machine.nextBit (control program) machine).run
                                program.stage).trace ++ tail)) stickyTrace.symm
                            exact firstTrace.trans (appendNil.trans appendSticky)
                      | ok machine =>
                          rw [first] at success
                          obtain ⟨lastValue, lastTrace⟩ := ih machine current remaining rest value next success
                          constructor
                          · simpa only [Replay.Machine.advance, Protocol.iterate, Protocol.bind_run_value,
                              ← firstValue] using lastValue
                          · simp only [Replay.Machine.advance, Protocol.iterate, Protocol.bind_run_trace, ← firstValue]
                            rw [lastTrace, firstTrace, Append.append_assoc]
                            rfl

/-- A successful selected read returns the retained stage's reading and records its actual receipt. -/
theorem selectedReading_run_success {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (retained : Receipt.Source program Item) {initial : List (Item)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Item)))
    (request : CertifiedProgram.Request) (state : ReadState retained initial InnerQuery InnerReply)
    (oracle : OuterQuery → OuterReply) (selected : Except InvalidReply Reading)
    (next : ReadState retained initial InnerQuery InnerReply)
    (success : ((requestReadingUsing (control program) request (readRecordedUsing retained forward) state).run
      oracle).value = .ok (selected, next)) :
    let index := selectedIndex (control program) request
    selected = .ok (reading (control program) index (program.stage index)) ∧
      ∃ receipt : Item, retained.val.index receipt = index ∧ retained.val.model receipt = program.stage index ∧
        receipt ∈ next.bank ∧ next.occurrences = state.occurrences ++ [⟨index, receipt⟩] := by
  let index := selectedIndex (control program) request
  change (((readRecordedUsing retained forward index state).map
    (fun result => result.map fun (model, updated) => (validate (control program) index model, updated))).run
      oracle).value = _ at success
  rw [Protocol.map_run_value] at success
  cases actual : ((readRecordedUsing retained forward index state).run oracle).value with
  | error error => rw [actual] at success; cases success
  | ok pair =>
      cases pair with
      | mk model updated =>
          rw [actual] at success
          simp only [Except.map] at success
          cases Except.ok.inj success
          obtain ⟨receipt, indexEq, modelEq, member, occurrences, stageEq, _, _⟩ :=
            readRecordedUsing_run_success retained forward index state oracle model next actual
          refine ⟨?_, receipt, indexEq, modelEq.trans stageEq, member, occurrences⟩
          rw [stageEq, validate_stage]

/-- A successful selected replay retains the original selected reading and its actual receipt. -/
theorem selectedReading_replay_success {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (retained : Receipt.Source program Item) {initial : List (Item)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Item)))
    (request : CertifiedProgram.Request) (state : ReadState retained initial InnerQuery InnerReply)
    (input rest : Basic.Trace OuterQuery OuterReply) (selected : Except InvalidReply Reading)
    (next : ReadState retained initial InnerQuery InnerReply)
    (success : (requestReadingUsing (control program) request
      (readRecordedUsing retained forward) state).replay input = .ok (.ok (selected, next), rest)) :
    let index := selectedIndex (control program) request
    selected = .ok (reading (control program) index (program.stage index)) ∧
      ∃ receipt : Item, retained.val.index receipt = index ∧ retained.val.model receipt = program.stage index ∧
        receipt ∈ next.bank ∧ next.occurrences = state.occurrences ++ [⟨index, receipt⟩] := by
  let index := selectedIndex (control program) request
  simp only [requestReadingUsing, readUsing, Protocol.map, Protocol.bind, Protocol.pure] at success
  cases actual : (readRecordedUsing retained forward index state).replay input with
  | error error => rw [actual] at success; cases success
  | ok pair =>
      cases pair with
      | mk result remaining =>
          cases result with
          | error error => rw [actual] at success; cases success
          | ok pair =>
              cases pair with
              | mk model updated =>
                  rw [actual] at success
                  simp only [Except.map] at success
                  have same := Except.ok.inj (congrArg Prod.fst (Except.ok.inj success))
                  cases same
                  obtain ⟨receipt, indexEq, modelEq, member, occurrences, stageEq, _, _⟩ :=
                    readRecordedUsing_replay_success retained forward index state input remaining model next actual
                  refine ⟨?_, receipt, indexEq, modelEq.trans stageEq, member, occurrences⟩
                  rw [stageEq, validate_stage]

/-- A successful outer replay agrees with the complete direct finite observation.

The value retains a runner failure when one occurs. Projecting the actual
receipt occurrences preserves the caller's prefix and the whole direct trace. -/
theorem computationUsing_replay_corresponds {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (retained : Receipt.Source program Item) {initial : List (Item)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Item)))
    (request : CertifiedProgram.Request) (count : Nat) (state : ReadState retained initial InnerQuery InnerReply)
    (input rest : Basic.Trace OuterQuery OuterReply) (value : Except Failure Replay.Observation)
    (final : ReadState retained initial InnerQuery InnerReply)
    (success : (computationUsing (control program) request count
      (readRecordedUsing retained forward) state).replay input = .ok (.ok (value, final), rest)) :
    value = ((Basic.computation (control program) request count).run
      program.stage).value ∧
    final.occurrences.map (fun entry => (⟨entry.query, retained.val.model entry.reply⟩ :
      Basic.Exchange Nat Cached.Basic.CachedModel)) =
      state.occurrences.map (fun entry => (⟨entry.query, retained.val.model entry.reply⟩ :
        Basic.Exchange Nat Cached.Basic.CachedModel)) ++
      ((Basic.computation (control program) request count).run
        program.stage).trace := by
  let index := selectedIndex (control program) request
  simp only [computationUsing, Protocol.bind] at success
  cases before : (requestReadingUsing (control program) request
      (readRecordedUsing retained forward) state).replay input with
  | error error => rw [before] at success; cases success
  | ok pair =>
      cases pair with
      | mk firstResult remaining =>
          cases firstResult with
          | error error =>
              rw [before] at success
              simp only [Protocol.pure] at success
              cases success
          | ok pair =>
              cases pair with
              | mk selected first =>
                  obtain ⟨selectedEq, receipt, _, modelEq, _, occurrences⟩ :=
                    selectedReading_replay_success retained forward request state input remaining selected first before
                  rw [before, selectedEq] at success
                  simp only [Protocol.map, Protocol.bind, Protocol.pure] at success
                  cases after : (Replay.Machine.advanceUsing (control program)
                      (readRecordedUsing retained forward) count
                      (.initial (reading (control program) index (program.stage index)).index)
                      first).replay remaining with
                  | error error => rw [after] at success; cases success
                  | ok pair =>
                      cases pair with
                      | mk result afterRest =>
                          cases result with
                          | error error => rw [after] at success; cases success
                          | ok pair =>
                              cases pair with
                              | mk result next =>
                                  rw [after] at success
                                  simp only [Except.map] at success
                                  have same := Except.ok.inj (congrArg Prod.fst (Except.ok.inj success))
                                  have valueEq := congrArg Prod.fst same
                                  have stateEq := congrArg Prod.snd same
                                  cases stateEq
                                  obtain ⟨machineEq, traceEq⟩ := advanceUsing_replay_corresponds retained forward count
                                    (.initial (reading (control program) index
                                      (program.stage index)).index)
                                    first remaining afterRest result final after
                                  dsimp only [index] at machineEq traceEq modelEq occurrences
                                  constructor
                                  · simp only [Basic.computation, Protocol.bind_run_value,
                                      requestReading_run, read_stage_value,
                                      Basic.continueObservation,
                                      Protocol.map_run_value, ← machineEq]
                                    exact valueEq.symm
                                  · simp only [Basic.computation, Protocol.bind_run_trace,
                                      requestReading_run, read_stage_value,
                                      Basic.continueObservation,
                                      Protocol.map_run_trace, read_trace]
                                    rw [traceEq, occurrences, Map.map_append]
                                    rw [List.map_cons, List.map_nil, modelEq, Append.append_assoc]

/-- A successful outer run agrees with the complete direct finite observation. -/
theorem computationUsing_run_corresponds {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (retained : Receipt.Source program Item) {initial : List (Item)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Item)))
    (request : CertifiedProgram.Request) (count : Nat) (state : ReadState retained initial InnerQuery InnerReply)
    (oracle : OuterQuery → OuterReply) (value : Except Failure Replay.Observation)
    (final : ReadState retained initial InnerQuery InnerReply)
    (success : ((computationUsing (control program) request count
      (readRecordedUsing retained forward) state).run oracle).value = .ok (value, final)) :
    value = ((Basic.computation (control program) request count).run
      program.stage).value ∧
    final.occurrences.map (fun entry => (⟨entry.query, retained.val.model entry.reply⟩ :
      Basic.Exchange Nat Cached.Basic.CachedModel)) =
      state.occurrences.map (fun entry => (⟨entry.query, retained.val.model entry.reply⟩ :
        Basic.Exchange Nat Cached.Basic.CachedModel)) ++
      ((Basic.computation (control program) request count).run
        program.stage).trace := by
  have replay := (computationUsing (control program) request count
    (readRecordedUsing retained forward) state).replay_run_suffix oracle []
  rw [Append.append_nil, success] at replay
  exact computationUsing_replay_corresponds retained forward request count state _ [] value final replay

/-- A successful finite observation replay begins with its actual retained selected-stage receipt. -/
theorem computationUsing_replay_selected {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (retained : Receipt.Source program Item) {initial : List (Item)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Item)))
    (request : CertifiedProgram.Request) (count : Nat) (state : ReadState retained initial InnerQuery InnerReply)
    (input rest : Basic.Trace OuterQuery OuterReply) (observation : Replay.Observation)
    (final : ReadState retained initial InnerQuery InnerReply)
    (success : (computationUsing (control program) request count
      (readRecordedUsing retained forward) state).replay input = .ok (.ok (.ok observation, final), rest)) :
    let index := selectedIndex (control program) request
    observation.selected = reading (control program) index (program.stage index) ∧
      ∃ first : ReadState retained initial InnerQuery InnerReply, ∃ receipt : Item,
        retained.val.index receipt = index ∧ retained.val.model receipt = program.stage index ∧ receipt ∈ first.bank ∧
          first.occurrences = state.occurrences ++ [⟨index, receipt⟩] ∧ first.Extends final := by
  let index := selectedIndex (control program) request
  simp only [computationUsing, Protocol.bind] at success
  cases before : (requestReadingUsing (control program) request
      (readRecordedUsing retained forward) state).replay input with
  | error error => rw [before] at success; cases success
  | ok pair =>
      cases pair with
      | mk firstResult remaining =>
          cases firstResult with
          | error error =>
              rw [before] at success
              simp only [Protocol.pure] at success
              cases success
          | ok pair =>
              cases pair with
              | mk selected first =>
                  obtain ⟨selectedEq, receipt, indexEq, modelEq, member, occurrences⟩ :=
                    selectedReading_replay_success retained forward request state input remaining selected first before
                  rw [before, selectedEq] at success
                  simp only [Protocol.map, Protocol.bind, Protocol.pure] at success
                  cases after : (Replay.Machine.advanceUsing (control program)
                      (readRecordedUsing retained forward) count
                      (.initial (reading (control program) index (program.stage index)).index)
                      first).replay remaining with
                  | error error => rw [after] at success; cases success
                  | ok pair =>
                      cases pair with
                      | mk result afterRest =>
                          cases result with
                          | error error => rw [after] at success; cases success
                          | ok pair =>
                              cases pair with
                              | mk result next =>
                                  cases result with
                                  | error failure => rw [after] at success; cases success
                                  | ok machine =>
                                      rw [after] at success
                                      simp only [Except.map] at success
                                      have same := Except.ok.inj (congrArg Prod.fst (Except.ok.inj success))
                                      have observationSame := Except.ok.inj (congrArg Prod.fst same)
                                      have selectedSame := congrArg Replay.Observation.selected observationSame
                                      have stateEq := congrArg Prod.snd same
                                      cases stateEq
                                      have retainedState := advanceUsing_replay_extends retained forward count
                                        (.initial (reading (control program) index
                                          (program.stage index)).index)
                                        first remaining afterRest (.ok machine) final after
                                      exact ⟨selectedSame.symm, first, receipt, indexEq, modelEq, member, occurrences,
                                        retainedState⟩

/-- A successful finite observation run begins with its actual retained selected-stage receipt. -/
theorem computationUsing_run_selected {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (retained : Receipt.Source program Item) {initial : List (Item)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Item)))
    (request : CertifiedProgram.Request) (count : Nat) (state : ReadState retained initial InnerQuery InnerReply)
    (oracle : OuterQuery → OuterReply) (observation : Replay.Observation)
    (final : ReadState retained initial InnerQuery InnerReply)
    (success : ((computationUsing (control program) request count
      (readRecordedUsing retained forward) state).run oracle).value = .ok (.ok observation, final)) :
    let index := selectedIndex (control program) request
    observation.selected = reading (control program) index (program.stage index) ∧
      ∃ first : ReadState retained initial InnerQuery InnerReply, ∃ receipt : Item,
        retained.val.index receipt = index ∧ retained.val.model receipt = program.stage index ∧ receipt ∈ first.bank ∧
          first.occurrences = state.occurrences ++ [⟨index, receipt⟩] ∧ first.Extends final := by
  have replay := (computationUsing (control program) request count
    (readRecordedUsing retained forward) state).replay_run_suffix oracle []
  rw [Append.append_nil, success] at replay
  exact computationUsing_replay_selected retained forward request count state _ [] observation final replay

/-- Attach a replay-stable invariant to the value already returned by a protocol. -/
private def attachReplayInvariant {Query Reply Value : Type}
    (protocol : Protocol Query Reply Value) (invariant : Value → Prop)
    (valid : ∀ input value rest, protocol.replay input = .ok (value, rest) → invariant value) :
    Protocol Query Reply {value : Value // invariant value} where
  run oracle :=
    let execution := protocol.run oracle
    ⟨⟨execution.value, valid execution.trace execution.value [] (by
      simpa only [Append.append_nil] using protocol.replay_run_suffix oracle [])⟩, execution.trace⟩
  replay input :=
    match result : protocol.replay input with
    | .error failure => .error failure
    | .ok (value, rest) => .ok (⟨value, valid input value rest result⟩, rest)
  replay_run_suffix oracle suffix := by
    dsimp only
    split
    · rename_i failure result
      have same := protocol.replay_run_suffix oracle suffix
      rw [result] at same
      cases same
    · rename_i value rest result
      have same := protocol.replay_run_suffix oracle suffix
      rw [result] at same
      have pair := Except.ok.inj same
      cases pair
      rfl
  answers_run oracle := protocol.answers_run oracle
  run_of_answers first second answers := by
    apply Basic.Execution.ext
    · apply Subtype.ext
      exact congrArg Basic.Execution.value (protocol.run_of_answers first second answers)
    · change (protocol.run second).trace = (protocol.run first).trace
      exact congrArg Basic.Execution.trace (protocol.run_of_answers first second answers)

/-- The actual finite observation result carries its value and ordered model correspondence.

The actual read state, including its receipt bank and forwarded exchanges, is
retained unchanged. Failures retain their original state and need no success
certificate. -/
@[expose] def ObservationInvariant {Item : Type} {program : CachedProgram}
    {InnerQuery InnerReply Error : Type} (retained : Receipt.Source program Item)
    {initial : List (Item)} (request : CertifiedProgram.Request) (count : Nat)
    (state : ReadState retained initial InnerQuery InnerReply)
    (result : Except (ReadFailure retained initial InnerQuery InnerReply Error)
      (Except Failure Replay.Observation × ReadState retained initial InnerQuery InnerReply)) : Prop :=
  match result with
  | .error _ => True
  | .ok (value, final) =>
      value = ((Basic.computation (control program) request count).run program.stage).value ∧
      final.occurrences.map (fun entry => (⟨entry.query, retained.val.model entry.reply⟩ :
        Basic.Exchange Nat Cached.Basic.CachedModel)) =
        state.occurrences.map (fun entry => (⟨entry.query, retained.val.model entry.reply⟩ :
          Basic.Exchange Nat Cached.Basic.CachedModel)) ++
        ((Basic.computation (control program) request count).run program.stage).trace

/-- Observe the model once and retain the correspondence certificate of the actual result.

The callback, original receipt bank, ordered occurrences and forwarded
exchanges are those of `computationUsing`; the proof is attached from its
successful replay and does not run the observation again. -/
def computationUsingCertified {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (retained : Receipt.Source program Item) {initial : List (Item)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Item)))
    (request : CertifiedProgram.Request) (count : Nat) (state : ReadState retained initial InnerQuery InnerReply) :=
  attachReplayInvariant (computationUsing (control program) request count
    (readRecordedUsing retained forward) state) (ObservationInvariant retained request count state) (by
      intro input result rest success
      cases result with
      | error failure => trivial
      | ok pair =>
          cases pair with
          | mk value final =>
              exact computationUsing_replay_corresponds retained forward request count state
                input rest value final success)

/-- Certification retains the exact value of the same finite observation run. -/
theorem computationUsingCertified_run_value {Item : Type} {program : CachedProgram}
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (retained : Receipt.Source program Item) {initial : List (Item)}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option (Item)))
    (request : CertifiedProgram.Request) (count : Nat) (state : ReadState retained initial InnerQuery InnerReply)
    (oracle : OuterQuery → OuterReply) :
    ((computationUsingCertified retained forward request count state).run oracle).value.val =
      ((computationUsing (control program) request count
        (readRecordedUsing retained forward) state).run oracle).value := (rfl)

/-- A complete original model execution certified against the same retained program. -/
abbrev Certified {Item : Type} {program : CachedProgram}
    (_retained : Receipt.Source program Item) {Value : Type}
    (original : Protocol Nat Cached.Basic.CachedModel Value) :=
  {execution : Basic.Execution Nat Cached.Basic.CachedModel Value //
    execution = original.run program.stage}

/-- Build the existing original runner record from its actual authenticated execution and successful observation.

The original model trace is reused directly. The retained equality certifies
both record fields; no stage, model or runner query is repeated. -/
@[expose] def recorded {Item : Type} {program : CachedProgram}
    (retained : Receipt.Source program Item) (request : CertifiedProgram.Request) (count : Nat)
    (execution : Certified retained (Basic.computation (control program) request count))
    (observation : Replay.Observation) (success : execution.val.value = .ok observation) :
    Record.Recorded program request count := by
  have same := execution.property
  exact ⟨observation, execution.val.trace, (congrArg Basic.Execution.value same).symm.trans success,
    congrArg Basic.Execution.trace same⟩

/-- The resulting original runner record retains the actual authenticated model trace. -/
theorem recorded_trace {Item : Type} {program : CachedProgram}
    (retained : Receipt.Source program Item) (request : CertifiedProgram.Request) (count : Nat)
    (execution : Certified retained (Basic.computation (control program) request count))
    (observation : Replay.Observation) (success : execution.val.value = .ok observation) :
    (recorded retained request count execution observation success).trace = execution.val.trace := rfl


/-- A cursor observation cannot fail its outer read when its supplied reader always returns a model. -/
private theorem cursorObserveUsing_run_total {Question Reply State Error : Type} (control : Control)
    (reader : Nat → State → Protocol Question Reply (Except Error (Cached.Basic.CachedModel × State)))
    (oracle : Question → Reply)
    (total : ∀ index state, ∃ model next, ((reader index state).run oracle).value = .ok (model, next))
    (cursor : Cursor) (target : Fraction.Rational) (state : State) :
    ∃ result next, ((Cursor.observeUsing control reader cursor target state).run oracle).value =
      .ok (result, next) := by
  obtain ⟨model, next, returned⟩ := total (cursor.refined control target).index state
  let refined := cursor.refined control target
  let ball := (validate control refined.index model).map fun reading =>
    refined.recipe.transform (BallData.ofBall reading.ball)
  let result : Except Failure (Cursor × BallData) := match ball with
    | .error error => .error (.source error)
    | .ok value => (Replay.Check.checkedBall refined.index target value).map fun checked => (refined, checked)
  refine ⟨result, next, ?_⟩
  simp only [Cursor.observeUsing, Recipe.ballUsing, readUsing, Protocol.map_run_value, returned, Except.map]
  rfl

/-- A finite controller step preserves outer read success, including its optional second observation. -/
private theorem controllerUsing_run_total {Question Reply State Error : Type} (control : Control)
    (reader : Nat → State → Protocol Question Reply (Except Error (Cached.Basic.CachedModel × State)))
    (oracle : Question → Reply)
    (total : ∀ index state, ∃ model next, ((reader index state).run oracle).value = .ok (model, next))
    (mode : Replay.Mode) (state : State) :
    ∃ result next, ((Replay.Controller.stepUsing control reader mode state).run oracle).value = .ok (result, next) := by
  cases mode with
  | initial cursor =>
      obtain ⟨observed, next, returned⟩ := cursorObserveUsing_run_total control reader oracle total cursor
        Emission.Initial.Budget.initialRadiusSq state
      refine ⟨observed.map (fun (cursor, ball) => Replay.Emission.Step.initialAfter control cursor ball), next, ?_⟩
      simp only [Replay.Controller.stepUsing, Protocol.map_run_value, returned, Except.map, -eq_self, -iff_self]
      rfl
  | low count cursor =>
      obtain ⟨observed, next, returned⟩ := cursorObserveUsing_run_total control reader oracle total cursor
        Emission.Initial.Budget.initialRadiusSq state
      refine ⟨observed.bind (fun (cursor, ball) => Replay.Emission.Step.lowAfter control count cursor ball), next, ?_⟩
      simp only [Replay.Controller.stepUsing, Protocol.map_run_value, returned, Except.map, -eq_self, -iff_self]
      rfl
  | loop kind count cursor domain =>
      obtain ⟨observed, next, returned⟩ := cursorObserveUsing_run_total control reader oracle total cursor
        domain.target state
      refine ⟨observed.bind (fun (cursor, ball) => Replay.Emission.Step.loopAfter control kind count cursor ball),
        next, ?_⟩
      simp only [Replay.Controller.stepUsing, Protocol.map_run_value, returned, Except.map, -eq_self, -iff_self]
      rfl
  | residual cursor count upper =>
      obtain ⟨observed, next, returned⟩ := cursorObserveUsing_run_total control reader oracle total cursor
        (Padding.Residual.paddingTarget (count + 1) / 6) state
      cases observed with
      | error failure =>
          refine ⟨.error failure, next, ?_⟩
          simp only [Replay.Controller.stepUsing, Protocol.bind_run_value, returned, Protocol.pure, -eq_self, -iff_self]
          rfl
      | ok pair =>
          obtain ⟨nextCursor, ball⟩ := pair
          cases decision : Replay.Controller.residualDecision control count upper nextCursor ball with
          | inl emission =>
              refine ⟨.ok emission, next, ?_⟩
              simp only [Replay.Controller.stepUsing, Protocol.bind_run_value, returned, decision, Protocol.pure,
                -eq_self, -iff_self]
              rfl
          | inr pair =>
              obtain ⟨inverse, domain⟩ := pair
              obtain ⟨observed, final, after⟩ := cursorObserveUsing_run_total control reader oracle total inverse
                domain.target next
              refine ⟨observed.bind (fun (cursor, ball) =>
                Replay.Emission.Step.loopAfter control .loop count cursor ball), final, ?_⟩
              simp only [Replay.Controller.stepUsing, Protocol.bind_run_value, returned, decision,
                Protocol.map_run_value, after, Except.map, -eq_self, -iff_self]
              rfl

/-- One finite replay step preserves outer read success and retains runner failures. -/
private theorem nextBitUsing_run_total {Question Reply State Error : Type} (control : Control)
    (reader : Nat → State → Protocol Question Reply (Except Error (Cached.Basic.CachedModel × State)))
    (oracle : Question → Reply)
    (total : ∀ index state, ∃ model next, ((reader index state).run oracle).value = .ok (model, next))
    (machine : Replay.Machine) (state : State) :
    ∃ result next, ((Replay.Machine.nextBitUsing control reader machine state).run oracle).value =
      .ok (result, next) := by
  cases pending : machine.pending with
  | nil =>
      obtain ⟨emission, next, returned⟩ := controllerUsing_run_total control reader oracle total machine.mode state
      refine ⟨emission.bind (Replay.Machine.Consume.consume machine.emitted), next, ?_⟩
      simp only [Replay.Machine.nextBitUsing, pending, Protocol.map_run_value, returned, Except.map,
        -eq_self, -iff_self]
      rfl
  | cons bit rest =>
      refine ⟨.ok ⟨machine.mode, machine.emitted ++ [bit], rest⟩, state, ?_⟩
      simp only [Replay.Machine.nextBitUsing, pending, Protocol.pure, -eq_self, -iff_self]
      rfl

/-- Finite machine advance preserves outer read success for every requested bit count. -/
private theorem advanceUsing_run_total {Question Reply State Error : Type} (control : Control)
    (reader : Nat → State → Protocol Question Reply (Except Error (Cached.Basic.CachedModel × State)))
    (oracle : Question → Reply)
    (total : ∀ index state, ∃ model next, ((reader index state).run oracle).value = .ok (model, next))
    (count : Nat) (machine : Replay.Machine) (state : State) :
    ∃ result next, ((Replay.Machine.advanceUsing control reader count machine state).run oracle).value =
      .ok (result, next) := by
  induction count generalizing machine state with
  | zero => exact ⟨.ok machine, state, rfl⟩
  | succ count ih =>
      obtain ⟨result, next, returned⟩ := nextBitUsing_run_total control reader oracle total machine state
      cases result with
      | error failure =>
          refine ⟨.error failure, next, ?_⟩
          simp only [Replay.Machine.advanceUsing, Protocol.bind_run_value, returned, Protocol.pure, -eq_self, -iff_self]
          rfl
      | ok nextMachine =>
          obtain ⟨result, final, after⟩ := ih nextMachine next
          refine ⟨result, final, ?_⟩
          simp only [Replay.Machine.advanceUsing, Protocol.bind_run_value, returned, after, -eq_self, -iff_self]
          rfl

/-- The finite observation preserves outer read success while retaining its inner runner outcome. -/
theorem observationUsing_run_total {Question Reply State Error : Type} (control : Control)
    (reader : Nat → State → Protocol Question Reply (Except Error (Cached.Basic.CachedModel × State)))
    (oracle : Question → Reply)
    (total : ∀ index state, ∃ model next, ((reader index state).run oracle).value = .ok (model, next))
    (request : CertifiedProgram.Request) (count : Nat) (state : State) :
    ∃ result next, ((computationUsing control request count reader state).run oracle).value = .ok (result, next) := by
  obtain ⟨model, next, returned⟩ := total (selectedIndex control request) state
  cases checked : validate control (selectedIndex control request) model with
  | error invalid =>
      refine ⟨.error (.source invalid), next, ?_⟩
      simp only [computationUsing, requestReadingUsing, readUsing, Protocol.bind_run_value, Protocol.map_run_value,
        returned, Except.map, checked, Protocol.pure, -eq_self, -iff_self]
      rfl
  | ok selected =>
      obtain ⟨machine, final, after⟩ := advanceUsing_run_total control reader oracle total count
        (.initial selected.index) next
      refine ⟨machine.map (fun value => ⟨selected, value⟩), final, ?_⟩
      simp only [computationUsing, requestReadingUsing, readUsing, Protocol.bind_run_value, Protocol.map_run_value,
        returned, Except.map, checked, after, -eq_self, -iff_self]
      rfl


end Purelib.Integration.Program.Gaussian.CCL.Replay.Observation.Receipt.Cache

end
