module

public import Purelib.RootIsolation.SquareRoot.Newton.Observation
import Purelib.Computation.Query.Computation

/-!
# Expanding each actual finite root acceptance callback

The original axis order, grid, proposals and fuel remain fixed. Each
acceptance callback may run its own displayed protocol. Expansion retains
its same Boolean reply in the outer root-search log and its actual internal
checks in the inner log, without rerunning the evaluator to obtain a trace.
-/

public section

namespace Purelib.RootIsolation.SquareRoot.Newton.Search.Observation

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian
open Purelib.Computation
open Purelib.Computation.Query

namespace Expansion

/-- The checked recording of point/Boolean exchanges, with no handler error alternative. -/
private abbrev Recording (Question Reply : Type) :=
  CheckedRecording Question Reply Canonical Bool Empty

/-- Forward one acceptance procedure and retain its actual point and Boolean reply. -/
private def read {Question Reply : Type} (handlers : Canonical → Protocol Question Reply Bool)
    (point : Canonical) : CheckedRecording Question Reply Canonical Bool Empty Bool :=
  CheckedRecording.query (fun point => (handlers point).map Except.ok) point

/-- A forwarded acceptance call records the exact original exchange. -/
private theorem read_recorded {Question Reply : Type}
    (handlers : Canonical → Protocol Question Reply Bool) (point : Canonical)
    (oracle : Question → Reply) :
    ((read handlers point).run oracle).value = .ok ((Protocol.query point).run
      (fun point => ((handlers point).run oracle).value)) := (rfl)

/-- A selected point retains the actual reply and the complete original single-check trace. -/
private theorem check_recorded {Question Reply : Type}
    (handlers : Canonical → Protocol Question Reply Bool) (point : Canonical)
    (oracle : Question → Reply) :
    ((checkUsing (m := Recording Question Reply) (read handlers) point).run oracle).value = .ok ((check point).run
      (fun point => ((handlers point).run oracle).value)) :=
  CheckedRecording.map_run_agreement (fun accepted : Bool => if accepted then some point else none)
    _ _ _ _ (read_recorded handlers point oracle)

/-- Forwarding the axis selector preserves its complete original short-circuit execution. -/
private theorem select_recorded {Question Reply : Type}
    (handlers : Canonical → Protocol Question Reply Bool) (parameter point : Canonical)
    (oracle : Question → Reply) :
    ((selectUsing (m := Recording Question Reply) (read handlers) parameter point).run oracle).value =
      .ok ((select parameter point).run (fun point => ((handlers point).run oracle).value)) := by
  change ((if parameter.im = 0 then
    CheckedRecording.bind (checkUsing (m := Recording Question Reply) (read handlers) ⟨point.re, 0⟩) (fun real =>
      match real with
      | some accepted => CheckedRecording.pure (some accepted)
      | none => CheckedRecording.bind
          (checkUsing (m := Recording Question Reply) (read handlers) ⟨0, point.im⟩) (fun imaginary =>
          match imaginary with
          | some accepted => CheckedRecording.pure (some accepted)
          | none => checkUsing (m := Recording Question Reply) (read handlers) point))
    else checkUsing (m := Recording Question Reply) (read handlers) point).run oracle).value =
      .ok ((if parameter.im = 0 then
        (check ⟨point.re, 0⟩).bind fun real =>
          match real with
          | some accepted => Protocol.pure (some accepted)
          | none => (check ⟨0, point.im⟩).bind fun imaginary =>
              match imaginary with
              | some accepted => Protocol.pure (some accepted)
              | none => check point
        else check point).run (fun point => ((handlers point).run oracle).value))
  by_cases axis : parameter.im = 0
  · rewrite [ite_eq_left axis, ite_eq_left axis]
    apply CheckedRecording.bind_run_agreement _ _ _ _ oracle _ (check_recorded handlers _ oracle)
    cases ((check (⟨point.re, 0⟩ : Canonical)).run
      (fun point => ((handlers point).run oracle).value)).value with
    | some accepted => rfl
    | none =>
        apply CheckedRecording.bind_run_agreement _ _ _ _ oracle _ (check_recorded handlers _ oracle)
        cases ((check (⟨0, point.im⟩ : Canonical)).run
          (fun point => ((handlers point).run oracle).value)).value with
        | some accepted => rfl
        | none => exact check_recorded handlers point oracle
  · rewrite [ite_eq_right axis, ite_eq_right axis]
    exact check_recorded handlers point oracle

/-- Forwarding the fueled search preserves its complete original execution for every input. -/
private theorem search_recorded {Question Reply : Type}
    (handlers : Canonical → Protocol Question Reply Bool) (parameter : Canonical)
    (fuel : Nat) (grid : Fraction.Rational) (proposal : Canonical) (oracle : Question → Reply) :
    ((searchUsing (m := Recording Question Reply) (read handlers) parameter fuel grid proposal).run oracle).value =
      .ok ((search parameter fuel grid proposal).run
        (fun point => ((handlers point).run oracle).value)) := by
  induction fuel generalizing grid proposal with
  | zero => rfl
  | succ fuel induction =>
      change ((CheckedRecording.bind
        (selectUsing (m := Recording Question Reply) (read handlers) parameter
          (Grid.Nearest.Basic.rounded grid proposal)) (fun selected =>
          match selected with
          | some accepted => CheckedRecording.pure (some accepted)
          | none => searchUsing (m := Recording Question Reply) (read handlers) parameter fuel (grid / 4)
              (Newton.Basic.step parameter (Grid.Nearest.Basic.rounded grid proposal)))).run oracle).value =
        .ok (((select parameter (Grid.Nearest.Basic.rounded grid proposal)).bind fun selected =>
          match selected with
          | some accepted => Protocol.pure (some accepted)
          | none => search parameter fuel (grid / 4)
              (Newton.Basic.step parameter (Grid.Nearest.Basic.rounded grid proposal))).run
                (fun point => ((handlers point).run oracle).value))
      apply CheckedRecording.bind_run_agreement _ _ _ _ oracle _
        (select_recorded handlers parameter _ oracle)
      cases ((select parameter (Grid.Nearest.Basic.rounded grid proposal)).run
        (fun point => ((handlers point).run oracle).value)).value with
      | some accepted => rfl
      | none => exact induction _ _

/-- Expand the actual acceptance callbacks while retaining the complete original root-search execution as the value.

Each handler runs once per actual request. Its returned Boolean is cached in
the original point log, while its own protocol retains the internal checks.
The error carrier is empty because these handlers return ordinary Boolean replies.
-/
def computation {Question Reply : Type} (handlers : Canonical → Protocol Question Reply Bool)
    (parameter : Canonical) (fuel : Nat) (grid : Fraction.Rational) (proposal : Canonical) :
    Protocol Question Reply (Basic.Execution Canonical Bool (Option Canonical)) :=
  Protocol.map (fun result : Except Empty (Basic.Execution Canonical Bool (Option Canonical)) =>
    match result with
    | .error impossible => nomatch impossible
    | .ok execution => execution)
      (searchUsing (m := Recording Question Reply) (read handlers) parameter fuel grid proposal)

/-- The expanded run retains the exact original numerical root search and every original Boolean callback reply. -/
theorem computation_value {Question Reply : Type} (handlers : Canonical → Protocol Question Reply Bool)
    (parameter : Canonical) (fuel : Nat) (grid : Fraction.Rational) (proposal : Canonical)
    (oracle : Question → Reply) :
    ((computation handlers parameter fuel grid proposal).run oracle).value =
      (Observation.search parameter fuel grid proposal).run
        (fun point => ((handlers point).run oracle).value) := by
  unfold computation
  rewrite [Protocol.map_run_value, search_recorded]
  rfl

/-- Replay from the inner checks retains the complete original root-search result and outer callback log. -/
theorem computation_replay {Question Reply : Type} (handlers : Canonical → Protocol Question Reply Bool)
    (parameter : Canonical) (fuel : Nat) (grid : Fraction.Rational) (proposal : Canonical)
    (oracle : Question → Reply) :
    (computation handlers parameter fuel grid proposal).replayExact
      ((computation handlers parameter fuel grid proposal).run oracle).trace =
      .ok ((Observation.search parameter fuel grid proposal).run
        (fun point => ((handlers point).run oracle).value)) :=
  ((computation handlers parameter fuel grid proposal).replayExact_run oracle).trans
    (congrArg Except.ok (computation_value handlers parameter fuel grid proposal oracle))

/-- Outside-inner-check payload changes preserve the original root result, both logs and every repeated occurrence. -/
theorem payload_erasure {Question Reply Payload : Type} [DecidableEq Question]
    (handlers : Canonical → Protocol Question Reply Bool) (parameter : Canonical) (fuel : Nat)
    (grid : Fraction.Rational) (proposal : Canonical) (oracle : Question → Reply)
    (payload : Payload) (outside : Payload → Question → Reply) :
    let computation := computation handlers parameter fuel grid proposal
    computation.run (Boundary.Trace.overlay (computation.run oracle).trace (outside payload)) =
      computation.run oracle :=
  Protocol.annotation_erasure (computation handlers parameter fuel grid proposal) oracle payload outside

end Expansion

end Purelib.RootIsolation.SquareRoot.Newton.Search.Observation
