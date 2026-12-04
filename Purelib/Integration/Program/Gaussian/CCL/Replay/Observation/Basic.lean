module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.CCL.Progressive.IntegrationQueries
import Purelib.Integration.CertifiedProgram
import Purelib.Data.CCL.Transducer.Replay.Failure
import Purelib.Data.CCL.Transducer.Replay.Machine.Basic
public import Purelib.Integration.Program.Gaussian.CCL.Replay.Machine
import Purelib.Computation.Query.Computation

/-!
# Retained integration observations

The selected integration reading and advanced replay machine form one
retained successful observation. Request continuation keeps the original
query computation and explicit source or machine failure outcomes.
-/

namespace Purelib.Integration.Program.Gaussian.CCL.Replay

-- The established family namespace and its retained carrier both use
-- Observation; preserve their original public names in this owner.

open Purelib.CCL.Progressive.IntegrationReplay
open Purelib.Integration.CertifiedProgram (Request InvalidRequest)
open Purelib.Integration.Program.Gaussian.CCL.Replay
open Purelib.Computation.Query
open Purelib.Data.CCL.Transducer.Replay renaming Machine -> ReplayMachine, Failure -> ReplayFailure
open Purelib.Approximation.Gaussian

@[expose] public section

set_option genInjectivity false in
/-- The original selected integration reading together with its retained replay machine.

Both fields are the actual successful observation data, retaining the
selected reading's index and the machine's emitted and pending words. -/
structure Observation where
  /-- The original selected integration reading and its retained index. -/ selected : Reading
  /-- The exact replay machine advanced from the selected reading. -/ machine : ReplayMachine

constructive_injectivity Observation

end

namespace Observation

/-- Read the exact emitted word from the retained observation machine.

The word is read from the same retained replay machine; no machine
advance, source query or prefix reconstruction is performed. -/
@[expose] public def word (observation : Observation) : List Bool := observation.machine.emitted

end Observation

namespace Observation.Basic

/-- Execute the original selected-reading continuation through its retained query construction. -/
@[expose] public def continueObservation (control : Control) (count : Nat) :
    Except InvalidReply Reading → QueryComputation (Except ReplayFailure Observation) :=
  fun selected => match selected with
    | .error error => .pure (.error (.source error))
    | .ok reading => (Machine.advance control (.initial reading.index) count).map fun result =>
        result.map fun machine => ⟨reading, machine⟩

/-- Selected-reading execution preserves the original source failure or exact advanced observation and query trace. -/
public theorem continueObservation_run (control : Control) (count : Nat) (selected : Except InvalidReply Reading)
    (oracle : Nat → CachedModel) :
    (continueObservation control count selected).run oracle =
      ((match selected with
      | .error error => .pure (.error (.source error))
      | .ok selected => (Machine.advance control (.initial selected.index) count).map fun result =>
          result.map fun machine => (⟨selected, machine⟩ : Observation)) :
        QueryComputation (Except ReplayFailure Observation)).run oracle := rfl

/-- Execute the shared observation construction selected by the original request and finite bit count. -/
@[expose] public def computation (control : Control) (request : Request) (count : Nat) :
    QueryComputation (Except ReplayFailure Observation) :=
  (requestReading control request).bind (continueObservation control count)

/-- Run the selected reading and finite replay using the actual state returned by model acquisition.

The selected reading is acquired first. The requested bit count bounds replay;
each subsequent source read receives the state returned by its predecessor. -/
@[expose] public def computationUsing {Question : Type*} {Reply : Type*} {State : Type*} {Error : Type*}
    (control : Control) (request : Request)
    (count : Nat) (reader : Nat → State → Protocol Question Reply (Except Error (CachedModel × State)))
    (state : State) : Protocol Question Reply (Except Error (Except ReplayFailure Observation × State)) :=
  (requestReadingUsing control request reader state).bind fun result => match result with
  | .error error => Protocol.pure (.error error)
  | .ok (.error error, next) => Protocol.pure (.ok (.error (.source error), next))
  | .ok (.ok selected, next) =>
      (Machine.advanceUsing control reader count (.initial selected.index) next).map fun returned =>
        returned.map fun (machine, final) => (machine.map fun value => ⟨selected, value⟩, final)

/-- Observation execution consumes its original selected reply once and retains the complete ordered model-query log. -/
public theorem computation_run (control : Control) (request : Request) (count : Nat) (oracle : Nat → CachedModel) :
    (computation control request count).run oracle =
      ((requestReading control request).bind (continueObservation control count)).run oracle := rfl

end Observation.Basic

end Purelib.Integration.Program.Gaussian.CCL.Replay
