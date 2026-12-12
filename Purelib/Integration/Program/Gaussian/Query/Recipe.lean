module
import Purelib.Approximation.Gaussian.Enclosure.Ball.Data
public import Purelib.Approximation.Gaussian.Process.Recipe.Basic
public import Purelib.Integration.CCL.Queries
public import Purelib.Computation.Query.Computation
import Purelib.Computation.Query.Basic

section
@[expose] public section

/-!
# Finite numerical chart expressions for transducer replay

The expression contains only displayed arithmetic data and cached center
bounds.  It has no model evaluator or hidden process callback.  Its source
accuracy request is pure finite arithmetic; observing its ball performs one
explicit model query and transforms that retained reply.

These expressions are the numerical part of the existing chart operations,
not independent semantic enclosure certificates.  `Represents` below ties a
generated expression to an actual certified process.  In particular, a raw
division expression alone does not establish apartness or accuracy.  The
controller bridge must derive that representation and reject invalid numeric
decisions; this module alone is not an arbitrary-prefix replay theorem.
-/

namespace Purelib.Approximation.Gaussian.Process.Recipe

open Purelib.Approximation.Gaussian
open Purelib.Integration.CCL
open Purelib.Computation.Query (Protocol)

/-- Transform one checked model reading while retaining its updated acquisition state. -/
def ballUsing {Question : Type*} {Reply : Type*} {State : Type*} {Error : Type*}
    (control : Queries.Control) (recipe : Recipe)
    (reader : Nat → State → Protocol Question Reply (Except Error (Queries.CachedModel × State)))
    (index : Nat) (state : State) : Protocol Question Reply
      (Except Error (Except Queries.InvalidReply Enclosure.Ball.Data.BallData × State)) :=
  (Queries.readUsing control reader index state).map fun result => result.map fun (reading, next) =>
    (reading.map fun value => recipe.transform (Enclosure.Ball.Data.BallData.ofBall value.ball), next)

/-- Execute the retained recipe construction through its original protocol boundary. -/
def ball (control : Queries.Control) (recipe : Recipe) (index : Nat) :
    Queries.QueryComputation (Except Queries.InvalidReply Enclosure.Ball.Data.BallData) :=
  (Queries.read control index).map fun result =>
    result.map fun reading => recipe.transform (Enclosure.Ball.Data.BallData.ofBall reading.ball)

/-- Recipe execution transforms the original checked reading and preserves its complete ordered trace. -/
theorem ball_run (control : Queries.Control) (recipe : Recipe) (index : Nat)
    (oracle : Nat → Queries.CachedModel) :
    (ball control recipe index).run oracle =
      ((Queries.read control index).map fun result =>
        result.map fun reading => recipe.transform (Enclosure.Ball.Data.BallData.ofBall reading.ball)).run oracle :=
  rfl

/-- The recipe ball query records exactly the original requested index and its oracle reply. -/
theorem ball_trace (control :
  Queries.Control) (recipe : Recipe) (index : Nat)
    (oracle : Nat → Queries.CachedModel) :
    ((recipe.ball control index).run oracle).trace = [⟨index, oracle index⟩] :=
  (congrArg (fun execution => execution.trace) (ball_run control recipe index oracle)).trans
    ((Protocol.map_run_trace _ _ _).trans (Queries.read_trace control index oracle))

end Purelib.Approximation.Gaussian.Process.Recipe

end
