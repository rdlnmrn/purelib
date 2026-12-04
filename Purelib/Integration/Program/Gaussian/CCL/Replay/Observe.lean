module
import Purelib.Data.Rat.Fraction
public import Purelib.Integration.Program.Gaussian.Query.Recipe
import Purelib.Approximation.Gaussian.Enclosure.Ball.Data
import Purelib.Approximation.Gaussian.Process.Recipe.Cursor
import Purelib.CCL.Progressive.IntegrationQueries
public import Purelib.Data.CCL.Transducer.Replay.Check
import Purelib.Data.CCL.Transducer.Replay.Failure
import Purelib.Computation.Query.Computation

section
@[expose] public section

/-!
# Finite numerical controller and adaptive replay

All executable state below is finite chart syntax, rational bounds, natural
source indices and bit lists.  In particular, neither a `Process` nor a
source evaluator occurs in a returned state.  Each productive chunk records
its model reads, including the second read after a residual inverse chart
change.  Buffered bits do not perform a model query.

This is the numerical interpreter.  Its connection to the certified
transducer is established separately; successful replay of an invented log
does not certify global coherence of its replies.
-/

namespace Purelib.Approximation.Gaussian.Process.Recipe.Cursor

open Purelib.Approximation.Gaussian
open Purelib.CCL.Progressive
open Purelib.Computation.Query (Protocol)
open Purelib.Data.CCL.Transducer
open Purelib.Data.Rat

/-- Observe the refined cursor through the supplied stateful model reader. -/
def observeUsing {Question : Type*} {Reply : Type*} {State : Type*} {Error : Type*}
    (control : IntegrationReplay.Control)
    (reader : Nat → State → Protocol Question Reply (Except Error (IntegrationReplay.CachedModel × State)))
    (cursor : Cursor) (target : Fraction.Rational) (state : State) : Protocol Question Reply
      (Except Error (Except Data.CCL.Transducer.Replay.Failure (Cursor × Enclosure.Ball.Data.BallData) × State)) :=
  let next := cursor.refined control target
  (ballUsing control next.recipe reader next.index state).map fun result => result.map fun (ball, updated) =>
    (match ball with
      | .error error => .error (.source error)
      | .ok value => (Replay.Check.checkedBall next.index target value).map (fun checked => (next, checked)),
      updated)

/-- Execute the retained cursor observation construction with its original explicit failures. -/
def observe (control : IntegrationReplay.Control) (cursor : Cursor) (target : Fraction.Rational) :
    IntegrationReplay.QueryComputation (Except Data.CCL.Transducer.Replay.Failure
      (Cursor × Enclosure.Ball.Data.BallData)) :=
  let next := cursor.refined control target
  (ball control next.recipe next.index).map fun result =>
    match result with
    | .error error => .error (.source error)
    | .ok value => (Replay.Check.checkedBall next.index target value).map fun checked => (next, checked)

/-- Cursor execution checks the original transformed ball and retains the same refined cursor and query log. -/
theorem observe_run (control : IntegrationReplay.Control) (cursor : Cursor) (target : Fraction.Rational)
    (oracle : Nat → IntegrationReplay.CachedModel) :
    (observe control cursor target).run oracle =
      let next := cursor.refined control target
      ((ball control next.recipe next.index).map fun result =>
        match result with
        | .error error => .error (.source error)
        | .ok ball => (Replay.Check.checkedBall next.index target ball).map fun checked =>
            (next, checked)).run oracle :=
  rfl

end Purelib.Approximation.Gaussian.Process.Recipe.Cursor

end
