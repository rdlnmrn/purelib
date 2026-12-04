module
import Purelib.Data.Gaussian.Norm.Comparison
public import Purelib.Integration.Program.Gaussian.CCL.Replay.Observe
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Enclosure.Ball.Data
import Purelib.Approximation.Gaussian.Enclosure.Ball.Data.Bounds
import Purelib.Approximation.Gaussian.Process.Normalization.Data
import Purelib.Approximation.Gaussian.Process.Recipe.Cursor
public import Purelib.Approximation.Gaussian.Process.Recipe.Inverse
import Purelib.CCL.Progressive.IntegrationQueries
import Purelib.Data.CCL.Encoding.Padding.Residual
public import Purelib.Data.CCL.Transducer.Emission.Initial.Budget
import Purelib.Data.CCL.Transducer.Mode.Basic
import Purelib.Data.CCL.Transducer.Replay.Emission
public import Purelib.Data.CCL.Transducer.Replay.Emission.Step
import Purelib.Data.CCL.Transducer.Replay.Failure
import Purelib.Data.CCL.Transducer.Replay.Mode
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Computation.Query.Computation

/-!
# Finite numerical controller and adaptive replay

The controller's inspectable query constructions supply the phase decisions
for both ordinary replay and expanded model reads. Returned states retain
only finite chart syntax, rational bounds, source indices and bit lists.
Residual inversion requests its second model only after the actual first
reading selects that branch. Explicit source failures stop that continuation.
-/

@[expose] public section

namespace Purelib.Integration.Program.Gaussian.CCL.Replay.Controller

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Enclosure.Ball.Data.Bounds (smallUpper)
open Purelib.Approximation.Gaussian.Process.Normalization.Data (Domain inverseDomain)
open Purelib.Approximation.Gaussian.Process.Recipe (Cursor)
open Purelib.CCL.Progressive
open Purelib.Computation.Query (Protocol)
open Purelib.Data.CCL.Encoding
open Purelib.Data.CCL.Transducer
open Purelib.Data.CCL.Transducer.Replay (Failure)
open Purelib.Data.Gaussian
open Purelib.Data.Rat

/-- Execute the original initial emission query construction. -/
def initialStep (control : IntegrationReplay.Control) (cursor : Cursor) :
    IntegrationReplay.QueryComputation (Except Failure Replay.Emission) :=
  (Cursor.observe control cursor Emission.Initial.Budget.initialRadiusSq).map fun result =>
    result.map fun (next, ball) => Replay.Emission.Step.initialAfter control next ball

/-- Initial execution retains the same observed cursor, emission and complete model-query log. -/
theorem initialStep_run (control : IntegrationReplay.Control) (cursor : Cursor)
    (oracle : Nat → IntegrationReplay.CachedModel) :
    (initialStep control cursor).run oracle =
      ((Cursor.observe control cursor Emission.Initial.Budget.initialRadiusSq).map fun result =>
        result.map fun (next, ball) => Replay.Emission.Step.initialAfter control next ball).run oracle :=
  rfl

/-- Execute the retained low emission query construction at its original count. -/
def lowStep (control : IntegrationReplay.Control) (count : Nat) (cursor : Cursor) :
    IntegrationReplay.QueryComputation (Except Failure Replay.Emission) :=
  (Cursor.observe control cursor Emission.Initial.Budget.initialRadiusSq).map fun result =>
    result.bind fun (next, ball) => Replay.Emission.Step.lowAfter control count next ball

/-- Low execution retains the same observation, count-indexed emission and complete model-query log. -/
theorem lowStep_run (control : IntegrationReplay.Control) (count : Nat) (cursor : Cursor)
    (oracle : Nat → IntegrationReplay.CachedModel) :
    (lowStep control count cursor).run oracle =
      ((Cursor.observe control cursor Emission.Initial.Budget.initialRadiusSq).map fun result =>
        result.bind fun (next, ball) => Replay.Emission.Step.lowAfter control count next ball).run oracle :=
  rfl

/-- Execute the original loop emission query construction at its retained domain target. -/
def loopStep (control : IntegrationReplay.Control) (kind : Mode.Basic.RegularKind) (count : Nat)
    (cursor : Cursor) (domain : Domain) :
    IntegrationReplay.QueryComputation (Except Failure Replay.Emission) :=
  (Cursor.observe control cursor domain.target).map fun result =>
    result.bind fun (next, ball) => Replay.Emission.Step.loopAfter control kind count next ball

/-- Loop execution retains the same target-indexed observation, checked emission and complete model-query log. -/
theorem loopStep_run (control : IntegrationReplay.Control) (kind : Mode.Basic.RegularKind) (count : Nat)
    (cursor : Cursor) (domain : Domain) (oracle : Nat → IntegrationReplay.CachedModel) :
    (loopStep control kind count cursor domain).run oracle =
      ((Cursor.observe control cursor domain.target).map fun result =>
        result.bind fun (next, ball) => Replay.Emission.Step.loopAfter control kind count next ball).run oracle :=
  rfl

/-- Choose the retained residual padding emission or the original inverse-loop cursor and domain.

Both query execution routes use this decision after observing the residual
ball, so the conditional second observation receives the same cursor and
domain in each route. -/
def residualDecision (control : IntegrationReplay.Control) (count : Nat) (upper : Fraction.Rational)
    (cursor : Cursor) (ball : Enclosure.Ball.Data.BallData) : Replay.Emission ⊕ (Cursor × Domain) :=
  if smallUpper ball < Padding.Residual.paddingTarget (count + 1) then
    .inl ⟨[true], .residual cursor (count + 1) (smallUpper ball)⟩
  else
    let lowerSq := Basic.Canonical.Norm.Comparison.normSqFromReduced ball.center / 2 - ball.radiusSq
    .inr (Process.Recipe.Inverse.inverseCursor control cursor lowerSq count, inverseDomain count upper)

/-- Execute the retained residual padding or inverse-loop construction. -/
def residualAfter (control : IntegrationReplay.Control) (count : Nat) (upper : Fraction.Rational)
    (cursor : Cursor) (ball : Enclosure.Ball.Data.BallData) :
    IntegrationReplay.QueryComputation (Except Failure Replay.Emission) :=
  match residualDecision control count upper cursor ball with
  | .inl emission => .pure (.ok emission)
  | .inr (inverse, domain) => loopStep control .loop count inverse domain

/-- Residual execution keeps the same padding decision and conditional inverse-loop query log. -/
theorem residualAfter_run (control : IntegrationReplay.Control) (count : Nat) (upper : Fraction.Rational)
    (cursor : Cursor) (ball : Enclosure.Ball.Data.BallData) (oracle : Nat → IntegrationReplay.CachedModel) :
    (residualAfter control count upper cursor ball).run oracle =
      (if smallUpper ball < Padding.Residual.paddingTarget (count + 1) then
        .pure (.ok ⟨[true], .residual cursor (count + 1) (smallUpper ball)⟩)
      else
        let lowerSq := Basic.Canonical.Norm.Comparison.normSqFromReduced ball.center / 2 - ball.radiusSq
        loopStep control .loop count (Process.Recipe.Inverse.inverseCursor control cursor lowerSq count)
          (inverseDomain count upper)).run oracle := by
  unfold residualAfter residualDecision
  by_cases h : smallUpper ball < Padding.Residual.paddingTarget (count + 1)
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Execute the retained residual observation and its actual selected continuation. -/
def residualStep (control : IntegrationReplay.Control) (cursor : Cursor) (count : Nat)
    (upper : Fraction.Rational) : IntegrationReplay.QueryComputation (Except Failure Replay.Emission) :=
  (Cursor.observe control cursor (Padding.Residual.paddingTarget (count + 1) / 6)).bind fun result =>
    match result with
    | .error error => .pure (.error error)
    | .ok (next, ball) => residualAfter control count upper next ball

/-- Residual execution stops at the same source failure or consumes its original successful observation once. -/
theorem residualStep_run (control : IntegrationReplay.Control) (cursor : Cursor) (count : Nat)
    (upper : Fraction.Rational) (oracle : Nat → IntegrationReplay.CachedModel) :
    (residualStep control cursor count upper).run oracle =
      ((Cursor.observe control cursor (Padding.Residual.paddingTarget (count + 1) / 6)).bind fun result =>
        match result with
        | .error error => .pure (.error error)
        | .ok (next, ball) => residualAfter control count upper next ball).run oracle := rfl

/-- Execute the exact retained mode's shared controller construction. -/
def step (control : IntegrationReplay.Control) :
    Replay.Mode → IntegrationReplay.QueryComputation (Except Failure Replay.Emission) :=
  fun mode => match mode with
    | .initial cursor => initialStep control cursor
    | .low count cursor => lowStep control count cursor
    | .loop kind count cursor domain => loopStep control kind count cursor domain
    | .residual cursor count upper => residualStep control cursor count upper

/-- Run one finite controller step with the actual state returned by each model read.

Residual inversion makes its second observation only after the first checked
ball selects that branch. Each subsequent read receives the state returned by
the preceding read, and any acquisition or source failure stops the step. -/
def stepUsing {Question : Type*} {Reply : Type*} {State : Type*} {Error : Type*}
    (control : IntegrationReplay.Control)
    (reader : Nat → State → Protocol Question Reply (Except Error (IntegrationReplay.CachedModel × State)))
    (mode : Replay.Mode) (state : State) :
    Protocol Question Reply (Except Error (Except Failure Replay.Emission × State)) :=
  let observe := fun cursor target current => Cursor.observeUsing control reader cursor target current
  let initial := fun cursor current => (observe cursor Emission.Initial.Budget.initialRadiusSq current).map
    fun result => result.map fun (observed, next) => (observed.map fun (cursor, ball) =>
      Replay.Emission.Step.initialAfter control cursor ball, next)
  let low := fun count cursor current => (observe cursor Emission.Initial.Budget.initialRadiusSq current).map
    fun result => result.map fun (observed, next) => (observed.bind fun (cursor, ball) =>
      Replay.Emission.Step.lowAfter control count cursor ball, next)
  let loop := fun kind count cursor domain current => (observe cursor domain.target current).map fun result =>
    result.map fun (observed, next) => (observed.bind fun (cursor, ball) =>
      Replay.Emission.Step.loopAfter control kind count cursor ball, next)
  match mode with
  | .initial cursor => initial cursor state
  | .low count cursor => low count cursor state
  | .loop kind count cursor domain => loop kind count cursor domain state
  | .residual cursor count upper =>
      (observe cursor (Padding.Residual.paddingTarget (count + 1) / 6) state).bind fun result =>
        match result with
        | .error error => Protocol.pure (.error error)
        | .ok (.error error, next) => Protocol.pure (.ok (.error error, next))
        | .ok (.ok (nextCursor, ball), next) =>
            match residualDecision control count upper nextCursor ball with
            | .inl emission => Protocol.pure (.ok (.ok emission, next))
            | .inr (inverse, domain) => loop .loop count inverse domain next

end Purelib.Integration.Program.Gaussian.CCL.Replay.Controller
