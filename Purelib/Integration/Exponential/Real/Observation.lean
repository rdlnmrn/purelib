module

public import Purelib.Integration.Exponential.Real
public import Purelib.Integration.Cell.Numerical.Continuous.Observation.Continuation
public import Purelib.Approximation.Gaussian.Exponential.Horner.Real.State
public import Purelib.Approximation.Gaussian.Process.Coordinate.Observation
import Purelib.Computation.Query.Computation
import Purelib.Approximation.Bound.Process
import Purelib.Approximation.Gaussian.Sequence.Process
import Purelib.Integration.Cell.Numerical
import Purelib.Integration.Cell.Numerical.Common.Observation
import Purelib.Integration.Cell.Numerical.Continuous.Observation
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Gaussian operations behind real exponential point requests

Each rational unit tag owns its original finite Gaussian Horner process.
Displayed requests retain that tag together with the exact refinement or ball
readback. Checked responses cannot silently change the point or operation.
-/

public section

namespace Purelib.Integration.Exponential.Real.Observation

open Purelib.Approximation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Approximation.Gaussian.Process
open Purelib.Computation.Query
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Integration.NumericalFrontier
open Purelib.Integration.NumericalFrontier.Continuous
open Purelib.Integration.NumericalFrontier.Continuous.Observation

/-- An original rational exponential point inside the unit integration interval. -/
abbrev Point := {point : Fraction.Rational // 0 ≤ point ∧ point ≤ 1}

/-- The exact Gaussian finite process attached to an original rational unit point. -/
@[expose] def process (point : Point) : Gaussian.Process :=
  (Horner.Real.approximation point.val point.property).toProcess

/-- The original finite Gaussian process index has executable equality. -/
instance processStateDecidableEq (point : Point) : DecidableEq (process point).State :=
  Sequence.ApproximationData.stateDecidableEq (Horner.Real.approximation point.val point.property)

/-- A tagged original Gaussian refinement or ball readback. -/
abbrev Query := Point × Coordinate.Observation.Request Nat

/-- A reply retains the rational point owning its original Gaussian operation. -/
abbrev Reply := Σ point : Point, Coordinate.Observation.Reply (process point)

set_option genInjectivity false in
/-- A Gaussian reply identifies a different rational point or a different original operation. -/
inductive Failure where
  /-- The reply belongs to a different rational point. -/
  | point (requested reported : Point) (different : reported ≠ requested)
  /-- The returned operation is not the original refinement or ball request. -/
  | operation (point : Point) (invalid : Coordinate.Observation.Invalid Nat)

constructive_injectivity Failure

/-- Execute the original finite Gaussian operation at its retained rational point. -/
@[expose] def original (query : Query) : Reply :=
  ⟨query.1, Coordinate.Observation.original (process query.1) query.2⟩

/-- Observe a real coordinate through its actual tagged Gaussian replies.

The first returned refinement selects the second request. Point mismatches are
outer failures; operation mismatches are retained in the inner execution with
the replies received up to that point. -/
@[expose] def coordinateProtocol (point : Point)
    (previous : Coordinate.State (process point) (0 : Nat) Basic.Canonical.re)
    (request : AccuracyRequest) :
    Protocol Query Reply
      (Except Failure (Basic.Execution (Coordinate.Observation.Request Nat)
        (Coordinate.Observation.Reply (process point))
        (Except (Coordinate.Observation.Invalid Nat)
          (Coordinate.Observation.CertifiedState Norm.Coordinates.re_sub_sq_le_basic_normSq
            previous request.tolerance request.positive)))) :=
  let refinement := Coordinate.Observation.refinementRequest previous request.tolerance request.positive
  (Protocol.query (point, refinement)).bind fun tagged =>
    if owner : tagged.1 = point then
      let reply : Coordinate.Observation.Reply (process point) := owner ▸ tagged.2
      let first : Basic.Exchange (Coordinate.Observation.Request Nat)
          (Coordinate.Observation.Reply (process point)) := ⟨refinement, reply⟩
      if same : reply.1 = refinement then
        let next : Coordinate.Observation.ReturnedState previous request.tolerance request.positive :=
          (show Coordinate.Observation.Response (process point) refinement from same ▸ reply.2)
        let ballRequest : Coordinate.Observation.Request Nat := .ball next.val
        (Protocol.query (point, ballRequest)).bind fun taggedBall =>
          if ballOwner : taggedBall.1 = point then
            let ballReply : Coordinate.Observation.Reply (process point) := ballOwner ▸ taggedBall.2
            let trace := [first, ⟨ballRequest, ballReply⟩]
            let returnedRequest : Coordinate.Observation.Request Nat := ballReply.1
            if ballSame : returnedRequest = ballRequest then
              let ball : Coordinate.Observation.Response (process point) (.ball next.val) :=
                (show Coordinate.Observation.Response (process point) ballRequest from ballSame ▸ ballReply.2)
              Protocol.pure (.ok ⟨.ok (Coordinate.Observation.assembleState
                Norm.Coordinates.re_sub_sq_le_basic_normSq previous request.tolerance request.positive next ball),
                trace⟩)
            else
              Protocol.pure (.ok ⟨.error ⟨ballRequest, ballReply.1, ballSame⟩, trace⟩)
          else Protocol.pure (.error (.point point taggedBall.1 ballOwner))
      else Protocol.pure (.ok ⟨.error ⟨refinement, reply.1, same⟩, [first]⟩)
    else Protocol.pure (.error (.point point tagged.1 owner))

/-- A refinement reply owned by another point stops the request immediately. -/
theorem coordinateProtocol_point_failure (point : Point)
    (previous : Coordinate.State (process point) (0 : Nat) Basic.Canonical.re)
    (request : AccuracyRequest) (oracle : Query → Reply)
    (different : (oracle (point, Coordinate.Observation.refinementRequest previous
      request.tolerance request.positive)).1 ≠ point) :
    ((coordinateProtocol point previous request).run oracle).value =
      .error (.point point (oracle (point, Coordinate.Observation.refinementRequest previous
        request.tolerance request.positive)).1 different) := by
  dsimp only [coordinateProtocol, Protocol.bind, Protocol.query]
  split
  · rename_i same
    exact (different same).elim
  · rfl

/-- A mismatched refinement owner records just the single tagged exchange. -/
theorem coordinateProtocol_point_failure_trace (point : Point)
    (previous : Coordinate.State (process point) (0 : Nat) Basic.Canonical.re)
    (request : AccuracyRequest) (oracle : Query → Reply)
    (different : (oracle (point, Coordinate.Observation.refinementRequest previous
      request.tolerance request.positive)).1 ≠ point) :
    ((coordinateProtocol point previous request).run oracle).trace =
      [⟨(point, Coordinate.Observation.refinementRequest previous request.tolerance request.positive),
        oracle (point, Coordinate.Observation.refinementRequest previous request.tolerance request.positive)⟩] := by
  dsimp only [coordinateProtocol, Protocol.bind, Protocol.query]
  split
  · rename_i same
    exact (different same).elim
  · rfl

/-- A wrong refinement operation retains the exact inner and tagged exchanges.

The point is checked first; an operation mismatch stops before a ball request. -/
theorem coordinateProtocol_refinement_failure (point : Point)
    (previous : Coordinate.State (process point) (0 : Nat) Basic.Canonical.re)
    (request : AccuracyRequest) (oracle : Query → Reply) :
    let refinement := Coordinate.Observation.refinementRequest previous request.tolerance request.positive
    ∀ (owner : (oracle (point, refinement)).1 = point)
      (different : (owner ▸ (oracle (point, refinement)).2).1 ≠ refinement),
      (coordinateProtocol point previous request).run oracle =
        ⟨.ok ⟨.error ⟨refinement, (owner ▸ (oracle (point, refinement)).2).1, different⟩,
          [⟨refinement, owner ▸ (oracle (point, refinement)).2⟩]⟩,
          [⟨(point, refinement), oracle (point, refinement)⟩]⟩ := by
  dsimp only
  intro owner different
  dsimp only [coordinateProtocol, Protocol.bind, Protocol.query, Protocol.pure]
  rewrite (config := {transparency := .default}) [dite_eq_left owner, dite_eq_right different]
  rfl

/-- A wrong owner for the selected ball stops after both tagged exchanges.

The selected ball request uses the state returned by the actual refinement. -/
theorem coordinateProtocol_ball_point_failure (point : Point)
    (previous : Coordinate.State (process point) (0 : Nat) Basic.Canonical.re)
    (request : AccuracyRequest) (oracle : Query → Reply) :
    let refinement := Coordinate.Observation.refinementRequest previous request.tolerance request.positive
    ∀ (owner : (oracle (point, refinement)).1 = point)
      (same : (owner ▸ (oracle (point, refinement)).2).1 = refinement),
      let reply : Coordinate.Observation.Reply (process point) := owner ▸ (oracle (point, refinement)).2
      let next : Coordinate.Observation.ReturnedState previous request.tolerance request.positive :=
        (show Coordinate.Observation.Response (process point) refinement from same ▸ reply.2)
      let ballRequest : Coordinate.Observation.Request Nat := .ball next.val
      ∀ (different : (oracle (point, ballRequest)).1 ≠ point),
        (coordinateProtocol point previous request).run oracle =
          ⟨.error (.point point (oracle (point, ballRequest)).1 different),
            [⟨(point, refinement), oracle (point, refinement)⟩,
              ⟨(point, ballRequest), oracle (point, ballRequest)⟩]⟩ := by
  dsimp only
  intro owner same different
  dsimp only [coordinateProtocol, Protocol.bind, Protocol.query, Protocol.pure]
  rewrite (config := {transparency := .default}) [dite_eq_left owner, dite_eq_left same]
  dsimp only [Protocol.bind, Protocol.query, Protocol.pure]
  rewrite (config := {transparency := .default}) [dite_eq_right different]
  rfl

/-- A wrong ball operation retains both exact inner exchanges and both tagged exchanges.

The returned invalidity identifies the selected ball request and the operation
reported by its actual point-owned reply. -/
theorem coordinateProtocol_ball_operation_failure (point : Point)
    (previous : Coordinate.State (process point) (0 : Nat) Basic.Canonical.re)
    (request : AccuracyRequest) (oracle : Query → Reply) :
    let refinement := Coordinate.Observation.refinementRequest previous request.tolerance request.positive
    ∀ (owner : (oracle (point, refinement)).1 = point)
      (same : (owner ▸ (oracle (point, refinement)).2).1 = refinement),
      let reply : Coordinate.Observation.Reply (process point) := owner ▸ (oracle (point, refinement)).2
      let next : Coordinate.Observation.ReturnedState previous request.tolerance request.positive :=
        (show Coordinate.Observation.Response (process point) refinement from same ▸ reply.2)
      let ballRequest : Coordinate.Observation.Request Nat := .ball next.val
      ∀ (ballOwner : (oracle (point, ballRequest)).1 = point)
        (different : (ballOwner ▸ (oracle (point, ballRequest)).2).1 ≠ ballRequest),
        (coordinateProtocol point previous request).run oracle =
          ⟨.ok ⟨.error ⟨ballRequest, (ballOwner ▸ (oracle (point, ballRequest)).2).1, different⟩,
            [⟨refinement, reply⟩, ⟨ballRequest, ballOwner ▸ (oracle (point, ballRequest)).2⟩]⟩,
            [⟨(point, refinement), oracle (point, refinement)⟩,
              ⟨(point, ballRequest), oracle (point, ballRequest)⟩]⟩ := by
  dsimp only
  intro owner same ballOwner different
  dsimp only [coordinateProtocol, Protocol.bind, Protocol.query, Protocol.pure]
  rewrite (config := {transparency := .default}) [dite_eq_left owner, dite_eq_left same]
  dsimp only [Protocol.bind, Protocol.query, Protocol.pure]
  rewrite (config := {transparency := .default}) [dite_eq_left ballOwner, dite_eq_right different]
  rfl

/-- Matching replies return the state assembled from the two actual replies.

Both the inner coordinate trace and the outer tagged trace retain the same
ordered refinement and selected ball exchanges. -/
theorem coordinateProtocol_success (point : Point)
    (previous : Coordinate.State (process point) (0 : Nat) Basic.Canonical.re)
    (request : AccuracyRequest) (oracle : Query → Reply) :
    let refinement := Coordinate.Observation.refinementRequest previous request.tolerance request.positive
    ∀ (owner : (oracle (point, refinement)).1 = point)
      (same : (owner ▸ (oracle (point, refinement)).2).1 = refinement),
      let reply : Coordinate.Observation.Reply (process point) := owner ▸ (oracle (point, refinement)).2
      let next : Coordinate.Observation.ReturnedState previous request.tolerance request.positive :=
        (show Coordinate.Observation.Response (process point) refinement from same ▸ reply.2)
      let ballRequest : Coordinate.Observation.Request Nat := .ball next.val
      ∀ (ballOwner : (oracle (point, ballRequest)).1 = point)
        (ballSame : (ballOwner ▸ (oracle (point, ballRequest)).2).1 = ballRequest),
        (coordinateProtocol point previous request).run oracle =
          ⟨.ok ⟨.ok (Coordinate.Observation.assembleState Norm.Coordinates.re_sub_sq_le_basic_normSq
              previous request.tolerance request.positive next
              (show Coordinate.Observation.Response (process point) ballRequest from
                ballSame ▸ (ballOwner ▸ (oracle (point, ballRequest)).2).2)),
            [⟨refinement, reply⟩, ⟨ballRequest, ballOwner ▸ (oracle (point, ballRequest)).2⟩]⟩,
            [⟨(point, refinement), oracle (point, refinement)⟩,
              ⟨(point, ballRequest), oracle (point, ballRequest)⟩]⟩ := by
  dsimp only
  intro owner same ballOwner ballSame
  dsimp only [coordinateProtocol, Protocol.bind, Protocol.query, Protocol.pure]
  rewrite (config := {transparency := .default}) [dite_eq_left owner, dite_eq_left same]
  dsimp only [Protocol.bind, Protocol.query, Protocol.pure]
  rewrite (config := {transparency := .default}) [dite_eq_left ballOwner, dite_eq_left ballSame]
  rfl

/-- Original tagged replies retain the complete direct coordinate execution.

The inner result is the original requested state, and its trace retains the
refinement and returned state's ball in their original order. -/
theorem coordinateProtocol_original (point : Point)
    (previous : Coordinate.State (process point) (0 : Nat) Basic.Canonical.re) (request : AccuracyRequest) :
    ((coordinateProtocol point previous request).run original).value =
      .ok ((Coordinate.Observation.coordinateProtocol Norm.Coordinates.re_sub_sq_le_basic_normSq previous
        request.tolerance request.positive).run (Coordinate.Observation.original (process point))) := by
  have actual := coordinateProtocol_success point previous request original rfl rfl rfl rfl
  rw [actual]
  apply congrArg Except.ok
  apply Basic.Execution.ext
  · refine Eq.trans ?_ (Coordinate.Observation.coordinateProtocol_original
      Norm.Coordinates.re_sub_sq_le_basic_normSq previous request.tolerance request.positive).symm
    apply congrArg Except.ok
    apply Subtype.ext
    rfl
  · exact (Coordinate.Observation.coordinateProtocol_original_trace
      Norm.Coordinates.re_sub_sq_le_basic_normSq previous request.tolerance request.positive).symm

/-- Exact replay returns the complete result of the actual tagged run. -/
theorem coordinateProtocol_replay (point : Point)
    (previous : Coordinate.State (process point) (0 : Nat) Basic.Canonical.re)
    (request : AccuracyRequest) (oracle : Query → Reply) :
    (coordinateProtocol point previous request).replayExact
      ((coordinateProtocol point previous request).run oracle).trace =
        .ok ((coordinateProtocol point previous request).run oracle).value :=
  (coordinateProtocol point previous request).replayExact_run oracle

/-- Return the actual coordinate state and its cached interval to the original numerical point request.

The exact source-owner equality transports the same returned state; the
reading is its already constructed coordinate interval. No refinement or
Gaussian ball readback is repeated. -/
@[expose] def requestReply (point : Point) (previous : (Horner.Real.source point.val).State)
    (request : AccuracyRequest)
    (next : Coordinate.Observation.CertifiedState Norm.Coordinates.re_sub_sq_le_basic_normSq
      (Horner.Real.originalState point.val point.property previous) request.tolerance request.positive) :
    (NumericalPoint.Selection.request previous :
      NumericalPoint.Selection Horner.Real.source point.val request).Reply := by
  let same := Horner.Real.source_eq_unit point.val point.property
  let state : (Horner.Real.source point.val).State := same.symm ▸ next.val
  have nextEq : next.val = (Horner.Real.unitProcess point.val point.property).request
      (same ▸ previous) request.tolerance request.positive := next.property
  have stateEq : state = (Horner.Real.source point.val).request previous request.tolerance request.positive :=
    (congrArg (fun value : (Horner.Real.unitProcess point.val point.property).State => same.symm ▸ value) nextEq).trans
      (BoundProcess.request_transport _ _ same previous request.tolerance request.positive)
  have readingEq : next.val.interval = (Horner.Real.source point.val).bound state :=
    BoundProcess.bound_transport _ _ same.symm next.val
  exact ⟨⟨state, stateEq⟩, ⟨next.val.interval, readingEq⟩⟩

/-- The original state and cached interval for one selected numerical point branch. -/
@[expose] def originalSelectionReply (point : Point) (request : AccuracyRequest) :
    (choice : NumericalPoint.Selection Horner.Real.source point.val request) → choice.Reply
  | .reuse _ _ _ => ()
  | .request previous =>
      let state := (Horner.Real.source point.val).request previous request.tolerance request.positive
      let reading := (Horner.Real.source point.val).bound state
      ⟨⟨state, rfl⟩, ⟨reading, rfl⟩⟩

/-- Certified replies for one original point branch have the same state and cached reading. -/
theorem selectionReply_unique (point : Point) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Horner.Real.source point.val request) (left right : choice.Reply) :
    left = right := by
  cases choice with
  | reuse retained same accurate =>
      cases left
      cases right
      rfl
  | request previous =>
      rcases left with ⟨⟨leftState, leftStateEq⟩, ⟨leftReading, leftReadingEq⟩⟩
      rcases right with ⟨⟨rightState, rightStateEq⟩, ⟨rightReading, rightReadingEq⟩⟩
      have states : leftState = rightState := leftStateEq.trans rightStateEq.symm
      cases states
      have readings : leftReading = rightReading := leftReadingEq.trans rightReadingEq.symm
      cases readings
      rfl

namespace Progress

/-- The exact original numerical predecessor selected at a rational point. -/
@[expose] def Previous (point : Point) := (Horner.Real.source point.val).State

/-- The exact bank-selection branch that requested this predecessor. -/
@[expose] def Selected (point : Point) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Horner.Real.source point.val request) (previous : Previous point) : Prop :=
  choice = .request previous

/-- The original Gaussian refinement response for that selected predecessor. -/
@[expose] def Refined (point : Point) (request : AccuracyRequest) (previous : Previous point) :=
  Coordinate.Observation.ReturnedState (Horner.Real.originalState point.val point.property previous)
    request.tolerance request.positive

section
attribute [local irreducible] Previous Selected Refined

set_option genInjectivity false in
/-- An actual returned refinement and the exact original selected predecessor. -/
structure Pending (point : Point) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Horner.Real.source point.val request) (Error : Type) where
  /-- The original numerical state supplied to the actual request. -/ previous : Previous point
  /-- The retained point decision requested that exact predecessor. -/ selected : Selected point request choice previous
  /-- The Gaussian state returned by the original refinement. -/ refined : Refined point request previous
  /-- The point, operation or outer-handler failure that interrupted the ball. -/ reason : Error

constructive_injectivity Pending

set_option genInjectivity false in
/-- A failed point decision, retaining its intermediate refinement when available. -/
inductive SelectionFailure (point : Point) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Horner.Real.source point.val request) (Error : Type) where
  /-- No refinement response was returned. -/ | initial (reason : Error)
  /-- The refinement succeeded and its ball read failed. -/ | pending (receipt : Pending point request choice Error)

constructive_injectivity SelectionFailure
end

/-- Check one tagged operation through a finite protocol.

The point is checked before the original operation, and a successful reply
retains the response indexed by that exact operation. -/
@[expose] def checkedProtocol (point : Point)
    (operation : Coordinate.Observation.Request (process point).State) :
    Protocol Query Reply (Except Failure (Coordinate.Observation.Response (process point) operation)) :=
  (Protocol.query (point, operation)).bind fun tagged =>
    if owner : tagged.1 = point then
      let reply : Coordinate.Observation.Reply (process point) := owner ▸ tagged.2
      if same : reply.1 = operation then Protocol.pure (.ok (same ▸ reply.2))
      else Protocol.pure (.error (.operation point ⟨operation, reply.1, same⟩))
    else Protocol.pure (.error (.point point tagged.1 owner))

/-- The original tagged response passes both finite protocol checks. -/
theorem checkedProtocol_original (point : Point)
    (operation : Coordinate.Observation.Request (process point).State) :
    ((checkedProtocol point operation).run original).value =
      .ok (Coordinate.Observation.original_request (process point) operation ▸
        (Coordinate.Observation.original (process point) operation).2) := by
  dsimp only [checkedProtocol, Protocol.bind, Protocol.query, original, Protocol.pure]
  rewrite (config := {transparency := .default}) [dite_eq_left rfl,
    dite_eq_left (Coordinate.Observation.original_request (process point) operation)]
  rfl

/-- A checked operation retains the actual tagged question and reply. -/
theorem checkedProtocol_trace (point : Point)
    (operation : Coordinate.Observation.Request (process point).State) (oracle : Query → Reply) :
    ((checkedProtocol point operation).run oracle).trace = [⟨(point, operation), oracle (point, operation)⟩] := by
  dsimp only [checkedProtocol, Protocol.bind, Protocol.query, Protocol.pure]
  by_cases owner : (oracle (point, operation)).1 = point
  · rewrite (config := {transparency := .default}) [dite_eq_left owner]
    by_cases same : (owner ▸ (oracle (point, operation)).2).1 = operation
    · rewrite (config := {transparency := .default}) [dite_eq_left same]
      rfl
    · rewrite (config := {transparency := .default}) [dite_eq_right same]
      rfl
  · rewrite (config := {transparency := .default}) [dite_eq_right owner]
    rfl

/-- Execute a point decision with finite checked operations and retained progress.

A failed ball read retains the actual returned refinement in the original
pending receipt; an adequate cached selection makes no query. -/
@[expose] def selectionProtocol (point : Point) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Horner.Real.source point.val request) :
    Protocol Query Reply (Except (SelectionFailure point request choice Failure) choice.Reply) := by
  cases choice with
  | reuse retained same accurate => exact Protocol.pure (.ok ())
  | request previous =>
      let state := Horner.Real.originalState point.val point.property previous
      exact (Coordinate.Observation.coordinateWithProtocol (checkedProtocol point)
        Norm.Coordinates.re_sub_sq_le_basic_normSq state request.tolerance request.positive).map fun result =>
        match result with
        | .error (.refinement invalid) => .error (.initial invalid)
        | .error (.ball refined invalid) => .error (.pending ⟨previous, rfl, refined, invalid⟩)
        | .ok next => .ok (requestReply point previous request next)

/-- Original tagged replies return the original selected state and cached reading. -/
theorem selectionProtocol_original (point : Point) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Horner.Real.source point.val request) :
    ((selectionProtocol point request choice).run original).value =
      .ok (originalSelectionReply point request choice) := by
  cases choice with
  | reuse retained same accurate => rfl
  | request previous =>
      unfold selectionProtocol Coordinate.Observation.coordinateWithProtocol
      rw [Protocol.map_run_value, Protocol.bind_run_value, checkedProtocol_original]
      dsimp only [Coordinate.Observation.original, Coordinate.Observation.original_request]
      rw [Protocol.map_run_value, checkedProtocol_original]
      apply congrArg Except.ok
      exact selectionReply_unique _ _ _ _ _

/-- An adequate retained point returns without a tagged Gaussian request. -/
theorem selectionProtocol_reused (point : Point) (request : AccuracyRequest)
    (retained : NumericalPoint Horner.Real.source) (same : point.val = retained.point)
    (accurate : retained.reading.width < request.tolerance) (oracle : Query → Reply) :
    ((selectionProtocol point request (.reuse retained same accurate)).run oracle).trace = [] := rfl

/-- A failed ball request retains the actual refinement and failure in the original pending receipt. -/
theorem selectionProtocol_ball_failure (point : Point) (request : AccuracyRequest)
    (previous : Previous point) (next : Refined point request previous) (oracle : Query → Reply)
    (reason : Failure)
    (refined : ((checkedProtocol point (Coordinate.Observation.refinementRequest
      (Horner.Real.originalState point.val point.property previous) request.tolerance request.positive)).run
        oracle).value = .ok next)
    (failure : ((checkedProtocol point (.ball next.val)).run oracle).value = .error reason) :
    ((selectionProtocol point request (.request previous)).run oracle).value =
      .error (.pending ⟨previous, rfl, next, reason⟩) := by
  have base := Coordinate.Observation.coordinateWithProtocol_ball_failure (checkedProtocol point)
    Norm.Coordinates.re_sub_sq_le_basic_normSq (Horner.Real.originalState point.val point.property previous)
    request.tolerance request.positive next oracle reason refined failure
  let state := Horner.Real.originalState point.val point.property previous
  let finish : Except
      (Coordinate.Observation.CoordinateFailure state request.tolerance request.positive Failure)
      (Coordinate.Observation.CertifiedState Norm.Coordinates.re_sub_sq_le_basic_normSq
        state request.tolerance request.positive) →
      Except (SelectionFailure point request (.request previous) Failure)
        (NumericalPoint.Selection.request previous :
          NumericalPoint.Selection Horner.Real.source point.val request).Reply := fun result =>
    match result with
    | .error (.refinement invalid) => .error (.initial invalid)
    | .error (.ball refined invalid) => .error (.pending ⟨previous, rfl, refined, invalid⟩)
    | .ok next => .ok (requestReply point previous request next)
  dsimp only [selectionProtocol]
  rw [Protocol.map_run_value]
  exact congrArg finish base

/-- Replay the exact tagged trace of a finite point selection. -/
theorem selectionProtocol_replay (point : Point) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Horner.Real.source point.val request) (oracle : Query → Reply) :
    (selectionProtocol point request choice).replayExact ((selectionProtocol point request choice).run oracle).trace =
      .ok ((selectionProtocol point request choice).run oracle).value :=
  (selectionProtocol point request choice).replayExact_run oracle

/-- Resume a retained point refinement with one finite checked ball operation.

A further failure updates only the reason in the same pending receipt; a
successful response uses the retained refinement and its returned ball. -/
@[expose] def resumeProtocol (point : Point) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Horner.Real.source point.val request)
    (pending : Pending point request choice Failure) :
    Protocol Query Reply (Except (Pending point request choice Failure) choice.Reply) :=
  let state : Coordinate.State (process point) (0 : Nat) Basic.Canonical.re :=
    Horner.Real.originalState point.val point.property pending.previous
  let finish := fun result : Except
      (Coordinate.Observation.CoordinateFailure state request.tolerance request.positive Failure)
      (Coordinate.Observation.CertifiedState Norm.Coordinates.re_sub_sq_le_basic_normSq
        state request.tolerance request.positive) =>
    match result with
    | .error (.refinement error) => Except.error { pending with reason := error }
    | .error (.ball _ error) => Except.error { pending with reason := error }
    | .ok next => Except.ok (pending.selected.symm ▸ requestReply point pending.previous request next)
  (Coordinate.Observation.resumeWithProtocol (checkedProtocol point) Norm.Coordinates.re_sub_sq_le_basic_normSq
    state request.tolerance request.positive pending.refined).map finish

/-- Original replies finish the retained refinement with the original point state and reading.

Only the ball of the actual saved refinement is requested; the original
predecessor and bank-selected branch remain those of the pending receipt. -/
theorem resumeProtocol_original (point : Point) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Horner.Real.source point.val request)
    (pending : Pending point request choice Failure) :
    ((resumeProtocol point request choice pending).run original).value =
      .ok (originalSelectionReply point request choice) := by
  unfold resumeProtocol
  rw [Protocol.map_run_value]
  let state : Coordinate.State (process point) (0 : Nat) Basic.Canonical.re :=
    Horner.Real.originalState point.val point.property pending.previous
  have answer := checkedProtocol_original point (.ball pending.refined.val)
  have actual := Coordinate.Observation.resumeWithProtocol_original (checkedProtocol point)
    Norm.Coordinates.re_sub_sq_le_basic_normSq state request.tolerance request.positive pending.refined original answer
  let finish := fun result : Except
      (Coordinate.Observation.CoordinateFailure state request.tolerance request.positive Failure)
      (Coordinate.Observation.CertifiedState Norm.Coordinates.re_sub_sq_le_basic_normSq
        state request.tolerance request.positive) =>
    match result with
    | .error (.refinement error) => Except.error { pending with reason := error }
    | .error (.ball _ error) => Except.error { pending with reason := error }
    | .ok next => Except.ok (pending.selected.symm ▸ requestReply point pending.previous request next)
  change finish (((Coordinate.Observation.resumeWithProtocol (checkedProtocol point)
    Norm.Coordinates.re_sub_sq_le_basic_normSq state request.tolerance request.positive pending.refined).run
      original).value) = _
  refine (congrArg finish actual).trans ?_
  apply congrArg Except.ok
  exact selectionReply_unique _ _ _ _ _

/-- A finite resume asks only for the ball of the retained actual refinement. -/
theorem resumeProtocol_trace (point : Point) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Horner.Real.source point.val request)
    (pending : Pending point request choice Failure) (oracle : Query → Reply) :
    ((resumeProtocol point request choice pending).run oracle).trace =
      [⟨(point, .ball pending.refined.val), oracle (point, .ball pending.refined.val)⟩] := by
  unfold resumeProtocol
  rewrite [Protocol.map_run_trace]
  let state : Coordinate.State (process point) (0 : Nat) Basic.Canonical.re :=
    Horner.Real.originalState point.val point.property pending.previous
  exact (Coordinate.Observation.resumeWithProtocol_trace (checkedProtocol point)
    Norm.Coordinates.re_sub_sq_le_basic_normSq state request.tolerance request.positive
    pending.refined oracle).trans (checkedProtocol_trace point (.ball pending.refined.val) oracle)

/-- Replay the exact tagged trace of a finite resumed point selection. -/
theorem resumeProtocol_replay (point : Point) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Horner.Real.source point.val request)
    (pending : Pending point request choice Failure) (oracle : Query → Reply) :
    (resumeProtocol point request choice pending).replayExact
      ((resumeProtocol point request choice pending).run oracle).trace =
        .ok ((resumeProtocol point request choice pending).run oracle).value :=
  (resumeProtocol point request choice pending).replayExact_run oracle

end Progress

/-- The original prepared mesh occurrence supplies its rational unit tag. -/
@[expose] def preparedPoint (prepared : Preparation Horner.Real.modulus) (entry : Entry prepared) : Point :=
  let valid := prepared.partition.valid entry.val entry.property
  ⟨entry.val.start, valid.1, valid.2.1.le.trans valid.2.2⟩

/-- The original common-child occurrence supplies its rational unit tag. -/
@[expose] def commonPoint (query : Common.Observation.Query) : Point :=
  ⟨query.val.start, query.property.1, query.property.2.1.le.trans query.property.2.2⟩

/-- Assemble the original fresh-mesh point reply from the same returned Gaussian state and interval. -/
@[expose] def freshPointReply (prepared : Preparation Horner.Real.modulus)
    (cached : List (NumericalPoint Horner.Real.source)) (entry : Entry prepared)
    (reply : (NumericalPoint.selectBank Horner.Real.source cached entry.val.start prepared.pointRequest).Reply) :
    CachedReply prepared cached := by
  let valid := prepared.partition.valid entry.val entry.property
  let choice := NumericalPoint.selectBank Horner.Real.source cached entry.val.start prepared.pointRequest
  let selected := choice.resolveWith entry.val le_rfl valid.2.1.le reply
  have same := NumericalPoint.selectBank_resolveWith_eq_atCached Horner.Real.source cached entry.val
    entry.val.start le_rfl valid.2.1.le prepared.pointRequest reply
  exact ⟨entry, ⟨selected.val, congrArg Subtype.val same⟩⟩

/-- Returned Gaussian data produce the exact original fresh-mesh point reply. -/
theorem freshPointReply_eq (prepared : Preparation Horner.Real.modulus)
    (cached : List (NumericalPoint Horner.Real.source)) (entry : Entry prepared)
    (reply : (NumericalPoint.selectBank Horner.Real.source cached entry.val.start prepared.pointRequest).Reply) :
    freshPointReply prepared cached entry reply = originalCachedReply prepared cached entry := by
  let valid := prepared.partition.valid entry.val entry.property
  have same := NumericalPoint.selectBank_resolveWith_eq_atCached Horner.Real.source cached entry.val
    entry.val.start le_rfl valid.2.1.le prepared.pointRequest reply
  have pointEq :
      ((NumericalPoint.selectBank Horner.Real.source cached entry.val.start prepared.pointRequest).resolveWith
        entry.val le_rfl valid.2.1.le reply).val = (prepared.cachedStart cached entry).val :=
    congrArg (fun observation : NumericalPoint.Observation Horner.Real.source entry.val entry.val.start
      prepared.pointRequest => observation.val) same
  unfold freshPointReply originalCachedReply
  exact congrArg (fun data : CachedPoint prepared cached entry => CachedReply.mk entry data) (Subtype.ext pointEq)

/-- Assemble the original common-child reply from the returned state selected using its actual bank. -/
@[expose] def commonPointReply (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (query : Common.Observation.Query)
    (reply : (NumericalPoint.selectBank Horner.Real.source cached query.val.start request).Reply) :
    Common.Observation.Reply cached request := by
  let choice := NumericalPoint.selectBank Horner.Real.source cached query.val.start request
  let selected := choice.resolveWith query.val le_rfl query.property.2.1.le reply
  have same := NumericalPoint.selectBank_resolveWith_eq_atCached Horner.Real.source cached query.val
    query.val.start le_rfl query.property.2.1.le request reply
  exact ⟨query, ⟨selected, same⟩⟩

/-- Returned Gaussian data produce the exact original common-child point reply. -/
theorem commonPointReply_eq (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (query : Common.Observation.Query)
    (reply : (NumericalPoint.selectBank Horner.Real.source cached query.val.start request).Reply) :
    commonPointReply cached request query reply = Common.Observation.originalReply cached request query := by
  have same := NumericalPoint.selectBank_resolveWith_eq_atCached Horner.Real.source cached query.val
    query.val.start le_rfl query.property.2.1.le request reply
  unfold commonPointReply Common.Observation.originalReply
  apply congrArg (fun data : Common.Observation.Selected cached request query => Common.Observation.Reply.mk query data)
  apply Subtype.ext
  exact same

end Purelib.Integration.Exponential.Real.Observation

end
