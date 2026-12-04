module

public import Purelib.RootIsolation.SquareRoot.Newton.Search
public import Purelib.Computation.Query.Boundary

/-!
# Predicate requests of the finite rounded square-root search

The original search's acceptance callback is an explicit query at each
tested rational point. Axis projections retain their original order and
short circuit. Rounding and Newton proposals are finite control work.
The returned point forgets the predicate proof; the complete trace retains
every actual check, including rejected and repeated points.
-/

public section

namespace Purelib.RootIsolation.SquareRoot.Newton.Search

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian
open Purelib.Computation.Query

namespace Observation

/-- Check one point through the supplied finite acceptance procedure. -/
@[expose] def checkUsing {m : Type → Type} [Monad m]
    (read : Canonical → m Bool) (point : Canonical) : m (Option Canonical) :=
  (fun accepted => if accepted then some point else none) <$> read point

/-- Select the first accepted real, imaginary or unprojected proposal.

The supplied procedure is called in the original short-circuit order. Each
actual reply determines the continuation; rejected and repeated checks are
retained by the chosen procedure's execution operations.
-/
@[expose] def selectUsing {m : Type → Type} [Monad m]
    (read : Canonical → m Bool) (parameter point : Canonical) : m (Option Canonical) :=
  if parameter.im = 0 then
    checkUsing read ⟨point.re, 0⟩ >>= fun real =>
      match real with
      | some accepted => pure (some accepted)
      | none => checkUsing read ⟨0, point.im⟩ >>= fun imaginary =>
          match imaginary with
          | some accepted => pure (some accepted)
          | none => checkUsing read point
  else checkUsing read point

/-- Run the fueled rounded Newton search through a supplied acceptance procedure.

Every rejected attempt consumes one fuel unit and uses the same quartered
grid and Newton successor. Zero fuel performs no acceptance call.
-/
@[expose] def searchUsing {m : Type → Type} [Monad m]
    (read : Canonical → m Bool) (parameter : Canonical) :
    Nat → Fraction.Rational → Canonical → m (Option Canonical)
  | 0, _, _ => pure none
  | fuel + 1, grid, proposal =>
      let point := Grid.Nearest.Basic.rounded grid proposal
      selectUsing read parameter point >>= fun selected =>
        match selected with
        | some accepted => pure (some accepted)
        | none => searchUsing read parameter fuel (grid / 4) (Newton.Basic.step parameter point)

/-- Check one supplied point and return it precisely when its displayed predicate reply accepts. -/
@[expose] def check (point : Canonical) : Protocol Canonical Bool (Option Canonical) :=
  checkUsing Protocol.query point

/-- Check the original real, imaginary and unprojected proposals in their original short-circuit order. -/
@[expose] def select (parameter point : Canonical) : Protocol Canonical Bool (Option Canonical) :=
  selectUsing Protocol.query parameter point

/-- Compile the finite rounded search, displaying every call of its acceptance predicate.

The same fuel, grid and rounded Newton point determine each subsequent
attempt. A failed finite search retains its complete check trace.
-/
@[expose] def search (parameter : Canonical) (fuel : Nat) (grid : Fraction.Rational)
    (proposal : Canonical) : Protocol Canonical Bool (Option Canonical) :=
  searchUsing Protocol.query parameter fuel grid proposal

/-- Read the original predicate's exact decidable answer at the requested rational point. -/
@[expose] def answer (acceptable : Canonical → Prop) [DecidablePred acceptable]
    (point : Canonical) : Bool := decide (acceptable point)

/-- The displayed single check forgets only the original successful predicate proof. -/
private theorem check_value (acceptable : Canonical → Prop) [DecidablePred acceptable]
    (point : Canonical) :
    ((check point).run (answer acceptable)).value =
      if acceptable point then some point else none := by
  change (if decide (acceptable point) then some point else none) = _
  by_cases valid : acceptable point
  · rewrite [ite_eq_left valid, decide_eq_true valid]
    rfl
  · rewrite [ite_eq_right valid, decide_eq_false valid]
    rfl

/-- The compiled selector returns exactly the original selector's rational point. -/
theorem select_value (parameter point : Canonical) (acceptable : Canonical → Prop)
    [DecidablePred acceptable] :
    ((select parameter point).run (answer acceptable)).value =
      (Search.select parameter acceptable point).map Subtype.val := by
  change ((if parameter.im = 0 then
    (check ⟨point.re, 0⟩).bind fun real =>
      match real with
      | some accepted => Protocol.pure (some accepted)
      | none => (check ⟨0, point.im⟩).bind fun imaginary =>
          match imaginary with
          | some accepted => Protocol.pure (some accepted)
          | none => check point
    else check point).run (answer acceptable)).value = _
  by_cases axis : parameter.im = 0
  · rewrite [ite_eq_left axis, Protocol.bind_run_value, check_value]
    by_cases real : acceptable (⟨point.re, 0⟩ : Canonical)
    · rewrite [ite_eq_left real]
      unfold Search.select
      rewrite [ite_eq_left axis, dite_eq_left real]
      rfl
    · rewrite [ite_eq_right real]
      rewrite [Protocol.bind_run_value, check_value]
      by_cases imaginary : acceptable (⟨0, point.im⟩ : Canonical)
      · rewrite [ite_eq_left imaginary]
        unfold Search.select
        rewrite [ite_eq_left axis, dite_eq_right real, dite_eq_left imaginary]
        rfl
      · rewrite [ite_eq_right imaginary, check_value]
        unfold Search.select
        rewrite [ite_eq_left axis, dite_eq_right real, dite_eq_right imaginary]
        by_cases valid : acceptable point
        · rewrite [ite_eq_left valid, dite_eq_left valid]
          rfl
        · rewrite [ite_eq_right valid, dite_eq_right valid]
          rfl
  · rewrite [ite_eq_right axis, check_value]
    unfold Search.select
    rewrite [ite_eq_right axis]
    by_cases valid : acceptable point
    · rewrite [ite_eq_left valid, dite_eq_left valid]
      rfl
    · rewrite [ite_eq_right valid, dite_eq_right valid]
      rfl

/-- The compiled finite search returns exactly the original search's point for every input and predicate. -/
theorem search_value (parameter : Canonical) (acceptable : Canonical → Prop)
    [DecidablePred acceptable] (fuel : Nat) (grid : Fraction.Rational) (proposal : Canonical) :
    ((search parameter fuel grid proposal).run (answer acceptable)).value =
      (Search.search parameter acceptable fuel grid proposal).map Subtype.val := by
  induction fuel generalizing grid proposal with
  | zero => rfl
  | succ fuel induction =>
      change (((select parameter (Grid.Nearest.Basic.rounded grid proposal)).bind fun selected =>
        match selected with
        | some accepted => Protocol.pure (some accepted)
        | none => search parameter fuel (grid / 4)
            (Newton.Basic.step parameter (Grid.Nearest.Basic.rounded grid proposal))).run
              (answer acceptable)).value = _
      rewrite [Protocol.bind_run_value, select_value, Search.search_step]
      cases selected : Search.select parameter acceptable (Grid.Nearest.Basic.rounded grid proposal) with
      | some accepted => rfl
      | none => exact induction _ _

/-- Retain the complete executed predicate trace with the original search's exact numerical result. -/
@[expose] def record (parameter : Canonical) (acceptable : Canonical → Prop)
    [DecidablePred acceptable] (fuel : Nat) (grid : Fraction.Rational) (proposal : Canonical) :
    Basic.Execution Canonical Bool (Option Canonical) :=
  (search parameter fuel grid proposal).run (answer acceptable)

/-- The complete recorded execution consists of the original numerical result and the same ordered predicate checks. -/
theorem recorded_execution (parameter : Canonical) (acceptable : Canonical → Prop)
    [DecidablePred acceptable] (fuel : Nat) (grid : Fraction.Rational) (proposal : Canonical) :
    (search parameter fuel grid proposal).run (answer acceptable) =
      ⟨(Search.search parameter acceptable fuel grid proposal).map Subtype.val,
        (record parameter acceptable fuel grid proposal).trace⟩ := by
  apply Basic.Execution.ext
  · exact search_value parameter acceptable fuel grid proposal
  · rfl

/-- Arbitrary predicate payload changes outside the consumed checks preserve the entire finite search execution. -/
theorem payload_erasure {Payload : Type} (parameter : Canonical) (acceptable : Canonical → Prop)
    [DecidablePred acceptable] (fuel : Nat) (grid : Fraction.Rational) (proposal : Canonical)
    (payload : Payload) (outside : Payload → Canonical → Bool) :
    (search parameter fuel grid proposal).run
        (Boundary.Trace.overlay (record parameter acceptable fuel grid proposal).trace (outside payload)) =
      record parameter acceptable fuel grid proposal :=
  Protocol.annotation_erasure (search parameter fuel grid proposal) (answer acceptable) payload outside

end Observation

end Purelib.RootIsolation.SquareRoot.Newton.Search
