module
public import Purelib.System.IO
import Purelib.Approximation.Gaussian.Process.Coordinate
import Purelib.Approximation.Gaussian.Process.Coordinate.Observation
import Purelib.Approximation.Gaussian.Sequence.Process
import Purelib.Approximation.Gaussian.Exponential.Horner.Sequence
import Purelib.Computation.Query.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field

/-! Coordinate projections retain original Gaussian process states and finite witnesses. -/

namespace TestPurelib.Approximation.Gaussian.Process.Coordinate

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Process.Coordinate
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Computation.Query (Protocol)
open Purelib.Computation.Query.Basic (Exchange)

/-- An exact Gaussian source with two different rational coordinates. -/
private def point : Basic.Canonical := ⟨2, 3⟩

/-- Its original Gaussian process and two rational coordinate projections. -/
private def source : Process := Process.exact point
private instance : DecidableEq source.State := Process.exactStateDecidableEq point
private def real := Purelib.Approximation.Gaussian.Process.Coordinate.real source ()
private def imaginary := Purelib.Approximation.Gaussian.Process.Coordinate.imaginary source ()

/-- Continue each projection with two distinct positive requests. -/
private def realFirst := real.request real.initial 4 (by decide)
private def realLater := real.request realFirst 2 (by decide)
private def imaginaryFirst := imaginary.request imaginary.initial 4 (by decide)

/-- A paired observation continues both coordinates through the same nonreal Gaussian process. -/
private def paired := Purelib.Approximation.Gaussian.Process.Coordinate.Paired.initial source ()
private def pairedLater := paired.request 2 (by decide) 1 (by decide)

/-- The actual paired request observed at its two refinement and ball boundaries. -/
private def pairedObservation := Observation.computation paired 2 (by decide) 1 (by decide)

/-- Continue only the saved imaginary coordinate at the original nonreal Gaussian state. -/
private def imaginaryOnlyLater := pairedLater.requestImaginary (1 / 2) (by decide)
private def imaginaryOnlyObservation := Observation.imaginaryOnly pairedLater (1 / 2) (by decide)

/-- Pair an already retained real state by observing the original Gaussian origin ball. -/
private def fromRealObservation := Observation.fromReal realLater

/-- A ball reply returned where the first refinement was requested. -/
private def wrongReply (_ : Observation.Request source.State) : Observation.Reply source :=
  Observation.original source (.ball ())

/-- A refinement reply returned where the original ball was requested. -/
private def wrongOriginReply (_ : Observation.Request source.State) : Observation.Reply source :=
  Observation.original source (.refine () 1 (by decide))

/-- Return the actual refinement but identify a different request for the ball. -/
private def wrongBallReply (request : Observation.Request source.State) : Observation.Reply source :=
  match request with
  | .refine _ _ _ => Observation.original source request
  | .ball _ => wrongOriginReply request

/-- The real-coordinate refinement and its original returned process state. -/
private def realRefinement := Observation.refinementRequest realFirst 2 (by decide)
private def savedRefinement : Observation.ReturnedState realFirst 2 (by decide) :=
  ⟨source.refine realFirst.current ((2 / 4) ^ 2) (by decide), rfl⟩

/-- The direct protocol retains both failure stages and their original replies. -/
private def directCoordinate := Observation.coordinateWithProtocol (Observation.checkedProtocol source)
  Norm.Coordinates.re_sub_sq_le_basic_normSq realFirst 2 (by decide)

/-- The concrete checked coordinate protocol from the same retained real state. -/
private def concreteCoordinate := Observation.coordinateProtocol
  Norm.Coordinates.re_sub_sq_le_basic_normSq realFirst 2 (by decide)

example : (concreteCoordinate.run (Observation.original source)).value = .ok ⟨realLater, rfl⟩ :=
  Observation.coordinateProtocol_original Norm.Coordinates.re_sub_sq_le_basic_normSq realFirst 2 (by decide)

example : (concreteCoordinate.run (Observation.original source)).trace =
    [⟨realRefinement, Observation.original source realRefinement⟩,
      ⟨.ball realLater.current, Observation.original source (.ball realLater.current)⟩] :=
  Observation.coordinateProtocol_original_trace Norm.Coordinates.re_sub_sq_le_basic_normSq realFirst 2 (by decide)

example : concreteCoordinate.replayExact (concreteCoordinate.run (Observation.original source)).trace =
    .ok (.ok ⟨realLater, rfl⟩) :=
  Observation.coordinateProtocol_replay Norm.Coordinates.re_sub_sq_le_basic_normSq realFirst 2 (by decide)

/-- Resume from the actual refinement retained by the failed ball readback. -/
private def resumeSaved (oracle : Observation.Request source.State → Observation.Reply source) :
    Option (Purelib.Computation.Query.Basic.Execution (Observation.Request source.State)
      (Observation.Reply source)
      (Except (Observation.CoordinateFailure realFirst 2 (by decide) (Observation.Invalid source.State))
        (Observation.CertifiedState Norm.Coordinates.re_sub_sq_le_basic_normSq realFirst 2 (by decide)))) :=
  match (directCoordinate.run wrongBallReply).value with
  | .error (.ball next _) => some ((Observation.resumeWithProtocol (Observation.checkedProtocol source)
      Norm.Coordinates.re_sub_sq_le_basic_normSq realFirst 2 (by decide) next).run oracle)
  | _ => none

example : (match (directCoordinate.run (Observation.original source)).value with
    | .ok result => result.val = realLater
    | .error _ => False) := by
  rfl

example : (directCoordinate.run (Observation.original source)).trace =
    [⟨realRefinement, Observation.original source realRefinement⟩,
      ⟨.ball savedRefinement.val, Observation.original source (.ball savedRefinement.val)⟩] := by
  rfl

example : directCoordinate.replayExact (directCoordinate.run (Observation.original source)).trace =
    .ok (directCoordinate.run (Observation.original source)).value :=
  directCoordinate.replayExact_run (Observation.original source)

example : (match (directCoordinate.run wrongReply).value with
    | .error (.refinement invalid) =>
        decide (invalid.requested = realRefinement) && decide (invalid.reported = .ball ())
    | _ => false) = true := by decide +kernel

example : (directCoordinate.run wrongReply).trace = [⟨realRefinement, wrongReply realRefinement⟩] := by
  rfl

example : (match (directCoordinate.run wrongBallReply).value with
    | .error (.ball next invalid) =>
        decide (next.val = savedRefinement.val) && decide (invalid.requested = .ball next.val) &&
          decide (invalid.reported = .refine () 1 (by decide))
    | _ => false) = true := by decide +kernel

example : (directCoordinate.run wrongBallReply).trace =
    [⟨realRefinement, Observation.original source realRefinement⟩,
      ⟨.ball savedRefinement.val, wrongBallReply (.ball savedRefinement.val)⟩] := by
  rfl

example : (match resumeSaved (Observation.original source) with
    | some execution => match execution.value with
      | .ok result => result.val = realLater
      | .error _ => False
    | none => False) := by
  rfl

example : (match resumeSaved wrongBallReply with
    | some execution => match execution.value with
      | .error (.ball next invalid) =>
          decide (next.val = savedRefinement.val) && decide (invalid.requested = .ball next.val) &&
            decide (invalid.reported = .refine () 1 (by decide))
      | _ => false
    | none => false) = true := by decide +kernel

example : (match resumeSaved (Observation.original source) with
    | some execution => execution.trace
    | none => []) =
      [⟨.ball savedRefinement.val, Observation.original source (.ball savedRefinement.val)⟩] := by
  rfl

example : (match resumeSaved wrongBallReply with
    | some execution => execution.trace
    | none => []) = [⟨.ball savedRefinement.val, wrongBallReply (.ball savedRefinement.val)⟩] := by
  rfl

example : directCoordinate.replayExact (directCoordinate.run wrongBallReply).trace =
    .ok (directCoordinate.run wrongBallReply).value := directCoordinate.replayExact_run wrongBallReply

example : directCoordinate.replayExact (directCoordinate.run wrongReply).trace =
    .ok (directCoordinate.run wrongReply).value := directCoordinate.replayExact_run wrongReply

example : (match (directCoordinate.run wrongBallReply).value with
    | .error (.ball next _) =>
        let resumed := Observation.resumeWithProtocol (Observation.checkedProtocol source)
          Norm.Coordinates.re_sub_sq_le_basic_normSq realFirst 2 (by decide) next
        resumed.replayExact (resumed.run (Observation.original source)).trace =
          .ok (resumed.run (Observation.original source)).value
    | _ => False) := by
  change (Observation.resumeWithProtocol (Observation.checkedProtocol source)
    Norm.Coordinates.re_sub_sq_le_basic_normSq realFirst 2 (by decide) savedRefinement).replayExact _ = _
  exact _root_.Purelib.Computation.Query.Protocol.replayExact_run _ _

example : (match (directCoordinate.run wrongBallReply).value with
    | .error (.ball next _) =>
        let resumed := Observation.resumeWithProtocol (Observation.checkedProtocol source)
          Norm.Coordinates.re_sub_sq_le_basic_normSq realFirst 2 (by decide) next
        resumed.replayExact (resumed.run wrongBallReply).trace = .ok (resumed.run wrongBallReply).value
    | _ => False) := by
  change (Observation.resumeWithProtocol (Observation.checkedProtocol source)
    Norm.Coordinates.re_sub_sq_le_basic_normSq realFirst 2 (by decide) savedRefinement).replayExact _ = _
  exact _root_.Purelib.Computation.Query.Protocol.replayExact_run _ _

example : (pairedObservation.run (Observation.original source)).value = .ok pairedLater :=
  Observation.computation_original paired 2 (by decide) 1 (by decide)

example : (pairedObservation.run (Observation.original source)).trace.length = 4 :=
  Observation.computation_original_count paired 2 (by decide) 1 (by decide)

example : pairedObservation.replayExact (pairedObservation.run (Observation.original source)).trace =
    .ok (.ok pairedLater) := Observation.computation_replay paired 2 (by decide) 1 (by decide)

example : (match (pairedObservation.run wrongReply).value with
    | .error invalid => match invalid.requested with
      | .refine _ _ _ => true
      | .ball _ => false
    | .ok _ => false) = true := by decide +kernel

example : (pairedObservation.run wrongReply).trace.length = 1 := by decide +kernel

example : imaginaryOnlyLater.real = pairedLater.real := pairedLater.requestImaginary_real (1 / 2) (by decide)

example : imaginaryOnlyLater.imaginary.interval.width < 1 / 2 :=
  pairedLater.requestImaginary_accurate (1 / 2) (by decide)

example : imaginaryOnlyLater.real.interval.Contains point.re ∧
    imaginaryOnlyLater.imaginary.interval.Contains point.im :=
  imaginaryOnlyLater.admits point rfl

example : (imaginaryOnlyObservation.run (Observation.original source)).value =
    .ok ⟨imaginaryOnlyLater, rfl⟩ := Observation.imaginaryOnly_original pairedLater (1 / 2) (by decide)

example : (imaginaryOnlyObservation.run (Observation.original source)).trace.length = 2 := by
  exact (congrArg List.length (Observation.imaginaryOnly_trace pairedLater (1 / 2) (by decide))).trans rfl

example : imaginaryOnlyObservation.replayExact
    (imaginaryOnlyObservation.run (Observation.original source)).trace = .ok (.ok ⟨imaginaryOnlyLater, rfl⟩) :=
  Observation.imaginaryOnly_replay pairedLater (1 / 2) (by decide)

example : (match (imaginaryOnlyObservation.run wrongReply).value with
    | .error invalid => match invalid.requested with
      | .refine _ _ _ => true
      | .ball _ => false
    | .ok _ => false) = true := by decide +kernel

example : (imaginaryOnlyObservation.run wrongReply).trace.length = 1 := by decide +kernel

/-- Retain the exact origin ball used to construct the paired coordinate. -/
private def cachedFromRealObservation := Observation.fromRealCached realLater

example : (cachedFromRealObservation.run (Observation.original source)).value =
    .ok ⟨⟨source.ball (), rfl⟩, ⟨Paired.fromReal realLater, rfl⟩⟩ :=
  Observation.fromRealCached_original realLater

example : (cachedFromRealObservation.run (Observation.original source)).trace.length = 1 := by
  exact (congrArg List.length (Observation.fromRealCached_trace realLater (Observation.original source))).trans rfl

example : cachedFromRealObservation.replayExact
    (cachedFromRealObservation.run (Observation.original source)).trace =
      .ok (.ok ⟨⟨source.ball (), rfl⟩, ⟨Paired.fromReal realLater, rfl⟩⟩) :=
  Observation.fromRealCached_replay realLater

example : (fromRealObservation.run (Observation.original source)).value =
    .ok ⟨Paired.fromReal realLater, rfl⟩ := Observation.fromReal_original realLater

example : (fromRealObservation.run (Observation.original source)).trace.length = 1 := by
  exact (congrArg List.length (Observation.fromReal_trace realLater (Observation.original source))).trans rfl

example : fromRealObservation.replayExact
    (fromRealObservation.run (Observation.original source)).trace =
      .ok (.ok ⟨Paired.fromReal realLater, rfl⟩) :=
  Observation.fromReal_replay realLater

example : (match (fromRealObservation.run wrongOriginReply).value with
    | .error invalid => match invalid.requested with
      | .ball _ => true
      | .refine _ _ _ => false
    | .ok _ => false) = true := by decide +kernel

example : (fromRealObservation.run wrongOriginReply).trace.length = 1 := by decide +kernel

example : pairedLater.real.interval.Contains point.re ∧ pairedLater.imaginary.interval.Contains point.im :=
  pairedLater.admits point rfl

example : Norm.Basic.normSq (point - pairedLater.midpoint) ≤
    (pairedLater.real.interval.width * (1 / 2)) ^ 2 +
      (pairedLater.imaginary.interval.width * (1 / 2)) ^ 2 :=
  pairedLater.normSq_sub_midpoint_le point rfl

example : pairedLater.real.interval.width < 2 ∧ pairedLater.imaginary.interval.width < 1 :=
  ⟨paired.request_real_accurate 2 (by decide) 1 (by decide),
    paired.request_imaginary_accurate 2 (by decide) 1 (by decide)⟩

example : (real.bound realLater).Contains 2 := by
  exact realLater.admits point rfl

example : (imaginary.bound imaginaryFirst).Contains 3 := by
  exact imaginaryFirst.admits point rfl

example : (real.bound realLater).Refines (real.bound realFirst) :=
  real.request_refines realFirst 2 (by decide)

example : (real.bound realLater).width < 2 :=
  real.accurate realFirst 2 (by decide)

example : (real.bound realLater).lower = 3 / 2 ∧ (real.bound realLater).upper = 5 / 2 := by
  constructor <;> decide

/-- The original finite exponential approximation at zero input. -/
private def exponential := Exponential.Horner.Sequence.approximation 0 (by
  rw [Norm.Basic.normSq_zero]
  decide)

/-- Its original Gaussian process and a real-coordinate request. -/
private def exponentialSource := exponential.toProcess
private instance : DecidableEq exponentialSource.State := Sequence.ApproximationData.stateDecidableEq exponential
private def exponentialReal := Purelib.Approximation.Gaussian.Process.Coordinate.real exponentialSource (0 : Nat)
private def exponentialState := exponentialReal.request exponentialReal.initial 4 (by decide)

/-- Pair the actual retained exponential real state with its original Gaussian imaginary coordinate. -/
private def exponentialPaired :=
  Purelib.Approximation.Gaussian.Process.Coordinate.Paired.fromReal exponentialState

/-- Observe two requests continuing the original retained exponential Gaussian state. -/
private def exponentialObservation := Observation.computation exponentialPaired 4 (by decide) 2 (by decide)

/-- Continue the original sequence index through the direct finite coordinate protocol. -/
private def exponentialDirect := Observation.coordinateWithProtocol (Observation.checkedProtocol exponentialSource)
  Norm.Coordinates.re_sub_sq_le_basic_normSq exponentialState 4 (by decide)

/-- The concrete protocol continues the original sequence-backed coordinate. -/
private def exponentialConcrete := Observation.coordinateProtocol
  Norm.Coordinates.re_sub_sq_le_basic_normSq exponentialState 4 (by decide)
private def exponentialNext := exponentialReal.request exponentialState 4 (by decide)

example : (exponentialConcrete.run (Observation.original exponentialSource)).value =
    .ok ⟨exponentialNext, rfl⟩ :=
  Observation.coordinateProtocol_original Norm.Coordinates.re_sub_sq_le_basic_normSq exponentialState 4 (by decide)

example : (exponentialConcrete.run (Observation.original exponentialSource)).trace =
    [⟨Observation.refinementRequest exponentialState 4 (by decide),
        Observation.original exponentialSource (Observation.refinementRequest exponentialState 4 (by decide))⟩,
      ⟨.ball exponentialNext.current, Observation.original exponentialSource (.ball exponentialNext.current)⟩] :=
  Observation.coordinateProtocol_original_trace Norm.Coordinates.re_sub_sq_le_basic_normSq exponentialState 4
    (by decide)

example : exponentialConcrete.replayExact (exponentialConcrete.run (Observation.original exponentialSource)).trace =
    .ok (.ok ⟨exponentialNext, rfl⟩) :=
  Observation.coordinateProtocol_replay Norm.Coordinates.re_sub_sq_le_basic_normSq exponentialState 4 (by decide)

/-- The actual original index returned by the sequence's refinement operation. -/
private def exponentialRefinement := Observation.refinementRequest exponentialState 4 (by decide)
private def exponentialReturned : Observation.ReturnedState exponentialState 4 (by decide) :=
  ⟨exponentialSource.refine exponentialState.current ((4 / 4) ^ 2) (by decide), rfl⟩

example : (exponentialDirect.run (Observation.original exponentialSource)).trace =
    [⟨exponentialRefinement, Observation.original exponentialSource exponentialRefinement⟩,
      ⟨.ball exponentialReturned.val, Observation.original exponentialSource (.ball exponentialReturned.val)⟩] := by
  rfl

example : exponentialDirect.replayExact (exponentialDirect.run (Observation.original exponentialSource)).trace =
    .ok (exponentialDirect.run (Observation.original exponentialSource)).value :=
  exponentialDirect.replayExact_run (Observation.original exponentialSource)

example : (exponentialObservation.run (Observation.original exponentialSource)).value =
    .ok (exponentialPaired.request 4 (by decide) 2 (by decide)) :=
  Observation.computation_original exponentialPaired 4 (by decide) 2 (by decide)

example : (exponentialObservation.run (Observation.original exponentialSource)).trace.length = 4 :=
  Observation.computation_original_count exponentialPaired 4 (by decide) 2 (by decide)

example : exponentialPaired.real.interval.Contains (exponential.sample exponentialPaired.current).re ∧
    exponentialPaired.imaginary.interval.Contains (exponential.sample exponentialPaired.current).im :=
  exponentialPaired.admits (exponential.sample exponentialPaired.current)
    (exponential.sample_possible exponentialPaired.current)

example : (exponentialReal.bound exponentialState).Contains 1 := by
  have present := exponentialState.admits (exponential.sample exponentialState.current)
    (exponential.sample_possible exponentialState.current)
  change (exponentialReal.bound exponentialState).Contains
    (Exponential.Horner.Sample.sample 0 exponentialState.current).re at present
  have sample := congrArg Basic.re (Exponential.Horner.Sample.sample_zero exponentialState.current)
  exact Eq.mp (congrArg (exponentialReal.bound exponentialState).Contains sample) present

example : (exponentialReal.bound exponentialState).width < 4 :=
  exponentialReal.accurate exponentialReal.initial 4 (by decide)

/-- The executable state index and retained coordinate interval endpoints. -/
private abbrev StateData := Nat × Fraction.Rational × Fraction.Rational

/-- Both retained coordinate states and their actual common state index. -/
private abbrev PairedData := StateData × StateData × Nat

/-- Read every executable field of a retained coordinate state. -/
private def stateData {process : Process} {origin : process.State}
    {read : Basic.Canonical → Fraction.Rational} (index : process.State → Nat)
    (saved : State process origin read) : StateData :=
  (index saved.current, saved.interval.lower, saved.interval.upper)

/-- Read both original coordinate states and the common Gaussian predecessor. -/
private def pairedData {process : Process} {origin : process.State} (index : process.State → Nat)
    (saved : Paired process origin) : PairedData :=
  (stateData index saved.real, stateData index saved.imaginary, index saved.current)

/-- Read the exact Gaussian centre and squared-radius payload of a returned ball. -/
private def ballData (ball : Enclosure.Ball) : Fraction.Rational × Fraction.Rational × Fraction.Rational :=
  (ball.center.re, ball.center.im, ball.radiusSq)

/-- Retain the operation, original predecessor and positive refinement target. -/
private def requestData {State : Type} (index : State → Nat) :
    Observation.Request State → Bool × Nat × Fraction.Rational
  | .refine previous target _ => (false, index previous, target)
  | .ball saved => (true, index saved, 0)

/-- Retain each reply's actual request and complete returned state or ball data. -/
private def replyData {process : Process} (index : process.State → Nat) :
    Observation.Reply process → (Bool × Nat × Fraction.Rational) ×
      Sum Nat (Fraction.Rational × Fraction.Rational × Fraction.Rational)
  | ⟨.refine previous target _, next⟩ => ((false, index previous, target), .inl (index next.val))
  | ⟨.ball saved, ball⟩ => ((true, index saved, 0), .inr (ballData ball.val))

/-- Retain both the displayed question and the complete actual response payload. -/
private def exchangeData {process : Process} (index : process.State → Nat)
    (exchange : Exchange (Observation.Request process.State) (Observation.Reply process)) :=
  (requestData index exchange.query, replyData index exchange.reply)

/-- Check the exact source's ordered query and complete reply data against independently selected operations. -/
private def checkExactTrace (trace : List (Exchange (Observation.Request source.State) (Observation.Reply source)))
    (expected : List (Observation.Request source.State))
    (oracle : Observation.Request source.State → Observation.Reply source) : IO Unit := do
  let index := fun _ : source.State => 0
  unless trace.map (exchangeData index) ==
      expected.map (fun question => exchangeData index ⟨question, oracle question⟩) do
    throw (IO.userError "coordinate observer changed its ordered requests or complete returned payloads")

/-- Check the exact requested/reported operations, stopped prefix and replay of a rejected paired request. -/
private def checkExactFailure {Value : Type}
    (program : Protocol (Observation.Request source.State) (Observation.Reply source)
      (Except (Observation.Invalid source.State) Value))
    (oracle : Observation.Request source.State → Observation.Reply source)
    (expected : List (Observation.Request source.State))
    (requested reported : Observation.Request source.State) : IO Unit := do
  let result := program.run oracle
  checkExactTrace result.trace expected oracle
  let index := fun _ : source.State => 0
  let failed := fun (value : Except (Observation.Invalid source.State) Value) => match value with
    | .error invalid => requestData index invalid.requested == requestData index requested &&
        requestData index invalid.reported == requestData index reported
    | .ok _ => false
  unless failed result.value do
    throw (IO.userError "coordinate observer changed its typed requested or reported operation")
  match program.replayExact result.trace with
  | .ok value => unless failed value do
      throw (IO.userError "coordinate observer replay changed its original operation failure")
  | .error _ => throw (IO.userError "coordinate observer rejected its complete failure prefix")

/-- Execute original origin, cached-pair, imaginary, paired and retained-refinement contracts.

The fixed nonreal source supplies independently expected coordinate endpoints.
The original sequence-backed exponential also checks actual predecessor indices
and returned-state ball order. Failures retain complete stopped replies, while
resuming a failed ball read uses its saved refinement without another refinement. -/
public def run : IO Unit := do
  let index := fun _ : source.State => 0
  let oracle := Observation.original source
  let originRead := Observation.observeOrigin (process := source) (origin := ()) (fun ball => ballData ball.val)
  let originRun := originRead.run oracle
  let originQuestions : List (Observation.Request source.State) := [.ball ()]
  checkExactTrace originRun.trace originQuestions oracle
  match originRun.value with
  | .ok ball => unless ball == (2, 3, 0) do
      throw (IO.userError "coordinate origin observation changed its original Gaussian ball")
  | .error _ => throw (IO.userError "coordinate origin observation rejected its original ball")
  let expectedAttached : PairedData := ((0, 3 / 2, 5 / 2), (0, 2, 4), 0)
  let attached := fromRealObservation.run oracle
  checkExactTrace attached.trace originQuestions oracle
  match attached.value, fromRealObservation.replayExact attached.trace with
  | .ok result, .ok (.ok replayed) =>
      unless pairedData index result.val == expectedAttached && pairedData index replayed.val == expectedAttached do
        throw (IO.userError "coordinate attachment changed its retained real state or original imaginary interval")
  | _, _ => throw (IO.userError "coordinate attachment rejected its original ball or complete replay")
  let cached := cachedFromRealObservation.run oracle
  checkExactTrace cached.trace originQuestions oracle
  match cached.value, cachedFromRealObservation.replayExact cached.trace with
  | .ok result, .ok (.ok replayed) =>
      unless ballData result.1.val == (2, 3, 0) && ballData replayed.1.val == (2, 3, 0) &&
          pairedData index result.2.val == expectedAttached && pairedData index replayed.2.val == expectedAttached do
        throw (IO.userError "coordinate cached attachment lost its original ball, saved real state or paired data")
  | _, _ => throw (IO.userError "coordinate cached attachment rejected its original ball or replay")
  checkExactFailure originRead wrongOriginReply originQuestions (.ball ()) (.refine () 1 (by decide))
  checkExactFailure fromRealObservation wrongOriginReply originQuestions (.ball ()) (.refine () 1 (by decide))
  checkExactFailure cachedFromRealObservation wrongOriginReply originQuestions (.ball ()) (.refine () 1 (by decide))
  let expectedPair : PairedData := ((0, 3 / 2, 5 / 2), (0, 11 / 4, 13 / 4), 0)
  let realQuestion : Observation.Request source.State := .refine () (1 / 4) (by decide)
  let imaginaryQuestion : Observation.Request source.State := .refine () (1 / 16) (by decide)
  let pairedQuestions : List (Observation.Request source.State) :=
    [realQuestion, .ball (), imaginaryQuestion, .ball ()]
  let certified := Observation.paired paired 2 (by decide) 1 (by decide)
  let checkedPair := certified.run oracle
  let plainPair := pairedObservation.run oracle
  checkExactTrace checkedPair.trace pairedQuestions oracle
  checkExactTrace plainPair.trace pairedQuestions oracle
  match checkedPair.value, certified.replayExact checkedPair.trace with
  | .ok result, .ok (.ok replayed) =>
      unless pairedData index result.val == expectedPair && pairedData index replayed.val == expectedPair do
        throw (IO.userError "coordinate certified pair changed its original retained real or imaginary state")
  | _, _ => throw (IO.userError "coordinate certified pair rejected its original replies or complete replay")
  match plainPair.value, pairedObservation.replayExact plainPair.trace with
  | .ok result, .ok (.ok replayed) =>
      unless pairedData index result == expectedPair && pairedData index replayed == expectedPair do
        throw (IO.userError "coordinate pair changed its original retained real or imaginary state")
  | _, _ => throw (IO.userError "coordinate pair rejected its original replies or complete replay")
  let wrongLater := fun request : Observation.Request source.State => match request with
    | .refine _ target _ => if target == 1 / 16 then wrongReply request else oracle request
    | .ball _ => oracle request
  checkExactFailure pairedObservation wrongReply (pairedQuestions.take 1) realQuestion (.ball ())
  checkExactFailure pairedObservation wrongBallReply (pairedQuestions.take 2) (.ball ()) (.refine () 1 (by decide))
  checkExactFailure pairedObservation wrongLater (pairedQuestions.take 3) imaginaryQuestion (.ball ())
  have imaginaryTargetPositive : (0 : Fraction.Rational) < 1 / 64 :=
    Fraction.Order.Field.div_pos_direct (by decide)
      (Fraction.Cast.Order.natCast_pos_direct (by decide : 0 < 64))
  let imaginaryQuestions : List (Observation.Request source.State) :=
    [.refine () (1 / 64) imaginaryTargetPositive, .ball ()]
  let imaginaryRun := imaginaryOnlyObservation.run oracle
  checkExactTrace imaginaryRun.trace imaginaryQuestions oracle
  let expectedImaginary : PairedData := ((0, 3 / 2, 5 / 2), (0, 23 / 8, 25 / 8), 0)
  match imaginaryRun.value, imaginaryOnlyObservation.replayExact imaginaryRun.trace with
  | .ok result, .ok (.ok replayed) =>
      unless pairedData index result.val == expectedImaginary && pairedData index replayed.val == expectedImaginary do
        throw (IO.userError "imaginary-only observation changed its retained real state or original imaginary request")
  | _, _ => throw (IO.userError "imaginary-only observation rejected its original replies or replay")
  checkExactFailure imaginaryOnlyObservation wrongReply (imaginaryQuestions.take 1)
    (.refine () (1 / 64) imaginaryTargetPositive) (.ball ())
  checkExactFailure imaginaryOnlyObservation wrongBallReply imaginaryQuestions (.ball ()) (.refine () 1 (by decide))
  match (directCoordinate.run wrongBallReply).value with
  | .error (.ball next invalid) =>
      unless next.val == savedRefinement.val && requestData index invalid.requested == (true, 0, 0) do
        throw (IO.userError "coordinate ball failure lost its actual returned refinement")
      let resumed := Observation.resumeWithProtocol (Observation.checkedProtocol source)
        Norm.Coordinates.re_sub_sq_le_basic_normSq realFirst 2 (by decide) next
      let resumedRun := resumed.run oracle
      checkExactTrace resumedRun.trace [.ball next.val] oracle
      match resumedRun.value, resumed.replayExact resumedRun.trace with
      | .ok result, .ok (.ok replayed) =>
          unless stateData index result.val == (0, 3 / 2, 5 / 2) &&
              stateData index replayed.val == (0, 3 / 2, 5 / 2) do
            throw (IO.userError "coordinate ball resume changed the state retained before its failure")
      | _, _ => throw (IO.userError "coordinate ball resume rejected its original saved state or replay")
      let failedAgain := resumed.run wrongBallReply
      checkExactTrace failedAgain.trace [.ball next.val] wrongBallReply
      match failedAgain.value, resumed.replayExact failedAgain.trace with
      | .error (.ball retained _), .ok (.error (.ball replayed _)) =>
          unless retained.val == next.val && replayed.val == next.val do
            throw (IO.userError "coordinate failed resume replaced its retained returned refinement")
      | _, _ => throw (IO.userError "coordinate failed resume lost its typed ball failure or replay")
  | _ => throw (IO.userError "coordinate source did not retain its refinement at the ball failure")
  let exponentialExpected := exponentialPaired.request 4 (by decide) 2 (by decide)
  let exponentialQuestions : List (Observation.Request exponentialSource.State) :=
    [.refine exponentialPaired.current 1 (by decide), .ball exponentialExpected.real.current,
      .refine exponentialExpected.real.current (1 / 4) (by decide), .ball exponentialExpected.imaginary.current]
  let exponentialOracle := Observation.original exponentialSource
  let exponentialRun := exponentialObservation.run exponentialOracle
  unless exponentialRun.trace.map (exchangeData id) == exponentialQuestions.map
      (fun question => exchangeData id ⟨question, exponentialOracle question⟩) do
    throw (IO.userError "sequence coordinate pair changed predecessor indices or returned-state ball payloads")
  match exponentialRun.value, exponentialObservation.replayExact exponentialRun.trace with
  | .ok result, .ok (.ok replayed) =>
      unless pairedData id result == pairedData id exponentialExpected &&
          pairedData id replayed == pairedData id exponentialExpected do
        throw (IO.userError "sequence coordinate pair changed its actual retained source states or intervals")
  | _, _ => throw (IO.userError "sequence coordinate pair rejected its original replies or replay")

end TestPurelib.Approximation.Gaussian.Process.Coordinate
