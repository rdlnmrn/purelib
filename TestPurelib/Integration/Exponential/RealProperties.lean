module
import Purelib.Integration.Exponential.Real
import Purelib.Integration.Exponential.Real.Observation
import Purelib.Integration.Exponential.Real.Observation.Progress
import Purelib.Integration.Exponential.Real.Paired.Frontier
import Purelib.Integration.Exponential.Real.Paired.History
import Purelib.Integration.Cell.Numerical.Continuous.Observation
import Purelib.Integration.Cell.Numerical.Continuous.Observation.Continuation
import Purelib.Approximation.Gaussian.Exponential.Horner.Real.State

open Purelib.Data.Rat (AccuracyRequest)
/-! Integration of actual finite exponential point processes on the rational unit interval. -/

namespace TestPurelib.Integration.Exponential.RealProperties

open Purelib.Approximation
open Purelib.Approximation.Gaussian.Exponential.Horner
open Purelib.Approximation.Gaussian.Process
open Purelib.Integration
open Purelib.Integration.Exponential.Real
open Purelib.Integration.NumericalFrontier.Continuous
open Purelib.Integration.Exponential.Real.Observation
open Purelib.Computation.Query

/-- Two finite requests with independent computed source frontiers. -/
private def firstRequest : AccuracyRequest := ⟨8, by decide⟩
private def secondRequest : AccuracyRequest := ⟨4, by decide⟩
private def first := integrate firstRequest
private def second := integrate secondRequest

/-- The actual preparation and its original finite point-query computation. -/
private def prepared := first.preparation
private def observation := Observation.computation prepared
private def originalReply := Observation.originalReply prepared

/-- A fallback that makes an additional actual request if it is ever called. -/
private def changedReply (_ : Unit) (entry : Observation.Entry prepared) :=
  (originalReply entry).refine ⟨1, by decide⟩

example : (integralBound first.frontier.cells).width < firstRequest.tolerance := first.accurate

example : (integralBound second.frontier.cells).width < secondRequest.tolerance := second.accurate

/-- A nonempty actual integration history and a later refinement. -/
private def process := integrationProcess
private def saved := process.request process.initial firstRequest.tolerance firstRequest.positive
private def later := process.request saved secondRequest.tolerance secondRequest.positive


/-- The original exponential integration history has an executable point-state observer and replay. -/
example := Observation.Continuation.historyComputation_original Real.modulus saved secondRequest

example := Observation.Continuation.historyComputation_replay Real.modulus saved secondRequest

/-- An actual exponential point state and its paired original Gaussian coordinate state. -/
private def pointState := (Real.source (1 / 2)).request (Real.source (1 / 2)).initial 2 (by decide)
private def otherPointState := (Real.source (1 / 2)).request (Real.source (1 / 2)).initial 1 (by decide)
private theorem pointUnit : 0 ≤ (1 / 2 : Purelib.Data.Rat.Fraction.Rational) ∧
    (1 / 2 : Purelib.Data.Rat.Fraction.Rational) ≤ 1 := ⟨by decide, by decide⟩
private def pairedPoint := Real.pairedState (1 / 2) pointUnit pointState

/-- The same actual point state observed through its tagged Gaussian source operations. -/
private def taggedPoint : Point := ⟨1 / 2, pointUnit⟩
private def gaussianPrevious := Real.originalState (1 / 2) pointUnit pointState


example := coordinateProtocol_original taggedPoint gaussianPrevious firstRequest

example := coordinateProtocol_replay taggedPoint gaussianPrevious firstRequest original

/-- Exact replay retains the complete direct execution, including its inner trace. -/
example (oracle : Query → Reply) :
    (coordinateProtocol taggedPoint gaussianPrevious firstRequest).replayExact
      ((coordinateProtocol taggedPoint gaussianPrevious firstRequest).run oracle).trace =
        .ok ((coordinateProtocol taggedPoint gaussianPrevious firstRequest).run oracle).value :=
  coordinateProtocol_replay taggedPoint gaussianPrevious firstRequest oracle

/-- Exact finite selection replay preserves the complete result for every oracle. -/
example (point : Point) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Real.source point.val request) (oracle : Query → Reply) :
    (Progress.selectionProtocol point request choice).replayExact
      ((Progress.selectionProtocol point request choice).run oracle).trace =
        .ok ((Progress.selectionProtocol point request choice).run oracle).value :=
  Progress.selectionProtocol_replay point request choice oracle

/-- Original replies complete a saved refinement without replacing its selected predecessor. -/
example (point : Point) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Real.source point.val request)
    (pending : Progress.Pending point request choice Failure) :
    ((Progress.resumeProtocol point request choice pending).run original).value =
      .ok (originalSelectionReply point request choice) :=
  Progress.resumeProtocol_original point request choice pending

/-- A first observation and the two actual cache decisions at its original rational tag. -/
private def retainedPoint := NumericalPoint.observe Real.source ⟨0, 1⟩ (1 / 2) (by decide) (by decide)
  (Real.source (1 / 2)).initial firstRequest
private def cachedSelection := NumericalPoint.selectBank Real.source [retainedPoint] (1 / 2) firstRequest
private def freshSelection := NumericalPoint.selectBank Real.source [] (1 / 2) firstRequest

example := Progress.selectionProtocol_original taggedPoint firstRequest cachedSelection

example := Progress.selectionProtocol_replay taggedPoint firstRequest freshSelection original

example : ((Progress.selectionProtocol taggedPoint firstRequest cachedSelection).run original).trace.length = 0 := by
  decide +kernel

example : ((Progress.selectionProtocol taggedPoint firstRequest freshSelection).run original).trace.length = 2 := by
  decide +kernel

/-- Original Gaussian replies complete the finite numerical history and its ordered trace. -/
example := Progress.finiteHistoryWith_original_trace
  (fun question => (Protocol.query question).map (Except.ok (ε := Failure))) id
  saved secondRequest original (fun _ => rfl)

example (state : integrationProcess.State)
    (adequate : (integralBound state.1.cells).width < firstRequest.tolerance) :
    ((Progress.finiteHistoryWith
      (fun question => (Protocol.query question).map (Except.ok (ε := Failure))) id state firstRequest).run
        original).trace = [] := by
  unfold Progress.finiteHistoryWith
  rw [dite_eq_left adequate]
  rfl

/-- A successful finite history identifies the full original state for any actual tagged oracle. -/
example (oracle : Query → Reply) (completed : Paired.History.Execution saved secondRequest)
    (success : ((Progress.finiteHistoryWith
      (fun question => (Protocol.query question).map (Except.ok (ε := Failure))) id saved secondRequest).run
        oracle).value = .ok completed) :
    completed.value = integrationProcess.request saved secondRequest.tolerance secondRequest.positive :=
  Progress.finiteHistoryWith_success_value
    (fun question => (Protocol.query question).map (Except.ok (ε := Failure))) id saved secondRequest oracle
    completed success

/-- A successful finite retry identifies that same original state without assuming all replies succeed. -/
example (stopped : Progress.FiniteHistoryStop saved secondRequest Failure) (oracle : Query → Reply)
    (completed : Paired.History.Execution saved secondRequest)
    (success : ((Progress.resumeFiniteHistoryWith
      (fun question => (Protocol.query question).map (Except.ok (ε := Failure))) id saved secondRequest stopped).run
        oracle).value = .ok completed) :
    completed.value = integrationProcess.request saved secondRequest.tolerance secondRequest.positive :=
  Progress.resumeFiniteHistoryWith_success_value
    (fun question => (Protocol.query question).map (Except.ok (ε := Failure))) id saved secondRequest stopped oracle
    completed success

example : pairedPoint.real.interval = (Real.source (1 / 2)).bound pointState :=
  Real.pairedState_real_bound (1 / 2) pointUnit pointState

example : pairedPoint.real.interval.Contains ((Real.approximation (1 / 2) pointUnit).sample pairedPoint.current).re ∧
    pairedPoint.imaginary.interval.Contains ((Real.approximation (1 / 2) pointUnit).sample pairedPoint.current).im :=
  Real.pairedState_sample_inside (1 / 2) pointUnit pointState pairedPoint.current (Nat.le_refl _)

example : Purelib.Data.Gaussian.Norm.Basic.normSq
    (pairedPoint.midpoint - (Real.pairedState (1 / 2) pointUnit otherPointState).midpoint) ≤
      (pairedPoint.real.interval.width + (Real.pairedState (1 / 2) pointUnit otherPointState).real.interval.width) ^ 2 +
        (pairedPoint.imaginary.interval.width +
          (Real.pairedState (1 / 2) pointUnit otherPointState).imaginary.interval.width) ^ 2 :=
  Real.pairedState_midpoints_normSq_le (1 / 2) pointUnit pointState otherPointState

example : IntegrationFrontierRefines (process.frontier later) (process.frontier saved) :=
  process.request_refines saved secondRequest.tolerance secondRequest.positive

example : (Real.source 0).Coherent := Real.modulus.coherent 0 (by decide) (by decide)

example : (observation.run originalReply).value.map
    (Observation.cachedCell prepared) = prepared.frontier.cells :=
  Observation.original_cells prepared

example : (observation.replayExact (observation.run originalReply).trace).map
    (List.map (Observation.cachedCell prepared)) = .ok prepared.frontier.cells :=
  Observation.replay_cells prepared

example : observation.run (Boundary.Trace.overlay (observation.run originalReply).trace
      (changedReply ())) = observation.run originalReply :=
  Observation.payload_erasure prepared () changedReply

example : (observation.run originalReply).trace.length = 3 := by decide +kernel


end TestPurelib.Integration.Exponential.RealProperties
