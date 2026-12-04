module

import Purelib.Integration.Algebraic.SquareFactor.PathContinuation.Observation
import Purelib.Integration.Algebraic.SquareFactor.OwnedCells.Preparation
import Purelib.Integration.Algebraic.SquareFactor.IntegrationLayers.Observation
import Purelib.Integration.Algebraic.SquareFactor.IntegrationProgram
import Purelib.Integration.Algebraic.SquareFactor.Accuracy
import Purelib.Integration.Algebraic.SquareFactor.UniformRefinement.Observation
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.RootIsolation.Track.Observation
import Purelib.RootIsolation.CCL.Persistent.Terminal.Observation.Refinement
import Purelib.RootIsolation.CCL.Persistent.Terminal.Observation.Pair
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Dense.Gaussian.Evaluation.Observation
import Purelib.Computation.Query.Basic
import Purelib.Computation.Query.Computation
import Purelib.Computation.Query.Replay
import Purelib.Riemann.RootContinuation.SquareRootDegree
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.RootIsolation.CCL.Persistent.Terminal
open Purelib.RootIsolation.Track.Observation

/-! # Actual mesh preparation and retained winding-refinement callbacks -/

namespace TestPurelib.Integration.Algebraic.SquareFactor.PreparationObservation

open Purelib
open Purelib.Integration.Algebraic.SquareFactor

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)
open Purelib.RootIsolation.CCL
open Purelib.RootIsolation.State.WindingOne.Basic (WindingOneState)
open Purelib.Polynomial.Dense.Gaussian.Evaluation (Reading)
open Purelib.Computation.Query

/-- Check the retained parent's actual next accuracy target and exact replay of the returned refinement caches. -/
private def checkNext {polynomial : SquareFactor.GaussianPolynomial}
    {request : SquareFactor.Request}
    {prepared : SquareFactor.Prepared polynomial request}
    {segment : PathInput.Segment} {data : PathInput.Data prepared segment} {safe : data.Safe} {index : Nat}
    (parent : IntegrationLayers.Layer safe index) : IO Unit := do
  let target := quarterRadius 1 (index + 1)
  have positive := quarterRadius_pos
    (by decide : (0 : OwnedCells.Coordinate) < 1) (index + 1)
  let resolution := Accuracy.resolve safe 1 (by decide) target positive
  let computation := IntegrationLayers.Observation.next parent resolution rfl
  let recorded := computation.run (IntegrationLayers.Observation.nextAnswer parent resolution)
  match recorded.value with
  | .error _ => throw (IO.userError "next layer rejected its original selected-bank or cell receipt")
  | .ok retained =>
      let layer := retained.val.layer
      unless layer.cells.length == 2 ^ layer.depth && layer.model.cells.length == layer.cells.length &&
          recorded.trace.length == 1 + 3 * layer.cells.length && decide (layer.allowance ≤ target) do
        throw (IO.userError "next layer lost its parent's geometry, next-target accuracy or complete source calls")
      match computation.replayExact recorded.trace with
      | .ok (.ok replayed) =>
          unless replayed.val.layer.depth == layer.depth &&
              decide (replayed.val.layer.allowance = layer.allowance) &&
              decide (replayed.val.layer.cells.map (fun (cell : OwnedCells.Cell safe) => cell.model.center) =
                layer.cells.map (fun (cell : OwnedCells.Cell safe) => cell.model.center)) do
            throw (IO.userError "next-layer replay changed its original refinement depth, allowance or cached model")
      | _ => throw (IO.userError "next-layer replay rejected its actual retained refinement source trace")

/-- Build the exact initial layer and refine that returned original parent at its next accuracy target. -/
private def checkNextFromSafe {polynomial : SquareFactor.GaussianPolynomial}
    {request : SquareFactor.Request}
    {prepared : SquareFactor.Prepared polynomial request}
    {segment : PathInput.Segment} {data : PathInput.Data prepared segment} (safe : data.Safe) : IO Unit := do
  let resolution := Accuracy.resolve safe 1 (by decide) 1 (by decide)
  let sheet : Fin 2 := ⟨0, by decide⟩
  let computation := IntegrationLayers.Observation.initial safe sheet resolution rfl
  let recorded := computation.run (IntegrationLayers.Observation.initialAnswer safe sheet resolution)
  match (recorded.value : Except OwnedCells.Preparation.Invalidity
      (IntegrationLayers.Observation.InitialRealization safe sheet)) with
  | .error _ => throw (IO.userError "next-layer fixture failed its actual initial-layer construction")
  | .ok parent => checkNext (safe := safe) (index := 0) parent.val

/-- Run actual successor refinement of a prepared constant-position path without changing its original owners. -/
private def checkNextFixture : IO Unit := do
  match PathInput.prepare ⟨[1]⟩ (.original 0) ⟨0, 0⟩ with
  | .error _ => throw (IO.userError "next-layer fixture failed original coefficient preparation")
  | .ok prepared =>
      match prepared.outcome with
      | .endpointObstruction _ _ => throw (IO.userError "next-layer fixture has an endpoint obstruction")
      | .inconclusive _ => throw (IO.userError "next-layer fixture lacks certified path margins")
      | .accepted safe => checkNextFromSafe safe

/-- Check original selected mesh-bank construction, all cell calls, exact replay and early wrong-stage rejection. -/
private def checkSynchronization {polynomial : SquareFactor.GaussianPolynomial}
    {request : SquareFactor.Request}
    {prepared : SquareFactor.Prepared polynomial request}
    {segment : PathInput.Segment} {data : PathInput.Data prepared segment} {safe : data.Safe}
    (parents : List (OwnedCells.Cell safe)) : IO Unit := do
  let computation := UniformRefinement.Observation.synchronize parents (1 / 2) (by decide) 0
  let recorded := computation.run (UniformRefinement.Observation.answer parents (1 / 2) (by decide) 0)
  match recorded.value with
  | .error _ => throw (IO.userError "mesh-bank compilation rejected an original cell reply")
  | .ok retained =>
      let cells := retained.val.expansion.cells
      unless cells.length == parents.length * 2 ^ retained.val.depth &&
          recorded.trace.length == 1 + 3 * cells.length do
        throw (IO.userError "mesh-bank assembly lost a parent block, dyadic child or source request")
      match computation.replayExact recorded.trace with
      | .ok (.ok replayed) =>
          unless decide (replayed.val.expansion.cells.map (fun (cell : OwnedCells.Cell safe) => cell.model.center) =
              cells.map (fun (cell : OwnedCells.Cell safe) => cell.model.center)) do
            throw (IO.userError "mesh-bank replay changed an original cached coefficient")
      | _ => throw (IO.userError "mesh-bank replay rejected the actual original cell trace")
      match recorded.trace with
      | first :: second :: _ =>
          match first.reply, second.query with
          | .selected original, .cell cached _ =>
              unless original.val.depth == cached.val.depth && cached.val.depth == retained.val.depth do
                throw (IO.userError "cell callback lost its actual selected mesh-bank depth")
              let wrong := computation.run (fun _ => first.reply)
              match wrong.value with
              | .error .expectedCell =>
                  unless wrong.trace.length == 2 do
                    throw (IO.userError "wrong-stage mesh-bank reply executed later cell callbacks")
              | _ => throw (IO.userError "mesh-bank construction accepted selection data as a cell reading")
          | _, _ => throw (IO.userError "mesh-bank trace lost selection before its first actual cell request")
      | _ => throw (IO.userError "mesh-bank fixture has no actual selected cell requests")

/-- Check actual initial-layer model assembly and replay from its original unit-accuracy request. -/
private def checkInitialLayer {polynomial : SquareFactor.GaussianPolynomial}
    {request : SquareFactor.Request}
    {prepared : SquareFactor.Prepared polynomial request}
    {segment : PathInput.Segment} {data : PathInput.Data prepared segment} (safe : data.Safe) : IO Unit := do
  let resolution := Accuracy.resolve safe 1 (by decide) 1 (by decide)
  let computation := IntegrationLayers.Observation.initial safe ⟨0, by decide⟩ resolution rfl
  let recorded := computation.run (IntegrationLayers.Observation.initialAnswer safe ⟨0, by decide⟩ resolution)
  match recorded.value with
  | .error _ => throw (IO.userError "initial layer rejected its original mesh or cell replies")
  | .ok retained =>
      let layer := retained.val
      let cached := IntegrationProgram.cachedFrom layer
      let stage := cached.stage 0
      unless decide (stage.sample = layer.model.integralSample) &&
          decide (stage.allowance = layer.model.aggregateAllowance) do
        throw (IO.userError "cached program lost the actual retained initial model's sample or allowance")
      unless layer.cells.length == 2 ^ layer.depth && layer.model.cells.length == layer.cells.length &&
          recorded.trace.length == 2 + 3 * layer.cells.length && decide (layer.allowance ≤ 1) do
        throw (IO.userError "initial layer lost its original geometry, model, allowance or source calls")
      match computation.replayExact recorded.trace with
      | .ok (.ok replayed) =>
          unless replayed.val.depth == layer.depth && decide (replayed.val.allowance = layer.allowance) &&
              decide (replayed.val.cells.map (fun (cell : OwnedCells.Cell safe) => cell.model.center) =
                layer.cells.map (fun (cell : OwnedCells.Cell safe) => cell.model.center)) do
            throw (IO.userError "initial layer replay changed its retained mesh, allowance or model caches")
      | _ => throw (IO.userError "initial layer failed replay from its actual preparation and cell replies")
      checkSynchronization layer.cells

/-- Check whole preparation and ordered cell compilation on the actual safe path, including exact cached replay. -/
private def checkPreparedRun {polynomial : SquareFactor.GaussianPolynomial}
    {request : SquareFactor.Request}
    {prepared : SquareFactor.Prepared polynomial request}
    {segment : PathInput.Segment} {data : PathInput.Data prepared segment} (safe : data.Safe) : IO Unit := do
  let computation := OwnedCells.Preparation.compile safe ⟨0, by decide⟩ (1 / 2) (by decide) 0
  let oracle := OwnedCells.Preparation.answer safe ⟨0, by decide⟩ (1 / 2) (by decide) 0
  let recorded := computation.run oracle
  match recorded.value with
  | .error _ => throw (IO.userError "whole prepared run rejected an original preparation or cell reply")
  | .ok retained =>
      unless recorded.trace.length == 2 + 3 * retained.val.cells.length do
        throw (IO.userError "whole prepared run omitted initial isolation, mesh preparation or a cell callback")
      match recorded.trace with
      | _ :: _ :: firstCell :: _ =>
          match firstCell.query with
          | .cell cached _ =>
              unless cached.val.depth == retained.val.depth do
                throw (IO.userError "cell request lost the exact returned prepared mesh")
          | _ => throw (IO.userError "whole prepared run did not compile the retained mesh after preparation")
      | _ => throw (IO.userError "whole prepared run has an incomplete callback trace")
      match computation.replayExact recorded.trace with
      | .ok (.ok replayed) =>
          unless replayed.val.depth == retained.val.depth &&
              decide (replayed.val.cells.map (fun (cell : OwnedCells.Cell safe) => cell.model.center) =
                retained.val.cells.map (fun (cell : OwnedCells.Cell safe) => cell.model.center)) do
            throw (IO.userError "whole prepared replay changed the actual mesh or cached cell models")
      | _ => throw (IO.userError "whole prepared replay rejected its original cached construction")
  let rejected := computation.run (fun _ => oracle (.prepare .isolate))
  match rejected.value with
  | .error (.preparation .expectedMesh) =>
      unless rejected.trace.length == 2 do
        throw (IO.userError "failed mesh preparation executed a later cell callback")
  | _ => throw (IO.userError "whole prepared run accepted an isolation reply at its mesh-preparation boundary")

/-- Check exact cached track replay and rejection of a receipt for another radius. -/
private def checkTrack {p : CoefficientPolynomial} {ambient : Box}
    (track : WindingOneTrack p ambient) : IO Unit := do
  let question := Question.ofCurrent track.initial (1 / 16) (by decide)
  let refine := RootIsolation.Track.Observation.request track track.initial question
  let refinement := refine.run (RootIsolation.Track.Observation.answer track track.initial)
  match refinement.value with
  | .error _ => throw (IO.userError "track refinement rejected its actual original callback")
  | .ok state =>
      unless decide (state.val.box.diagonalSq ≤ (1 / 16) ^ 2) && refinement.trace.length == 1 do
        throw (IO.userError "track callback lost its requested accuracy or actual refinement receipt")
      match refine.replayExact refinement.trace with
      | .ok (.ok replayed) =>
          unless decide (replayed.val.box.diagonalSq = state.val.box.diagonalSq) do
            throw (IO.userError "track replay changed the original cached refinement")
      | _ => throw (IO.userError "track replay rejected its actual refinement receipt")
  let different := Question.ofCurrent track.initial (1 / 8) (by decide)
  let mismatch := refine.run
    (fun _ => RootIsolation.Track.Observation.answer track track.initial different)
  match mismatch.value with
  | .ok _ => throw (IO.userError "track refinement accepted a receipt for another radius")
  | .error invalid =>
      unless decide (invalid.expected.epsilon = 1 / 16) &&
          decide (invalid.reported.epsilon = 1 / 8) do
        throw (IO.userError "track invalidity lost its actual expected and reported radii")

/-- Read the operation, point or complete current state and radius of a terminal request. -/
private def pointQuestion {p : CoefficientPolynomial} {ambient : Box}
    {current : Persistent.State p ambient}
    (question : Observation.Refinement.Question current) :
    Sum Canonical (WindingOneState p ambient × Data.Rat.Fraction.Rational) :=
  match question with
  | .evaluate point => .inl point
  | .refine wanted => .inr (wanted.current.val, wanted.epsilon)

/-- Read every executable reply field while retaining its original polynomial and ambient state indices. -/
private def pointReply {p : CoefficientPolynomial} {ambient : Box}
    {track : WindingOneTrack p ambient} {current : Persistent.State p ambient}
    (reply : Observation.Refinement.Reply track current) :
    Sum (Canonical × Canonical)
      (WindingOneState p ambient × Data.Rat.Fraction.Rational × WindingOneState p ambient) :=
  match reply with
  | .reading reading => Sum.inl (reading.point, reading.value)
  | .refined cached => Sum.inr (cached.question.current.val, cached.question.epsilon, cached.state)

/-- Read the complete ordered requests and executable reply data of a terminal point trace. -/
private def pointTrace {p : CoefficientPolynomial} {ambient : Box}
    {track : WindingOneTrack p ambient} {current : Persistent.State p ambient}
    (trace : Basic.Trace (Observation.Refinement.Question current) (Observation.Refinement.Reply track current)) :=
  trace.map fun entry => (pointQuestion entry.query, pointReply entry.reply)

/-- Read the exact outcome tag, point, persistent word and complete numerical state of a point resolution. -/
private def pointOutcome {p : CoefficientPolynomial} {ambient : Box}
    {current : Persistent.State p ambient} {point : Canonical}
    (resolved : Point.PointResolution current point) :=
  match resolved with
  | .exact root => (true, root.point, current.word, current.numerical)
  | .excluded next _ _ _ => (false, point, next.word, next.numerical)

/-- Compare the successful complete point outcome and every ordered evaluator/refinement exchange. -/
private def samePointExecution {p : CoefficientPolynomial} {ambient : Box}
    {degreePositive : 0 < p.natDegree} {track : WindingOneTrack p ambient}
    {current : Persistent.State p ambient} {point : Canonical}
    (left right : Basic.Execution (Observation.Refinement.Question current)
      (Observation.Refinement.Reply track current)
      (Except (Observation.Refinement.Invalidity current)
        (Observation.Refinement.Realization degreePositive track current point))) : Bool :=
  match left.value, right.value with
  | .ok first, .ok second =>
      decide (pointOutcome first.val = pointOutcome second.val) &&
        decide (pointTrace left.trace = pointTrace right.trace)
  | _, _ => false

/-- Check complete terminal point refinement, typed rejection and checked expansion from the same retained state. -/
private def checkPoint {p : CoefficientPolynomial} {ambient : Box}
    (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient)
    (current : Persistent.State p ambient) : IO Unit := do
  let terminal := Observation.Refinement.resolvePoint
    degreePositive track current 0
  let terminalOracle :=
    Observation.Refinement.answer track current
  let resolved := terminal.run terminalOracle
  match resolved.value with
  | .error _ => throw (IO.userError "terminal point rejected its actual evaluator or track receipt")
  | .ok retained => match retained.val with
    | .exact _ => throw (IO.userError "zero was falsely returned as the nonzero radicand's root")
    | .excluded next _ _ _ =>
      unless decide (next.word = current.word) &&
          decide (¬next.numerical.box.Contains 0) && resolved.trace.length == 2 do
        throw (IO.userError "terminal point lost its prefix, exclusion or displayed refinement")
      match terminal.replayExact resolved.trace with
      | .ok (.ok retained) => match retained.val with
        | .excluded replayed _ _ _ =>
          unless decide (replayed.word = next.word) &&
              decide (replayed.numerical = next.numerical) do
            throw (IO.userError "terminal replay lost its same cached winding state")
        | _ => throw (IO.userError "terminal replay changed its original exclusion outcome")
      | _ => throw (IO.userError "terminal replay rejected its evaluator/refinement trace")
      match resolved.trace with
      | [evaluation, refinement] =>
          match evaluation.query, evaluation.reply, refinement.query, refinement.reply with
          | .evaluate point, .reading reading, .refine question, .refined receipt =>
              unless decide (point = 0) && decide (reading.point = point) &&
                  decide (reading.value = p.eval point) && decide (receipt.question = question) &&
                  decide (question.current.val = current.numerical) && decide (receipt.state = next.numerical) do
                throw (IO.userError "terminal trace changed its actual point, value, request or complete cached state")
              let wrongOperation := terminal.run (fun _ => refinement.reply)
              match wrongOperation.value with
              | .error .expectedReading =>
                  unless decide (pointTrace wrongOperation.trace =
                      pointTrace [⟨evaluation.query, refinement.reply⟩]) do
                    throw (IO.userError "wrong-operation point reply executed a later callback")
              | _ => throw (IO.userError "terminal evaluation accepted a winding refinement receipt")
              let wrongRefinement := terminal.run (fun _ => evaluation.reply)
              match wrongRefinement.value with
              | .error .expectedRefinement =>
                  unless decide (pointTrace wrongRefinement.trace =
                      pointTrace [evaluation, ⟨refinement.query, evaluation.reply⟩]) do
                    throw (IO.userError "wrong-operation refinement reply changed its stopping trace")
              | _ => throw (IO.userError "terminal refinement accepted a polynomial reading")
          | _, _, _, _ => throw (IO.userError "terminal trace lost evaluation before its retained refinement")
      | _ => throw (IO.userError "terminal point did not retain its two exact callback exchanges")
  let wrongPoint := terminal.run (fun _ => .reading (Reading.ofPoint p 1))
  match wrongPoint.value with
  | .error (.point mismatch) =>
      unless decide (mismatch.expected = 0) && decide (mismatch.reported = 1) &&
          wrongPoint.trace.length == 1 do
        throw (IO.userError "wrong-point rejection lost its actual points or invoked refinement")
  | _ => throw (IO.userError "terminal point accepted another point's polynomial reading")
  let differentReceipt := terminal.run fun question =>
    match question with
    | .evaluate _ => terminalOracle question
    | .refine wanted =>
        let other := Question.ofRetained wanted.current
          (wanted.epsilon / 2)
          (Data.Rat.Fraction.Order.Field.div_pos_direct wanted.positive (by decide))
        .refined (RootIsolation.Track.Observation.answer track current.numerical other)
  match differentReceipt.value with
  | .error (.request mismatch) =>
      unless decide (mismatch.reported.epsilon = mismatch.expected.epsilon / 2) &&
          decide (mismatch.reported.current.val = current.numerical) && differentReceipt.trace.length == 2 do
        throw (IO.userError "wrong-radius rejection lost its actual request or executed a later callback")
  | _ => throw (IO.userError "terminal point accepted a cached refinement for a different radius")
  let forwarding (question : Observation.Refinement.Question current) :
      Protocol (Observation.Refinement.Question current) (Observation.Refinement.Reply track current)
        (Except Bool (Observation.Refinement.Reply track current)) :=
    (Protocol.query question).map Except.ok
  let direct := Observation.Refinement.expand degreePositive track current 0 forwarding
  let expanded := direct.run terminalOracle
  match expanded.value with
  | .ok executed =>
      unless samePointExecution executed resolved &&
          decide (pointTrace expanded.trace = pointTrace resolved.trace) do
        throw (IO.userError "direct checked expansion changed the complete point execution or ordered trace")
      match direct.replayExact expanded.trace with
      | .ok (.ok replayed) =>
          unless samePointExecution replayed resolved do
            throw (IO.userError "direct checked expansion replay changed the original point execution")
      | _ => throw (IO.userError "direct checked expansion rejected its exact returned trace")
  | .error _ => throw (IO.userError "direct checked expansion rejected its actual forwarding handler")
  let nestedHandler (question : Observation.Refinement.Question current) :
      Protocol (Observation.Refinement.Question current × Bool) (Observation.Refinement.Reply track current)
        (Except Bool (Observation.Refinement.Reply track current)) :=
    (Protocol.query (question, false)).bind fun _ =>
      (Protocol.query (question, true)).map Except.ok
  let nested := Observation.Refinement.expand degreePositive track current 0 nestedHandler
  let nestedOracle := fun (question : Observation.Refinement.Question current × Bool) => terminalOracle question.1
  let nestedRun := nested.run nestedOracle
  let nestedTrace := fun (trace : Basic.Trace (Observation.Refinement.Question current × Bool)
      (Observation.Refinement.Reply track current)) =>
    trace.map fun entry => (entry.query, pointReply entry.reply)
  let expectedNested := resolved.trace.flatMap fun entry =>
    [((entry.query, false), pointReply entry.reply), ((entry.query, true), pointReply entry.reply)]
  match nestedRun.value with
  | .ok executed =>
      unless samePointExecution executed resolved && decide (nestedTrace nestedRun.trace = expectedNested) do
        throw (IO.userError "nested checked expansion changed its original execution or ordered handler exchanges")
      match nested.replayExact nestedRun.trace with
      | .ok (.ok replayed) =>
          unless samePointExecution replayed resolved do
            throw (IO.userError "nested checked expansion replay changed its complete original point execution")
      | _ => throw (IO.userError "nested checked expansion rejected its exact handler transcript")
  | .error _ => throw (IO.userError "nested checked expansion rejected its actual forwarding handler")
  let stopping (question : Observation.Refinement.Question current) :
      Protocol (Observation.Refinement.Question current) (Observation.Refinement.Reply track current)
        (Except Bool (Observation.Refinement.Reply track current)) :=
    (Protocol.query question).map (fun _ => .error true)
  let stopped := (Observation.Refinement.expand degreePositive track current 0 stopping).run terminalOracle
  match stopped.value with
  | .error true =>
      unless decide (pointTrace stopped.trace = pointTrace (resolved.trace.take 1)) do
        throw (IO.userError "checked handler failure executed a later terminal callback")
  | _ => throw (IO.userError "checked expansion lost its handler's concrete failure")
  for candidate in ([1, -1] : List Canonical) do
    if p.eval candidate = 0 then
      if current.numerical.box.Contains candidate then
        let root := Observation.Refinement.resolvePoint degreePositive track current candidate
        let rootRun := root.run terminalOracle
        match rootRun.value, rootRun.trace with
        | .ok retained, [entry] =>
            match retained.val, entry.query, entry.reply with
            | .exact actual, .evaluate point, .reading reading =>
                unless decide (actual.point = candidate) && decide (point = candidate) &&
                    decide (reading.point = candidate) && decide (reading.value = 0) do
                  throw (IO.userError "exact-root terminal short circuit lost its original point or zero reading")
                IO.print "terminal exact-root point: one evaluator callback and no refinement passed\n"
            | _, _, _ => throw (IO.userError "exact-root terminal branch invoked a refinement callback")
        | _, _ => throw (IO.userError "exact-root terminal branch did not stop after its one evaluator callback")

/-- Read complete ordered pair requests and stage-tagged executable replies at their original state indices. -/
private def pairTrace {p : CoefficientPolynomial} {ambient : Box}
    {degreePositive : 0 < p.natDegree} {track : WindingOneTrack p ambient}
    {current : Persistent.State p ambient} {left : Canonical}
    (trace : Basic.Trace (Observation.Pair.Question degreePositive track current left)
      (Observation.Pair.Reply degreePositive track current left)) :
    List ((Bool × Sum Canonical (WindingOneState p ambient × Data.Rat.Fraction.Rational)) ×
      (Bool × Sum (Canonical × Canonical)
        (WindingOneState p ambient × Data.Rat.Fraction.Rational × WindingOneState p ambient))) :=
  trace.map fun entry =>
    ((match entry.query with
      | .first question => (false, pointQuestion question)
      | .second question => (true, pointQuestion question)),
      match entry.reply with
      | .first reply => (false, pointReply reply)
      | .second reply => (true, pointReply reply))

/-- Check chronological pair refinement, typed stopping failures and callback-free preparation for the empty word. -/
private def checkPair {p : CoefficientPolynomial} {ambient : Box}
    (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient)
    (current : Persistent.State p ambient) : IO Unit :=
  letI : DecidableEq (Bool × Sum Canonical (WindingOneState p ambient × Data.Rat.Fraction.Rational)) :=
    inferInstance
  letI : DecidableEq (Bool × Sum (Canonical × Canonical)
      (WindingOneState p ambient × Data.Rat.Fraction.Rational × WindingOneState p ambient)) :=
    inferInstance
  do
    let pair := Observation.Pair.resolvePair
      degreePositive track current 0 0
    let pairOracle := Observation.Pair.answer
      degreePositive track current 0
    let paired := pair.run pairOracle
    let view := pairTrace (degreePositive := degreePositive) (track := track) (current := current) (left := 0)
    match paired.value with
    | .ok (.excluded next _ _ _ _) =>
        unless decide (next.word = current.word) && paired.trace.length == 4 do
          throw (IO.userError "joint terminal resolution lost its prefix or either conditional callback")
        match paired.trace with
        | [firstEvaluation, firstRefinement, secondEvaluation, secondRefinement] =>
            match firstEvaluation.query, firstEvaluation.reply, firstRefinement.query, firstRefinement.reply,
                secondEvaluation.query, secondEvaluation.reply, secondRefinement.query, secondRefinement.reply with
            | .first (.evaluate left), .first (.reading leftReading), .first (.refine leftQuestion),
                .first (.refined first), .second (.evaluate right), .second (.reading rightReading),
                .second (.refine rightQuestion), .second (.refined second) =>
                unless decide (left = 0) && decide (right = 0) && decide (leftReading.point = left) &&
                    decide (leftReading.value = p.eval left) && decide (rightReading.point = right) &&
                    decide (rightReading.value = p.eval right) && decide (first.question = leftQuestion) &&
                    decide (second.question = rightQuestion) &&
                    decide (first.question.current.val = current.numerical) &&
                    decide (second.question.current.val = first.state) && decide (second.state = next.numerical) do
                  throw (IO.userError "joint terminal callbacks changed ordered points, requests or the complete \
                    retained state")
                let wrongFirst := pair.run (fun _ => secondEvaluation.reply)
                match wrongFirst.value with
                | .error .expectedFirst =>
                    unless decide (view wrongFirst.trace =
                        view [⟨firstEvaluation.query, secondEvaluation.reply⟩]) do
                      throw (IO.userError "wrong first-stage reply executed a later pair callback")
                | _ => throw (IO.userError "joint terminal resolution accepted a second-stage reply at its first stage")
                let wrongSecond := pair.run fun question =>
                  match question with
                  | .first _ => pairOracle question
                  | .second _ => firstEvaluation.reply
                match wrongSecond.value with
                | .error .expectedSecond =>
                    unless decide (view wrongSecond.trace =
                        view [firstEvaluation, firstRefinement, ⟨secondEvaluation.query, firstEvaluation.reply⟩]) do
                      throw (IO.userError "wrong second-stage reply executed its refinement or changed the \
                        retained first trace")
                | _ => throw (IO.userError "joint terminal resolution accepted a first-stage reply at its second stage")
                let wrongOperation := pair.run fun question =>
                  match question with
                  | .first _ => pairOracle question
                  | .second _ => secondRefinement.reply
                match wrongOperation.value with
                | .error (.second .expectedReading) =>
                    unless wrongOperation.trace.length == 3 do
                      throw (IO.userError "wrong-operation second evaluation continued to a winding callback")
                | _ => throw (IO.userError "joint terminal resolution lost the second point's typed operation failure")
            | _, _, _, _, _, _, _, _ =>
                throw (IO.userError "joint terminal trace lost its ordered stage, evaluator or winding-state receipts")
        | _ => throw (IO.userError "joint terminal trace has the wrong evaluator/refinement ordering")
        match pair.replayExact paired.trace with
        | .ok (.ok (.excluded replayed _ _ _ _)) =>
            unless decide (replayed.word = next.word) &&
                decide (replayed.numerical = next.numerical) do
              throw (IO.userError "joint terminal replay changed the final retained winding state")
        | _ => throw (IO.userError "joint terminal replay rejected its retained callback trace")
    | _ => throw (IO.userError "joint terminal resolution failed its actual nonroot inputs")
    let wrongPoint := pair.run fun question =>
      match question with
      | .first _ => pairOracle question
      | .second _ => .second (.reading (Reading.ofPoint p 1))
    match wrongPoint.value with
    | .error (.second (.point mismatch)) =>
        unless decide (mismatch.expected = 0) && decide (mismatch.reported = 1) &&
            wrongPoint.trace.length == 3 do
          throw (IO.userError "second-point mismatch lost the actual points or executed a later refinement")
    | _ => throw (IO.userError "joint terminal resolution accepted another point's second-stage reading")
    let wrongRadius := pair.run fun question =>
      match question with
      | .first _ => pairOracle question
      | .second (.evaluate _) => pairOracle question
      | .second (.refine wanted) =>
          let other := Question.ofRetained wanted.current (wanted.epsilon / 2)
            (Data.Rat.Fraction.Order.Field.div_pos_direct wanted.positive (by decide))
          .second (.refined (RootIsolation.Track.Observation.answer track
            (Observation.Pair.secondCurrent degreePositive track current 0).numerical other))
    match wrongRadius.value with
    | .error (.second (.request mismatch)) =>
        unless decide (mismatch.reported.epsilon = mismatch.expected.epsilon / 2) &&
            wrongRadius.trace.length == 4 do
          throw (IO.userError "second-radius mismatch lost the actual request or changed its stopping trace")
    | _ => throw (IO.userError "joint terminal resolution accepted another radius's second-stage receipt")
    for candidate in ([1, -1] : List Canonical) do
      if p.eval candidate = 0 then
        if current.numerical.box.Contains candidate then
          let rootPair := Observation.Pair.resolvePair degreePositive track current candidate 0
          let rootRun := rootPair.run (Observation.Pair.answer degreePositive track current candidate)
          match rootRun.value, rootRun.trace with
          | .ok (.exact root), [entry] =>
              match entry.query, entry.reply with
              | .first (.evaluate point), .first (.reading reading) =>
                  unless decide (root.point = candidate) && decide (point = candidate) &&
                      decide (reading.point = candidate) && decide (reading.value = 0) do
                    throw (IO.userError "root-pair short circuit lost its actual first point or reading")
                  IO.print "terminal exact-root pair: one first-stage evaluator callback and no second stage passed\n"
              | _, _ => throw (IO.userError "root-pair short circuit invoked a second-stage or refinement callback")
          | _, _ => throw (IO.userError "root-pair short circuit did not stop after its first evaluation")
    let preparation := Observation.Pair.prepare
      degreePositive track current
    let empty := preparation.run (Observation.Pair.answer
      degreePositive track current (Observation.Pair.leftCandidate
        current (Data.CCL.Encoding.Parser.State.parse current.word).phase))
    unless empty.trace.isEmpty do
      throw (IO.userError "nonterminal empty prefix invoked a polynomial or winding callback")

/-- Run the retained terminal track, point and pair checks from the original safe path's isolated owner.

The unchanged coefficient, segment, sheet and resolution inputs produce the
same cached track used by preparation. All three checks share that returned
track, and point and pair resolution share its one original persistent state.
-/
public def runTerminal : IO Unit := do
  match PathInput.prepare ⟨[1]⟩ (.original 0) ⟨0, 1⟩ with
  | .error _ => throw (IO.userError "terminal refinement fixture failed coefficient preparation")
  | .ok prepared =>
      match prepared.outcome with
      | .endpointObstruction _ _ => throw (IO.userError "terminal refinement fixture has an endpoint obstruction")
      | .inconclusive _ => throw (IO.userError "terminal refinement fixture lacks certified path margins")
      | .accepted safe =>
          let sheet : Fin 2 := ⟨0, by decide⟩
          let positive : (0 : OwnedCells.Coordinate) < 1 / 2 := by decide
          let oracle : PathContinuation.Observation.Question safe sheet →
              PathContinuation.Observation.Reply safe sheet (1 / 2) positive 0 :=
            PathContinuation.Observation.answer safe sheet (1 / 2) positive 0
          match oracle .isolate with
          | .owner cached =>
              let track := cached.val.track
              let current := Persistent.State.initial track.initial
              have degreePositive : 0 <
                  (Polynomial.Power.Gaussian.rootPolynomial _
                    Riemann.RootContinuation.SquareRootDegree.degreeTwo).natDegree := by
                rewrite [Polynomial.Power.Gaussian.rootPolynomial_degree]
                exact Riemann.RootContinuation.SquareRootDegree.degreeTwo.positive
              checkTrack track
              checkPoint degreePositive track current
              checkPair degreePositive track current
          | .mesh _ _ => throw (IO.userError "terminal fixture returned mesh data for its original isolation request")
  IO.print "terminal refinement: retained track, typed failures, ordered caches, checked expansion and replay passed\n"

/-- Run actual isolation/preparation and the original owner's track refinement, then replay their cached replies. -/
public def run : IO Unit := do
  checkNextFixture
  match PathInput.prepare ⟨[1]⟩ (.original 0) ⟨0, 1⟩ with
  | .error _ => throw (IO.userError "preparation observation fixture failed coefficient preparation")
  | .ok prepared =>
      match prepared.outcome with
      | .endpointObstruction _ _ => throw (IO.userError "preparation observation fixture has an endpoint obstruction")
      | .inconclusive _ => throw (IO.userError "preparation observation fixture lacks certified path margins")
      | .accepted safe =>
          checkInitialLayer safe
          checkPreparedRun safe
          let computation := PathContinuation.Observation.prepare safe ⟨0, by decide⟩ (1 / 2) (by decide) 0
          let oracle := PathContinuation.Observation.answer safe ⟨0, by decide⟩ (1 / 2) (by decide) 0
          let recorded := computation.run oracle
          match recorded.value, recorded.trace with
          | .ok selected, [ownerEntry, meshEntry] =>
              match ownerEntry.reply, meshEntry.reply with
              | .owner cached, .mesh mesh _ =>
                  unless selected.depth == mesh.depth && selected.run.stepCount == 2 ^ selected.depth do
                    throw (IO.userError "mesh preparation lost its original retained subdivision or request depth")
                  match computation.replayExact recorded.trace with
                  | .ok (.ok replayed) =>
                      unless replayed.depth == selected.depth && replayed.run.stepCount == selected.run.stepCount do
                        throw (IO.userError "mesh replay lost its exact prepared subdivision")
                  | _ => throw (IO.userError "mesh replay rejected its original owner and prepared mesh")
                  let wrong := computation.run (fun _ => meshEntry.reply)
                  match wrong.value with
                  | .error .expectedOwner =>
                      unless wrong.trace.length == 1 do
                        throw (IO.userError "wrong initial-isolation reply did not stop before preparation")
                  | _ => throw (IO.userError "mesh preparation accepted a wrong-operation reply")
                  let track := cached.val.track
                  checkTrack track
                  let current := Persistent.State.initial track.initial
                  have degreePositive : 0 <
                      (Polynomial.Power.Gaussian.rootPolynomial _
                        Riemann.RootContinuation.SquareRootDegree.degreeTwo).natDegree := by
                    rewrite [Polynomial.Power.Gaussian.rootPolynomial_degree]
                    exact Riemann.RootContinuation.SquareRootDegree.degreeTwo.positive
                  checkPoint degreePositive track current
                  checkPair degreePositive track current
              | _, _ => throw (IO.userError "prepared mesh trace lost its original isolation/preparation tags")
          | _, _ => throw (IO.userError "mesh observation failed or omitted a root/preparation callback")
  IO.print "owned preparation: isolated owner, actual mesh, cached track refinement, replay and invalidity passed\n"

end TestPurelib.Integration.Algebraic.SquareFactor.PreparationObservation
