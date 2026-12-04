module

public import Purelib.RootIsolation.CCL.Persistent.Terminal.Observation
public import Purelib.RootIsolation.Track.Observation
import Purelib.Computation.Query.Computation
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Exclusion.Uniform

/-!
# Terminal point resolution with recorded winding refinement

The polynomial value and the conditional track refinement are separate
requests. The nonroot branch consumes the returned winding state through
the original point-resolution constructor. Replay performs neither callback
and preserves the original raw word, box and exclusion certificates.
-/

public section

namespace Purelib.RootIsolation.CCL.Persistent.Terminal.Observation

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Evaluation (Reading)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)
open Purelib.Computation.Query

namespace Refinement

variable {p : CoefficientPolynomial} {ambient : Box}

set_option genInjectivity false in
/-- A polynomial evaluation or an actual original track-refinement request at the retained current state. -/
inductive Question (current : State p ambient) where
  /-- Evaluate this exact terminal candidate. -/ | evaluate (point : Canonical)
  /-- Refine the exact retained numerical state at the supplied positive radius. -/ | refine
      (question : Track.Observation.Question current.numerical)
  deriving @[expose] DecidableEq

set_option genInjectivity false in
/-- The exact polynomial reading or actual cached winding-refinement receipt from the same original track. -/
inductive Reply (track : WindingOneTrack p ambient) (current : State p ambient) where
  /-- Retain the original polynomial and point identity with its cached value. -/ | reading (cached : Reading p)
  /-- Retain the original track's actual state and complete refinement request. -/ | refined
      (cached : Track.Observation.Reply track current.numerical)

set_option genInjectivity false in
/-- An actual terminal reply violates its requested operation, candidate point or positive refinement request. -/
inductive Invalidity (current : State p ambient) where
  /-- Evaluation received a track state instead of a polynomial reading. -/ | expectedReading
  /-- Refinement received a polynomial reading instead of a track state. -/ | expectedRefinement
  /-- The polynomial reading belongs to a different actual point. -/ | point (mismatch : Reading.Mismatch)
  /-- The track receipt belongs to a different actual refinement request. -/ | request
      (mismatch : Track.Observation.Mismatch current.numerical)

/-- The actual cached point-resolution outcome with identity to its same original track/current/point operation. -/
abbrev Realization (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient)
    (current : State p ambient) (point : Canonical) :=
  {resolved : Point.PointResolution current point // resolved = Point.resolvePoint degreePositive track current point}

/-- A retained successful resolution is exactly the same original outcome with its defining identity. -/
private theorem realization_eq {degreePositive : 0 < p.natDegree} {track : WindingOneTrack p ambient}
    {current : State p ambient} {point : Canonical} (actual : Realization degreePositive track current point) :
    actual = ⟨Point.resolvePoint degreePositive track current point, rfl⟩ := by
  cases actual with
  | mk resolved resolvedEq =>
      cases resolvedEq
      rfl

/-- Execute the displayed original evaluator or track callback and retain its exact reply. -/
def answer (track : WindingOneTrack p ambient) (current : State p ambient) : Question current → Reply track current
  | .evaluate point => .reading (Reading.ofPoint p point)
  | .refine question => .refined (Track.Observation.answer track current.numerical question)

/-- An evaluation request retains the original polynomial reading at its same actual point. -/
private theorem answer_evaluate_spec (track : WindingOneTrack p ambient) (current : State p ambient)
    (point : Canonical) : answer track current (.evaluate point) = .reading (Reading.ofPoint p point) := rfl

/-- The displayed polynomial callback returns its exact original point/value certificate. -/
theorem answer_evaluate (track : WindingOneTrack p ambient) (current : State p ambient)
    (point : Canonical) : answer track current (.evaluate point) = .reading (Reading.ofPoint p point) :=
  answer_evaluate_spec track current point

/-- A refinement request retains the actual original callback state and same request. -/
private theorem answer_refine_spec (track : WindingOneTrack p ambient) (current : State p ambient)
    (question : Track.Observation.Question current.numerical) :
    answer track current (.refine question) =
      .refined ⟨question, track.refine question.current.val question.epsilon question.positive, rfl⟩ := by
  unfold answer
  dsimp only
  rewrite [Track.Observation.answer_eq]
  rfl

/-- The displayed winding callback returns its same retained request and original state. -/
theorem answer_refine (track : WindingOneTrack p ambient) (current : State p ambient)
    (question : Track.Observation.Question current.numerical) :
    answer track current (.refine question) =
      .refined ⟨question, track.refine question.current.val question.epsilon question.positive, rfl⟩ :=
  answer_refine_spec track current question

/-- Compute the original nonroot exclusion radius directly from the same retained polynomial value. -/
private def refinementQuestion (current : State p ambient) (reading : Reading p) (nonzero : reading.value ≠ 0) :
    Track.Observation.Question current.numerical :=
  Track.Observation.Question.ofCurrent current.numerical
    (Polynomial.Dense.Gaussian.Bounds.Box.Exclusion.Uniform.uniformExclusionRadius p ambient
      (Data.Gaussian.Norm.Basic.normSq reading.value))
    (Polynomial.Dense.Gaussian.Bounds.Box.Exclusion.Uniform.uniformExclusionRadius_pos p ambient
      (Data.Gaussian.Norm.Basic.normSq_pos nonzero))

/-- Check a nonroot refinement reply against its original requested radius and cached polynomial value. -/
private def receiveRefinement (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient)
    (current : State p ambient) (reading : Reading p) (nonzero : reading.value ≠ 0)
    (reply : Reply track current) : Except (Invalidity current)
      (Realization degreePositive track current reading.point) :=
  match reply with
  | .reading _ => .error .expectedRefinement
  | .refined receipt =>
      match Track.Observation.receive track current.numerical (refinementQuestion current reading nonzero) receipt with
      | .error mismatch => .error (.request mismatch)
      | .ok retained =>
          let nonroot : p.eval reading.point ≠ 0 := fun zero => nonzero (reading.valueEq.symm.trans zero)
          have originalEq : retained.val =
              Track.Exclusion.Point.refinePastPoint track current.numerical reading.point nonroot :=
            retained.property.trans (Track.Exclusion.Point.refinePastValue_eq
              track current.numerical reading.point reading.value reading.valueEq nonzero)
          .ok ⟨Point.ofRefinement degreePositive track current reading.point nonroot retained.val originalEq,
            Point.ofRefinement_eq_resolvePoint degreePositive track current reading.point nonroot
              retained.val originalEq⟩

/-- Resolve the retained reading, calling the supplied refinement procedure only on the nonroot branch. -/
private def continueReadingUsing {m : Type → Type} [Monad m]
    (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient) (current : State p ambient)
    (read : Question current → m (Reply track current)) (reading : Reading p) :
    m (Except (Invalidity current) (Realization degreePositive track current reading.point)) :=
  if root : reading.value = 0 then
    if inside : current.numerical.box.Contains reading.point then
      let resolved : Point.PointResolution current reading.point :=
        .exact ⟨reading.point, reading.valueEq.trans root, inside⟩
      have resolvedEq : resolved = Point.resolvePoint degreePositive track current reading.point := by
        unfold Point.resolvePoint
        rewrite [dite_eq_left (reading.valueEq.trans root), dite_eq_left inside]
        rfl
      pure (.ok ⟨resolved, resolvedEq⟩)
    else
      let resolved : Point.PointResolution current reading.point :=
        .excluded current (Box.refines_refl _) rfl inside
      have resolvedEq : resolved = Point.resolvePoint degreePositive track current reading.point := by
        unfold Point.resolvePoint
        rewrite [dite_eq_left (reading.valueEq.trans root), dite_eq_right inside]
        rfl
      pure (.ok ⟨resolved, resolvedEq⟩)
  else
    receiveRefinement degreePositive track current reading root <$>
      read (.refine (refinementQuestion current reading root))

/-- Validate the actual evaluator receipt and retain the same point while continuing its conditional refinement. -/
private def receiveReadingUsing {m : Type → Type} [Monad m]
    (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient) (current : State p ambient)
    (point : Canonical) (read : Question current → m (Reply track current)) (reply : Reply track current) :
    m (Except (Invalidity current) (Realization degreePositive track current point)) :=
  match reply with
  | .refined _ => pure (.error .expectedReading)
  | .reading reading =>
      if same : reading.point = point then
        (fun result => result.map (fun resolved => same ▸ resolved)) <$>
          continueReadingUsing degreePositive track current read reading
      else pure (.error (.point ⟨point, reading.point, same⟩))

/-- Resolve one point through the supplied evaluator/refinement procedure, preserving its actual replies. -/
private def resolvePointUsing {m : Type → Type} [Monad m]
    (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient) (current : State p ambient)
    (point : Canonical) (read : Question current → m (Reply track current)) :
    m (Except (Invalidity current) (Realization degreePositive track current point)) :=
  read (.evaluate point) >>= receiveReadingUsing degreePositive track current point read

/-- The original conditional refinement with both actual evaluator and winding receipts displayed. -/
private def continueReading (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient)
    (current : State p ambient) (reading : Reading p) :
    Protocol (Question current) (Reply track current)
      (Except (Invalidity current) (Realization degreePositive track current reading.point)) :=
  continueReadingUsing degreePositive track current Protocol.query reading

/-- Resolve one original terminal point with its polynomial and conditional track callbacks fully displayed. -/
def resolvePoint (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient)
    (current : State p ambient) (point : Canonical) :
    Protocol (Question current) (Reply track current)
      (Except (Invalidity current) (Realization degreePositive track current point)) :=
  resolvePointUsing degreePositive track current point Protocol.query

/-- Original replies give the same certified point resolution on both root and nonroot branches. -/
private theorem continueReading_value (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient)
    (current : State p ambient) (reading : Reading p) :
    ((continueReading degreePositive track current reading).run (answer track current)).value =
      .ok ⟨Point.resolvePoint degreePositive track current reading.point, rfl⟩ := by
  cases reading with
  | mk point value valueEq =>
      cases valueEq
      unfold continueReading continueReadingUsing
      by_cases root : p.eval point = 0
      · rewrite [dite_eq_left root]
        by_cases inside : current.numerical.box.Contains point
        · rewrite [dite_eq_left inside]
          exact congrArg Except.ok (realization_eq _)
        · rewrite [dite_eq_right inside]
          exact congrArg Except.ok (realization_eq _)
      · rewrite [dite_eq_right root]
        change (((Protocol.query (.refine (refinementQuestion current ⟨point, p.eval point, rfl⟩ root))).map
          (receiveRefinement degreePositive track current ⟨point, p.eval point, rfl⟩ root)).run
            (answer track current)).value = _
        rewrite [Protocol.map_run_value]
        dsimp only [Protocol.query, Protocol.pure, answer, receiveRefinement]
        rewrite [Track.Observation.receive_answer]
        exact congrArg Except.ok (realization_eq _)

/-- The fully displayed point operation preserves the exact original point-resolution result for every track. -/
theorem resolvePoint_value (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient)
    (current : State p ambient) (point : Canonical) :
    ((resolvePoint degreePositive track current point).run (answer track current)).value =
      .ok ⟨Point.resolvePoint degreePositive track current point, rfl⟩ := by
  change (((Protocol.query (.evaluate point)).bind
    (receiveReadingUsing degreePositive track current point Protocol.query)).run (answer track current)).value = _
  rewrite [Protocol.bind_run_value]
  change ((receiveReadingUsing degreePositive track current point Protocol.query
    (.reading (Reading.ofPoint p point))).run (answer track current)).value = _
  unfold receiveReadingUsing
  dsimp only
  rewrite [dite_eq_left (show (Reading.ofPoint p point).point = point from rfl)]
  change (((continueReading degreePositive track current (Reading.ofPoint p point)).map
    (fun result => result.map (fun resolved => resolved))).run (answer track current)).value = _
  rewrite [Protocol.map_run_value, continueReading_value]
  rfl

/-- The checked recording of actual original requests, retaining forwarding failures separately. -/
private abbrev Recording (OuterQuestion OuterReply Error : Type) (track : WindingOneTrack p ambient)
    (current : State p ambient) :=
  CheckedRecording OuterQuestion OuterReply (Question current) (Reply track current) Error

/-- A successful forwarding call retains its exact original question and cached reply. -/
private theorem query_recorded {OuterQuestion OuterReply Error : Type}
    (track : WindingOneTrack p ambient) (current : State p ambient)
    (handlers : Question current → Protocol OuterQuestion OuterReply (Except Error (Reply track current)))
    (outer : OuterQuestion → OuterReply) (inner : Question current → Reply track current)
    (same : ∀ question, ((handlers question).run outer).value = .ok (inner question)) (question : Question current) :
    ((CheckedRecording.query handlers question).run outer).value = .ok ((Protocol.query question).run inner) := by
  rewrite [CheckedRecording.query_run_value, same question]
  rfl

/-- Forwarding the conditional refinement preserves the entire original continuation execution. -/
private theorem continueReading_recorded {OuterQuestion OuterReply Error : Type}
    (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient) (current : State p ambient)
    (reading : Reading p)
    (handlers : Question current → Protocol OuterQuestion OuterReply (Except Error (Reply track current)))
    (outer : OuterQuestion → OuterReply) (inner : Question current → Reply track current)
    (same : ∀ question, ((handlers question).run outer).value = .ok (inner question)) :
    ((continueReadingUsing (m := Recording OuterQuestion OuterReply Error track current)
      degreePositive track current (CheckedRecording.query handlers) reading).run outer).value =
      .ok ((continueReading degreePositive track current reading).run inner) := by
  unfold continueReading continueReadingUsing
  by_cases root : reading.value = 0
  · rewrite [dite_eq_left root, dite_eq_left root]
    by_cases inside : current.numerical.box.Contains reading.point
    · rewrite [dite_eq_left inside, dite_eq_left inside]
      rfl
    · rewrite [dite_eq_right inside, dite_eq_right inside]
      rfl
  · rewrite [dite_eq_right root, dite_eq_right root]
    exact CheckedRecording.map_run_agreement (receiveRefinement degreePositive track current reading root)
      _ _ outer inner (query_recorded track current handlers outer inner same _)

/-- Forwarding the evaluator reply preserves every original invalidity and conditional continuation. -/
private theorem receiveReading_recorded {OuterQuestion OuterReply Error : Type}
    (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient) (current : State p ambient)
    (point : Canonical) (reply : Reply track current)
    (handlers : Question current → Protocol OuterQuestion OuterReply (Except Error (Reply track current)))
    (outer : OuterQuestion → OuterReply) (inner : Question current → Reply track current)
    (same : ∀ question, ((handlers question).run outer).value = .ok (inner question)) :
    ((receiveReadingUsing (m := Recording OuterQuestion OuterReply Error track current)
      degreePositive track current point (CheckedRecording.query handlers) reply).run outer).value =
      .ok ((receiveReadingUsing degreePositive track current point Protocol.query reply).run inner) := by
  cases reply with
  | refined receipt => rfl
  | reading reading =>
      unfold receiveReadingUsing
      dsimp only
      by_cases equal : reading.point = point
      · rewrite [dite_eq_left equal, dite_eq_left equal]
        exact CheckedRecording.map_run_agreement
          (fun result : Except (Invalidity current) (Realization degreePositive track current reading.point) =>
            result.map (fun resolved => equal ▸ resolved)) _ _ outer inner
          (continueReading_recorded degreePositive track current reading handlers outer inner same)
      · rewrite [dite_eq_right equal, dite_eq_right equal]
        rfl

/-- Expand the actual evaluator and refinement procedures while retaining their complete original execution.

Forwarding errors stop before further original requests. Successful forwarding
retains the actual polynomial and winding receipts in the original request log,
separately from each handler's internal protocol trace.
-/
def expand {OuterQuestion OuterReply Error : Type}
    (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient) (current : State p ambient)
    (point : Canonical)
    (handlers : Question current → Protocol OuterQuestion OuterReply (Except Error (Reply track current))) :
    Protocol OuterQuestion OuterReply (Except Error (Basic.Execution (Question current) (Reply track current)
      (Except (Invalidity current) (Realization degreePositive track current point)))) :=
  resolvePointUsing (m := Recording OuterQuestion OuterReply Error track current)
    degreePositive track current point (CheckedRecording.query handlers)

/-- Successful forwarding preserves the complete original point execution, invalidities and replies. -/
theorem expand_value {OuterQuestion OuterReply Error : Type}
    (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient) (current : State p ambient)
    (point : Canonical)
    (handlers : Question current → Protocol OuterQuestion OuterReply (Except Error (Reply track current)))
    (outer : OuterQuestion → OuterReply) (inner : Question current → Reply track current)
    (same : ∀ question, ((handlers question).run outer).value = .ok (inner question)) :
    ((expand degreePositive track current point handlers).run outer).value =
      .ok ((resolvePoint degreePositive track current point).run inner) := by
  change ((CheckedRecording.bind (CheckedRecording.query handlers (.evaluate point))
    (receiveReadingUsing degreePositive track current point (CheckedRecording.query handlers))).run outer).value =
      .ok (((Protocol.query (.evaluate point)).bind
        (receiveReadingUsing degreePositive track current point Protocol.query)).run inner)
  apply CheckedRecording.bind_run_agreement _ _ _ _ outer inner
    (query_recorded track current handlers outer inner same _)
  exact receiveReading_recorded degreePositive track current point _ handlers outer inner same

/-- Exact handler replay recovers the complete original execution after successful actual forwarding. -/
theorem expand_replay {OuterQuestion OuterReply Error : Type}
    (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient) (current : State p ambient)
    (point : Canonical)
    (handlers : Question current → Protocol OuterQuestion OuterReply (Except Error (Reply track current)))
    (outer : OuterQuestion → OuterReply) (inner : Question current → Reply track current)
    (same : ∀ question, ((handlers question).run outer).value = .ok (inner question)) :
    (expand degreePositive track current point handlers).replayExact
      ((expand degreePositive track current point handlers).run outer).trace =
      .ok (.ok ((resolvePoint degreePositive track current point).run inner)) :=
  ((expand degreePositive track current point handlers).replayExact_run outer).trans
    (congrArg Except.ok (expand_value degreePositive track current point handlers outer inner same))

/-- Changes outside actual internal handler requests preserve the whole checked expansion and both logs. -/
theorem expand_payload_erasure {OuterQuestion OuterReply Error Payload : Type} [DecidableEq OuterQuestion]
    (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient) (current : State p ambient)
    (point : Canonical)
    (handlers : Question current → Protocol OuterQuestion OuterReply (Except Error (Reply track current)))
    (outer : OuterQuestion → OuterReply) (payload : Payload) (outside : Payload → OuterQuestion → OuterReply) :
    let computation := expand degreePositive track current point handlers
    computation.run (Boundary.Trace.overlay (computation.run outer).trace (outside payload)) = computation.run outer :=
  Protocol.annotation_erasure (expand degreePositive track current point handlers) outer payload outside

/-- The complete source execution retains its original certified point result and actual conditional callback log. -/
theorem resolvePoint_execution (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient)
    (current : State p ambient) (point : Canonical) :
    (resolvePoint degreePositive track current point).run (answer track current) =
      ⟨.ok ⟨Point.resolvePoint degreePositive track current point, rfl⟩,
        ((resolvePoint degreePositive track current point).run (answer track current)).trace⟩ :=
  Basic.Execution.ext (resolvePoint_value degreePositive track current point) rfl

/-- Replay reconstructs the original point resolution from its cached polynomial value and winding state. -/
theorem resolvePoint_replay (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient)
    (current : State p ambient) (point : Canonical) :
    (resolvePoint degreePositive track current point).replayExact
      ((resolvePoint degreePositive track current point).run (answer track current)).trace =
      .ok (.ok ⟨Point.resolvePoint degreePositive track current point, rfl⟩) :=
  ((resolvePoint degreePositive track current point).replayExact_run _).trans
    (congrArg Except.ok (resolvePoint_value degreePositive track current point))

/-- Outside-query changes preserve the complete point resolution and its conditional evaluation/refinement trace. -/
theorem payload_erasure {Payload : Type} (degreePositive : 0 < p.natDegree) (track : WindingOneTrack p ambient)
    (current : State p ambient) (point : Canonical) (payload : Payload)
    (outside : Payload → Question current → Reply track current) :
    let computation := resolvePoint degreePositive track current point
    computation.run (Boundary.Trace.overlay (computation.run (answer track current)).trace (outside payload)) =
      computation.run (answer track current) :=
  Protocol.annotation_erasure (resolvePoint degreePositive track current point) (answer track current) payload outside

end Refinement

end Purelib.RootIsolation.CCL.Persistent.Terminal.Observation
