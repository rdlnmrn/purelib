module
public import Purelib.Computation.Query.Basic
public import Purelib.Computation.Query.Replay
import Purelib.Computation.Query.Computation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Polynomial.Clearance.Box.Boundary.Lines
import Purelib.Polynomial.Winding.Box.Basic

import Purelib.RootIsolation.SquareRoot.Clearance.QuadraticAxisElimination
import Purelib.RootIsolation.SquareRoot.Clearance.QuadraticLineClearance
public import Purelib.RootIsolation.SquareRoot.Clearance.ExactQuadraticOwnerClearance
import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Polynomial.Clearance.Box.Grid.Four.Basic
import Purelib.Polynomial.Clearance.Box.Grid.Four.Clearance
import Purelib.Polynomial.Clearance.Box.Line.Basic
import Purelib.Polynomial.Power.Gaussian
import Purelib.Riemann.RootContinuation.SquareRootDegree
import Purelib.Riemann.Topology.SquareRootContinuationChain
import Purelib.RootIsolation.State.WindingOne.Basic
import Purelib.RootIsolation.Track.Basic

open Purelib.Polynomial.Clearance.Box.Boundary

open Purelib.Geometry.Rational

open Purelib.Polynomial

open Purelib.RootIsolation

public section

/-! A finite request protocol for restoring the original moving reset. Each
winding reply carries its canonical equation; the completed value retains the
original owner and bridge, including the original refiner. -/

namespace Purelib.RootIsolation.SquareRoot.Replay.MovingRecenterReplay

open Purelib.RootIsolation.SquareRoot.Clearance.ExactQuadraticOwnerClearance
open Purelib.RootIsolation.SquareRoot.Clearance.QuadraticLineClearance.ExactQuadraticOwnerClearance

/-- A successful replay value equals the original finite interpretation. -/
abbrev Checked {Result : Type} (specification : Result) :=
  {value : Result // value = specification}

/-- The actual winding reply for one original query box. -/
abbrev WindingReply (polynomial : GaussianPolynomial) (box : Geometry.Rational.Box) :=
  Checked (Winding.Box.Basic.quadrupledBoxWinding polynomial box)

/-- A winding reply retains its original nominal query box and indexed equation. -/
abbrev WindingPacket (polynomial : GaussianPolynomial) :=
  (box : Geometry.Rational.Box) × WindingReply polynomial box

open Purelib.Computation.Query

/-- Attach each original query box to its indexed winding reply. -/
private def packetOracle {polynomial : GaussianPolynomial}
    (oracle : (box : Geometry.Rational.Box) → WindingReply polynomial box)
    (box : Geometry.Rational.Box) : WindingPacket polynomial := ⟨box, oracle box⟩

set_option genInjectivity false in
/-- An executable winding protocol with an exact finite request budget.

The delayed canonical interpretation supplies the result of `run`. Each successful
replay retains the actual supplied reply and proves its terminal value agrees
with that interpretation.
-/
structure Plan (polynomial : GaussianPolynomial) (Result : Type) (budget : Nat) where
  private mk ::
  /-- Delay the original unrecorded interpretation until requested. -/
  private evaluate : Unit → Result
  /-- Run and replay the same finite request procedure using stored winding packets. -/
  private protocol : Protocol Geometry.Rational.Box (WindingPacket polynomial)
    (Except (Replay.ReplayError Geometry.Rational.Box) (Checked (evaluate ())))
  /-- The exact recorded request count fits the advertised finite budget. -/
  private requests_le : ∀ oracle, (protocol.run oracle).trace.length ≤ budget
  /-- Successful prefix replay consumes at most the displayed budget. -/
  private replay_requests_le : ∀ input value rest, protocol.replay input = .ok (value, rest) →
    input.length ≤ rest.length + budget
  /-- Winding replies indexed by their queries produce the exact canonical value. -/
  private run_matches : ∀ oracle, (protocol.run (packetOracle oracle)).value = .ok ⟨evaluate (), rfl⟩

namespace Plan

variable {polynomial : GaussianPolynomial} {Result Target : Type} {budget : Nat}

/-- Evaluate the original unrecorded winding computation. -/
def run (plan : Plan polynomial Result budget) : Result := plan.evaluate ()

/-- Return the original result without a query at this budget. -/
def done (value : Result) : Plan polynomial Result budget where
  evaluate _ := value
  protocol := Protocol.pure (.ok ⟨value, rfl⟩)
  requests_le _ := Nat.zero_le _
  replay_requests_le _ _ _ success := by
    cases success
    exact Nat.le_add_right _ _
  run_matches _ := rfl

/-- Compare the four exact endpoints of the original nominal boxes. -/
private def decidableBoxEq (left right : Geometry.Rational.Box) : Decidable (left = right) :=
  if xLower : left.xLower = right.xLower then
    if xUpper : left.xUpper = right.xUpper then
      if yLower : left.yLower = right.yLower then
        if yUpper : left.yUpper = right.yUpper then
          isTrue (Geometry.Rational.Box.ext xLower xUpper yLower yUpper)
        else isFalse (fun same => yUpper (congrArg Geometry.Rational.Box.yUpper same))
      else isFalse (fun same => yLower (congrArg Geometry.Rational.Box.yLower same))
    else isFalse (fun same => xUpper (congrArg Geometry.Rational.Box.xUpper same))
  else isFalse (fun same => xLower (congrArg Geometry.Rational.Box.xLower same))

/-- Transforming a replay result leaves its request bound unchanged. -/
private theorem replay_map_requests_le {A B : Type}
    (program : Protocol Geometry.Rational.Box (WindingPacket polynomial) A) (transform : A → B)
    (bounded : ∀ input value rest, program.replay input = .ok (value, rest) →
      input.length ≤ rest.length + budget) :
    ∀ input value rest, (program.map transform).replay input = .ok (value, rest) →
      input.length ≤ rest.length + budget := by
  intro input value rest success
  unfold Protocol.map Protocol.bind at success
  dsimp only at success
  cases replay : program.replay input with
  | error error =>
    rw [replay] at success
    cases success
  | ok answer =>
    rcases answer with ⟨previous, remaining⟩
    rw [replay] at success
    cases success
    exact bounded _ _ _ replay

/-- Spend one request and continue with its original checked reply. -/
def query (box : Geometry.Rational.Box)
    (next : WindingReply polynomial box → Plan polynomial Result budget) :
    Plan polynomial Result (budget + 1) := by
  letI : DecidableEq Geometry.Rational.Box := decidableBoxEq
  let evaluate : Unit → Result := fun _ =>
    (next ⟨Winding.Box.Basic.quadrupledBoxWinding polynomial box, rfl⟩).run
  let resume (packet : WindingPacket polynomial) :
      Protocol Geometry.Rational.Box (WindingPacket polynomial)
        (Except (Replay.ReplayError Geometry.Rational.Box) (Checked (evaluate ()))) :=
    if same : packet.1 = box then
      let reply : WindingReply polynomial box := same ▸ packet.2
      (next reply).protocol.map fun answer => answer.map fun result =>
        ⟨result.val, result.property.trans
          (congrArg (fun delivered => (next delivered).run) (Subtype.ext reply.property))⟩
    else Protocol.pure (.error (.mismatch box packet.1 same))
  refine ⟨evaluate, (Protocol.query box).bind resume, ?_, ?_, ?_⟩
  · intro oracle
    rw [Protocol.bind_run_trace]
    change ((resume (oracle box)).run oracle).trace.length + 1 ≤ budget + 1
    apply Nat.succ_le_succ
    unfold resume
    split
    · rw [Protocol.map_run_trace]
      exact (next _).requests_le oracle
    · exact Nat.zero_le _
  · intro input value rest success
    cases input with
    | nil => exact Nat.zero_le _
    | cons entry remaining =>
      unfold Protocol.bind Protocol.query at success
      dsimp only at success
      by_cases same : entry.query = box
      · rw [dite_eq_left same] at success
        dsimp only at success
        apply Nat.succ_le_succ
        unfold resume at success
        split at success
        · exact replay_map_requests_le _ _ (next _).replay_requests_le _ _ _ success
        · cases success
          exact Nat.le_add_right _ _
      · rw [dite_eq_right same] at success
        dsimp only at success
        cases success
  · intro oracle
    rw [Protocol.bind_run_value]
    change ((resume ⟨box, oracle box⟩).run (packetOracle oracle)).value = _
    unfold resume
    rw [dite_eq_left rfl, Protocol.map_run_value, (next (oracle box)).run_matches]
    have same : oracle box = ⟨Winding.Box.Basic.quadrupledBoxWinding polynomial box, rfl⟩ :=
      Subtype.ext (oracle box).property
    exact congrArg Except.ok (Subtype.ext (congrArg (fun reply => (next reply).run) same))

/-- Apply the given transformation while retaining the same winding calls. -/
def map (plan : Plan polynomial Result budget) (transform : Result → Target) :
    Plan polynomial Target budget where
  evaluate _ := transform plan.run
  protocol := plan.protocol.map fun answer =>
    answer.map fun value => ⟨transform value.val, congrArg transform value.property⟩
  requests_le oracle := by
    rw [Protocol.map_run_trace]
    exact plan.requests_le oracle
  replay_requests_le := replay_map_requests_le _ _ plan.replay_requests_le
  run_matches oracle := by
    rw [Protocol.map_run_value, plan.run_matches oracle]
    rfl

/-- Expose the exact successful replay certificate at the original result type. -/
def checked (plan : Plan polynomial Result budget) :
    Plan polynomial (Checked plan.run) budget where
  evaluate _ := ⟨plan.run, rfl⟩
  protocol := plan.protocol.map fun answer =>
    answer.map fun value => ⟨value, Subtype.ext value.property⟩
  requests_le oracle := by
    rw [Protocol.map_run_trace]
    exact plan.requests_le oracle
  replay_requests_le := replay_map_requests_le _ _ plan.replay_requests_le
  run_matches oracle := by
    rw [Protocol.map_run_value, plan.run_matches oracle]
    rfl

/-- A saved trace retains matching original query and reply-box identities. -/
abbrev SavedTrace (polynomial : GaussianPolynomial) :=
  {trace : Basic.Trace Geometry.Rational.Box (WindingPacket polynomial) //
    ∀ exchange ∈ trace, exchange.reply.1 = exchange.query}

/-- Record the ordered trace of the actual supplied checked winding replies. -/
def record (plan : Plan polynomial Result budget)
    (oracle : (box : Geometry.Rational.Box) → WindingReply polynomial box) : SavedTrace polynomial :=
  ⟨(plan.protocol.run (packetOracle oracle)).trace, fun entry member =>
    (congrArg Sigma.fst (plan.protocol.answers_run (packetOracle oracle) entry member)).symm⟩

/-- A recorded trace fits the original plan's finite request budget. -/
theorem record_requests_le (plan : Plan polynomial Result budget)
    (oracle : (box : Geometry.Rational.Box) → WindingReply polynomial box) :
    (plan.record oracle).val.length ≤ budget :=
  plan.requests_le (packetOracle oracle)

/-- Consume the entire checked winding trace, preserving concrete replay discrepancies. -/
def replayExact (plan : Plan polynomial Result budget) (trace : SavedTrace polynomial) :
    Except (Replay.ReplayError Geometry.Rational.Box) Result :=
  match plan.protocol.replayExact trace.val with
  | .error error => .error error
  | .ok answer => answer.map Subtype.val

/-- Exact replay of a recorded run recovers the same value as the original unrecorded computation. -/
theorem replayExact_record (plan : Plan polynomial Result budget)
    (oracle : (box : Geometry.Rational.Box) → WindingReply polynomial box) :
    plan.replayExact (plan.record oracle) = .ok plan.run := by
  unfold replayExact record
  rw [Protocol.replayExact_run, plan.run_matches oracle]
  rfl

/-- Every successful exact replay agrees with the original unrecorded computation. -/
theorem replayExact_success (plan : Plan polynomial Result budget) (trace : SavedTrace polynomial)
    (result : Result) (success : plan.replayExact trace = .ok result) : result = plan.run := by
  unfold replayExact at success
  split at success
  · cases success
  · rename_i answer _
    cases answer with
    | error => cases success
    | ok checked =>
      change Except.ok checked.val = .ok result at success
      cases success
      exact checked.property

/-- A successful exact replay consumes no more than the plan's original request budget. -/
theorem replayExact_requests_le (plan : Plan polynomial Result budget) (trace : SavedTrace polynomial)
    (result : Result) (success : plan.replayExact trace = .ok result) : trace.val.length ≤ budget := by
  unfold replayExact Protocol.replayExact at success
  cases replay : plan.protocol.replay trace.val with
  | error error =>
    rw [replay] at success
    cases success
  | ok answer =>
    rcases answer with ⟨answer, rest⟩
    cases rest with
    | nil => simpa only [List.length_nil, Nat.zero_add] using plan.replay_requests_le _ _ [] replay
    | cons entry rest =>
      rw [replay] at success
      cases success

end Plan

@[expose] public section

/-- Construct the direct quadratic owner through at most one retained winding query.

The original four-side resultant checks precede the query; its actual checked reply determines whether the same box
yields a certified owner. -/
def direct {budget : Nat} (parameter :
  Gaussian) (parameterNonzero : parameter ≠ 0)
    (box : Clearance.QuadraticLineClearance.ExactQuadraticOwnerClearance.Box) (proper : box.Proper) :
    Plan (rootPolynomial
      parameter)
      (Checked
        (directOwnerOnBox? parameter parameterNonzero box proper))
        (budget + 1) := by
  if leftNonzero : Clearance.QuadraticAxisElimination.verticalDeterminant parameter box.xLower ≠ 0 then
    if rightNonzero : Clearance.QuadraticAxisElimination.verticalDeterminant parameter box.xUpper ≠ 0 then
      if bottomNonzero : Clearance.QuadraticAxisElimination.horizontalDeterminant parameter box.yLower ≠ 0
        then
        if topNonzero : Clearance.QuadraticAxisElimination.horizontalDeterminant parameter box.yUpper ≠ 0
          then
          exact .query box fun winding => by
            if windingFour : winding.val = 4 then
              have canonicalFour : Winding.Box.Basic.quadrupledBoxWinding
                (rootPolynomial parameter) box = 4 :=
                winding.property.symm.trans windingFour
              let restored : DirectBoxOwner parameter box :=
                { owner :=
                    directOwnerOfBox parameter parameterNonzero box proper
                      leftNonzero rightNonzero bottomNonzero topNonzero canonicalFour
                  ownerLaws :=
                    { deferred := rfl
                      initialBox :=
                        directOwnerOfBox_initial_box parameter
                          parameterNonzero box proper
                          leftNonzero rightNonzero bottomNonzero topNonzero canonicalFour
                      ambientBox :=
                        directOwnerOfBox_ambient parameter parameterNonzero
                          box proper
                          leftNonzero rightNonzero bottomNonzero topNonzero canonicalFour
                      dominance :=
                        directOwnerOfBox_ambientClearanceDominance
                          parameter parameterNonzero box proper
                          leftNonzero rightNonzero bottomNonzero topNonzero canonicalFour }
                  clearanceLaws :=
                    { leftNonzero := leftNonzero
                      rightNonzero := rightNonzero
                      bottomNonzero := bottomNonzero
                      topNonzero := topNonzero
                      initialClearanceBound :=
                        directOwnerOfBox_initial_clearance_bound parameter
                          parameterNonzero box proper
                          leftNonzero rightNonzero bottomNonzero topNonzero canonicalFour
                      ambientLeftClearanceBound := rfl } }
              exact .done ⟨some restored, by
                unfold directOwnerOnBox?
                rw [dite_eq_left leftNonzero, dite_eq_left rightNonzero, dite_eq_left bottomNonzero,
                    dite_eq_left topNonzero, dite_eq_left
                  canonicalFour]⟩
            else
              have canonicalMiss : ¬ Winding.Box.Basic.quadrupledBoxWinding
                (rootPolynomial parameter) box = 4 := by
                rw [← winding.property]
                exact windingFour
              exact .done ⟨none, by
                unfold directOwnerOnBox?
                rw [dite_eq_left leftNonzero, dite_eq_left rightNonzero, dite_eq_left bottomNonzero,
                    dite_eq_left topNonzero, dite_eq_right
                  canonicalMiss]⟩
        else
          exact .done ⟨none, by
            unfold directOwnerOnBox?
            rw [dite_eq_left leftNonzero, dite_eq_left rightNonzero, dite_eq_left bottomNonzero,
                dite_eq_right topNonzero]⟩
      else
        exact .done ⟨none, by
          unfold directOwnerOnBox?
          rw [dite_eq_left leftNonzero, dite_eq_left rightNonzero, dite_eq_right bottomNonzero]⟩
    else
      exact .done ⟨none, by
        unfold directOwnerOnBox?
        rw [dite_eq_left leftNonzero, dite_eq_right rightNonzero]⟩
  else
    exact .done ⟨none, by
      unfold directOwnerOnBox?
      rw [dite_eq_right leftNonzero]⟩

/-- Restore the chosen replacement without rerunning its winding calculation.
Failure of this candidate ends the original reset; it does not try another child. -/
def candidate {budget : Nat} {parameter :
  Gaussian} (source :
  Owner parameter)
    (child : Clearance.QuadraticLineClearance.ExactQuadraticOwnerClearance.Box) (childRefines : child.Refines
      source.track.initial.box)
    (bridgeOwner : Owner parameter) (bridgeBox :
      bridgeOwner.track.initial.box = child) :
    Plan (rootPolynomial
      parameter)
      (Checked
        (movingCandidate? source child childRefines bridgeOwner
        bridgeBox)) (budget + 1) := open Purelib.Data.Rat in by
  let sourceBox := source.track.initial.box
  let radius := sourceBox.widthX / 2
  have radiusPositive : 0 < radius :=
    Fraction.Order.Field.div_pos_direct
      (Fraction.Order.Arithmetic.sub_pos_direct source.track.initial.proper.1) (by decide)
  let replacement := Box.Square.Centered.Affine.centeredSquare
    (gentleCenter sourceBox child) radius radiusPositive.le
  if childStrict : child.StrictInterior replacement then
    exact (direct parameter source.parameterNonzero replacement
      (Box.Square.Centered.centeredSquare_proper
        (gentleCenter sourceBox child) radiusPositive)).map fun
          restored => by
      rcases restored with ⟨restored, equal⟩
      cases restored with
      | none =>
          refine ⟨none, ?_⟩
          unfold movingCandidate?
          unfold movingCandidateData?
          rw [dite_eq_left childStrict, ← equal]
      | some moved =>
          let reset : MovingRecenter parameter source :=
            { owner := (DirectBoxOwner.owner moved)
              ownerBox := replacement
              bridgeOwner := bridgeOwner
              ownerLaws :=
                { deferred := (DirectBoxOwner.deferred moved)
                  ownerInitialBox := (DirectBoxOwner.initialBox moved)
                  ownerAmbientBox := (DirectBoxOwner.ambientBox moved)
                  ownerDominance := (DirectBoxOwner.dominance moved)
                  bridgeRefinesSource := by
                    rw [bridgeBox]
                    exact childRefines
                  bridgeStrictOwner := by
                    rw [bridgeBox, (DirectBoxOwner.initialBox moved)]
                    exact childStrict }
              clearanceLaws :=
                { ownerLeftNonzero := (DirectBoxOwner.leftNonzero moved)
                  ownerRightNonzero := (DirectBoxOwner.rightNonzero moved)
                  ownerBottomNonzero := (DirectBoxOwner.bottomNonzero moved)
                  ownerTopNonzero := (DirectBoxOwner.topNonzero moved)
                  ownerDirectClearanceBound := (DirectBoxOwner.initialClearanceBound moved)
                  ownerAmbientLeftClearanceBound := (DirectBoxOwner.ambientLeftClearanceBound moved) } }
          refine ⟨some reset, ?_⟩
          unfold movingCandidate?
          unfold movingCandidateData?
          rw [dite_eq_left childStrict, ← equal]
  else
    refine .done ⟨none, ?_⟩
    unfold movingCandidate?
    unfold movingCandidateData?
    rw [dite_eq_right childStrict]

/-- The original reset needs at most four child queries and one replacement
query. Its bridge owner is constructed from the original source state. -/
def moving {parameter : Gaussian} (source :
  Owner parameter) :
    Plan (rootPolynomial
      parameter) (Checked
      (movingRecenter? source)) 5 := by
  let box := source.track.initial.box
  let proper := source.track.initial.proper
  let xCut := midpoint box.xLower box.xUpper
  let yCut := midpoint box.yLower box.yUpper
  if xNonzero : Clearance.QuadraticAxisElimination.verticalDeterminant parameter xCut ≠ 0 then
    if yNonzero : Clearance.QuadraticAxisElimination.horizontalDeterminant parameter yCut ≠ 0 then
      let grid := midpointGrid parameter box proper xNonzero yNonzero
      exact .query grid.lowerLeft fun reply0 => by
        if lowerLeft : reply0.val = 4 then
          have lowerLeftWinding : Winding.Box.Basic.quadrupledBoxWinding
            (rootPolynomial parameter) grid.lowerLeft = 4 :=
            reply0.property.symm.trans lowerLeft
          let childClearances :=
            grid.childClearances source.track.initial.clearance
          let bridgeState := childState source grid.lowerLeft
            grid.lowerLeft_refines
            ⟨(midpoint_strict proper.1).1,
              (midpoint_strict proper.2).1⟩
            childClearances.1 lowerLeftWinding
            (Lines.leftOfBoundary source.track.initial.clearance)
            grid.verticalClearance
            (Lines.bottomOfBoundary source.track.initial.clearance)
            grid.horizontalClearance
          let bridgeOwner := ownerOfState source.parameterNonzero
            bridgeState
          exact (candidate source grid.lowerLeft grid.lowerLeft_refines
            bridgeOwner rfl).map fun restored =>
            ⟨restored.val, by
              unfold movingRecenter?
              dsimp only
              rw [dite_eq_left xNonzero, dite_eq_left yNonzero, dite_eq_left lowerLeftWinding]
              exact restored.property⟩
        else
          have lowerLeftMiss : ¬ Winding.Box.Basic.quadrupledBoxWinding
            (rootPolynomial parameter) grid.lowerLeft = 4 := by
            rw [← reply0.property]
            exact lowerLeft
          exact .query grid.upperLeft fun reply1 => by
            if upperLeft : reply1.val = 4 then
              have upperLeftWinding : Winding.Box.Basic.quadrupledBoxWinding
                (rootPolynomial parameter) grid.upperLeft = 4 :=
                reply1.property.symm.trans upperLeft
              let childClearances :=
                grid.childClearances source.track.initial.clearance
              let bridgeState := childState source grid.upperLeft
                grid.upperLeft_refines
                ⟨(midpoint_strict proper.1).1,
                  (midpoint_strict proper.2).2⟩
                childClearances.2.1 upperLeftWinding
                (Lines.leftOfBoundary source.track.initial.clearance)
                grid.verticalClearance grid.horizontalClearance
                (Lines.topOfBoundary source.track.initial.clearance)
              let bridgeOwner := ownerOfState source.parameterNonzero
                bridgeState
              exact (candidate source grid.upperLeft grid.upperLeft_refines
                bridgeOwner rfl).map fun restored =>
                ⟨restored.val, by
                  unfold movingRecenter?
                  dsimp only
                  rw [dite_eq_left xNonzero, dite_eq_left yNonzero, dite_eq_right lowerLeftMiss,
                      dite_eq_left upperLeftWinding]
                  exact restored.property⟩
            else
              have upperLeftMiss : ¬ Winding.Box.Basic.quadrupledBoxWinding
                (rootPolynomial parameter) grid.upperLeft = 4 := by
                rw [← reply1.property]
                exact upperLeft
              exact .query grid.lowerRight fun reply2 => by
                if lowerRight : reply2.val = 4 then
                  have lowerRightWinding : Winding.Box.Basic.quadrupledBoxWinding
                    (rootPolynomial parameter) grid.lowerRight = 4 :=
                    reply2.property.symm.trans lowerRight
                  let childClearances :=
                    grid.childClearances source.track.initial.clearance
                  let bridgeState := childState source grid.lowerRight
                    grid.lowerRight_refines
                    ⟨(midpoint_strict proper.1).2,
                      (midpoint_strict proper.2).1⟩
                    childClearances.2.2.1 lowerRightWinding grid.verticalClearance
                    (Lines.rightOfBoundary source.track.initial.clearance)
                    (Lines.bottomOfBoundary source.track.initial.clearance)
                    grid.horizontalClearance
                  let bridgeOwner := ownerOfState
                    source.parameterNonzero bridgeState
                  exact (candidate source grid.lowerRight grid.lowerRight_refines
                    bridgeOwner rfl).map fun restored =>
                    ⟨restored.val, by
                      unfold movingRecenter?
                      dsimp only
                      rw [dite_eq_left xNonzero, dite_eq_left yNonzero, dite_eq_right lowerLeftMiss,
                          dite_eq_right upperLeftMiss, dite_eq_left
                        lowerRightWinding]
                      exact restored.property⟩
                else
                  have lowerRightMiss : ¬ Winding.Box.Basic.quadrupledBoxWinding
                    (rootPolynomial parameter) grid.lowerRight = 4 :=
                    by
                    rw [← reply2.property]
                    exact lowerRight
                  exact .query grid.upperRight fun reply3 => by
                    if upperRight : reply3.val = 4 then
                      have upperRightWinding : Winding.Box.Basic.quadrupledBoxWinding
                        (rootPolynomial parameter) grid.upperRight = 4
                        :=
                        reply3.property.symm.trans upperRight
                      let childClearances :=
                        grid.childClearances source.track.initial.clearance
                      let bridgeState := childState source
                        grid.upperRight
                        grid.upperRight_refines
                        ⟨(midpoint_strict proper.1).2,
                          (midpoint_strict proper.2).2⟩
                        childClearances.2.2.2 upperRightWinding grid.verticalClearance
                        (Lines.rightOfBoundary source.track.initial.clearance)
                        grid.horizontalClearance
                        (Lines.topOfBoundary source.track.initial.clearance)
                      let bridgeOwner := ownerOfState
                        source.parameterNonzero bridgeState
                      exact (candidate source grid.upperRight
                        grid.upperRight_refines bridgeOwner rfl).map fun restored =>
                        ⟨restored.val, by
                          unfold movingRecenter?
                          dsimp only
                          rw [dite_eq_left xNonzero, dite_eq_left yNonzero,
                              dite_eq_right lowerLeftMiss, dite_eq_right upperLeftMiss, dite_eq_right
                            lowerRightMiss, dite_eq_left upperRightWinding]
                          exact restored.property⟩
                    else
                      have upperRightMiss : ¬ Winding.Box.Basic.quadrupledBoxWinding
                        (rootPolynomial parameter) grid.upperRight = 4
                        := by
                        rw [← reply3.property]
                        exact upperRight
                      exact .done ⟨none, by
                        unfold movingRecenter?
                        dsimp only
                        rw [dite_eq_left xNonzero, dite_eq_left yNonzero, dite_eq_right lowerLeftMiss,
                            dite_eq_right upperLeftMiss, dite_eq_right
                          lowerRightMiss, dite_eq_right upperRightMiss]⟩
    else
      exact .done ⟨none, by unfold movingRecenter?; dsimp only; rw
        [dite_eq_left xNonzero, dite_eq_right yNonzero]⟩
  else
    exact .done ⟨none, by unfold movingRecenter?; dsimp only; rw
      [dite_eq_right xNonzero]⟩

end

end Purelib.RootIsolation.SquareRoot.Replay.MovingRecenterReplay
