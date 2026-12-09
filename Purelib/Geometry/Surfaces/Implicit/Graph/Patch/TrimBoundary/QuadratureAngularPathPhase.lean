module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureAngularPath
-- Read the original option fold without changing how any chord attempt is retained.
public import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord.Curve.Word
import Purelib.Tactic.Ring

/-! # Phase readback of the actual retained implicit angular path -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Rational.Plane.Turn.Differential
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3} {patch : Patch equation box normal}
variable {firstClock : Bool} {direction : SolveDirection patch trim firstClock} {request : ReadingRequest patch trim}
variable {solve : Bounds} {start finish : Rational}
variable {atStart : (box.axis (clockAxis normal firstClock)).Contains start}
variable {atFinish : (box.axis (clockAxis normal firstClock)).Contains finish}

/-- Two directed affine rays with the phase of their retained physical-clock left tags. -/
public abbrev AngularPhase := (Pair Rational 1 × Pair Rational 1) × Bool

namespace Sample.AngularChord

variable {first : Sample direction request solve start atStart}
  {last : Sample direction request solve finish atFinish} {clock : Quadrature}

/-- Read the actual affine ray endpoints in boundary order and retain the original clock phase. -/
@[expose] public def phase (saved : AngularChord first last clock) (positiveChart : Bool := true) :
    AngularPhase :=
  let chart := (direction.clockSlice start atStart).boundaryForward
  let ascending := if positiveChart then chart else !chart
  if ascending then ((saved.endpoints.firstFrame.1, saved.endpoints.lastRay), true)
  else ((-saved.endpoints.lastRay, -saved.endpoints.firstFrame.1), false)

/-- The original stored term has exactly these cached phases after applying the selected orientation sign. -/
public theorem chord_eq_phase (saved : AngularChord first last clock) (positiveChart : Bool := true) :
    let exactPhase := saved.phase positiveChart
    Differential.directed positiveChart saved.chord = (request.period.read 1 / request.period.fullTurnDenominator) *
      phasedChordReading exactPhase.1.1 exactPhase.1.2 exactPhase.2 clock := by
  dsimp only
  rw [saved.chord_eq]
  let factor := request.period.read 1 / request.period.fullTurnDenominator
  let measured := chordReading saved.endpoints.firstFrame.1 saved.endpoints.lastRay clock
  unfold phase Differential.directed
  cases positiveChart <;> cases (direction.clockSlice start atStart).boundaryForward
  · change -(-measured * factor) = factor * phasedChordReading _ _ true clock
    rw [phasedChordReading_true]
    change -(-measured * factor) = factor * measured
    ring1
  · change -(measured * factor) =
      factor * phasedChordReading (-saved.endpoints.lastRay) (-saved.endpoints.firstFrame.1) false clock
    rw [phasedChordReading_false, neg_neg, neg_neg]
    change -(measured * factor) = factor * -measured
    ring1
  · change -measured * factor =
      factor * phasedChordReading (-saved.endpoints.lastRay) (-saved.endpoints.firstFrame.1) false clock
    rw [phasedChordReading_false, neg_neg, neg_neg]
    change -measured * factor = factor * -measured
    ring1
  · change measured * factor = factor * phasedChordReading _ _ true clock
    rw [phasedChordReading_true]
    change measured * factor = factor * measured
    ring1

end Sample.AngularChord

namespace Reading.AngularPath

variable {last : AngularNode direction request solve finish} {clock : Quadrature}

/-- Read every actual successful chord's affine phase in the original physical row order. -/
@[expose] public def phases (positiveChart : Bool := true) :
    {cells : List ClockCell} → {reading : Reading direction request solve cells} →
    {first : AngularNode direction request solve (firstClockOf finish cells)} →
    AngularPath last clock reading first → Option (List AngularPhase)
  | _, _, _, .done => some []
  | _, _, _, .next _ _ _ (.paid saved) later => (phases positiveChart later).map (saved.phase positiveChart :: ·)
  | _, _, _, .next _ _ _ (.reversed _) _ => none
  | _, _, _, .next _ _ _ (.wide _ _ _ _ _) _ => none

/-- The retained successful chord total reads exactly these signed affine phases.

The original path still owns every success and refusal. This readback
scales the unchanged affine left tags by their original period and
does not evaluate a new clock or replace any of the sampled rays.
-/
public theorem chordValues_eq_phases {cells : List ClockCell} {reading : Reading direction request solve cells}
    {first : AngularNode direction request solve (firstClockOf finish cells)}
    (path : AngularPath last clock reading first) (positiveChart : Bool := true) :
    path.chordValues.map (fun terms => Differential.directed positiveChart terms.1) =
      (path.phases positiveChart).map (fun rows => (request.period.read 1 / request.period.fullTurnDenominator) *
        phasedWordReading rows Prod.fst Prod.snd clock) := by
  let weight := request.period.read 1 / request.period.fullTurnDenominator
  let signed := Differential.directed positiveChart
  have joined (a b : Rational) : signed (a + b) = signed a + signed b := by
    unfold signed Differential.directed
    cases positiveChart
    · change -(a + b) = -a + -b
      ring1
    · rfl
  induction path with
  | done =>
    change some (signed 0) = some (weight * phasedWordReading ([] : List AngularPhase) Prod.fst Prod.snd clock)
    rw [phasedWordReading_nil]
    apply congrArg some
    unfold signed Differential.directed
    cases positiveChart
    · change -(0 : Rational) = weight * 0
      ring1
    · change (0 : Rational) = weight * 0
      ring1
  | @next cell tail inside sample rest node same after shared comparison later ih =>
    cases comparison with
    | reversed _ => rfl
    | wide _ _ _ _ _ => rfl
    | paid saved =>
      let head := saved.phase positiveChart
      let read := fun rows : List AngularPhase => phasedWordReading rows Prod.fst Prod.snd clock
      cases firstRead : later.chordValues with
      | none =>
        cases phasesRead : later.phases positiveChart with
        | none =>
          change ((later.chordValues.map (fun vals => (saved.chord + vals.1, saved.allowance + vals.2))).map
            (fun terms => signed terms.1)) =
                (((later.phases positiveChart).map (head :: ·)).map (fun rows => weight * read rows))
          rw [firstRead, phasesRead]
          rfl
        | some rows =>
          rw [firstRead, phasesRead] at ih
          exact Bool.noConfusion (congrArg Option.isSome ih)
      | some pair =>
        cases phasesRead : later.phases positiveChart with
        | none =>
          rw [firstRead, phasesRead] at ih
          exact Bool.noConfusion (congrArg Option.isSome ih)
        | some rows =>
          rw [firstRead, phasesRead] at ih
          change some (signed pair.1) = some (weight * read rows) at ih
          change ((later.chordValues.map (fun vals => (saved.chord + vals.1, saved.allowance + vals.2))).map
            (fun terms => signed terms.1)) =
                (((later.phases positiveChart).map (head :: ·)).map (fun rows => weight * read rows))
          rw [firstRead, phasesRead]
          have added : read (head :: rows) =
              phasedChordReading head.1.1 head.1.2 head.2 clock + read rows :=
            phasedWordReading_cons rows Prod.fst Prod.snd clock head
          change some (signed (saved.chord + pair.1)) = some (weight * read (head :: rows))
          apply congrArg some
          have cached : signed saved.chord = weight * phasedChordReading head.1.1 head.1.2 head.2 clock :=
            saved.chord_eq_phase positiveChart
          rw [joined, cached, Option.some.inj ih, added]
          change weight * _ + weight * _ = _
          ring1

/-- Read the same cached phases in the original vector path's chosen directed row order. -/
@[expose] public def directedPhases {cells : List ClockCell}
    {reading : Reading direction request solve cells}
    {first : AngularNode direction request solve (firstClockOf finish cells)}
    (path : AngularPath last clock reading first) (ascending : Bool) (positiveChart : Bool := true) :
    Option (List AngularPhase) :=
  (path.phases positiveChart).map (fun rows => if ascending then rows else rows.reverse)

/-- The exact original signed angular value also reads from the phases in directed row order. -/
public theorem chordValues_eq_directedPhases {cells : List ClockCell}
    {reading : Reading direction request solve cells}
    {first : AngularNode direction request solve (firstClockOf finish cells)}
    (path : AngularPath last clock reading first) (ascending : Bool) (positiveChart : Bool := true) :
    path.chordValues.map (fun terms => Differential.directed positiveChart terms.1) =
      (path.directedPhases ascending positiveChart).map
        (fun rows => (request.period.read 1 / request.period.fullTurnDenominator) *
          phasedWordReading rows Prod.fst Prod.snd clock) := by
  rw [path.chordValues_eq_phases positiveChart]
  unfold directedPhases
  cases path.phases positiveChart with
  | none => rfl
  | some phases =>
    cases ascending
    · let weight := request.period.read 1 / request.period.fullTurnDenominator
      change some (weight * phasedWordReading phases Prod.fst Prod.snd clock) =
        some (weight * phasedWordReading phases.reverse Prod.fst Prod.snd clock)
      exact congrArg (fun value => some (weight * value))
        (phasedWordReading_reverse phases Prod.fst Prod.snd clock).symm
    · rfl

end Reading.AngularPath

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary
