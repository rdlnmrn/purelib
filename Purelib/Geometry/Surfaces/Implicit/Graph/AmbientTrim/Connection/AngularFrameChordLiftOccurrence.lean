module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordJoin
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordLiftPeriod
-- Compare the literal original tagged list and indexed sums without constructing another observation bank.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordCycle
-- Read the exact retained numeric observations and the identical chronological chord export.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordSchedule
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordLiftRows
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChord
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.List.Fold
-- The structural row list retains the same original directed adjacency.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordLiftWord
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordLift
import Purelib.Data.Vector.Dependent
import Purelib.Tactic.Ring

/-! # Exact occurrence readback between retained angular and signed chord banks -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.List
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Plane.Turn.Differential (chordReading)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The first genuine tag of the remaining passage, if there is one. -/
private def firstTag (finish : Canonical) : List Canonical → Canonical
  | [] => finish
  | head :: _ => head

/-- Read each genuine indexed departure once and use the supplied final tag. -/
private def steps (read : Canonical → Canonical → Rational) (finish : Canonical) : List Canonical → Rational
  | [] => 0
  | first :: tail => read first (firstTag finish tail) + steps read finish tail

/-- The original next indexed tag, or the exact supplied terminal tag. -/
private def nextTag {count : Nat} (tags : Fin count → Canonical) (finish : Canonical) (index : Fin count) : Canonical :=
  if next : index.val + 1 < count then tags ⟨index.val + 1, next⟩ else finish

/-- The first index of the remaining list has the exact same fallback. -/
private theorem first_ofFn {count : Nat} (tags : Fin count → Canonical) (finish : Canonical) :
    firstTag finish (List.ofFn tags) = if valid : 0 < count then tags ⟨0, valid⟩ else finish := by
  cases count with
  | zero => rfl
  | succ count => rw [OfFn.Basic.ofFn_succ]; rfl

/-- Shifting every actual index preserves the next tag and final fallback. -/
private theorem next_succ {count : Nat} (tags : Fin (count + 1) → Canonical) (finish : Canonical)
    (index : Fin count) : nextTag tags finish index.succ = nextTag (fun slot => tags slot.succ) finish index := by
  unfold nextTag
  by_cases next : index.val + 1 < count
  · have following : index.succ.val + 1 < count + 1 := Nat.succ_lt_succ next
    rw [dite_eq_left following, dite_eq_left next]
    rfl
  · have following : ¬ index.succ.val + 1 < count + 1 := fun larger => next (Nat.lt_of_succ_lt_succ larger)
    rw [dite_eq_right following, dite_eq_right next]

/-- Materializing the actual indexed tags yields the same exact weighted departure fold. -/
private theorem steps_ofFn (read : Canonical → Canonical → Rational) (finish : Canonical) :
    ∀ {count : Nat} (tags : Fin count → Canonical), steps read finish (List.ofFn tags) =
      sumFin (fun index => read (tags index) (nextTag tags finish index))
  | 0, tags => rfl
  | count + 1, tags => by
    rw [OfFn.Basic.ofFn_succ, sumFin_succ]
    change read (tags 0) (firstTag finish (List.ofFn (fun index : Fin count => tags index.succ))) +
      steps read finish (List.ofFn (fun index : Fin count => tags index.succ)) = _
    have initial : firstTag finish (List.ofFn (fun index : Fin count => tags index.succ)) = nextTag tags finish 0 := by
      rw [first_ofFn]
      cases count with
      | zero => rfl
      | succ n => rfl
    have rest := steps_ofFn read finish (fun index : Fin count => tags index.succ)
    have shifted := sumFin_congr (K := Rational) (fun index : Fin count =>
      congrArg (read (tags index.succ)) (next_succ tags finish index).symm)
    exact congrArg₂ (· + ·) (congrArg (read (tags 0)) initial) (rest.trans shifted)

/-- Consecutive lists of true tags meet at the first remaining tag. -/
private theorem steps_append (read : Canonical → Canonical → Rational) (finish : Canonical)
    (first last : List Canonical) : steps read finish (first ++ last) =
      steps read (firstTag finish last) first + steps read finish last := by
  induction first with
  | nil =>
    change steps read finish last = 0 + steps read finish last
    ring1
  | cons next remaining retained =>
    have head : firstTag finish (remaining ++ last) = firstTag (firstTag finish last) remaining := by
      cases remaining <;> rfl
    change read next (firstTag finish (remaining ++ last)) + steps read finish (remaining ++ last) = _
    rw [head, retained]
    change read next (firstTag (firstTag finish last) remaining) +
      (steps read (firstTag finish last) remaining + steps read finish last) =
      (read next (firstTag (firstTag finish last) remaining) +
        steps read (firstTag finish last) remaining) + steps read finish last
    ring1

/-- The normalized tagged affine kernel on the exact two original framed endpoint rays. -/
@[expose] public def normalizedChordAt (level height : Sparse Rational 2) (grid chordClock : Quadrature)
    (first last : Canonical) : Rational :=
  (grid.read 1 / grid.fullTurnDenominator) * chordReading (contactFrameJet level height grid first).1
    (contactFrameJet level height grid last).1 chordClock

namespace FrameDyadic

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {span : Bounds} {depth rootDepth : Nat}
variable {samples : ContactDyadicSamples piece span depth rootDepth}
variable {endpoint : Σ resolution : Nat, ContactFiberSample piece span.upper resolution}
variable {height : Sparse Rational 2} {grid chordClock : Quadrature}

/-- The exact original dyadic bank has the same chronological chord readings as its actual tag list. -/
private theorem chord_steps (actual : Attempts samples endpoint height grid chordClock) (ready : Ready actual) :
    chord actual ready = steps (normalizedChordAt level height grid chordClock) endpoint.2.midpointTag
      (List.ofFn fun index : Fin (2 ^ depth) => (samples index).midpointTag) := by
  let read := normalizedChordAt level height grid chordClock
  let tags := fun index : Fin (2 ^ depth) => (samples index).midpointTag
  rw [steps_ofFn]
  unfold chord
  apply sumFin_congr
  intro index
  let observed := ((actual.get index).ready?.get (ready index))
  have original := observed.chord_eq
  change observed.chord = read (cellAt samples endpoint index).first.midpointTag
    (cellAt samples endpoint index).last.midpointTag at original
  exact original.trans (congrArg₂ read (cellAt_firstTag samples endpoint index)
    (cellAt_lastTag samples endpoint index))

end FrameDyadic

namespace ContactChordWord

variable {level height : Sparse Rational 2} {grid : Quadrature} {last : Canonical}

/-- Summing a function of original endpoint pairs follows the actual structural row word. -/
private theorem rows_sum {first : Canonical} {inside : List Canonical}
    (actual : ContactChordWord level height grid last first inside) (read : Canonical → Canonical → Rational) :
    ((rows actual).map (fun row => read row.1.1 row.1.2)).sum =
      read first (firstTag last inside) + steps read last inside := by
  induction inside generalizing first with
  | nil => rfl
  | cons middle tail retained =>
    change read first middle + ((rows actual.2).map (fun row => read row.1.1 row.1.2)).sum = _
    rw [retained actual.2]
    rfl

end ContactChordWord

namespace ContactArcSchedule

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {clock : piece.Clock}
variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable (saved : ContactArcSchedule piece clock clockDepth rootDepth terminalDepth terminalRoot)
variable {height : Sparse Rational 2} {grid chordClock : Quadrature}

/-- The two actual port corrections connect the central and terminal chord schedule to its closed directed word. -/
@[expose] public def portChordReading : Rational :=
  let read := normalizedChordAt level height grid chordClock
  let first : Fin (2 ^ clockDepth) := ⟨0, Nat.pow_pos (by decide +kernel)⟩
  read (piece.port false).tag (saved.central first).midpointTag +
    read saved.terminal.finish.midpointTag (piece.port true).tag

/-- The complete affine word adds exactly the original two port corrections to the paid indexed schedule. -/
private theorem rows_chord (word : ContactChordWord level height grid (piece.port true).tag
    (piece.port false).tag saved.chordInteriorTags) (actual : saved.ChordAttempts height grid chordClock)
    (ready : ChordReady actual) :
    ((word.rows).map (fun row => normalizedChordAt level height grid chordClock row.1.1 row.1.2)).sum =
      chordReading actual ready +
        saved.portChordReading (height := height) (grid := grid) (chordClock := chordClock) := by
  let read := normalizedChordAt level height grid chordClock
  let first := (piece.port false).tag
  let last := (piece.port true).tag
  let final := saved.terminal.finish.midpointTag
  let central := List.ofFn (fun index : Fin (2 ^ clockDepth) => (saved.central index).midpointTag)
  let terminal := List.ofFn (fun index : Fin (2 ^ terminalDepth) => (saved.terminal.samples index).midpointTag)
  let initial : Fin (2 ^ clockDepth) := ⟨0, Nat.pow_pos (by decide +kernel)⟩
  let join : Fin (2 ^ terminalDepth) := ⟨0, Nat.pow_pos (by decide +kernel)⟩
  have earlyFirst : firstTag last ((central ++ terminal) ++ [final]) = (saved.central initial).midpointTag := by
    have positioned := first_ofFn (fun index : Fin (2 ^ clockDepth) => (saved.central index).midpointTag) last
    rw [dite_eq_left initial.isLt] at positioned
    cases original : central with
    | nil =>
      have count : central.length = 2 ^ clockDepth := OfFn.Basic.length_ofFn
      rw [original] at count
      have emptyCount : 0 = 2 ^ clockDepth := count
      have actualPositive : 0 < 2 ^ clockDepth := initial.isLt
      rw [← emptyCount] at actualPositive
      exact False.elim (Nat.not_lt_zero 0 actualPositive)
    | cons first rest =>
      change first = (saved.central initial).midpointTag
      change firstTag last central = _ at positioned
      exact (congrArg (firstTag last) original).symm.trans positioned
  have lateFirst : firstTag final terminal = (saved.terminal.samples join).midpointTag := by
    unfold terminal
    rw [first_ofFn, dite_eq_left join.isLt]
  have centralEq := FrameDyadic.chord_steps actual.1 ready.1
  rw [centralChordEnd_tag] at centralEq
  have terminalEq := FrameDyadic.chord_steps actual.2 ready.2
  rw [terminalChordEnd_tag] at terminalEq
  rw [ContactChordWord.rows_sum]
  change read first (firstTag last ((central ++ terminal) ++ [final])) +
    steps read last ((central ++ terminal) ++ [final]) = _
  rw [earlyFirst, steps_append, steps_append, show firstTag last [final] = final from rfl, lateFirst]
  change read first (saved.central initial).midpointTag +
      ((steps read (saved.terminal.samples join).midpointTag central + steps read final terminal) +
        (read final last + 0)) = _
  rw [← centralEq, ← terminalEq]
  unfold chordReading portChordReading
  ring1

end ContactArcSchedule

namespace ContactLoop

open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Algebra.FiniteSum.Fin (sumFin_add)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {seed : Fin bank.rows.length} {table : List bank.Endpoints}
variable {seen : bank.Discovery seed table} {cycle : Cycle seen} {clocks : Clocks cycle}
variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable (schedules : ClockSchedules cycle clocks clockDepth rootDepth terminalDepth terminalRoot)
variable (grid chordClock : Quadrature)

/-- The two genuine port corrections on each original directed contact arc. -/
@[expose] public def schedulePortChordReading : Rational :=
  sumFin (fun index => (schedules index).portChordReading (height := height) (grid := grid) (chordClock := chordClock))

/-- A common scalar factor can be paid on the same original retained list folds. -/
private theorem scale_map_sum {Item : Type} (read : Item → Rational) (factor : Rational) (items : List Item) :
    factor * (items.map read).sum = (items.map fun item => factor * read item).sum := by
  induction items with
  | nil => change factor * 0 = 0; ring1
  | cons item tail retained =>
    change factor * (read item + (tail.map read).sum) =
      factor * read item + (tail.map (fun item => factor * read item)).sum
    rw [← retained]
    ring1

/-- The original ordered occurrence expansion computes the sum of its literal part sums. -/
private theorem sumOfFibers {Item Row : Type} (fiber : Item → List Row) (read : Row → Rational) (items : List Item) :
    ((items.flatMap fiber).map read).sum = (items.map fun item => ((fiber item).map read).sum).sum := by
  induction items with
  | nil => rfl
  | cons item tail retained =>
    rw [Flatten.flatMap_cons, Map.map_append, Fold.sum_append (fun _ : Rational => by ring1)
      (fun _ _ _ : Rational => by ring1), retained]
    rfl

/-- The exact finite tag fold agrees with standard summation over the same original index enumeration. -/
private theorem sumIndex : ∀ {count : Nat} (read : Fin count → Rational),
    (List.ofFn read).sum = sumFin read
  | 0, _ => rfl
  | count + 1, read => by
    rw [OfFn.Basic.ofFn_succ, sumFin_succ]
    exact congrArg (read 0 + ·) (sumIndex (fun index : Fin count => read index.succ))

variable {schedules grid chordClock}

/-- The complete signed period and original angular-to-chord banks differ exactly by their original port chords.

Every original central and terminal interval has the same two actual
endpoint tags and uses the same calibrated frame and chord quadrature.
The two additional terms per arc are the actual entry port to the first
sample and the actual terminal finish to the original exit port.
-/
public theorem framedRowsReading_eq_chords_add_ports
    (words : FramedWords schedules grid) (actual : FrameChordAttempts schedules grid chordClock)
    (ready : FrameChordReady actual) :
    framedRowsReading words chordClock = framedChordReading actual ready + schedulePortChordReading schedules grid
      chordClock := by
  let level := ambientTrimPolynomial height normal ambient
  let raw := fun row : ContactChordRow level height grid =>
    chordReading (contactFrameJet level height grid row.1.1).1 (contactFrameJet level height grid row.1.2).1 chordClock
  let normalized := fun row : ContactChordRow level height grid => normalizedChordAt level height grid chordClock
    row.1.1 row.1.2
  let indices := List.ofFn (fun index : Fin cycle.word.length => index)
  let parts := fun index : Fin cycle.word.length => ContactChordWord.rows (words.get index)
  unfold framedRowsReading ContactChordRow.normalizedReading ContactChordRow.taggedReading
  change (grid.read 1 / grid.fullTurnDenominator) * ((indices.flatMap parts).map raw).sum = _
  rw [scale_map_sum]
  change ((indices.flatMap parts).map normalized).sum = _
  rw [sumOfFibers, OfFn.Basic.map_ofFn, sumIndex]
  have readings := sumFin_congr (K := Rational) (fun index : Fin cycle.word.length =>
    ContactArcSchedule.rows_chord (schedules index) (words.get index) (actual.get index) (ready index))
  exact readings.trans (sumFin_add _ _)

end ContactLoop

end Purelib.Geometry.Surfaces.Implicit.Graph
