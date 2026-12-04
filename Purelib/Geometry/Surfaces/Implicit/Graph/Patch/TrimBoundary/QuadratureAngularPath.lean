module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureAngular
public import Purelib.Integration.Partition.Interval.Chain
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Exact consecutive angular chords on one original implicit trim quadrature -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Reading

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Sample (AngularChordOutcome)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3} {patch : Patch equation box normal}
variable {firstClock : Bool} {direction : SolveDirection patch trim firstClock} {request : ReadingRequest patch trim}
variable {solve : Bounds} {start finish : Rational}

/-- The first actual clock of a retained suffix, or the supplied last clock if the suffix is empty. -/
@[expose] public def firstClockOf (finish : Rational) : List ClockCell → Rational
  | [] => finish
  | cell :: _ => cell.start

/-- The suffix's first clock agrees with the first endpoint of its original interval chain. -/
private theorem firstClockOf_eq {cells : List ClockCell} (chain : ClockCell.Chain start finish cells) :
    firstClockOf finish cells = start := by
  cases chain <;> rfl

set_option genInjectivity false in
/-- One original joint sample with a retained frame shared by both adjacent chords. -/
public structure AngularNode (direction : SolveDirection patch trim firstClock) (request : ReadingRequest patch trim)
    (solve : Bounds) (time : Rational) where
  /-- The exact clock belongs to the retained original chart. -/
  inside : (box.axis (clockAxis normal firstClock)).Contains time
  /-- The original jointly refined crossing at this clock. -/
  sample : Sample direction request solve time inside
  /-- The actual calibrated frame and its derivative at the retained sample. -/
  frame : Pair Rational 1 × Pair Rational 1
  /-- Both chord comparisons use that exact frame. -/
  frame_eq : frame = sample.angularFrame

/-- Read the calibrated frame of the actual joint crossing once. -/
public def AngularNode.ofSample {inside : (box.axis (clockAxis normal firstClock)).Contains start}
    (sample : Sample direction request solve start inside) : AngularNode direction request solve start :=
  ⟨inside, sample, sample.angularFrame, rfl⟩

/-- Reading the cached angular node recovers the exact original joint sample. -/
public theorem AngularNode.ofSample_sample {inside : (box.axis (clockAxis normal firstClock)).Contains start}
    (sample : Sample direction request solve start inside) : (AngularNode.ofSample sample).sample = sample := (rfl)

set_option genInjectivity false in
/-- The exact angular chord attempts on the original ordered clock intervals.

A shared node occurs once in the certificate and is both the previous
chord's endpoint and the next chord's starting frame. The current row
is indexed by its retained original angular quadrature sample.
-/
public inductive AngularPath (last : AngularNode direction request solve finish) (chordGrid : Quadrature) :
    {cells : List ClockCell} → Reading direction request solve cells →
      AngularNode direction request solve (firstClockOf finish cells) → Type where
  /-- The last supplied original clock is the singleton empty suffix. -/
  | done : AngularPath last chordGrid .done last
  /-- The next original row retains its actual chord attempt and its exact subsequent path. -/
  | next {cell : ClockCell} {tail : List ClockCell}
      {inside : (box.axis (clockAxis normal firstClock)).Contains cell.start}
      {sample : Sample direction request solve cell.start inside} {rest : Reading direction request solve tail}
      (node : AngularNode direction request solve cell.start) (same : node.sample = sample)
      {after : AngularNode direction request solve (firstClockOf finish tail)}
      (shared : firstClockOf finish tail = cell.finish)
      (comparison : AngularChordOutcome node.sample after.sample chordGrid)
      (later : AngularPath last chordGrid rest after) :
      AngularPath last chordGrid (.next sample rest) node

/-- Walk the original completed suffix and evaluate each frame exactly once. -/
private def inspectAngularSuffix (last : AngularNode direction request solve finish) (chordGrid : Quadrature) :
    {cells : List ClockCell} → (reading : Reading direction request solve cells) →
      ClockCell.Chain (firstClockOf finish cells) finish cells → reading.totals.isSome = true →
      (first : AngularNode direction request solve (firstClockOf finish cells)) ×
        AngularPath last chordGrid reading first
  | _, .done, _, _ => ⟨last, .done⟩
  | _, .stopped failure, _, complete => by
    rw [totals_stopped] at complete
    exact Bool.noConfusion complete
  | _, .next (cell := cell) (tail := tail) sample rest, chain, complete =>
    let laterChain := chain.tail
    let shared := firstClockOf_eq laterChain
    have completeTail : rest.totals.isSome = true := by
      rw [totals_next] at complete
      cases terms : rest.totals with
      | none =>
        rw [terms] at complete
        exact complete
      | some total => rfl
    let later := inspectAngularSuffix last chordGrid rest (shared.symm ▸ laterChain) completeTail
    let node := AngularNode.ofSample sample
    let after := later.1
    let comparison := node.sample.checkAngularChord after.sample chordGrid node.frame node.frame_eq
      after.frame.1 (congrArg Prod.fst after.frame_eq)
    ⟨node, .next node rfl shared comparison later.2⟩

/-- Form every original chord attempt using one cached frame per actual clock sample. -/
public def inspectAngularPath (last : AngularNode direction request solve finish) (chordGrid : Quadrature)
    {cells : List ClockCell} (reading : Reading direction request solve cells)
    (chain : ClockCell.Chain start finish cells) (complete : reading.totals.isSome = true) :
    (first : AngularNode direction request solve (firstClockOf finish cells)) ×
      AngularPath last chordGrid reading first :=
  inspectAngularSuffix last chordGrid reading ((firstClockOf_eq chain).symm ▸ chain) complete

namespace AngularPath

variable {last : AngularNode direction request solve finish} {chordGrid : Quadrature}

/-- Sum the original angular chord readings and allowances when every chord attempt completed. -/
@[expose] public def chordValues : {cells : List ClockCell} → {reading : Reading direction request solve cells} →
    {first : AngularNode direction request solve (firstClockOf finish cells)} →
    AngularPath last chordGrid reading first → Option (Rational × Rational)
  | _, _, _, .done => some (0, 0)
  | _, _, _, .next _ _ _ (.paid saved) later =>
    (chordValues later).map fun values => (saved.chord + values.1, saved.allowance + values.2)
  | _, _, _, .next _ _ _ (.reversed _) _ => none
  | _, _, _, .next _ _ _ (.wide _ _ _ _ _) _ => none

/-- The summed chord allowance pays the original angular term on the exact same retained interval chain. -/
public theorem gap_le {cells : List ClockCell} {reading : Reading direction request solve cells}
    {first : AngularNode direction request solve (firstClockOf finish cells)}
    (path : AngularPath last chordGrid reading first)
    {terms : TurningTerms} (observed : reading.totals = some terms)
    {chord allowance : Rational} (read : path.chordValues = some (chord, allowance)) :
    Fraction.abs (chord - terms.angular) ≤ allowance := by
  induction path generalizing terms chord allowance with
  | done =>
    rw [totals_done] at observed
    cases Option.some.inj observed
    change some ((0 : Rational), (0 : Rational)) = some (chord, allowance) at read
    cases Option.some.inj read
    exact (show Fraction.abs ((0 : Rational) - 0) = 0 by decide +kernel).le
  | @next cell tail inside sample rest node same after shared comparison later ih =>
    cases comparison with
    | reversed _ =>
      change none = some (chord, allowance) at read
      exact Bool.noConfusion (congrArg Option.isSome read)
    | wide _ _ _ _ _ =>
      change none = some (chord, allowance) at read
      exact Bool.noConfusion (congrArg Option.isSome read)
    | paid saved =>
      rw [totals_next] at observed
      change later.chordValues.map (fun pair => (saved.chord + pair.1, saved.allowance + pair.2)) =
        some (chord, allowance) at read
      cases suffix : rest.totals with
      | none =>
        rw [suffix] at observed
        exact Bool.noConfusion (congrArg Option.isSome observed)
      | some suffixTerms =>
        rw [suffix] at observed
        cases sums : later.chordValues with
        | none =>
          rw [sums] at read
          exact Bool.noConfusion (congrArg Option.isSome read)
        | some vals =>
          rw [sums] at read
          have source : ClockCell.taggedReading [cell] (fun _ => sample.terms.angular) +
              suffixTerms.angular = terms.angular :=
            congrArg TurningTerms.angular (Option.some.inj observed)
          have computed : (saved.chord + vals.1, saved.allowance + vals.2) = (chord, allowance) :=
            Option.some.inj read
          have weighted : ClockCell.taggedReading [cell] (fun _ => sample.terms.angular) =
              (cell.finish - cell.start) * sample.terms.angular := by
            change (cell.finish - cell.start) * sample.terms.angular + 0 = _
            ring1
          let firstChord := saved.chord
          let firstFee := saved.allowance
          let firstAngle := node.sample.terms.angular
          have firstBound : Fraction.abs (firstChord - (firstClockOf finish tail - cell.start) * firstAngle) ≤
              firstFee := saved.paid
          have firstRead : firstAngle = sample.terms.angular :=
            congrArg (fun original => original.terms.angular) same
          rw [shared, firstRead] at firstBound
          have tailBound := ih suffix sums
          have chordRead : saved.chord + vals.1 = chord := congrArg Prod.fst computed
          have feeRead : saved.allowance + vals.2 = allowance := congrArg Prod.snd computed
          rw [← chordRead, ← feeRead, ← source, weighted]
          rw [show saved.chord + vals.1 -
              ((cell.finish - cell.start) * sample.terms.angular + suffixTerms.angular) =
              (saved.chord - (cell.finish - cell.start) * sample.terms.angular) +
                (vals.1 - suffixTerms.angular) by ring1]
          exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct firstBound tailBound)

end AngularPath

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Reading
