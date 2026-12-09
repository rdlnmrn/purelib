module

import Purelib.RationalFunctions.Curve.Turning.RationalMapWord

/-! Ordinary-import consumer of the original restriction bank's sequential branch. -/

namespace TestPurelib.Approximation.Gaussian.Logarithm.RationalMapSequential

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.RationalFunctions.Curve
open RationalCurve
open RationalCurve.Logarithm
open Word.Oriented

variable {curve : RationalCurve} {source : BranchAt curve} {targets : List (BranchAt curve)}
variable {start stop parameter : Rational} {prepared : Turning.Prepared curve start stop}
variable {whole : Winding.Comparison prepared.edge parameter}
variable {word : Word.Oriented prepared.differential source targets}
variable {strict : ∀ index, (word.sourceIndex index).time ≠ (word.targetIndex index).time →
  Cell.Oriented.Strict (word.step index)}
variable {sourceInside : ∀ index, whole.interval.Contains (word.sourceIndex index).time}
variable {targetInside : ∀ index, whole.interval.Contains (word.targetIndex index).time}

/-- An arbitrary admitted original word yields the same complete lift as its independent whole scan. -/
theorem original_word (bank : RestrictionBank prepared whole word strict sourceInside targetInside)
    (first : source.time = prepared.edge.start) (last : (terminal word).time = prepared.edge.stop)
    (initial : Turn.Lifted parameter) (meeting : initial.direction = whole.traversal.initial.direction) :
    (bank.sequential first last initial meeting).final = (Branch.ofComparison whole initial meeting).final ∧
    (bank.sequential first last initial meeting).final.winding = initial.winding + whole.traversal.crossings :=
  ⟨bank.sequential_final first last initial meeting, bank.sequential_winding first last initial meeting⟩

/-- An arbitrary saved word and target retain the computed signed correction and its sound decomposition. -/
theorem original_correction (bank : RestrictionBank prepared whole word strict sourceInside targetInside)
    (mapped : bank.MappedWord) (first : source.time = prepared.edge.start)
    (last : (terminal word).time = prepared.edge.stop) {initial : Turn.Lifted parameter}
    (meeting : initial.direction = whole.traversal.initial.direction)
    (branches : Branch.Mixed.Sequential bank.entries.get word.positions initial)
    (target : Turn.Lifted parameter) (target_eq : target.direction = whole.traversal.terminal.direction) :
    (bank.correction first last meeting branches target target_eq).value =
      target.winding - (initial.winding + mapped.crossings) ∧
    Turn.Lifted.compose branches.final (Turn.Lifted.integerTurns branches.final.positive
      (bank.correction first last meeting branches target target_eq).value) = target ∧
    ((bank.correction first last meeting branches target target_eq).value = 0 ↔ branches.final = target) :=
  ⟨mapped.correction_value first last meeting branches target target_eq,
    bank.correction_sound first last meeting branches target target_eq,
    bank.correction_zero_iff first last meeting branches target target_eq⟩

/-- Equal projected terminal directions allow both zero and nonzero complete-turn corrections. -/
theorem zero_and_one (bank : RestrictionBank prepared whole word strict sourceInside targetInside)
    (first : source.time = prepared.edge.start) (last : (terminal word).time = prepared.edge.stop)
    {initial : Turn.Lifted parameter} (meeting : initial.direction = whole.traversal.initial.direction)
    (branches : Branch.Mixed.Sequential bank.entries.get word.positions initial) :
    let target := Turn.Lifted.compose branches.final (Turn.Lifted.integerTurns branches.final.positive 1)
    ∃ (final_eq : branches.final.direction = whole.traversal.terminal.direction)
      (target_eq : target.direction = whole.traversal.terminal.direction),
      (bank.correction first last meeting branches branches.final final_eq).value = 0 ∧
      (bank.correction first last meeting branches target target_eq).value = 1 ∧
      branches.final ≠ target := by
  have final_eq : branches.final.direction = whole.traversal.terminal.direction :=
    branches.terminal_eq ((Branch.Mixed.restrictions_whole_endpoints whole (restrictionInterval word)
      bank.entries.get word.positions (restrictionInterval_chain_of_endpoints first last)).castStart meeting.symm)
  have target_eq : (Turn.Lifted.compose branches.final
      (Turn.Lifted.integerTurns branches.final.positive 1)).direction = whole.traversal.terminal.direction := by
    rw [Turn.Lifted.compose_integerTurns]
    exact final_eq
  refine ⟨final_eq, target_eq, (bank.correction_zero_iff first last meeting branches branches.final final_eq).mpr rfl,
    ?_, ?_⟩
  · exact (bank.correction_unique first last meeting branches _ target_eq 1 rfl).symm
  · intro same
    have zero := (bank.correction_zero_iff first last meeting branches _ target_eq).mpr same
    have one := (bank.correction_unique first last meeting branches _ target_eq 1 rfl).symm
    rw [one] at zero
    exact Int.one_ne_zero zero

end TestPurelib.Approximation.Gaussian.Logarithm.RationalMapSequential
