module

import Purelib.RationalFunctions.Curve.Logarithm.Source.Word

/-! Ordinary-import client of the original word source and sequential bank. -/

namespace TestPurelib.Approximation.Gaussian.Logarithm.SequentialWordReading

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Path.Primitive (PrimitivePath)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.RationalFunctions.Curve
open RationalCurve
open RationalCurve.Logarithm
open Word.Oriented

variable {curve : RationalCurve} {Step : BranchAt curve → BranchAt curve → Type}
  {Included : BranchAt curve → Prop}
  (pathSource : ∀ {first last}, Step first last → PrimitivePath (BranchAt.output first) (BranchAt.output last))
  (observed : ∀ {first last} (step : Step first last), PrimitivePath.Integral (pathSource step))
  {first : BranchAt curve} {vertices targets : List (BranchAt curve)}
  (initialPath : Data.List.Path Step Included first vertices)
  {start stop : Rational} (prepared : Turning.Prepared curve start stop)
  (whole : Winding.Comparison prepared.edge 1)
  (word : Word.Oriented prepared.differential initialPath.terminal targets)
  {strict : ∀ index, (word.sourceIndex index).time ≠ (word.targetIndex index).time →
    Cell.Oriented.Strict (word.step index)}
  {sourceInside : ∀ index, whole.interval.Contains (word.sourceIndex index).time}
  {targetInside : ∀ index, whole.interval.Contains (word.targetIndex index).time}
  (bank : RestrictionBank prepared whole word strict sourceInside targetInside)
  (firstEdge : initialPath.terminal.time = prepared.edge.start)
  (lastEdge : (terminal word).time = prepared.edge.stop)
  (step : Step initialPath.terminal (terminal word)) (included : Included (terminal word))
  (pathOriginal : pathSource step = word.primitive)
  (firstPotential lastPotential period : CoherentNamed)
  (initial : Lifted 1) (meeting : initial.direction = whole.traversal.initial.direction)
  (initialFinished : SourceReading.Finished BranchAt.output pathSource observed initialPath
    firstPotential period initial.winding)
  (reading : SourceReading (observed step) firstPotential lastPotential period whole.traversal.crossings)
  (mapped : bank.MappedWord)

/-- An arbitrary original word keeps its bank, source finish, whole count and ordered mapped count. -/
theorem original_continuation :
    let continued := SourceReading.Finished.appendWord pathSource observed initialPath prepared whole word bank
      firstEdge lastEdge step included pathOriginal firstPotential lastPotential period initial meeting
      initialFinished reading
    (continued.2 = bank.sequential firstEdge lastEdge initial meeting) ∧
    (continued.2.final.winding = initial.winding + whole.traversal.crossings) ∧
    (continued.2.final.winding =
      initial.winding + (word.positions.map (fun index => (mapped.get index).crossings)).foldl Int.add 0) :=
  ⟨SourceReading.Finished.appendWord_branches pathSource observed initialPath prepared whole word bank
      firstEdge lastEdge step included pathOriginal firstPotential lastPotential period initial meeting
      initialFinished reading,
    SourceReading.Finished.appendWord_winding pathSource observed initialPath prepared whole word bank
      firstEdge lastEdge step included pathOriginal firstPotential lastPotential period initial meeting
      initialFinished reading,
    SourceReading.Finished.appendWord_mapped_fold pathSource observed initialPath prepared whole word bank
      firstEdge lastEdge step included pathOriginal firstPotential lastPotential period initial meeting
      initialFinished reading mapped⟩

/-- A forward occurrence followed by a reverse occurrence keeps the same ordered mapped count. -/
theorem forward_then_reverse (forward backward : Fin targets.length)
    (forwardSign : (word.step forward).isBackward = false)
    (backwardSign : (word.step backward).isBackward = true) (order : forward.val < backward.val) :
    (word.step forward).isBackward = false ∧ (word.step backward).isBackward = true ∧
    forward.val < backward.val ∧
    (SourceReading.Finished.appendWord pathSource observed initialPath prepared whole word bank firstEdge lastEdge
      step included pathOriginal firstPotential lastPotential period initial meeting
      initialFinished reading).2.final.winding =
      initial.winding + (word.positions.map (fun index => (mapped.get index).crossings)).foldl Int.add 0 :=
  ⟨forwardSign, backwardSign, order,
    SourceReading.Finished.appendWord_mapped_fold pathSource observed initialPath prepared whole word bank
      firstEdge lastEdge step included pathOriginal firstPotential lastPotential period initial meeting
      initialFinished reading mapped⟩

/-- A reverse occurrence followed by a forward occurrence keeps the same ordered mapped count. -/
theorem reverse_then_forward (backward forward : Fin targets.length)
    (backwardSign : (word.step backward).isBackward = true)
    (forwardSign : (word.step forward).isBackward = false) (order : backward.val < forward.val) :
    (word.step backward).isBackward = true ∧ (word.step forward).isBackward = false ∧
    backward.val < forward.val ∧
    (SourceReading.Finished.appendWord pathSource observed initialPath prepared whole word bank firstEdge lastEdge
      step included pathOriginal firstPotential lastPotential period initial meeting
      initialFinished reading).2.final.winding =
      initial.winding + (word.positions.map (fun index => (mapped.get index).crossings)).foldl Int.add 0 :=
  ⟨backwardSign, forwardSign, order,
    SourceReading.Finished.appendWord_mapped_fold pathSource observed initialPath prepared whole word bank
      firstEdge lastEdge step included pathOriginal firstPotential lastPotential period initial meeting
      initialFinished reading mapped⟩

end TestPurelib.Approximation.Gaussian.Logarithm.SequentialWordReading
