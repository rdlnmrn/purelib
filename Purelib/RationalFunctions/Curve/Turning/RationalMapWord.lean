module

public import Purelib.RationalFunctions.Curve.Turning.RationalMapScan

/-!
# Ordered mapped scans of a logarithm word

A materialized dependent vector keeps one mapped scan for each original word
position. Its signed crossing fold reads those stored scans in word order.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Word.Oriented

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Integration.Partition renaming Interval → EndpointInterval

variable {curve : RationalCurve} {source : BranchAt curve} {targets : List (BranchAt curve)}
variable {start stop parameter : Rational} {prepared : Turning.Prepared curve start stop}
variable {whole : Winding.Comparison prepared.edge parameter}
variable {word : Oriented prepared.differential source targets}
variable {strict : ∀ index, (word.sourceIndex index).time ≠ (word.targetIndex index).time →
  Cell.Oriented.Strict (word.step index)}
variable {sourceInside : ∀ index, whole.interval.Contains (word.sourceIndex index).time}
variable {targetInside : ∀ index, whole.interval.Contains (word.targetIndex index).time}

/-- The stored mapped occurrences of the original bank, indexed in word order. -/
abbrev RestrictionBank.MappedWord (bank : RestrictionBank prepared whole word strict sourceInside targetInside) :=
  Vector.DependentVector bank.MappedOccurrence

/-- Materialize exactly one mapped occurrence for each original position. -/
def RestrictionBank.mappedWord (bank : RestrictionBank prepared whole word strict sourceInside targetInside) :
    bank.MappedWord := Vector.DependentVector.ofFn bank.mappedOccurrence

/-- Reading a materialized position returns the original occurrence producer's value. -/
theorem RestrictionBank.mappedWord_get (bank : RestrictionBank prepared whole word strict sourceInside targetInside)
    (index : Fin targets.length) : bank.mappedWord.get index = bank.mappedOccurrence index :=
  Vector.DependentVector.ofFn_get bank.mappedOccurrence index

/-- The signed mapped crossing of a stored occurrence in its original orientation. -/
def RestrictionBank.MappedOccurrence.crossings
    {bank : RestrictionBank prepared whole word strict sourceInside targetInside} {index : Fin targets.length}
    (occurrence : bank.MappedOccurrence index) : Int :=
  if (word.step index).isBackward then (Winding.Reversal.ofComparison occurrence.mapped).crossings
  else occurrence.mapped.traversal.crossings

/-- An original mapped occurrence has the crossing of its retained bank entry. -/
theorem RestrictionBank.MappedOccurrence.crossings_eq_entry
    {bank : RestrictionBank prepared whole word strict sourceInside targetInside} {index : Fin targets.length}
    (occurrence : bank.MappedOccurrence index) :
    occurrence.crossings = (bank.entries.get index).crossings :=
  occurrence.readings.1.trans (congrArg _ occurrence.entry.property)

/-- Read the saved mapped crossings in the original order without rebuilding scans. -/
def RestrictionBank.MappedWord.crossings
    {bank : RestrictionBank prepared whole word strict sourceInside targetInside} (mapped : bank.MappedWord) : Int :=
  (word.positions.map (fun index => (mapped.get index).crossings)).foldl Int.add 0

/-- The mapped-word crossing reads the retained occurrence crossings in their original order. -/
theorem RestrictionBank.MappedWord.crossings_eq_fold
    {bank : RestrictionBank prepared whole word strict sourceInside targetInside} (mapped : bank.MappedWord) :
    mapped.crossings = (word.positions.map (fun index => (mapped.get index).crossings)).foldl Int.add 0 := (rfl)

/-- Every retained mapped crossing is the crossing of its original bank entry. -/
theorem RestrictionBank.MappedWord.crossings_eq_bank
    {bank : RestrictionBank prepared whole word strict sourceInside targetInside} (mapped : bank.MappedWord) :
    mapped.crossings = (word.positions.map (fun index => (bank.entries.get index).crossings)).foldl Int.add 0 := by
  have pointwise (index : Fin targets.length) : (mapped.get index).crossings = (bank.entries.get index).crossings :=
    (mapped.get index).crossings_eq_entry
  have lists : ∀ positions : List (Fin targets.length),
      positions.map (fun index => (mapped.get index).crossings) =
        positions.map (fun index => (bank.entries.get index).crossings) := by
    intro positions
    induction positions with
    | nil => rfl
    | cons index rest ih =>
      exact congrArg₂ List.cons (pointwise index) ih
  exact congrArg (fun values => values.foldl Int.add 0) (lists word.positions)

/-- The actual word endpoints induce the original restriction chain when they meet the whole edge. -/
theorem restrictionInterval_chain_of_endpoints
    (first : source.time = prepared.edge.start) (last : (terminal word).time = prepared.edge.stop) :
    EndpointInterval.Chain prepared.edge.start prepared.edge.stop (word.positions.map (restrictionInterval word)) := by
  rw [← first, ← last]
  exact word.restrictionInterval_chain

/-- Prepare the word's sequential branches from its retained original entries.

The supplied lift starts at the independently compared whole edge's original
initial direction. Every occurrence uses the stored bank entry in word order.
-/
def RestrictionBank.sequential (bank : RestrictionBank prepared whole word strict sourceInside targetInside)
    (first : source.time = prepared.edge.start) (last : (terminal word).time = prepared.edge.stop)
    (initial : Turn.Lifted parameter) (meeting : initial.direction = whole.traversal.initial.direction) :
    Branch.Mixed.Sequential bank.entries.get word.positions initial :=
  Branch.Mixed.Sequential.ofRestrictions whole (restrictionInterval word) bank.entries.get word.positions
    (restrictionInterval_chain_of_endpoints first last) initial meeting

/-- The saved final word lift is the complete final lift of the independent whole branch. -/
theorem RestrictionBank.sequential_final
    (bank : RestrictionBank prepared whole word strict sourceInside targetInside)
    (first : source.time = prepared.edge.start) (last : (terminal word).time = prepared.edge.stop)
    (initial : Turn.Lifted parameter) (meeting : initial.direction = whole.traversal.initial.direction) :
    (bank.sequential first last initial meeting).final = (Branch.ofComparison whole initial meeting).final :=
  Branch.Mixed.Sequential.ofRestrictions_final whole (restrictionInterval word) bank.entries.get word.positions
    (restrictionInterval_chain_of_endpoints first last) initial meeting

/-- The saved word's final winding reads the independent whole's signed crossing count. -/
theorem RestrictionBank.sequential_winding
    (bank : RestrictionBank prepared whole word strict sourceInside targetInside)
    (first : source.time = prepared.edge.start) (last : (terminal word).time = prepared.edge.stop)
    (initial : Turn.Lifted parameter) (meeting : initial.direction = whole.traversal.initial.direction) :
    (bank.sequential first last initial meeting).final.winding = initial.winding + whole.traversal.crossings :=
  bank.final_winding (bank.sequential first last initial meeting) (restrictionInterval_chain_of_endpoints first last)

/-- The ordered stored mapped crossings recover the independent whole scan. -/
theorem RestrictionBank.MappedWord.crossings_eq_whole
    {bank : RestrictionBank prepared whole word strict sourceInside targetInside} (mapped : bank.MappedWord)
    (first : source.time = prepared.edge.start) (last : (terminal word).time = prepared.edge.stop) :
    mapped.crossings = whole.traversal.crossings :=
  mapped.crossings_eq_bank.trans (bank.crossings (restrictionInterval_chain_of_endpoints first last))

/-- The same mapped fold pays the final winding of a sequential branch over the retained entries. -/
theorem RestrictionBank.MappedWord.final_winding
    {bank : RestrictionBank prepared whole word strict sourceInside targetInside} (mapped : bank.MappedWord)
    {initial : Turn.Lifted parameter} (branches : Branch.Mixed.Sequential bank.entries.get word.positions initial)
    (first : source.time = prepared.edge.start) (last : (terminal word).time = prepared.edge.stop) :
    branches.final.winding = initial.winding + mapped.crossings := by
  rw [mapped.crossings_eq_whole first last]
  exact bank.final_winding branches (restrictionInterval_chain_of_endpoints first last)

/-- Compute the correction from the saved word branch to an independently retained terminal lift.

The original bank, whole comparison, endpoint chain and initial lift remain
indices of the supplied sequential branch. The target must project to the
whole traversal's actual terminal direction; its winding is not prescribed.
-/
def RestrictionBank.correction
    (bank : RestrictionBank prepared whole word strict sourceInside targetInside)
    (first : source.time = prepared.edge.start) (last : (terminal word).time = prepared.edge.stop)
    {initial : Turn.Lifted parameter} (meeting : initial.direction = whole.traversal.initial.direction)
    (branches : Branch.Mixed.Sequential bank.entries.get word.positions initial)
    (target : Turn.Lifted parameter) (target_eq : target.direction = whole.traversal.terminal.direction) :
    Turn.Lifted.Correction branches.final target :=
  Turn.Lifted.Correction.ofDirections branches.final target
    ((branches.terminal_eq ((Branch.Mixed.restrictions_whole_endpoints whole (restrictionInterval word)
      bank.entries.get word.positions (restrictionInterval_chain_of_endpoints first last)).castStart
        meeting.symm)).trans target_eq.symm)

/-- The retained target-minus-source correction reads the independent whole crossing count. -/
theorem RestrictionBank.correction_value
    (bank : RestrictionBank prepared whole word strict sourceInside targetInside)
    (first : source.time = prepared.edge.start) (last : (terminal word).time = prepared.edge.stop)
    {initial : Turn.Lifted parameter} (meeting : initial.direction = whole.traversal.initial.direction)
    (branches : Branch.Mixed.Sequential bank.entries.get word.positions initial)
    (target : Turn.Lifted parameter) (target_eq : target.direction = whole.traversal.terminal.direction) :
    (bank.correction first last meeting branches target target_eq).value =
      target.winding - (initial.winding + whole.traversal.crossings) := by
  rw [(bank.correction first last meeting branches target target_eq).value_eq,
    bank.final_winding branches (restrictionInterval_chain_of_endpoints first last)]

/-- The same correction reads the ordered signed crossings of the retained mapped word. -/
theorem RestrictionBank.MappedWord.correction_value
    {bank : RestrictionBank prepared whole word strict sourceInside targetInside} (mapped : bank.MappedWord)
    (first : source.time = prepared.edge.start) (last : (terminal word).time = prepared.edge.stop)
    {initial : Turn.Lifted parameter} (meeting : initial.direction = whole.traversal.initial.direction)
    (branches : Branch.Mixed.Sequential bank.entries.get word.positions initial)
    (target : Turn.Lifted parameter) (target_eq : target.direction = whole.traversal.terminal.direction) :
    (bank.correction first last meeting branches target target_eq).value =
      target.winding - (initial.winding + mapped.crossings) := by
  rw [mapped.crossings_eq_whole first last]
  exact bank.correction_value first last meeting branches target target_eq

/-- The computed complete turns compose the saved sequential final into the original target. -/
theorem RestrictionBank.correction_sound
    (bank : RestrictionBank prepared whole word strict sourceInside targetInside)
    (first : source.time = prepared.edge.start) (last : (terminal word).time = prepared.edge.stop)
    {initial : Turn.Lifted parameter} (meeting : initial.direction = whole.traversal.initial.direction)
    (branches : Branch.Mixed.Sequential bank.entries.get word.positions initial)
    (target : Turn.Lifted parameter) (target_eq : target.direction = whole.traversal.terminal.direction) :
    Turn.Lifted.compose branches.final
      (Turn.Lifted.integerTurns branches.final.positive
        (bank.correction first last meeting branches target target_eq).value) = target :=
  (bank.correction first last meeting branches target target_eq).sound

/-- Any complete-turn decomposition of these same saved lifts has the computed integer. -/
theorem RestrictionBank.correction_unique
    (bank : RestrictionBank prepared whole word strict sourceInside targetInside)
    (first : source.time = prepared.edge.start) (last : (terminal word).time = prepared.edge.stop)
    {initial : Turn.Lifted parameter} (meeting : initial.direction = whole.traversal.initial.direction)
    (branches : Branch.Mixed.Sequential bank.entries.get word.positions initial)
    (target : Turn.Lifted parameter) (target_eq : target.direction = whole.traversal.terminal.direction)
    (count : Int) (sound : Turn.Lifted.compose branches.final
      (Turn.Lifted.integerTurns branches.final.positive count) = target) :
    count = (bank.correction first last meeting branches target target_eq).value :=
  (bank.correction first last meeting branches target target_eq).unique count sound

/-- The computed correction is zero exactly when the saved final and target lifts coincide. -/
theorem RestrictionBank.correction_zero_iff
    (bank : RestrictionBank prepared whole word strict sourceInside targetInside)
    (first : source.time = prepared.edge.start) (last : (terminal word).time = prepared.edge.stop)
    {initial : Turn.Lifted parameter} (meeting : initial.direction = whole.traversal.initial.direction)
    (branches : Branch.Mixed.Sequential bank.entries.get word.positions initial)
    (target : Turn.Lifted parameter) (target_eq : target.direction = whole.traversal.terminal.direction) :
    (bank.correction first last meeting branches target target_eq).value = 0 ↔ branches.final = target :=
  (bank.correction first last meeting branches target target_eq).value_eq_zero_iff

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Word.Oriented

end
