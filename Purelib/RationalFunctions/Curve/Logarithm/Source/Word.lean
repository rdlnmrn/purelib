module

import Purelib.Approximation.Matrix.Operational.Named
public import Purelib.RationalFunctions.Curve.Logarithm.Source
public import Purelib.RationalFunctions.Curve.Turning.RationalMapWord

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

/-!
# Original logarithm word continuation

A certified initial source path can continue through its original signed word
and independent turning scan. Its finished count is the initial lift's winding
plus that scan's actual crossings. Stationary signed maps also read the same
physical parameter as that retained scan.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Word.Oriented

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Geometry.Rational.Plane.Turn

/-- Every original occurrence of a stationary word starts at its original physical parameter. -/
theorem stationary_sourceIndex {curve : RationalCurve} {differential : Differential curve}
    {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets)
    (same : ∀ index, (word.sourceIndex index).time = (word.targetIndex index).time)
    (index : Fin targets.length) : (word.sourceIndex index).time = source.time := by
  induction word with
  | nil => exact Fin.elim0 index
  | cons head tail ih =>
      refine Fin.cases rfl (fun next => ?_) index
      exact (ih (fun position => same position.succ) next).trans (same ⟨0, Nat.zero_lt_succ _⟩).symm

/-- Each selected original signed map reads the stationary source parameter on its whole unit cell.

The selected forward or reversed map and its own range and realness laws
give the result, including repeated occurrences and backward cells.
-/
theorem stationary_map {curve : RationalCurve} {differential : Differential curve}
    {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets)
    (same : ∀ index, (word.sourceIndex index).time = (word.targetIndex index).time)
    (index : Fin targets.length) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Cell.Oriented.map (word.step index)).eval (Purelib.Data.Gaussian.Cast.Path.ofCoordinate time) =
      coordinate source.time := by
  let cell := word.step index
  have endpoints := same index
  have range : (cell.map.eval (Purelib.Data.Gaussian.Cast.Path.ofCoordinate time)).re =
      (word.sourceIndex index).time := by
    cases cell with
    | inl forward =>
        have bounds := (Cell.parameterization forward).range time lower upper
        rw [← endpoints] at bounds
        exact bounds.2.antisymm bounds.1
    | inr backward =>
        have bounds := Cell.Reversal.range backward.2 time lower upper
        rw [← endpoints] at bounds
        exact bounds.2.antisymm bounds.1
  apply Purelib.Data.Gaussian.Basic.ext
  · exact range.trans (stationary_sourceIndex word same index)
  · exact Cell.Oriented.real cell time lower upper

/-- The original stationary signed maps and the independently scanned branch meet at the same parameter.

Every selected map reads the scan's original lower endpoint on its entire
unit cell, while the branch retains its initial winding. Both statements
follow from the actual occurrence maps and the retained scan.
-/
theorem stationary_branch {curve : RationalCurve} {differential : Differential curve}
    {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets)
    (same : ∀ index, (word.sourceIndex index).time = (word.targetIndex index).time)
    {start stop : Rational} (prepared : Turning.Prepared curve start stop)
    (scan : Path.Winding.Comparison prepared.edge 1)
    (source_eq : source.time = start) (terminal_eq : (terminal word).time = stop)
    (initial : Lifted 1) (initial_eq : initial.direction = scan.traversal.initial.direction) :
    (∀ index time, 0 ≤ time → time ≤ 1 →
      (Cell.Oriented.map (word.step index)).eval (Purelib.Data.Gaussian.Cast.Path.ofCoordinate time) =
        coordinate scan.interval.lower) ∧
      (Path.Branch.ofComparison scan initial initial_eq).final.winding = initial.winding := by
  constructor
  · intro index time lower upper
    have endpoint : scan.interval.lower = source.time :=
      scan.start_eq.trans (prepared.edge_start.trans source_eq.symm)
    exact (stationary_map word same index time lower upper).trans (congrArg coordinate endpoint.symm)
  · rw [(Path.Branch.ofComparison scan initial initial_eq).winding_eq,
      stationary_crossings word same prepared scan source_eq terminal_eq, Int.add_zero]

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Word.Oriented

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.SourceReading

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Path.Primitive (PrimitivePath)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib
open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Integration.CertifiedProgram
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Rational.Plane.Turn.Path

section WordContinuation

variable {curve : RationalCurve} {Step : BranchAt curve → BranchAt curve → Type u}
  {Included : BranchAt curve → Prop}
  (pathSource : ∀ {first last}, Step first last → PrimitivePath (BranchAt.output first) (BranchAt.output last))
  (observed : ∀ {first last} (step : Step first last), PrimitivePath.Integral (pathSource step))
  {first : BranchAt curve} {vertices targets : List (BranchAt curve)}
  (initialPath : Data.List.Path Step Included first vertices)
  {start stop : Rational} (prepared : Prepared curve start stop)
  (whole : Winding.Comparison prepared.edge 1)
  (word : Word.Oriented prepared.differential initialPath.terminal targets)
  {strict : ∀ index, (word.sourceIndex index).time ≠ (word.targetIndex index).time →
    Cell.Oriented.Strict (word.step index)}
  {sourceInside : ∀ index, whole.interval.Contains (word.sourceIndex index).time}
  {targetInside : ∀ index, whole.interval.Contains (word.targetIndex index).time}
  (bank : Word.Oriented.RestrictionBank prepared whole word strict sourceInside targetInside)
  (firstEdge : initialPath.terminal.time = prepared.edge.start)
  (lastEdge : (Word.Oriented.terminal word).time = prepared.edge.stop)
  (step : Step initialPath.terminal (Word.Oriented.terminal word))
  (included : Included (Word.Oriented.terminal word))
  (pathOriginal : pathSource step = word.primitive)
  (firstPotential lastPotential period : CoherentNamed)
  (initial : Lifted 1) (meeting : initial.direction = whole.traversal.initial.direction)
  (initialFinished : Finished BranchAt.output pathSource observed initialPath firstPotential period initial.winding)
  (reading : SourceReading (observed step) firstPotential lastPotential period whole.traversal.crossings)

/-- Continue a certified prefix through its original oriented word and retain its sequential branches.

The supplied reading belongs to the callback's actual integral, whose path is
the original word. The original bank constructs the branches in occurrence
order; the finished source uses that same whole scan's crossing count.
-/
def Finished.appendWord :
    Finished BranchAt.output pathSource observed (initialPath.append (.cons step (.nil _ included)))
      lastPotential period (initial.winding + whole.traversal.crossings) ×
      Branch.Mixed.Sequential bank.entries.get word.positions initial :=
  let _ := pathOriginal
  ⟨Finished.appendIntegral BranchAt.output pathSource observed initialPath step included firstPotential
    lastPotential period initial.winding whole.traversal.crossings initialFinished (observed step) rfl reading
    (BranchAt.output initialPath.terminal) (BranchAt.output (Word.Oriented.terminal word)) rfl rfl,
    bank.sequential firstEdge lastEdge initial meeting⟩

/-- The retained sequential branches are precisely the original bank's factory result. -/
theorem Finished.appendWord_branches :
    (Finished.appendWord pathSource observed initialPath prepared whole word bank firstEdge lastEdge step included
      pathOriginal firstPotential lastPotential period initial meeting initialFinished reading).2 =
      bank.sequential firstEdge lastEdge initial meeting := (rfl)

/-- The retained final lift reads the original whole scan's signed crossing count. -/
theorem Finished.appendWord_winding :
    (Finished.appendWord pathSource observed initialPath prepared whole word bank firstEdge lastEdge step included
      pathOriginal firstPotential lastPotential period initial meeting initialFinished reading).2.final.winding =
      initial.winding + whole.traversal.crossings := by
  rw [Finished.appendWord_branches]
  exact bank.sequential_winding firstEdge lastEdge initial meeting

/-- Any supplied mapped word reads the same final winding by its ordered signed fold. -/
theorem Finished.appendWord_mapped_winding (mapped : bank.MappedWord) :
    (Finished.appendWord pathSource observed initialPath prepared whole word bank firstEdge lastEdge step included
      pathOriginal firstPotential lastPotential period initial meeting initialFinished reading).2.final.winding =
      initial.winding + mapped.crossings := by
  rw [mapped.crossings_eq_whole firstEdge lastEdge]
  exact Finished.appendWord_winding pathSource observed initialPath prepared whole word bank firstEdge lastEdge
    step included pathOriginal firstPotential lastPotential period initial meeting initialFinished reading

/-- The final winding reads the supplied mapped occurrences in the original word order.

The fold uses each retained occurrence's signed crossing, including reversed
occurrences, and is tied to the same sequential branch and whole scan.
-/
theorem Finished.appendWord_mapped_fold (mapped : bank.MappedWord) :
    (Finished.appendWord pathSource observed initialPath prepared whole word bank firstEdge lastEdge step included
      pathOriginal firstPotential lastPotential period initial meeting initialFinished reading).2.final.winding =
      initial.winding + (word.positions.map (fun index => (mapped.get index).crossings)).foldl Int.add 0 := by
  rw [← mapped.crossings_eq_fold]
  exact Finished.appendWord_mapped_winding pathSource observed initialPath prepared whole word bank firstEdge lastEdge
    step included pathOriginal firstPotential lastPotential period initial meeting initialFinished reading mapped

end WordContinuation

/-- Continue an actual certified prefix through an original empty logarithm word.

The supplied step has exactly the original empty word's primitive path and
its Integral is the existing observation callback's cache. The retained
initial finish is indexed by the same initial lifted winding; the original
preparation, scan and branch determine the resulting signed count. The
pair returns both the actual finished source controller and geometric branch.
-/
def Finished.appendEmptyWord {curve : RationalCurve} {differential : Differential curve}
    {Step : BranchAt curve → BranchAt curve → Type u} {Included : BranchAt curve → Prop}
    (source : ∀ {first last}, Step first last → PrimitivePath (BranchAt.output first) (BranchAt.output last))
    (observed : ∀ {first last} (step : Step first last), PrimitivePath.Integral (source step))
    {first : BranchAt curve} {vertices : List (BranchAt curve)}
    (initialPath : Purelib.Data.List.Path Step Included first vertices)
    (step : Step initialPath.terminal initialPath.terminal) (included : Included initialPath.terminal)
    (nonzero : curve.point initialPath.terminal.time ≠ 0)
    (pathOriginal : source step = Word.primitive (.nil initialPath.terminal nonzero : Word differential _ []))
    (potential period : CoherentNamed) {start stop : Rational} (prepared : Turning.Prepared curve start stop)
    (scan : Path.Winding.Comparison prepared.edge (1 : Rational))
    (source_eq : initialPath.terminal.time = start) (terminal_eq : initialPath.terminal.time = stop)
    (differential_eq : prepared.differential = differential)
    (initial : Lifted (1 : Rational)) (initial_eq : initial.direction = scan.traversal.initial.direction)
    (initialFinished : Finished BranchAt.output source observed initialPath potential period initial.winding) :
    Finished BranchAt.output source observed (initialPath.append (.cons step (.nil initialPath.terminal included)))
      potential period (initial.winding + scan.traversal.crossings) × Path.Branch scan.traversal initial := by
  let word := (.nil initialPath.terminal nonzero : Word differential initialPath.terminal [])
  have readback : ∀ (path : PrimitivePath (BranchAt.output initialPath.terminal)
      (BranchAt.output initialPath.terminal)), path = Word.primitive word →
      (integral : PrimitivePath.Integral path) →
      SourceReading integral potential potential period scan.traversal.crossings := by
    intro path same integral
    cases same
    exact SourceReading.ofEmptyWord initialPath.terminal nonzero integral potential period prepared scan
      source_eq terminal_eq differential_eq
  let reading := readback (source step) pathOriginal (observed step)
  exact ⟨Finished.appendIntegral BranchAt.output source observed initialPath step included potential potential period
      initial.winding scan.traversal.crossings initialFinished (observed step) rfl reading
      (BranchAt.output initialPath.terminal) (BranchAt.output initialPath.terminal) rfl rfl,
    Word.branch word prepared scan source_eq terminal_eq differential_eq initial initial_eq⟩

/-- Continue a supplied finished prefix through its original stationary signed word.

The source path and observed Integral are the original callback values. The
stationary factory certifies the exact retained reading, while the independent
scan and initial lift determine the resulting branch and count.
-/
def Finished.appendStationaryWord {curve : RationalCurve} {differential : Differential curve}
    {Step : BranchAt curve → BranchAt curve → Type u} {Included : BranchAt curve → Prop}
    (pathSource : ∀ {first last}, Step first last → PrimitivePath (BranchAt.output first) (BranchAt.output last))
    (observed : ∀ {first last} (step : Step first last), PrimitivePath.Integral (pathSource step))
    {first : BranchAt curve} {vertices targets : List (BranchAt curve)}
    (initialPath : Data.List.Path Step Included first vertices)
    (word : Word.Oriented differential initialPath.terminal targets)
    (same : ∀ index, (word.sourceIndex index).time = (word.targetIndex index).time)
    {start stop : Rational} (prepared : Prepared curve start stop)
    (scan : Path.Winding.Comparison prepared.edge 1)
    (source_eq : initialPath.terminal.time = start) (terminal_eq : (Word.Oriented.terminal word).time = stop)
    (differential_eq : prepared.differential = differential)
    (canonical : Source 1) (period : Program Source.periodOperations)
    (periodOriginal : period = canonical.periodProgram)
    (periodFold : CoherentNamed × Geometric.GeometricApproximation)
    (periodGeometricOriginal : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (first : Source.Endpoint.Observation canonical periodFold scan.traversal.initial.direction)
    (last : Source.Endpoint.Observation canonical periodFold scan.traversal.terminal.direction)
    (firstCompared : NamedEquivalent first.fold.1.name (geometricNamed first.fold.2).name)
    (lastCompared : NamedEquivalent last.fold.1.name (geometricNamed last.fold.2).name)
    (firstPositive : 0 < Gaussian.Norm.Basic.normSq (curve.point initialPath.terminal.time))
    (lastPositive : 0 < Gaussian.Norm.Basic.normSq (curve.point (Word.Oriented.terminal word).time))
    (firstPotential lastPotential : CoherentNamed)
    (firstOriginal : firstPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
        (Positive.Coherent.positiveLog
          (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point initialPath.terminal.time))))
          (PositiveReal.exact _ firstPositive)))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) first.fold.1))
    (lastOriginal : lastPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
        (Positive.Coherent.positiveLog
          (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point (Word.Oriented.terminal word).time))))
          (PositiveReal.exact _ lastPositive)))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) last.fold.1))
    (geometric : Fin targets.length → Geometric.GeometricApproximation)
    (geometricOriginal : ∀ index, geometric index = (Cell.Oriented.primitive (word.step index)).program.geometric)
    (periodOutputOriginal : periodFold.1 = RefinementProgram.outputSum canonical.word)
    (complexPeriod : CoherentNamed)
    (periodNameOriginal : complexPeriod = CoherentNamed.mul
      (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) periodFold.1)
    (step : Step initialPath.terminal (Word.Oriented.terminal word))
    (included : Included (Word.Oriented.terminal word))
    (pathOriginal : pathSource step = word.primitive)
    (initial : Lifted (1 : Rational)) (initial_eq : initial.direction = scan.traversal.initial.direction)
    (initialFinished : Finished BranchAt.output pathSource observed initialPath firstPotential complexPeriod
      initial.winding) :
    Finished BranchAt.output pathSource observed (initialPath.append (.cons step (.nil _ included)))
      lastPotential complexPeriod (initial.winding + scan.traversal.crossings) ×
      Path.Branch scan.traversal initial := by
  have readback : ∀ (path : PrimitivePath (BranchAt.output initialPath.terminal)
      (BranchAt.output (Word.Oriented.terminal word))), path = word.primitive →
      (integral : PrimitivePath.Integral path) →
      SourceReading integral firstPotential lastPotential complexPeriod scan.traversal.crossings := by
    intro path samePath integral
    cases samePath
    let actual := Word.Oriented.stationary_reading word same prepared scan source_eq terminal_eq canonical period
      periodOriginal periodFold periodGeometricOriginal first last firstCompared lastCompared firstPositive
      lastPositive firstPotential lastPotential firstOriginal lastOriginal integral geometric geometricOriginal
      periodOutputOriginal complexPeriod periodNameOriginal
    exact SourceReading.ofCaches actual (SourceReading.Original.ofStationary word same prepared scan source_eq
      terminal_eq differential_eq canonical period periodOriginal periodFold periodGeometricOriginal first last
      firstCompared lastCompared firstPositive lastPositive firstPotential lastPotential firstOriginal lastOriginal
      integral geometric geometricOriginal periodOutputOriginal complexPeriod periodNameOriginal)
  let reading := readback (pathSource step) pathOriginal (observed step)
  exact ⟨Finished.appendIntegral BranchAt.output pathSource observed initialPath step included firstPotential
      lastPotential complexPeriod initial.winding scan.traversal.crossings initialFinished (observed step) rfl reading
      (BranchAt.output initialPath.terminal) (BranchAt.output (Word.Oriented.terminal word)) rfl rfl,
    Path.Branch.ofComparison scan initial initial_eq⟩

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.SourceReading

end
