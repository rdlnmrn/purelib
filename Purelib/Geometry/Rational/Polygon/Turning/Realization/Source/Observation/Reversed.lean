module

public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.Integration.Program.Gaussian.Admission.Reversal

/-!
# Genuine reversed observations of original realization sources

The same original forward bank determines its complementary physical
preparations and parameter-reversed source programs. Both ordered words,
completed heads and whole folds remain supplied retained data.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Turning.Realization.Sources.Observation

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.RationalFunctions.Curve.Canonical
open Line.Radial
open Line.Radial.Diamond.Source
open Line.Radial.Diamond.Source.Primitive
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic

variable {parameter : Rational} {positive : 0 < parameter} {Item : Type} {turns : Item → Lifted parameter}
  {base : Direction parameter} {entries : List Item}
  {original : Realization positive turns base entries} {sources : Sources original}
  {count : Nat} {countOriginal : count = entries.length}

set_option genInjectivity false in
/-- Defining reversal, head, occurrence and fold equations for a reversed source observation. -/
structure ReversedLaws (actual : Observation original sources count countOriginal)
    (programs : DependentVector fun entry =>
      VectorData RefinementProgram (actual.chords.partitions.get entry).count)
    (physical : DependentVector fun entry =>
      DependentVector fun cell : Fin (actual.chords.partitions.get entry).count =>
        Prepared (actual.chords.curves entry) (cellAt (actual.chords.partitions.get entry) cell).upper
          (cellAt (actual.chords.partitions.get entry) cell).lower)
    (heads : DependentVector fun entry => VectorData CoherentNamed (actual.chords.partitions.get entry).count)
    (occurrences : List (CellOccurrence (point := point)
      (starts := initial original sources) (finishes := terminal original sources) actual.chords.partitions))
    (folds : CoherentNamed × GeometricApproximation) : Prop where
  /-- The retained backward source-program rows agree with cell-row parameter reversal. -/
  programs_eq : programs = CellPrograms.reverseProgramRows
    (first := fun entry => point (initial original sources entry))
    (last := fun entry => point (terminal original sources entry)) (partitions := actual.chords.partitions)
    actual.programRows.programs
  /-- The retained backward physical preparations agree with cell-row interval reversal. -/
  physical_eq : physical = CellPrograms.reversePhysicalRows
    (first := fun entry => point (initial original sources entry))
    (last := fun entry => point (terminal original sources entry)) (partitions := actual.chords.partitions)
    actual.programRows.physical
  /-- Every retained backward head equals its corresponding backward program output. -/
  heads_eq : ∀ entry cell, (heads.get entry) cell = ((programs.get entry) cell).output
  /-- The retained backward occurrence word is the literal reverse of the forward occurrence word. -/
  occurrences_eq : occurrences = actual.summary.occurrences.reverse
  /-- The retained backward output fold is the output sum of the backward occurrence word. -/
  folds_output : folds.1 = RefinementProgram.outputSum
    (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2)
  /-- The retained backward geometric fold is the geometric sum of the backward occurrence word. -/
  folds_geometric : folds.2 = RefinementProgram.geometricSum
    (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2)

set_option genInjectivity false in
/-- Reversed observations retain genuine backward programs, preparations, heads, word and both complete folds.

Every constructor equation refers to the supplied original forward cache.
The backward occurrence list is stored once, and every physical preparation
uses the actual swapped interval of its same original cell and curve.
No negated output, turn or winding conclusion is a field.
-/
structure Reversed (actual : Observation original sources count countOriginal) where
  /-- The same once-constructed genuine backward source-program rows. -/
  programs : DependentVector fun entry =>
    VectorData RefinementProgram (actual.chords.partitions.get entry).count
  /-- The same retained backward physical preparations at their actual swapped intervals. -/
  physical : DependentVector fun entry =>
    DependentVector fun cell : Fin (actual.chords.partitions.get entry).count =>
      Prepared (actual.chords.curves entry) (cellAt (actual.chords.partitions.get entry) cell).upper
        (cellAt (actual.chords.partitions.get entry) cell).lower
  /-- Every same already completed backward program head. -/
  heads : DependentVector fun entry => VectorData CoherentNamed (actual.chords.partitions.get entry).count
  /-- The same stored complete backward bounded occurrence word. -/
  occurrences : List (CellOccurrence (point := point)
    (starts := initial original sources) (finishes := terminal original sources) actual.chords.partitions)
  /-- Both same retained complete backward source folds. -/
  folds : CoherentNamed × GeometricApproximation
  /-- Defining reversal, head, occurrence and fold equations. -/
  laws : ReversedLaws actual programs physical heads occurrences folds

namespace Reversed

variable {actual : Observation original sources count countOriginal}

/-- The retained backward source-program rows agree with cell-row parameter reversal. -/
theorem programs_eq (backwards : Reversed actual) :
    backwards.programs = CellPrograms.reverseProgramRows
      (first := fun entry => point (initial original sources entry))
      (last := fun entry => point (terminal original sources entry)) (partitions := actual.chords.partitions)
      actual.programRows.programs :=
  backwards.laws.programs_eq

/-- The retained backward physical preparations agree with cell-row interval reversal. -/
theorem physical_eq (backwards : Reversed actual) :
    backwards.physical = CellPrograms.reversePhysicalRows
      (first := fun entry => point (initial original sources entry))
      (last := fun entry => point (terminal original sources entry)) (partitions := actual.chords.partitions)
      actual.programRows.physical :=
  backwards.laws.physical_eq

/-- Every retained backward head equals its corresponding backward program output. -/
theorem heads_eq (backwards : Reversed actual) :
    ∀ entry cell, (backwards.heads.get entry) cell = ((backwards.programs.get entry) cell).output :=
  backwards.laws.heads_eq

/-- The retained backward occurrence word is the literal reverse of the forward occurrence word. -/
theorem occurrences_eq (backwards : Reversed actual) :
    backwards.occurrences = actual.summary.occurrences.reverse :=
  backwards.laws.occurrences_eq

/-- The retained backward output fold is the output sum of the backward occurrence word. -/
theorem folds_output (backwards : Reversed actual) :
    backwards.folds.1 = RefinementProgram.outputSum
      (backwards.occurrences.map fun occurrence => (backwards.programs.get occurrence.1) occurrence.2) :=
  backwards.laws.folds_output

/-- The retained backward geometric fold is the geometric sum of the backward occurrence word. -/
theorem folds_geometric (backwards : Reversed actual) :
    backwards.folds.2 = RefinementProgram.geometricSum
      (backwards.occurrences.map fun occurrence => (backwards.programs.get occurrence.1) occurrence.2) :=
  backwards.laws.folds_geometric

/-- The actual backward source negates the same retained forward source output through genuine sample reversal. -/
def output (backwards : Reversed actual) :
    NamedEquivalent backwards.folds.1.name (CoherentNamed.neg actual.summary.folds.1).name := by
  exact CellPrograms.reversed_output_ofObservations
    (first := fun entry => point (initial original sources entry))
    (last := fun entry => point (terminal original sources entry))
    (partitions := actual.chords.partitions) actual.programRows.programs backwards.programs
    (fun entry => congrArg (fun rows => rows.get entry) backwards.programs_eq)
    actual.programRows.heads backwards.heads
    (fun occurrence => Observation.heads_original actual occurrence.1 occurrence.2)
      (fun occurrence => backwards.heads_eq occurrence.1 occurrence.2)
    actual.summary.occurrences backwards.occurrences backwards.occurrences_eq
    actual.summary.folds.1 backwards.folds.1 actual.summary.folds.2 backwards.folds.2
    actual.summary.folds_output backwards.folds_output
    actual.summary.folds_geometric backwards.folds_geometric

/-- Genuine backward source observations retain swapped canonical anchors and the actual negated scanner coefficient. -/
def reading (backwards : Reversed actual) (canonical : Diamond.Source parameter)
    (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (first : Endpoint.Observation canonical period base)
    (last : Endpoint.Observation canonical period original.terminal) :
    NamedEquivalent backwards.folds.1.name
      (CoherentNamed.add (subtractName first.fold.1 last.fold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (-(wordCrossings actual.chords.comparisons original.positions : Canonical))) period.1)).name :=
  (output (actual := actual) backwards).trans
    ((coherentNeg_respects _ _
      (Observation.reading actual canonical period periodOutput periodGeometric quarterHeads quartersOriginal
        first last)).trans
      (Endpoint.reverseAnchored first.fold.1 last.fold.1 period.1
        (wordCrossings actual.chords.comparisons original.positions : Canonical)))

/-- Every backward program is the genuine parameter reversal of its same saved forward occurrence. -/
theorem programs_original (backwards : Reversed actual)
    (entry : Fin entries.length) (cell : Fin (actual.chords.partitions.get entry).count) :
    (backwards.programs.get entry) cell = ((actual.programRows.programs.get entry) cell).reverseParameter := by
  have table := congrArg
    (fun rows : DependentVector
      (fun entry => VectorData RefinementProgram (actual.chords.partitions.get entry).count) =>
      (rows.get entry) cell) backwards.programs_eq
  exact table.trans (CellPrograms.reverseProgramRows_get
    (first := fun entry => point (initial original sources entry))
    (last := fun entry => point (terminal original sources entry)) (partitions := actual.chords.partitions)
    actual.programRows.programs entry cell)

/-- Read the same original physical turning coefficient at its actual swapped cell interval. -/
@[expose] def coefficient (backwards : Reversed actual)
    (entry : Fin entries.length) (cell : Fin (actual.chords.partitions.get entry).count) : Rational → Canonical :=
  ((backwards.physical.get entry).get cell).turningCoefficient parameter

/-- The backward coefficient reads the retained physical preparation at the same supplied parameter. -/
theorem coefficient_apply (backwards : Reversed actual)
    (entry : Fin entries.length) (cell : Fin (actual.chords.partitions.get entry).count) (time : Rational) :
    coefficient backwards entry cell time =
      ((backwards.physical.get entry).get cell).turningCoefficient parameter time := rfl

/-- Actual swapped original preparations give the complementary negative coefficient of the same forward source. -/
theorem coefficient_reverse (backwards : Reversed actual)
    (entry : Fin entries.length) (cell : Fin (actual.chords.partitions.get entry).count) (time : Rational) :
    coefficient backwards entry cell time = -Observation.coefficient actual entry cell (1 - time) :=
  (coefficient_apply backwards entry cell time).trans
    ((((actual.programRows.physical.get entry).get cell).turningCoefficient_reverse
      ((backwards.physical.get entry).get cell) parameter time).trans
        (congrArg (fun value : Canonical => -value)
          (Observation.coefficient_apply actual entry cell (1 - time))).symm)

/-- The backward program admits the coefficient of its same retained actual swapped physical preparation. -/
theorem admitted (backwards : Reversed actual)
    (entry : Fin entries.length) (cell : Fin (actual.chords.partitions.get entry).count) :
    ((backwards.programs.get entry) cell).Admits (coefficient backwards entry cell) := by
  let reversedCoefficient := fun time => -Observation.coefficient actual entry cell (1 - time)
  have reversed : (((actual.programRows.programs.get entry) cell).reverseParameter).Admits reversedCoefficient :=
    (Observation.admitted actual entry cell).reverseParameter
  have adopted : ((backwards.programs.get entry) cell).Admits reversedCoefficient :=
    Eq.ndrec (motive := fun program : RefinementProgram => program.Admits reversedCoefficient)
      reversed (programs_original backwards entry cell).symm
  exact adopted.congr (fun time _ _ => (coefficient_reverse backwards entry cell time).symm)

/-- Materialize the missing genuine backward views from the same complete forward source observation.

The original reverse-parameter operation supplies the programs, and the
original restriction operation supplies their swapped physical intervals.
Their heads, reversed occurrence word and two whole folds are computed once
from these retained rows. No negated reading or scanner count is supplied.
-/
def prepare (actual : Observation original sources count countOriginal) : Reversed actual :=
  let programs := CellPrograms.reverseProgramRows
    (first := fun entry => point (initial original sources entry))
    (last := fun entry => point (terminal original sources entry)) (partitions := actual.chords.partitions)
    actual.programRows.programs
  let physical := CellPrograms.reversePhysicalRows
    (first := fun entry => point (initial original sources entry))
    (last := fun entry => point (terminal original sources entry)) (partitions := actual.chords.partitions)
    actual.programRows.physical
  let heads := CellPrograms.programHeadRows (partitions := actual.chords.partitions) programs
  have headsOriginal (entry : Fin entries.length) (cell : Fin (actual.chords.partitions.get entry).count) :
      (heads.get entry) cell = ((programs.get entry) cell).output :=
    CellPrograms.programHeadRows_get (partitions := actual.chords.partitions) programs entry cell
  let occurrences := actual.summary.occurrences.reverse
  let folds := CellPrograms.wordFolds (partitions := actual.chords.partitions) programs heads occurrences
  ⟨programs, physical, heads, occurrences, folds,
    ⟨rfl, rfl, headsOriginal, rfl,
      CellPrograms.wordFolds_output (partitions := actual.chords.partitions) programs heads headsOriginal occurrences,
      CellPrograms.wordFolds_geometric (partitions := actual.chords.partitions) programs heads occurrences⟩⟩

end Reversed

end Purelib.Geometry.Rational.Polygon.Turning.Realization.Sources.Observation
