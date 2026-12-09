module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Prefix
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Period
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Sample
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Output
import Purelib.Data.Vector.Dependent
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Projective.Homography.Parameter

/-!
# Retained cell banks on affine source words

Every row is the same already admitted radial cell bank. Structural views
retain its original matrices, preparations, programs and completed heads
for the operational comparison with one original canonical period source.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.CellPrograms

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Projective.Homography

variable {count : Nat} {parameter : Rational} {curves : VectorData RationalCurve count}
variable {first last : Fin count → Canonical}
variable {partitions : DependentVector fun entry : Fin count => AxisPartition 0 1 (cuts (first entry) (last entry))}
variable (rows : DependentVector fun entry : Fin count =>
  CellPrograms (curves entry) (first entry) (last entry) parameter (partitions.get entry))

/-- Retain the same stored radial matrices in their original ordered cell-bank rows. -/
def matrixRows :
    DependentVector fun entry : Fin count => VectorData (Matrix2 Rational) (partitions.get entry).count :=
  rows.map fun _ row _ => matrices row

/-- Each materialized row reads the same radial matrices view of its original cell bank. -/
theorem matrixRows_get (entry : Fin count) :
    (matrixRows rows).get entry = matrices (rows.get entry) :=
  DependentVector.map_get _ _ entry

/-- Retain the same stored restricted matrices in their original ordered cell-bank rows. -/
def restrictionRows :
    DependentVector fun entry : Fin count => VectorData (Matrix2 Rational) (partitions.get entry).count :=
  rows.map fun _ row _ => restrictions row

/-- Each materialized row reads the same restricted matrices view of its original cell bank. -/
theorem restrictionRows_get (entry : Fin count) :
    (restrictionRows rows).get entry = restrictions (rows.get entry) :=
  DependentVector.map_get _ _ entry

/-- Retain the same stored radial floors in their original ordered cell-bank rows. -/
def minimumRows :
    DependentVector fun entry : Fin count => VectorData Rational (partitions.get entry).count :=
  rows.map fun _ row _ => minima row

/-- Each materialized row reads the same radial floors view of its original cell bank. -/
theorem minimumRows_get (entry : Fin count) :
    (minimumRows rows).get entry = minima (rows.get entry) :=
  DependentVector.map_get _ _ entry

/-- Retain the same stored physical preparations in their original ordered cell-bank rows. -/
def physicalRows :
    DependentVector fun entry : Fin count => DependentVector fun cell : Fin (partitions.get entry).count =>
      Prepared (curves entry) (cellAt (partitions.get entry) cell).lower (cellAt (partitions.get entry) cell).upper :=
  rows.map fun _ row _ => physicals row

/-- Each materialized row reads the same physical preparations view of its original cell bank. -/
theorem physicalRows_get (entry : Fin count) :
    (physicalRows rows).get entry = physicals (rows.get entry) :=
  DependentVector.map_get _ _ entry

/-- Retain the same stored admitted programs in their original ordered cell-bank rows. -/
def programRows :
    DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count :=
  rows.map fun _ row _ => programs row

/-- Each materialized row reads the same admitted programs view of its original cell bank. -/
theorem programRows_get (entry : Fin count) :
    (programRows rows).get entry = programs (rows.get entry) :=
  DependentVector.map_get _ _ entry

/-- Retain the same stored completed heads in their original ordered cell-bank rows. -/
def headRows :
    DependentVector fun entry : Fin count => VectorData CoherentNamed (partitions.get entry).count :=
  rows.map fun _ row _ => heads row

/-- Each materialized row reads the same completed heads view of its original cell bank. -/
theorem headRows_get (entry : Fin count) :
    (headRows rows).get entry = heads (rows.get entry) :=
  DependentVector.map_get _ _ entry

/-- Materialize original projected preparations beside the same supplied retained matrix rows.

Each complete stored preparation is transported by its genuine matrix
readback. The structural callback uses the exact source-row identity; no
projection, derivative bank, scan or program is reconstructed.
-/
def projectionRows
    (supplied : DependentVector fun entry : Fin count => VectorData (Matrix2 Rational) (partitions.get entry).count)
    (retained : ∀ entry cell, (supplied.get entry) cell = matrix (rows.get entry) cell) :
    DependentVector fun entry : Fin count => DependentVector fun cell : Fin (partitions.get entry).count =>
      Prepared (project (curves entry) ((supplied.get entry) cell))
        (cellAt (partitions.get entry) cell).lower (cellAt (partitions.get entry) cell).upper :=
  rows.map fun entry row original => projections row (supplied.get entry) fun cell =>
    (retained entry cell).trans (congrArg (fun actual => matrix actual cell) original.symm)

/-- Each projected row retains its original preparations along the supplied exact matrix identities. -/
theorem projectionRows_get
    (supplied : DependentVector fun entry : Fin count => VectorData (Matrix2 Rational) (partitions.get entry).count)
    (retained : ∀ entry cell, (supplied.get entry) cell = matrix (rows.get entry) cell) (entry : Fin count) :
    (projectionRows rows supplied retained).get entry =
      projections (rows.get entry) (supplied.get entry) (retained entry) :=
  DependentVector.map_get _ _ entry

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Data.List
open Diamond.Source.Primitive

/-- Fold saved program pointers and completed heads in their exact original cell-occurrence order.

The two retained readings share the same signed word occurrences. The
output fold consumes the supplied heads; its geometric partner consumes the
supplied programs without rebuilding a source, preparation or scanner.
-/
@[inline] def wordFolds
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count)
    (heads : DependentVector fun entry : Fin count => VectorData CoherentNamed (partitions.get entry).count)
    (occurrences : List (CellOccurrence (point := id) (starts := first) (finishes := last) partitions)) :
    CoherentNamed × GeometricApproximation :=
  (Sum.sumList (occurrences.map fun occurrence => (heads.get occurrence.1) occurrence.2),
    RefinementProgram.geometricSum (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2))

/-- The retained output fold is exactly the same ordered supplied-head sum. -/
private theorem wordFolds_heads_readback
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count)
    (heads : DependentVector fun entry : Fin count => VectorData CoherentNamed (partitions.get entry).count)
    (occurrences : List (CellOccurrence (point := id) (starts := first) (finishes := last) partitions)) :
    (wordFolds (partitions := partitions) programs heads occurrences).1 =
      Sum.sumList (occurrences.map fun occurrence => (heads.get occurrence.1) occurrence.2) := rfl

/-- Read the same opaque retained heads fold without replaying its constructor. -/
theorem wordFolds_heads
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count)
    (heads : DependentVector fun entry : Fin count => VectorData CoherentNamed (partitions.get entry).count)
    (occurrences : List (CellOccurrence (point := id) (starts := first) (finishes := last) partitions)) :
    (wordFolds (partitions := partitions) programs heads occurrences).1 =
      Sum.sumList (occurrences.map fun occurrence => (heads.get occurrence.1) occurrence.2) :=
  wordFolds_heads_readback programs heads occurrences

/-- Genuine per-head output identities identify the saved whole fold with the original program-output sum. -/
theorem wordFolds_output
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count)
    (heads : DependentVector fun entry : Fin count => VectorData CoherentNamed (partitions.get entry).count)
    (retained : ∀ entry cell, (heads.get entry) cell = ((programs.get entry) cell).output)
    (occurrences : List (CellOccurrence (point := id) (starts := first) (finishes := last) partitions)) :
    (wordFolds (partitions := partitions) programs heads occurrences).1 = RefinementProgram.outputSum
      (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2) := by
  rewrite [wordFolds_heads, RefinementProgram.outputSum_eq_sumList, Map.map_map]
  apply congrArg Sum.sumList
  exact Map.map_congr_left (fun occurrence _ => retained occurrence.1 occurrence.2)

/-- The retained geometric fold reads exactly the same ordered original program pointers. -/
private theorem wordFolds_geometric_readback
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count)
    (heads : DependentVector fun entry : Fin count => VectorData CoherentNamed (partitions.get entry).count)
    (occurrences : List (CellOccurrence (point := id) (starts := first) (finishes := last) partitions)) :
    (wordFolds (partitions := partitions) programs heads occurrences).2 = RefinementProgram.geometricSum
      (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2) := rfl

/-- Read the same opaque retained geometric fold without replaying its constructor. -/
theorem wordFolds_geometric
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count)
    (heads : DependentVector fun entry : Fin count => VectorData CoherentNamed (partitions.get entry).count)
    (occurrences : List (CellOccurrence (point := id) (starts := first) (finishes := last) partitions)) :
    (wordFolds (partitions := partitions) programs heads occurrences).2 = RefinementProgram.geometricSum
      (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2) :=
  wordFolds_geometric_readback programs heads occurrences

open Diamond.Source
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Topology.Chain
open Purelib.Integration
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {Vertex : Type}

/-- The complete original cached-word comparison family at its exact finite dimension.

The alias retains every original geometry, admission and observation field.
Only its dimension is transported by the retained count equality; no
program, path, endpoint or scan is reconstructed by that transport.
-/
private def OutputFamily (count : Nat) :=
  ∀ {parameter : Rational} {Vertex : Type} (canonical : Diamond.Source parameter)
    (period : CertifiedProgram.Program periodOperations) (_ : period = canonical.periodProgram)
    (point : Vertex → Canonical) (starts finishes : Fin count → Vertex)
    (curves : VectorData RationalCurve count)
    (_ : ∀ entry, curves entry = segment (point (starts entry)) (point (finishes entry)))
    (whole : DependentVector fun entry : Fin count => Prepared (curves entry) 0 1)
    (comparisons : DependentVector fun entry : Fin count => Path.Winding.Comparison (whole.get entry).edge parameter)
    (partitions : DependentVector fun entry : Fin count =>
      AxisPartition 0 1 (cuts (point (starts entry)) (point (finishes entry))))
    (matrices restricted : DependentVector fun entry : Fin count => VectorData (Matrix2 Rational)
      (partitions.get entry).count)
    (minimum : DependentVector fun entry : Fin count => VectorData Rational (partitions.get entry).count)
    (cells : DependentVector fun entry : Fin count =>
      CellPrograms (curves entry) (point (starts entry)) (point (finishes entry)) parameter (partitions.get entry))
    (_ : ∀ entry, matrices.get entry = (matrixRows cells).get entry)
    (_ : ∀ entry, restricted.get entry = (restrictionRows cells).get entry)
    (_ : ∀ entry, minimum.get entry = (minimumRows cells).get entry)
    (physical : DependentVector fun entry : Fin count => DependentVector fun cell : Fin (partitions.get entry).count =>
      Prepared (curves entry) (cellAt (partitions.get entry) cell).lower (cellAt (partitions.get entry) cell).upper)
    (_ : DependentVector fun entry : Fin count => DependentVector fun cell : Fin (partitions.get entry).count =>
      Prepared (project (curves entry) ((matrices.get entry) cell))
        (cellAt (partitions.get entry) cell).lower (cellAt (partitions.get entry) cell).upper)
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count)
    (_ : ∀ entry, physical.get entry = (physicalRows cells).get entry)
    (_ : ∀ entry, programs.get entry = (programRows cells).get entry)
    {word : List (Fin count)} {first last : Vertex}
    (_ : PathBoundary.PathEndpoints starts finishes word first last)
    (occurrences : List (CellOccurrence partitions)) (_ : occurrences = wordCells partitions word)
    (geometric : GeometricApproximation)
    (_ : geometric = RefinementProgram.geometricSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (firstPhase lastPhase : Direction parameter)
    (initial : Endpoint.Prefix canonical firstPhase) (terminal : Endpoint.Prefix canonical lastPhase)
    (_ : (⟨(point first).re, (point first).im⟩ : Pair Rational parameter) ≠ 0)
    (_ : (⟨(point last).re, (point last).im⟩ : Pair Rational parameter) ≠ 0)
    (_ : firstPhase.value = Direction.normalizedPair ⟨(point first).re, (point first).im⟩)
    (_ : lastPhase.value = Direction.normalizedPair ⟨(point last).re, (point last).im⟩)
    (firstRaw lastRaw periodFold firstFold lastFold : CoherentNamed × GeometricApproximation)
    (_ : firstRaw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences initial.quadrant).map (Endpoint.program canonical initial.program)))
    (_ : lastRaw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences terminal.quadrant).map (Endpoint.program canonical terminal.program)))
    (_ : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (_ : firstFold = Endpoint.ofFolds initial.quadrant initial.time firstRaw periodFold)
    (_ : lastFold = Endpoint.ofFolds terminal.quadrant terminal.time lastRaw periodFold)
    (heads : DependentVector fun entry : Fin count => VectorData CoherentNamed (partitions.get entry).count)
    (_ : ∀ entry, heads.get entry = (headRows cells).get entry)
    (quarterOutputs : VectorData CoherentNamed 4)
    (_ : ∀ entry, quarterOutputs entry = (canonical.programs entry).output)
    (firstOutput lastOutput : CoherentNamed)
    (_ : firstOutput = initial.program.output)
    (_ : lastOutput = terminal.program.output)
    (sourceOutput : CoherentNamed)
    (_ : sourceOutput = RefinementProgram.outputSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (_ : firstRaw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences initial.quadrant).map (Endpoint.program canonical initial.program)))
    (_ : lastRaw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences terminal.quadrant).map (Endpoint.program canonical terminal.program)))
    (_ : periodFold.1 = RefinementProgram.outputSum canonical.word),
    NamedEquivalent sourceOutput.name
      (CoherentNamed.add
        (Purelib.Approximation.Gaussian.Coherent.Additive.subtractName lastFold.1 firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (wordCrossings comparisons word : Canonical))
          periodFold.1)).name

/-- Read the original cached cell-row comparison into the operational source comparison with the same canonical period.

The supplied row views retain their exact constructors. Their original
admissions and head readbacks discharge the physical source conditions;
actual endpoint prefixes and the independent ordered scanner determine the
endpoint residual and full signed period multiplicity.
-/
private def wordOutput (canonical : Diamond.Source parameter)
    (period : CertifiedProgram.Program periodOperations) (period_original : period = canonical.periodProgram)
    (point : Vertex → Canonical) (starts finishes : Fin count → Vertex)
    (curves : VectorData RationalCurve count)
    (curves_original : ∀ entry, curves entry = segment (point (starts entry)) (point (finishes entry)))
    (whole : DependentVector fun entry : Fin count => Prepared (curves entry) 0 1)
    (comparisons : DependentVector fun entry : Fin count => Path.Winding.Comparison (whole.get entry).edge parameter)
    (partitions : DependentVector fun entry : Fin count =>
      AxisPartition 0 1 (cuts (point (starts entry)) (point (finishes entry))))
    (matrices restricted : DependentVector fun entry : Fin count => VectorData (Matrix2 Rational)
      (partitions.get entry).count)
    (minimum : DependentVector fun entry : Fin count => VectorData Rational (partitions.get entry).count)
    (cells : DependentVector fun entry : Fin count =>
      CellPrograms (curves entry) (point (starts entry)) (point (finishes entry)) parameter (partitions.get entry))
    (matricesRetained : ∀ entry, matrices.get entry = (matrixRows cells).get entry)
    (restrictedRetained : ∀ entry, restricted.get entry = (restrictionRows cells).get entry)
    (minimumRetained : ∀ entry, minimum.get entry = (minimumRows cells).get entry)
    (physical : DependentVector fun entry : Fin count => DependentVector fun cell : Fin (partitions.get entry).count =>
      Prepared (curves entry) (cellAt (partitions.get entry) cell).lower (cellAt (partitions.get entry) cell).upper)
    (projected : DependentVector fun entry : Fin count => DependentVector fun cell : Fin (partitions.get entry).count =>
      Prepared (project (curves entry) ((matrices.get entry) cell))
        (cellAt (partitions.get entry) cell).lower (cellAt (partitions.get entry) cell).upper)
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count)
    (physicalRetained : ∀ entry, physical.get entry = (physicalRows cells).get entry)
    (programsRetained : ∀ entry, programs.get entry = (programRows cells).get entry)
    {word : List (Fin count)} {first last : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word first last)
    (occurrences : List (CellOccurrence partitions)) (occurrences_original : occurrences = wordCells partitions word)
    (geometric : GeometricApproximation)
    (geometric_original : geometric = RefinementProgram.geometricSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (firstPhase lastPhase : Direction parameter)
    (initial : Endpoint.Prefix canonical firstPhase) (terminal : Endpoint.Prefix canonical lastPhase)
    (firstNonzero : (⟨(point first).re, (point first).im⟩ : Pair Rational parameter) ≠ 0)
    (lastNonzero : (⟨(point last).re, (point last).im⟩ : Pair Rational parameter) ≠ 0)
    (first_original : firstPhase.value = Direction.normalizedPair ⟨(point first).re, (point first).im⟩)
    (last_original : lastPhase.value = Direction.normalizedPair ⟨(point last).re, (point last).im⟩)
    (firstRaw lastRaw periodFold firstFold lastFold : CoherentNamed × GeometricApproximation)
    (firstRaw_original : firstRaw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences initial.quadrant).map (Endpoint.program canonical initial.program)))
    (lastRaw_original : lastRaw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences terminal.quadrant).map (Endpoint.program canonical terminal.program)))
    (periodGeometric_original : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (firstFold_original : firstFold = Endpoint.ofFolds initial.quadrant initial.time firstRaw periodFold)
    (lastFold_original : lastFold = Endpoint.ofFolds terminal.quadrant terminal.time lastRaw periodFold)
    (heads : DependentVector fun entry : Fin count => VectorData CoherentNamed (partitions.get entry).count)
    (headsRetained : ∀ entry, heads.get entry = (headRows cells).get entry)
    (quarterOutputs : VectorData CoherentNamed 4)
    (quarters_original : ∀ entry, quarterOutputs entry = (canonical.programs entry).output)
    (firstOutput lastOutput : CoherentNamed)
    (firstOutput_original : firstOutput = initial.program.output)
    (lastOutput_original : lastOutput = terminal.program.output)
    (sourceOutput : CoherentNamed)
    (sourceOutput_original : sourceOutput = RefinementProgram.outputSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (firstRaw_output : firstRaw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences initial.quadrant).map (Endpoint.program canonical initial.program)))
    (lastRaw_output : lastRaw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences terminal.quadrant).map (Endpoint.program canonical terminal.program)))
    (periodOutput_original : periodFold.1 = RefinementProgram.outputSum canonical.word) :
    NamedEquivalent sourceOutput.name
      (CoherentNamed.add
        (Purelib.Approximation.Gaussian.Coherent.Additive.subtractName lastFold.1 firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (wordCrossings comparisons word : Canonical))
          periodFold.1)).name := by
  have matricesOriginal entry cell : (matrices.get entry) cell = parameterMatrix
      (quadrant (point (starts entry)) (point (finishes entry)) (cellAt (partitions.get entry) cell))
      (point (starts entry)) (point (finishes entry)) := by
    rewrite [matricesRetained entry, matrixRows_get]
    exact matrices_original (cells.get entry) cell
  have restrictedOriginal entry cell : (restricted.get entry) cell = Parameter.restrict ((matrices.get entry) cell)
      (cellAt (partitions.get entry) cell).lower (cellAt (partitions.get entry) cell).upper := by
    rewrite [restrictedRetained entry, restrictionRows_get, matricesRetained entry, matrixRows_get]
    exact restrictions_original (cells.get entry) cell
  have minimumOriginal entry cell : (minimum.get entry) cell = floor
      (quadrant (point (starts entry)) (point (finishes entry)) (cellAt (partitions.get entry) cell))
      (point (starts entry)) (point (finishes entry)) (cellAt (partitions.get entry) cell) := by
    rewrite [minimumRetained entry, minimumRows_get]
    exact minima_original (cells.get entry) cell
  have admitted entry cell : ((programs.get entry) cell).Admits
      (((physical.get entry).get cell).turningCoefficient parameter) := by
    rewrite [programsRetained entry, programRows_get, physicalRetained entry, physicalRows_get]
    exact programs_admitted (cells.get entry) cell
  have headsOriginal (occurrence : CellOccurrence partitions) : (heads.get occurrence.1) occurrence.2 =
      ((programs.get occurrence.1) occurrence.2).output := by
    rewrite [headsRetained occurrence.1, headRows_get, programsRetained occurrence.1, programRows_get]
    exact heads_original (cells.get occurrence.1) occurrence.2
  exact Diamond.Source.Primitive.word_output_equivalent_of_prefixes canonical period period_original point starts
    finishes curves curves_original whole comparisons partitions matrices restricted minimum matricesOriginal
    restrictedOriginal minimumOriginal physical projected programs admitted path occurrences occurrences_original
    geometric geometric_original firstPhase lastPhase initial terminal firstNonzero lastNonzero first_original
    last_original firstRaw lastRaw periodFold firstFold lastFold firstRaw_original lastRaw_original
    periodGeometric_original firstFold_original lastFold_original
    (fun occurrence => (heads.get occurrence.1) occurrence.2) headsOriginal quarterOutputs quarters_original
    firstOutput lastOutput firstOutput_original lastOutput_original sourceOutput sourceOutput_original
    firstRaw_output lastRaw_output periodOutput_original

/-- Adopt genuine saved cell rows into the operational source comparison with the same canonical period.

One supplied actual count and its true dimension equation retain the complete
comparison function. The supplied row views retain their exact constructors. Their original
admissions and head readbacks discharge the physical source conditions;
actual endpoint prefixes and the independent ordered scanner determine the
endpoint residual and full signed period multiplicity.
-/
def word_output_equivalent_of_prefixes
    (materialized : Nat) (countOriginal : materialized = count)
    (canonical : Diamond.Source parameter)
    (period : CertifiedProgram.Program periodOperations) (period_original : period = canonical.periodProgram)
    (point : Vertex → Canonical) (starts finishes : Fin count → Vertex)
    (curves : VectorData RationalCurve count)
    (curves_original : ∀ entry, curves entry = segment (point (starts entry)) (point (finishes entry)))
    (whole : DependentVector fun entry : Fin count => Prepared (curves entry) 0 1)
    (comparisons : DependentVector fun entry : Fin count => Path.Winding.Comparison (whole.get entry).edge parameter)
    (partitions : DependentVector fun entry : Fin count =>
      AxisPartition 0 1 (cuts (point (starts entry)) (point (finishes entry))))
    (matrices restricted : DependentVector fun entry : Fin count => VectorData (Matrix2 Rational)
      (partitions.get entry).count)
    (minimum : DependentVector fun entry : Fin count => VectorData Rational (partitions.get entry).count)
    (cells : DependentVector fun entry : Fin count =>
      CellPrograms (curves entry) (point (starts entry)) (point (finishes entry)) parameter (partitions.get entry))
    (matricesRetained : ∀ entry, matrices.get entry = (matrixRows cells).get entry)
    (restrictedRetained : ∀ entry, restricted.get entry = (restrictionRows cells).get entry)
    (minimumRetained : ∀ entry, minimum.get entry = (minimumRows cells).get entry)
    (physical : DependentVector fun entry : Fin count => DependentVector fun cell : Fin (partitions.get entry).count =>
      Prepared (curves entry) (cellAt (partitions.get entry) cell).lower (cellAt (partitions.get entry) cell).upper)
    (projected : DependentVector fun entry : Fin count => DependentVector fun cell : Fin (partitions.get entry).count =>
      Prepared (project (curves entry) ((matrices.get entry) cell))
        (cellAt (partitions.get entry) cell).lower (cellAt (partitions.get entry) cell).upper)
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count)
    (physicalRetained : ∀ entry, physical.get entry = (physicalRows cells).get entry)
    (programsRetained : ∀ entry, programs.get entry = (programRows cells).get entry)
    {word : List (Fin count)} {first last : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word first last)
    (occurrences : List (CellOccurrence partitions)) (occurrences_original : occurrences = wordCells partitions word)
    (geometric : GeometricApproximation)
    (geometric_original : geometric = RefinementProgram.geometricSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (firstPhase lastPhase : Direction parameter)
    (initial : Endpoint.Prefix canonical firstPhase) (terminal : Endpoint.Prefix canonical lastPhase)
    (firstNonzero : (⟨(point first).re, (point first).im⟩ : Pair Rational parameter) ≠ 0)
    (lastNonzero : (⟨(point last).re, (point last).im⟩ : Pair Rational parameter) ≠ 0)
    (first_original : firstPhase.value = Direction.normalizedPair ⟨(point first).re, (point first).im⟩)
    (last_original : lastPhase.value = Direction.normalizedPair ⟨(point last).re, (point last).im⟩)
    (firstRaw lastRaw periodFold firstFold lastFold : CoherentNamed × GeometricApproximation)
    (firstRaw_original : firstRaw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences initial.quadrant).map (Endpoint.program canonical initial.program)))
    (lastRaw_original : lastRaw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences terminal.quadrant).map (Endpoint.program canonical terminal.program)))
    (periodGeometric_original : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (firstFold_original : firstFold = Endpoint.ofFolds initial.quadrant initial.time firstRaw periodFold)
    (lastFold_original : lastFold = Endpoint.ofFolds terminal.quadrant terminal.time lastRaw periodFold)
    (heads : DependentVector fun entry : Fin count => VectorData CoherentNamed (partitions.get entry).count)
    (headsRetained : ∀ entry, heads.get entry = (headRows cells).get entry)
    (quarterOutputs : VectorData CoherentNamed 4)
    (quarters_original : ∀ entry, quarterOutputs entry = (canonical.programs entry).output)
    (firstOutput lastOutput : CoherentNamed)
    (firstOutput_original : firstOutput = initial.program.output)
    (lastOutput_original : lastOutput = terminal.program.output)
    (sourceOutput : CoherentNamed)
    (sourceOutput_original : sourceOutput = RefinementProgram.outputSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (firstRaw_output : firstRaw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences initial.quadrant).map (Endpoint.program canonical initial.program)))
    (lastRaw_output : lastRaw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences terminal.quadrant).map (Endpoint.program canonical terminal.program)))
    (periodOutput_original : periodFold.1 = RefinementProgram.outputSum canonical.word) :
    NamedEquivalent sourceOutput.name
      (CoherentNamed.add
        (Purelib.Approximation.Gaussian.Coherent.Additive.subtractName lastFold.1 firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (wordCrossings comparisons word : Canonical))
          periodFold.1)).name := by
  let actual : OutputFamily materialized := @wordOutput materialized
  let retained : OutputFamily count := Eq.ndrec (motive := OutputFamily) actual countOriginal
  exact retained canonical period period_original point starts finishes curves curves_original
    whole comparisons partitions
    matrices restricted minimum cells matricesRetained restrictedRetained minimumRetained physical projected programs
    physicalRetained programsRetained path occurrences occurrences_original geometric geometric_original firstPhase
    lastPhase initial terminal firstNonzero lastNonzero first_original last_original firstRaw lastRaw periodFold
    firstFold lastFold firstRaw_original lastRaw_original periodGeometric_original firstFold_original lastFold_original
    heads headsRetained quarterOutputs quarters_original firstOutput lastOutput firstOutput_original
    lastOutput_original sourceOutput sourceOutput_original firstRaw_output lastRaw_output periodOutput_original

/-- Retain every genuine parameter-reversed program by one structural traversal of the same source rows.

The dimension and cell bounds remain those of the supplied original rows.
Each missing reversed producer is built once from its actual source pointer;
no partition, curve, preparation, scan or output is constructed.
-/
def reverseProgramRows
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count) :
    DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count :=
  programs.map fun _ row _ => Purelib.Data.Vector.map RefinementProgram.reverseParameter row

/-- Each reversed row entry retains the exact original parameter-reversal constructor. -/
theorem reverseProgramRows_get
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count)
    (entry : Fin count) (cell : Fin (partitions.get entry).count) :
    ((reverseProgramRows programs).get entry) cell = ((programs.get entry) cell).reverseParameter := by
  rewrite [show (reverseProgramRows programs).get entry =
    Purelib.Data.Vector.map RefinementProgram.reverseParameter (programs.get entry) from
      DependentVector.map_get _ _ entry]
  exact Purelib.Data.Vector.Basic.map_apply _ _ cell

/-- Retain the missing output heads of the same supplied program rows by their original structural spines.

Every actual supplied program pointer produces one completed head. Repeated
word occurrences subsequently reuse those same heads; row dimensions are
read from their stored spines rather than regenerated from chart indices.
-/
def programHeadRows
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count) :
    DependentVector fun entry : Fin count => VectorData CoherentNamed (partitions.get entry).count :=
  programs.map fun _ row _ => Purelib.Data.Vector.map (fun program => program.output) row

/-- Every stored row head is the output of its same supplied original program pointer. -/
theorem programHeadRows_get
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count)
    (entry : Fin count) (cell : Fin (partitions.get entry).count) :
    ((programHeadRows programs).get entry) cell = ((programs.get entry) cell).output := by
  rewrite [show (programHeadRows programs).get entry =
    Purelib.Data.Vector.map (fun program => program.output) (programs.get entry) from
      DependentVector.map_get _ _ entry]
  exact Purelib.Data.Vector.Basic.map_apply _ _ cell

/-- The complete backward word retains genuine original parameter-reversed programs in reverse occurrence order. -/
theorem reverseProgramRows_word
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count)
    (word : List (CellOccurrence (point := id) (starts := first) (finishes := last) partitions)) :
    word.reverse.map (fun occurrence => ((reverseProgramRows programs).get occurrence.1) occurrence.2) =
      RefinementProgram.reverseWord (word.map (fun occurrence => (programs.get occurrence.1) occurrence.2)) := by
  rewrite [RefinementProgram.reverseWord_eq, ← Purelib.Data.List.Reverse.map_reverse,
    Purelib.Data.List.Map.map_map]
  exact Purelib.Data.List.Map.map_congr_left (fun occurrence _ =>
    reverseProgramRows_get programs occurrence.1 occurrence.2)

/-- Genuine reversal admits the original retained coefficient at the complementary physical cell parameter. -/
theorem reverseProgramRows_admitted
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count)
    (coefficient : CellOccurrence (point := id) (starts := first) (finishes := last) partitions → Rational → Canonical)
    (admitted : ∀ occurrence, ((programs.get occurrence.1) occurrence.2).Admits (coefficient occurrence))
    (occurrence : CellOccurrence (point := id) (starts := first) (finishes := last) partitions) :
    (((reverseProgramRows programs).get occurrence.1) occurrence.2).Admits
      (fun time => -(coefficient occurrence (1 - time))) := by
  rewrite [reverseProgramRows_get]
  exact (admitted occurrence).reverseParameter

/-- The same reversed row word negates its supplied source observation with both original head banks and whole folds.

Only genuine parameter reversal is assumed entrywise. The two supplied
geometric streams and head/output readbacks connect exact finite samples
to the same retained numeric observations; no winding or source comparison
is supplied as an input.
-/
def reversed_output_ofObservations
    (programs backwards : DependentVector fun entry : Fin count =>
      VectorData RefinementProgram (partitions.get entry).count)
    (backwardsOriginal : ∀ entry, backwards.get entry = (reverseProgramRows programs).get entry)
    (heads reverseHeads : DependentVector fun entry : Fin count =>
      VectorData CoherentNamed (partitions.get entry).count)
    (headsOriginal : ∀ occurrence : CellOccurrence (point := id) (starts := first) (finishes := last) partitions,
      (heads.get occurrence.1) occurrence.2 = ((programs.get occurrence.1) occurrence.2).output)
    (reverseHeadsOriginal : ∀ occurrence : CellOccurrence (point := id) (starts := first) (finishes := last) partitions,
      (reverseHeads.get occurrence.1) occurrence.2 = ((backwards.get occurrence.1) occurrence.2).output)
    (word backwardsWord :
      List (CellOccurrence (point := id) (starts := first) (finishes := last) partitions))
    (backwardsWordOriginal : backwardsWord = word.reverse)
    (sourceOutput targetOutput : CoherentNamed) (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceOutputOriginal : sourceOutput = RefinementProgram.outputSum
      (word.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (targetOutputOriginal : targetOutput = RefinementProgram.outputSum
      (backwardsWord.map (fun occurrence => (backwards.get occurrence.1) occurrence.2)))
    (sourceGeometricOriginal : sourceGeometric = RefinementProgram.geometricSum
      (word.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (targetGeometricOriginal : targetGeometric = RefinementProgram.geometricSum
      (backwardsWord.map (fun occurrence => (backwards.get occurrence.1) occurrence.2))) :
    NamedEquivalent targetOutput.name (CoherentNamed.neg sourceOutput).name :=
  RefinementProgram.outputSum_reverseParameter_ofObservations
    (fun occurrence => (programs.get occurrence.1) occurrence.2)
    (fun occurrence => (backwards.get occurrence.1) occurrence.2)
    (fun occurrence => (congrArg (fun row => row occurrence.2) (backwardsOriginal occurrence.1)).trans
      (reverseProgramRows_get programs occurrence.1 occurrence.2))
    (fun occurrence => (heads.get occurrence.1) occurrence.2)
    (fun occurrence => (reverseHeads.get occurrence.1) occurrence.2)
    headsOriginal reverseHeadsOriginal word backwardsWord backwardsWordOriginal
    sourceOutput targetOutput sourceGeometric targetGeometric
    sourceOutputOriginal targetOutputOriginal sourceGeometricOriginal targetGeometricOriginal

/-- Retain each missing backward physical preparation from the same original curve and swapped cell interval.

Both structural maps follow the supplied actual physical rows. The same
retained partition is read once per row and its actual cell once per entry;
original restriction retains the supplied curve and differential parents.
-/
def reversePhysicalRows
    (physical : DependentVector fun entry : Fin count => DependentVector fun cell : Fin (partitions.get entry).count =>
      Prepared (curves entry) (cellAt (partitions.get entry) cell).lower (cellAt (partitions.get entry) cell).upper) :
    DependentVector fun entry : Fin count => DependentVector fun cell : Fin (partitions.get entry).count =>
      Prepared (curves entry) (cellAt (partitions.get entry) cell).upper (cellAt (partitions.get entry) cell).lower :=
  physical.map fun entry row _ =>
    let actual := partitions.get entry
    row.map fun index prepared _ =>
      let cell := cellAt actual index
      prepared.restrict cell.upper cell.lower

/-- The same stored backward preparation is the original restriction at the actual swapped physical endpoints. -/
theorem reversePhysicalRows_get
    (physical : DependentVector fun entry : Fin count => DependentVector fun cell : Fin (partitions.get entry).count =>
      Prepared (curves entry) (cellAt (partitions.get entry) cell).lower (cellAt (partitions.get entry) cell).upper)
    (entry : Fin count) (cell : Fin (partitions.get entry).count) :
    ((reversePhysicalRows physical).get entry).get cell =
      ((physical.get entry).get cell).restrict (cellAt (partitions.get entry) cell).upper
        (cellAt (partitions.get entry) cell).lower := by
  rewrite [show (reversePhysicalRows physical).get entry =
    (physical.get entry).map (fun index prepared _ =>
      let span := cellAt (partitions.get entry) index
      prepared.restrict span.upper span.lower) from DependentVector.map_get _ _ entry]
  exact DependentVector.map_get _ _ cell

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.CellPrograms
