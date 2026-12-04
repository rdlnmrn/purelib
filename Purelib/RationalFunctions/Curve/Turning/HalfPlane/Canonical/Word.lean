module

import Purelib.RationalFunctions.Curve.Canonical.Circle.Source.Affine
import Purelib.Geometry.Rational.Plane.Turn.Path.HalfPlane.Quotient
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.Ring

public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical
import Purelib.Data.List.Fold
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Mul

/-!
# Admitted original curve words and their endpoint-period readings

Independent original preparations, scanners and source observations retain
all open endpoint corrections. Their genuine phase meetings telescope the
same chronological word; closure leaves its actual computed crossing multiple,
without imposing winding one or an affine reference-parent representation.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Riemann.Periods
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds

variable {count : Nat} {parameter : Rational}
    {curves : Fin count → RationalCurve} {starts stops : Fin count → Rational}
    (positive : 0 < parameter) (roots : ∀ index, Prepared (curves index) (starts index) (stops index))
    (scans : ∀ index, Comparison (roots index).edge parameter)
    (defined : ∀ index time, (scans index).interval.Contains time → (curves index).denominatorAt time ≠ 0)
    (proper : ∀ index, starts index < stops index)

variable
  {intervals : Fin count → Interval.Bounds}
  {covers : ∀ index, Path.Cover (roots index).edge (intervals index)}
  {leaves : ∀ index, List (Path.Cover.Leaf (roots index).edge)}
  {physical : ∀ index, Fin (leaves index).length → Partition.Interval}
  {rawExpressions : Fin count → RationalPolynomial}
  {floors uppers numeratorFactors : Fin count → Rational}
  (banks : ∀ index, CoverSources (roots index) (intervals index) (covers index) (leaves index)
    (physical index) (rawExpressions index) (floors index) (uppers index) (numeratorFactors index))
  (chords : ∀ index, Chords (banks index) parameter)
  (coverScans : ∀ index, Comparison (roots index).edge parameter)
  (coverIntervals : ∀ index, (coverScans index).interval = intervals index)
  (coverOriginal : ∀ index, covers index = Eq.ndrec (motive := fun span => Path.Cover (roots index).edge span)
    (coverScans index).traversal.cover (coverIntervals index))
  (rootPartials : Fin count → VectorData CoordinatePolynomial 2)
  (rootPartialsOriginal : ∀ index, rootPartials index = (roots index).edge.derivatives)
  (rawOriginal : ∀ index, rawExpressions index = (roots index).turningExpression (rootPartials index) parameter)
  (programs : Fin count → RefinementProgram)
  (admitted : ∀ index, (programs index).Admits ((roots index).turningCoefficient parameter))
  (observations : ∀ index, (programs index).Observation)
  (leafObservations : ∀ index leaf, ((banks index).sources.get leaf).program.Observation)
  (chordPrograms : ∀ index, Fin (leaves index).length → RefinementProgram)
  (chordAdmitted : ∀ index leaf, (chordPrograms index leaf).Admits
    (((chords index).preparations.get leaf).turningCoefficient parameter))
  (chordObservations : ∀ index leaf, (chordPrograms index leaf).Observation)
  (partials : ∀ index, Fin (leaves index).length → Fin 2 → VectorData CoordinatePolynomial 2)
  (partialsOriginal : ∀ index leaf side,
    partials index leaf side = ((chords index).pairedPreparations leaf side).edge.derivatives)
  (pivots transverses pivotDerivatives transverseDerivatives :
    ∀ index, Fin (leaves index).length → Fin 2 → CoordinatePolynomial)
  (pivotsOriginal : ∀ index leaf side, pivots index leaf side = if ((chords index).cell leaf).axis then
    ((chords index).pairedPreparations leaf side).edge.imagPart else
      ((chords index).pairedPreparations leaf side).edge.realPart)
  (transversesOriginal : ∀ index leaf side, transverses index leaf side = if ((chords index).cell leaf).axis then
    DensePolynomial.scale (-1 / parameter) ((chords index).pairedPreparations leaf side).edge.realPart else
      ((chords index).pairedPreparations leaf side).edge.imagPart)
  (pivotDerivativesOriginal : ∀ index leaf side,
    pivotDerivatives index leaf side = Dense.Derivative.derivative (pivots index leaf side))
  (transverseDerivativesOriginal : ∀ index leaf side,
    transverseDerivatives index leaf side = Dense.Derivative.derivative (transverses index leaf side))
  (values : ∀ index leaf side, Quotient.Values (transverses index leaf side) (pivots index leaf side)
    (transverseDerivatives index leaf side) (pivotDerivatives index leaf side)
      ((chords index).pairedIntervals leaf side))
  (radii factors : ∀ index, Fin (leaves index).length → Rational)
  (radiiOriginal : ∀ index leaf, radii index leaf = (values index leaf 0).numeratorBounds.value /
    ((chords index).cell leaf).pivotCertificate.squaredFloor + 1)
  (factorsOriginal : ∀ index leaf, factors index leaf = 1 / (2 * radii index leaf))
  (common : ∀ index, Fin (leaves index).length → RefinementProgram)
  (commonAdmitted : ∀ index leaf, (common index leaf).Admits (fun time =>
    (⟨2 * radii index leaf / (1 + parameter * (-radii index leaf + 2 * radii index leaf * time) ^ 2), 0⟩ : Canonical)))
  (positions : ∀ index, List (Fin (leaves index).length))
  (positionsOriginal : ∀ index, positions index = (chords index).positions)
  (leafFolds : ∀ index, Additive.Sum.ObservedFold (fun leaf => (leafObservations index leaf).output)
    (fun leaf => (leafObservations index leaf).geometric) (positions index))
  (chordFolds : ∀ index, Additive.Sum.ObservedFold (fun leaf => (chordObservations index leaf).output)
    (fun leaf => (chordObservations index leaf).geometric) (positions index))
  (reciprocal : Fin count → Rational)
  (reciprocalOriginal : ∀ index, reciprocal index = (stops index - starts index)⁻¹)
  (normalized : Fin count → List Partition.Interval)
  (occurrences : ∀ index, Fin (normalized index).length → Fin (leaves index).length)
  (inventory : ∀ index, positions index = List.ofFn (occurrences index))
  (normalizedOriginal : ∀ index (leaf : Fin (normalized index).length),
    (normalized index)[leaf.val]'leaf.isLt = Partition.Affine.normalize ⟨starts index, stops index⟩ (reciprocal index)
      (reciprocalOriginal index) (physical index (occurrences index leaf)))
  (leafWords : Fin count → List RefinementProgram)
  (leafWordsOriginal : ∀ index,
    leafWords index = (positions index).map (fun leaf => ((banks index).sources.get leaf).program))
  (parts : ∀ index, DependentVector fun leaf : Fin (leaves index).length =>
    AxisPartition 0 1 (cuts ((chords index).first leaf) ((chords index).last leaf)))
  (radial : ∀ index, DependentVector fun leaf : Fin (leaves index).length =>
    CellPrograms ((chords index).curves leaf) ((chords index).first leaf) ((chords index).last leaf)
      parameter ((parts index).get leaf))
  (tables : ∀ index, CellPrograms.Tables (radial index))
  (cellPrograms : ∀ index, DependentVector fun leaf : Fin (leaves index).length =>
    VectorData RefinementProgram ((parts index).get leaf).count)
  (cellProgramsOriginal : ∀ index leaf,
    (cellPrograms index).get leaf = (CellPrograms.Tables.programs (radial index) (tables index)).get leaf)
  (cellObservations : ∀ index (cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
    (starts := (chords index).first) (finishes := (chords index).last) (parts index)),
      (((cellPrograms index).get cell.1) cell.2).Observation)
  (rowWords : ∀ index, Fin (leaves index).length → List RefinementProgram)
  (rowWordsOriginal : ∀ index leaf, rowWords index leaf = List.ofFn ((cellPrograms index).get leaf))
  (rowFolds : ∀ index leaf, Additive.Sum.ObservedFold (fun cell => (cellObservations index ⟨leaf, cell⟩).output)
    (fun cell => (cellObservations index ⟨leaf, cell⟩).geometric)
      (List.ofFn fun cell : Fin ((parts index).get leaf).count => cell))
  (cells : ∀ index, List (Primitive.CellOccurrence (point := fun point : Canonical => point)
    (starts := (chords index).first) (finishes := (chords index).last) (parts index)))
  (cellsOriginal : ∀ index, cells index = Primitive.wordCells (point := fun point : Canonical => point)
    (starts := (chords index).first) (finishes := (chords index).last) (parts index) (chords index).positions)
  (cellFolds : ∀ index, Additive.Sum.ObservedFold (fun cell => (cellObservations index cell).output)
    (fun cell => (cellObservations index cell).geometric) (cells index))
  (canonical : Source parameter) (periodProgram : CertifiedProgram.Program periodOperations)
  (periodOriginal : periodProgram = canonical.periodProgram)
  (periodView : CoherentNamed × GeometricApproximation)
  (periodOutput : periodView.1 = RefinementProgram.outputSum canonical.word)
  (periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word)
  (initials : ∀ index, Endpoint.Observation canonical periodView (scans index).traversal.initial.direction)
  (terminals : ∀ index, Endpoint.Observation canonical periodView (scans index).traversal.terminal.direction)
  (initialCompared : ∀ index, NamedEquivalent (initials index).fold.1.name
    (PeriodMatrix.geometricNamed (initials index).fold.2).name)
  (terminalCompared : ∀ index, NamedEquivalent (terminals index).fold.1.name
    (PeriodMatrix.geometricNamed (terminals index).fold.2).name)
  (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name)
  (whole : Additive.Sum.ObservedFold (fun index => (observations index).output)
    (fun index => (observations index).geometric) (List.ofFn fun index : Fin count => index))

include positive roots scans defined proper banks chords coverScans coverIntervals coverOriginal
  rootPartials rootPartialsOriginal rawOriginal programs admitted observations leafObservations chordPrograms
  chordAdmitted chordObservations partials partialsOriginal pivots transverses pivotDerivatives transverseDerivatives
  pivotsOriginal transversesOriginal pivotDerivativesOriginal transverseDerivativesOriginal values radii factors
  radiiOriginal factorsOriginal common commonAdmitted positions positionsOriginal leafFolds chordFolds reciprocal
  reciprocalOriginal normalized occurrences inventory normalizedOriginal leafWords leafWordsOriginal parts radial
  tables cellPrograms cellProgramsOriginal cellObservations rowWords rowWordsOriginal rowFolds cells cellsOriginal
  cellFolds canonical periodProgram periodOriginal periodView periodOutput periodGeometric initials terminals
  initialCompared terminalCompared periodCompared whole

/-- Original admitted programme and cover caches give the retained finite word its actual open endpoint reading.

Every original preparation, independent scanner and complete observation
remains an operand. Genuine phase meetings pay the same canonical
endpoint comparisons. Only the existing per-curve readers and finite
endpoint telescope are used; the count is computed from these scanners,
without an affine reference triangle or a desired source comparison.
-/
@[noinline] def admitted_word_reading
    (first last : Fin count) (firstOriginal : first.val = 0) (lastOriginal : last.val + 1 = count)
    (meetings : ∀ left right : Fin count, left.val + 1 = right.val →
      (scans left).traversal.terminal.direction = (scans right).traversal.initial.direction) :
    Endpoint.Reading whole.1 (initials first).fold.1 (terminals last).fold.1 periodView.1
      ((List.ofFn fun index => (scans index).traversal.crossings).foldr Int.add 0) := by
  let readings := DependentVector.ofFn fun index : Fin count =>
    (chords index).admitted_reading_ofObservations positive (coverScans index) (coverIntervals index)
      (coverOriginal index) (scans index) (defined index)
      (proper index) (rootPartials index) (rootPartialsOriginal index) (rawOriginal index)
      (programs index) (admitted index) (observations index) (leafObservations index)
      (chordPrograms index) (chordAdmitted index) (chordObservations index) (partials index) (partialsOriginal index)
      (pivots index) (transverses index) (pivotDerivatives index) (transverseDerivatives index)
      (pivotsOriginal index) (transversesOriginal index) (pivotDerivativesOriginal index)
      (transverseDerivativesOriginal index) (values index) (radii index) (factors index)
      (radiiOriginal index) (factorsOriginal index) (common index) (commonAdmitted index)
      (positions index) (positionsOriginal index) (leafFolds index) (chordFolds index)
      (reciprocal index) (reciprocalOriginal index)
      (normalized index) (occurrences index) (inventory index) (normalizedOriginal index)
      (leafWords index) (leafWordsOriginal index) (parts index) (radial index) (tables index)
      (cellPrograms index) (cellProgramsOriginal index) (cellObservations index) (rowWords index)
      (rowWordsOriginal index) (rowFolds index) (cells index) (cellsOriginal index) (cellFolds index)
      canonical periodProgram periodOriginal periodView periodOutput periodGeometric (initials index)
      (terminals index) (initialCompared index) (terminalCompared index) periodCompared
  have joined (left right : Fin count) (adjacent : left.val + 1 = right.val) :
      NamedEquivalent (terminals left).fold.1.name (initials right).fold.1.name :=
    Endpoint.Observation.equivalent_ofComparisons canonical periodProgram periodOriginal periodView
      periodGeometric _ _ (meetings left right adjacent) (terminals left) (initials right)
      (terminalCompared left) (initialCompared right)
  have outputOriginal : whole.1 = Additive.Sum.sumList (List.ofFn fun index => (observations index).output) :=
    whole.2.2.property.1.trans (congrArg Additive.Sum.sumList OfFn.Basic.map_ofFn)
  exact Endpoint.Reading.ofFn (fun index => (observations index).output)
    (fun index => (initials index).fold.1) (fun index => (terminals index).fold.1) periodView.1
    (fun index => (scans index).traversal.crossings) first last firstOriginal lastOriginal
    (fun index => readings.get index) joined whole.1 outputOriginal

/-- Genuine closure cancels only the endpoint term, retaining the same scanners' computed signed period multiple.

All per-entry readings are derived from actual admitted source caches.
The original endpoint observations pay closure independently. The signed
integer is computed from the same finite scanner bank; closure does not
set it to zero or one, and no winding or source-period equality is an input.
-/
@[noinline] def admitted_word_multiple
    (first last : Fin count) (firstOriginal : first.val = 0) (lastOriginal : last.val + 1 = count)
    (meetings : ∀ left right : Fin count, left.val + 1 = right.val →
      (scans left).traversal.terminal.direction = (scans right).traversal.initial.direction)
    (closed : (scans last).traversal.terminal.direction = (scans first).traversal.initial.direction) :
    NamedEquivalent whole.1.name (Additive.Multiple.intMultiple
      ((List.ofFn fun index => (scans index).traversal.crossings).foldr Int.add 0) periodView.1).name := by
  let reading := admitted_word_reading
    (positive := positive) (roots := roots) (scans := scans) (defined := defined) (proper := proper)
    (banks := banks) (chords := chords) (coverScans := coverScans) (coverIntervals := coverIntervals)
    (coverOriginal := coverOriginal) (rootPartials := rootPartials)
    (rootPartialsOriginal := rootPartialsOriginal) (rawOriginal := rawOriginal) (programs := programs)
    (admitted := admitted) (observations := observations) (leafObservations := leafObservations)
    (chordPrograms := chordPrograms) (chordAdmitted := chordAdmitted) (chordObservations := chordObservations)
    (partials := partials) (partialsOriginal := partialsOriginal) (pivots := pivots) (transverses := transverses)
    (pivotDerivatives := pivotDerivatives) (transverseDerivatives := transverseDerivatives)
    (pivotsOriginal := pivotsOriginal) (transversesOriginal := transversesOriginal)
    (pivotDerivativesOriginal := pivotDerivativesOriginal)
    (transverseDerivativesOriginal := transverseDerivativesOriginal) (values := values) (radii := radii)
    (factors := factors) (radiiOriginal := radiiOriginal) (factorsOriginal := factorsOriginal) (common := common)
    (commonAdmitted := commonAdmitted) (positions := positions) (positionsOriginal := positionsOriginal)
    (leafFolds := leafFolds) (chordFolds := chordFolds) (reciprocal := reciprocal)
    (reciprocalOriginal := reciprocalOriginal) (normalized := normalized) (occurrences := occurrences)
    (inventory := inventory) (normalizedOriginal := normalizedOriginal) (leafWords := leafWords)
    (leafWordsOriginal := leafWordsOriginal) (parts := parts) (radial := radial) (tables := tables)
    (cellPrograms := cellPrograms) (cellProgramsOriginal := cellProgramsOriginal)
    (cellObservations := cellObservations) (rowWords := rowWords) (rowWordsOriginal := rowWordsOriginal)
    (rowFolds := rowFolds) (cells := cells) (cellsOriginal := cellsOriginal) (cellFolds := cellFolds)
    (canonical := canonical) (periodProgram := periodProgram) (periodOriginal := periodOriginal)
    (periodView := periodView) (periodOutput := periodOutput) (periodGeometric := periodGeometric)
    (initials := initials) (terminals := terminals) (initialCompared := initialCompared)
    (terminalCompared := terminalCompared) (periodCompared := periodCompared) (whole := whole)
    first last firstOriginal lastOriginal meetings
  let closure := Endpoint.Observation.equivalent_ofComparisons canonical periodProgram periodOriginal periodView
    periodGeometric _ _ closed (terminals last) (initials first) (terminalCompared last) (initialCompared first)
  let count := (List.ofFn fun index => (scans index).traversal.crossings).foldr Int.add 0
  let retained := Endpoint.Reading.reanchor whole.1 (initials first).fold.1 (terminals last).fold.1
    (initials first).fold.1 (initials first).fold.1 periodView.1 count reading (NamedEquivalent.refl _) closure
  change NamedEquivalent whole.1.name (CoherentNamed.add
    (CoherentNamed.add (initials first).fold.1 (CoherentNamed.neg (initials first).fold.1))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) periodView.1)).name at retained
  let multiple := CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) periodView.1
  have trimmed := (Sum.Congruence.coherentAdd_respects
    (CoherentNamed.add (initials first).fold.1 (CoherentNamed.neg (initials first).fold.1))
    (CoherentNamed.Coherence.exact 0) multiple multiple
    (Neg.coherentAdd_neg_right (initials first).fold.1) (NamedEquivalent.refl _)).trans
      (Add.coherentAdd_zero_left multiple)
  exact retained.trans (trimmed.trans (Additive.Multiple.intMultiple_mul periodView.1 count).symm)

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords

end

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Riemann.Periods
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds

variable {count : Nat} {parameter : Rational}
    {curves : Fin count → RationalCurve} {starts stops : Fin count → Rational}

set_option genInjectivity false in
/-- Retained construction data derive source readings for the same original finite curve word.

The original preparations, independent scanners, programmes, complete
observations, canonical source and whole fold are true indices. Fields
retain only actual cover/chord/quotient/cell/endpoint caches, admissions
and factory equations. No Reading, source-period comparison or desired
integer is stored. The nominal boundary keeps concrete parent types from
expanding through the complete dependent operation at every call site.
-/
structure WordInputs
    (roots : ∀ index, Prepared (curves index) (starts index) (stops index))
    (scans : ∀ index, Comparison (roots index).edge parameter)
    (programs : Fin count → RefinementProgram) (observations : ∀ index, (programs index).Observation)
    (canonical : Source parameter) (periodProgram : CertifiedProgram.Program periodOperations)
    (periodView : CoherentNamed × GeometricApproximation)
    (whole : Additive.Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) (List.ofFn fun index : Fin count => index)) where
  /-- The same actual quadratic parameter is positive. -/
  positive : 0 < parameter
  /-- The original curves have genuine denominator domains on their scanned intervals. -/
  defined : ∀ index time, (scans index).interval.Contains time → (curves index).denominatorAt time ≠ 0
  /-- Every original prepared interval is proper. -/
  proper : ∀ index, starts index < stops index
  /-- The original cover intervals retain their own endpoints. -/
  intervals : Fin count → Interval.Bounds
  /-- The retained positive-pivot covers concern those same original edges. -/
  covers : ∀ index, Path.Cover (roots index).edge (intervals index)
  /-- The original ordered cover-leaf banks. -/
  leaves : ∀ index, List (Path.Cover.Leaf (roots index).edge)
  /-- Each retained leaf keeps its original signed physical interval. -/
  physical : ∀ index, Fin (leaves index).length → Partition.Interval
  /-- The retained raw expressions operand keeps its original ownership and readback. -/
  rawExpressions : Fin count → RationalPolynomial
  /-- The retained floors operand keeps its original ownership and readback. -/
  floors : Fin count → Rational
  /-- The retained uppers operand keeps its original ownership and readback. -/
  uppers : Fin count → Rational
  /-- The retained numerator factors operand keeps its original ownership and readback. -/
  numeratorFactors : Fin count → Rational
  /-- The complete original source banks retain all their construction equations. -/
  banks : ∀ index, CoverSources (roots index) (intervals index) (covers index) (leaves index)
      (physical index) (rawExpressions index) (floors index) (uppers index) (numeratorFactors index)
  /-- The retained chord banks keep those exact original source-bank parents. -/
  chords : ∀ index, Chords (banks index) parameter
  /-- The retained cover scans operand keeps its original ownership and readback. -/
  coverScans : ∀ index, Comparison (roots index).edge parameter
  /-- The retained cover intervals operand keeps its original ownership and readback. -/
  coverIntervals : ∀ index, (coverScans index).interval = intervals index
  /-- The retained cover original operand keeps its original ownership and readback. -/
  coverOriginal : ∀ index, covers index = Eq.ndrec (motive := fun span => Path.Cover (roots index).edge span)
      (coverScans index).traversal.cover (coverIntervals index)
  /-- The retained root partials operand keeps its original ownership and readback. -/
  rootPartials : Fin count → VectorData CoordinatePolynomial 2
  /-- The retained root partials original operand keeps its original ownership and readback. -/
  rootPartialsOriginal : ∀ index, rootPartials index = (roots index).edge.derivatives
  /-- The retained raw original operand keeps its original ownership and readback. -/
  rawOriginal : ∀ index, rawExpressions index = (roots index).turningExpression (rootPartials index) parameter
  /-- The original programmes admit the actual prepared turning coefficients. -/
  admitted : ∀ index, (programs index).Admits ((roots index).turningCoefficient parameter)
  /-- The complete original leaf source observations. -/
  leafObservations : ∀ index leaf, ((banks index).sources.get leaf).program.Observation
  /-- The retained chord programs operand keeps its original ownership and readback. -/
  chordPrograms : ∀ index, Fin (leaves index).length → RefinementProgram
  /-- The retained chord admitted operand keeps its original ownership and readback. -/
  chordAdmitted : ∀ index leaf, (chordPrograms index leaf).Admits
      (((chords index).preparations.get leaf).turningCoefficient parameter)
  /-- The complete original chord programme observations. -/
  chordObservations : ∀ index leaf, (chordPrograms index leaf).Observation
  /-- The retained partials operand keeps its original ownership and readback. -/
  partials : ∀ index, Fin (leaves index).length → Fin 2 → VectorData CoordinatePolynomial 2
  /-- The retained partials original operand keeps its original ownership and readback. -/
  partialsOriginal : ∀ index leaf side,
      partials index leaf side = ((chords index).pairedPreparations leaf side).edge.derivatives
  /-- The retained pivots operand keeps its original ownership and readback. -/
  pivots : ∀ index, Fin (leaves index).length → Fin 2 → CoordinatePolynomial
  /-- The retained transverses operand keeps its original ownership and readback. -/
  transverses : ∀ index, Fin (leaves index).length → Fin 2 → CoordinatePolynomial
  /-- The retained pivot derivatives operand keeps its original ownership and readback. -/
  pivotDerivatives : ∀ index, Fin (leaves index).length → Fin 2 → CoordinatePolynomial
  /-- The retained transverse derivatives operand keeps its original ownership and readback. -/
  transverseDerivatives : ∀ index, Fin (leaves index).length → Fin 2 → CoordinatePolynomial
  /-- The retained pivots original operand keeps its original ownership and readback. -/
  pivotsOriginal : ∀ index leaf side, pivots index leaf side = if ((chords index).cell leaf).axis then
      ((chords index).pairedPreparations leaf side).edge.imagPart else
        ((chords index).pairedPreparations leaf side).edge.realPart
  /-- The retained transverses original operand keeps its original ownership and readback. -/
  transversesOriginal : ∀ index leaf side, transverses index leaf side = if ((chords index).cell leaf).axis then
      DensePolynomial.scale (-1 / parameter) ((chords index).pairedPreparations leaf side).edge.realPart else
        ((chords index).pairedPreparations leaf side).edge.imagPart
  /-- The retained pivot derivatives original operand keeps its original ownership and readback. -/
  pivotDerivativesOriginal : ∀ index leaf side,
      pivotDerivatives index leaf side = Dense.Derivative.derivative (pivots index leaf side)
  /-- The retained transverse derivatives original operand keeps its original ownership and readback. -/
  transverseDerivativesOriginal : ∀ index leaf side,
      transverseDerivatives index leaf side = Dense.Derivative.derivative (transverses index leaf side)
  /-- The original quotient value/derivative caches keep their actual intervals. -/
  values : ∀ index leaf side, Quotient.Values (transverses index leaf side) (pivots index leaf side)
      (transverseDerivatives index leaf side) (pivotDerivatives index leaf side)
        ((chords index).pairedIntervals leaf side)
  /-- The retained radii operand keeps its original ownership and readback. -/
  radii : ∀ index, Fin (leaves index).length → Rational
  /-- The retained factors operand keeps its original ownership and readback. -/
  factors : ∀ index, Fin (leaves index).length → Rational
  /-- The retained radii original operand keeps its original ownership and readback. -/
  radiiOriginal : ∀ index leaf, radii index leaf = (values index leaf 0).numeratorBounds.value /
      ((chords index).cell leaf).pivotCertificate.squaredFloor + 1
  /-- The retained factors original operand keeps its original ownership and readback. -/
  factorsOriginal : ∀ index leaf, factors index leaf = 1 / (2 * radii index leaf)
  /-- The retained common operand keeps its original ownership and readback. -/
  common : ∀ index, Fin (leaves index).length → RefinementProgram
  /-- The retained common admitted operand keeps its original ownership and readback. -/
  commonAdmitted : ∀ index leaf, (common index leaf).Admits (fun time =>
      (⟨2 * radii index leaf / (1 + parameter * (-radii index leaf + 2 * radii index leaf * time) ^ 2), 0⟩ : Canonical))
  /-- The retained positions operand keeps its original ownership and readback. -/
  positions : ∀ index, List (Fin (leaves index).length)
  /-- The retained positions original operand keeps its original ownership and readback. -/
  positionsOriginal : ∀ index, positions index = (chords index).positions
  /-- The retained leaf folds operand keeps its original ownership and readback. -/
  leafFolds : ∀ index, Additive.Sum.ObservedFold (fun leaf => (leafObservations index leaf).output)
      (fun leaf => (leafObservations index leaf).geometric) (positions index)
  /-- The retained chord folds operand keeps its original ownership and readback. -/
  chordFolds : ∀ index, Additive.Sum.ObservedFold (fun leaf => (chordObservations index leaf).output)
      (fun leaf => (chordObservations index leaf).geometric) (positions index)
  /-- The retained reciprocal operand keeps its original ownership and readback. -/
  reciprocal : Fin count → Rational
  /-- The retained reciprocal original operand keeps its original ownership and readback. -/
  reciprocalOriginal : ∀ index, reciprocal index = (stops index - starts index)⁻¹
  /-- The retained normalized operand keeps its original ownership and readback. -/
  normalized : Fin count → List Partition.Interval
  /-- The retained occurrences operand keeps its original ownership and readback. -/
  occurrences : ∀ index, Fin (normalized index).length → Fin (leaves index).length
  /-- The retained inventory operand keeps its original ownership and readback. -/
  inventory : ∀ index, positions index = List.ofFn (occurrences index)
  /-- The retained normalized original operand keeps its original ownership and readback. -/
  normalizedOriginal : ∀ index (leaf : Fin (normalized index).length),
      (normalized index)[leaf.val]'leaf.isLt = Partition.Affine.normalize ⟨starts index, stops index⟩ (reciprocal index)
        (reciprocalOriginal index) (physical index (occurrences index leaf))
  /-- The retained leaf words operand keeps its original ownership and readback. -/
  leafWords : Fin count → List RefinementProgram
  /-- The retained leaf words original operand keeps its original ownership and readback. -/
  leafWordsOriginal : ∀ index,
      leafWords index = (positions index).map (fun leaf => ((banks index).sources.get leaf).program)
  /-- The retained parts operand keeps its original ownership and readback. -/
  parts : ∀ index, DependentVector fun leaf : Fin (leaves index).length =>
      AxisPartition 0 1 (cuts ((chords index).first leaf) ((chords index).last leaf))
  /-- The retained radial cell programme owners. -/
  radial : ∀ index, DependentVector fun leaf : Fin (leaves index).length =>
      CellPrograms ((chords index).curves leaf) ((chords index).first leaf) ((chords index).last leaf)
        parameter ((parts index).get leaf)
  /-- The retained tables operand keeps its original ownership and readback. -/
  tables : ∀ index, CellPrograms.Tables (radial index)
  /-- The retained cell programs operand keeps its original ownership and readback. -/
  cellPrograms : ∀ index, DependentVector fun leaf : Fin (leaves index).length =>
      VectorData RefinementProgram ((parts index).get leaf).count
  /-- The retained cell programs original operand keeps its original ownership and readback. -/
  cellProgramsOriginal : ∀ index leaf,
      (cellPrograms index).get leaf = (CellPrograms.Tables.programs (radial index) (tables index)).get leaf
  /-- The complete original radial-cell observations. -/
  cellObservations : ∀ index (cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := (chords index).first) (finishes := (chords index).last) (parts index)),
        (((cellPrograms index).get cell.1) cell.2).Observation
  /-- The retained row words operand keeps its original ownership and readback. -/
  rowWords : ∀ index, Fin (leaves index).length → List RefinementProgram
  /-- The retained row words original operand keeps its original ownership and readback. -/
  rowWordsOriginal : ∀ index leaf, rowWords index leaf = List.ofFn ((cellPrograms index).get leaf)
  /-- The retained row folds operand keeps its original ownership and readback. -/
  rowFolds : ∀ index leaf, Additive.Sum.ObservedFold (fun cell => (cellObservations index ⟨leaf, cell⟩).output)
      (fun cell => (cellObservations index ⟨leaf, cell⟩).geometric)
        (List.ofFn fun cell : Fin ((parts index).get leaf).count => cell)
  /-- The retained cells operand keeps its original ownership and readback. -/
  cells : ∀ index, List (Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := (chords index).first) (finishes := (chords index).last) (parts index))
  /-- The retained cells original operand keeps its original ownership and readback. -/
  cellsOriginal : ∀ index, cells index = Primitive.wordCells (point := fun point : Canonical => point)
      (starts := (chords index).first) (finishes := (chords index).last) (parts index) (chords index).positions
  /-- The retained cell folds operand keeps its original ownership and readback. -/
  cellFolds : ∀ index, Additive.Sum.ObservedFold (fun cell => (cellObservations index cell).output)
      (fun cell => (cellObservations index cell).geometric) (cells index)
  /-- The retained period original operand keeps its original ownership and readback. -/
  periodOriginal : periodProgram = canonical.periodProgram
  /-- The retained period output operand keeps its original ownership and readback. -/
  periodOutput : periodView.1 = RefinementProgram.outputSum canonical.word
  /-- The retained period geometric operand keeps its original ownership and readback. -/
  periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word
  /-- The original initial endpoint observations keep the independent scanner phases. -/
  initials : ∀ index, Endpoint.Observation canonical periodView (scans index).traversal.initial.direction
  /-- The original terminal endpoint observations keep their own scanner phases. -/
  terminals : ∀ index, Endpoint.Observation canonical periodView (scans index).traversal.terminal.direction
  /-- The retained initial compared operand keeps its original ownership and readback. -/
  initialCompared : ∀ index, NamedEquivalent (initials index).fold.1.name
      (PeriodMatrix.geometricNamed (initials index).fold.2).name
  /-- The retained terminal compared operand keeps its original ownership and readback. -/
  terminalCompared : ∀ index, NamedEquivalent (terminals index).fold.1.name
      (PeriodMatrix.geometricNamed (terminals index).fold.2).name
  /-- The retained period compared operand keeps its original ownership and readback. -/
  periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name

  /-- Optional original-leaf slope ranges with their retained common programmes. -/
  commonRanges : Option (∀ index leaf, SlopeRange parameter ((chords index).pairedIntervals leaf 0)
    (pivots index leaf 0) (transverses index leaf 0)) := none

namespace WordInputs

variable {roots : ∀ index, Prepared (curves index) (starts index) (stops index)}
    {scans : ∀ index, Comparison (roots index).edge parameter}
    {programs : Fin count → RefinementProgram} {observations : ∀ index, (programs index).Observation}
    {canonical : Source parameter} {periodProgram : CertifiedProgram.Program periodOperations}
    {periodView : CoherentNamed × GeometricApproximation}
    {whole : Additive.Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) (List.ofFn fun index : Fin count => index)}

/-- The original entry's complete observations and retained chord caches derive its genuine open source Reading.

The original endpoint anchors and independent scanner count remain
unchanged. This reads one actual indexed entry of the same word input;
no source-output, winding or corner-meaning comparison is supplied.
-/
@[noinline] def piece_reading
    (input : WordInputs roots scans programs observations canonical periodProgram periodView whole)
    (index : Fin count) :
    Endpoint.Reading (observations index).output (input.initials index).fold.1
      (input.terminals index).fold.1 periodView.1 (scans index).traversal.crossings :=
  (input.chords index).admitted_reading_ofObservationsWithRanges input.positive (input.coverScans index)
    (input.coverIntervals index) (input.coverOriginal index) (scans index) (input.defined index)
    (input.proper index) (input.rootPartials index) (input.rootPartialsOriginal index) (input.rawOriginal index)
    (programs index) (input.admitted index)
    (observations index) (input.leafObservations index) (input.chordPrograms index) (input.chordAdmitted index)
    (input.chordObservations index) (input.partials index) (input.partialsOriginal index) (input.pivots index)
    (input.transverses index) (input.pivotDerivatives index) (input.transverseDerivatives index)
    (input.pivotsOriginal index) (input.transversesOriginal index) (input.pivotDerivativesOriginal index)
    (input.transverseDerivativesOriginal index) (input.values index) (input.radii index) (input.factors index)
    (input.radiiOriginal index) (input.factorsOriginal index) (input.common index) (input.commonAdmitted index)
    (input.positions index) (input.positionsOriginal index) (input.leafFolds index) (input.chordFolds index)
    (input.reciprocal index) (input.reciprocalOriginal index) (input.normalized index) (input.occurrences index)
    (input.inventory index) (input.normalizedOriginal index) (input.leafWords index) (input.leafWordsOriginal index)
    (input.parts index) (input.radial index) (input.tables index) (input.cellPrograms index)
    (input.cellProgramsOriginal index) (input.cellObservations index) (input.rowWords index) (input.rowWordsOriginal
    index) (input.rowFolds index) (input.cells index) (input.cellsOriginal index) (input.cellFolds index) canonical
    periodProgram input.periodOriginal periodView input.periodOutput input.periodGeometric (input.initials index)
    (input.terminals index) (input.initialCompared index) (input.terminalCompared index) input.periodCompared
    (input.commonRanges.map (fun ranges => ranges index))

/-- A certified view of the same original vector of derived entry readings.

The existing dependent vector is retained together with its exact
per-entry factory equation. No programme, observation, endpoint or scanner
owner is replaced, and no desired source-reading result is an input.
-/
abbrev Readings (input : WordInputs roots scans programs observations canonical periodProgram periodView whole) :=
  { rows : DependentVector (fun index : Fin count =>
      Endpoint.Reading (observations index).output (input.initials index).fold.1
        (input.terminals index).fold.1 periodView.1 (scans index).traversal.crossings) //
    rows = DependentVector.ofFn input.piece_reading }

/-- Derive each original entry once and retain that complete vector for both local and whole-word consumers. -/
@[noinline] def readings
    (input : WordInputs roots scans programs observations canonical periodProgram periodView whole) : input.Readings :=
  ⟨DependentVector.ofFn input.piece_reading, rfl⟩

/-- The reading-vector constructor returns exactly the same original per-entry factory results. -/
theorem readings_original
    (input : WordInputs roots scans programs observations canonical periodProgram periodView whole) :
    input.readings = (⟨DependentVector.ofFn input.piece_reading, rfl⟩ : input.Readings) := by rfl

/-- An original bounded row is the same derived entry without replaying its source or observation. -/
theorem readings_get
    (input : WordInputs roots scans programs observations canonical periodProgram periodView whole)
    (rows : input.Readings) (index : Fin count) : rows.val.get index = input.piece_reading index :=
  (congrArg (fun entries => entries.get index) rows.property).trans (DependentVector.ofFn_get _ _)

/-- Telescope the supplied original derived row vector while retaining both actual outer anchors. -/
@[noinline] def reading_from
    (input : WordInputs roots scans programs observations canonical periodProgram periodView whole)
    (rows : input.Readings)
    (first last : Fin count) (firstOriginal : first.val = 0) (lastOriginal : last.val + 1 = count)
    (meetings : ∀ left right : Fin count, left.val + 1 = right.val →
      (scans left).traversal.terminal.direction = (scans right).traversal.initial.direction) :
    Endpoint.Reading whole.1 (input.initials first).fold.1 (input.terminals last).fold.1 periodView.1
      ((List.ofFn fun index => (scans index).traversal.crossings).foldr Int.add 0) := by
  have joined (left right : Fin count) (adjacent : left.val + 1 = right.val) :
      NamedEquivalent (input.terminals left).fold.1.name (input.initials right).fold.1.name :=
    Endpoint.Observation.equivalent_ofComparisons canonical periodProgram input.periodOriginal periodView
      input.periodGeometric _ _ (meetings left right adjacent) (input.terminals left) (input.initials right)
      (input.terminalCompared left) (input.initialCompared right)
  have outputOriginal : whole.1 = Additive.Sum.sumList (List.ofFn fun index => (observations index).output) :=
    whole.2.2.property.1.trans (congrArg Additive.Sum.sumList OfFn.Basic.map_ofFn)
  exact Endpoint.Reading.ofFn (fun index => (observations index).output)
    (fun index => (input.initials index).fold.1) (fun index => (input.terminals index).fold.1) periodView.1
    (fun index => (scans index).traversal.crossings) first last firstOriginal lastOriginal
    rows.val.get joined whole.1 outputOriginal

/-- Read a negative admitted source word from the same retained positive-turning rows.

The original programmes and complete observations are compared coefficient
by coefficient. The same ordered whole output, actual scanner crossings and
both signed open endpoint anchors are retained.
-/
@[noinline] def negative_reading_from
    (input : WordInputs roots scans programs observations canonical periodProgram periodView whole)
    (rows : input.Readings)
    (negativePrograms : Fin count → RefinementProgram)
    (negativeAdmitted : ∀ index, (negativePrograms index).Admits
      (fun time => (-1 : Canonical) * (roots index).turningCoefficient parameter time))
    (negativeObservations : ∀ index, (negativePrograms index).Observation)
    (negativeWhole : Additive.Sum.ObservedFold (fun index => (negativeObservations index).output)
      (fun index => (negativeObservations index).geometric) (List.ofFn fun index : Fin count => index))
    (first last : Fin count) (firstOriginal : first.val = 0) (lastOriginal : last.val + 1 = count)
    (meetings : ∀ left right : Fin count, left.val + 1 = right.val →
      (scans left).traversal.terminal.direction = (scans right).traversal.initial.direction) :
    Endpoint.Reading negativeWhole.1 (CoherentNamed.neg (input.initials first).fold.1)
      (CoherentNamed.neg (input.terminals last).fold.1) periodView.1
      (-((List.ofFn fun index => (scans index).traversal.crossings).foldr Int.add 0)) := by
  let comparedRows := fun index : Fin count =>
    RefinementProgram.Admits.scaled_observations_equivalent (-1)
      (CoherentNamed.Coherence.exact (-1)) rfl (input.admitted index) (negativeAdmitted index)
      (observations index) (negativeObservations index)
  let comparedWhole := Additive.Sum.scaled_ofObservations (fun index => (observations index).output)
    (fun index => (negativeObservations index).output) (CoherentNamed.Coherence.exact (-1)) comparedRows
    (List.ofFn fun index : Fin count => index) whole.1 negativeWhole.1
    whole.2.2.property.1 negativeWhole.2.2.property.1
  let signedWhole := comparedWhole.trans (Mul.coherentMul_minus_one_left whole.1)
  let retained := input.reading_from rows first last firstOriginal lastOriginal meetings
  let negative := Endpoint.Reading.negate whole.1 (input.initials first).fold.1
    (input.terminals last).fold.1 periodView.1 _ retained
  exact signedWhole.trans negative

/-- Actual closure removes only the original endpoint difference from the same retained derived rows. -/
@[noinline] def multiple_from
    (input : WordInputs roots scans programs observations canonical periodProgram periodView whole)
    (rows : input.Readings)
    (first last : Fin count) (firstOriginal : first.val = 0) (lastOriginal : last.val + 1 = count)
    (meetings : ∀ left right : Fin count, left.val + 1 = right.val →
      (scans left).traversal.terminal.direction = (scans right).traversal.initial.direction)
    (closed : (scans last).traversal.terminal.direction = (scans first).traversal.initial.direction) :
    NamedEquivalent whole.1.name (Additive.Multiple.intMultiple
      ((List.ofFn fun index => (scans index).traversal.crossings).foldr Int.add 0) periodView.1).name := by
  let reading := input.reading_from rows first last firstOriginal lastOriginal meetings
  let closure := Endpoint.Observation.equivalent_ofComparisons canonical periodProgram input.periodOriginal periodView
    input.periodGeometric _ _ closed (input.terminals last) (input.initials first)
    (input.terminalCompared last) (input.initialCompared first)
  let count := (List.ofFn fun index => (scans index).traversal.crossings).foldr Int.add 0
  let retained := Endpoint.Reading.reanchor whole.1 (input.initials first).fold.1 (input.terminals last).fold.1
    (input.initials first).fold.1 (input.initials first).fold.1 periodView.1 count reading
    (NamedEquivalent.refl _) closure
  change NamedEquivalent whole.1.name (CoherentNamed.add
    (CoherentNamed.add (input.initials first).fold.1 (CoherentNamed.neg (input.initials first).fold.1))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) periodView.1)).name at retained
  let multiple := CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) periodView.1
  have trimmed := (Sum.Congruence.coherentAdd_respects
    (CoherentNamed.add (input.initials first).fold.1 (CoherentNamed.neg (input.initials first).fold.1))
    (CoherentNamed.Coherence.exact 0) multiple multiple
    (Neg.coherentAdd_neg_right (input.initials first).fold.1) (NamedEquivalent.refl _)).trans
      (Add.coherentAdd_zero_left multiple)
  exact retained.trans (trimmed.trans (Additive.Multiple.intMultiple_mul periodView.1 count).symm)

/-- The signed lifted value of a closed scan path reads its actual ordered crossing sum. -/
private theorem closed_crossings (positive : 0 < parameter) (first : Fin count)
    (path : Purelib.Topology.Chain.PathBoundary.PathEndpoints
      (fun index => (scans index).traversal.initial.direction)
      (fun index => (scans index).traversal.terminal.direction) (List.ofFn fun index : Fin count => index)
        (scans first).traversal.initial.direction (scans first).traversal.initial.direction)
    (winding : Int)
    (full : Lifted.sum positive (fun index => (scans index).traversal.turn)
      (List.ofFn fun index : Fin count => index) = Lifted.integerTurns positive winding) :
    ((List.ofFn fun index => (scans index).traversal.crossings).foldr Int.add 0) = winding := by
  have counted := Comparison.sum_winding_of_path scans positive (List.ofFn fun index : Fin count => index) path
  have zero : Direction.branchCarry (scans first).traversal.initial.direction
      (scans first).traversal.initial.direction = 0 := by
    have actual := Direction.carry_one_right positive (scans first).traversal.initial.direction
    change Direction.branchCarry (scans first).traversal.initial.direction
      (Direction.multiply positive (scans first).traversal.initial.direction Direction.one) = 0 at actual
    rewrite [Direction.multiply_one] at actual
    exact actual
  rewrite [zero] at counted
  have mapped : (List.ofFn (fun index : Fin count => index)).map
      (fun index => (scans index).traversal.crossings) = List.ofFn (fun index => (scans index).traversal.crossings) :=
    OfFn.Basic.map_ofFn
  have ordered := (congrArg (fun entries : List Int => entries.foldl Int.add 0) mapped).trans
    ((Fold.int_foldl_add (List.ofFn fun index => (scans index).traversal.crossings) 0).trans (Int.zero_add _))
  have subtractZero (value : Int) : value - 0 = value := by
    cases value <;> rfl
  have scalar := counted.trans ((subtractZero _).trans ordered)
  exact scalar.symm.trans (congrArg Lifted.winding full)

/-- A genuine closed lift pays its signed period multiple from the original retained row vector.

The retained path determines the complete signed crossing count. The
closed output uses the same endpoint and row observations, including
negative and zero signed lifts.
-/
@[noinline] def period_multiple_from
    (input : WordInputs roots scans programs observations canonical periodProgram periodView whole)
    (rows : input.Readings)
    (first last : Fin count) (firstOriginal : first.val = 0) (lastOriginal : last.val + 1 = count)
    (meetings : ∀ left right : Fin count, left.val + 1 = right.val →
      (scans left).traversal.terminal.direction = (scans right).traversal.initial.direction)
    (closed : (scans last).traversal.terminal.direction = (scans first).traversal.initial.direction)
    (path : Purelib.Topology.Chain.PathBoundary.PathEndpoints
      (fun index => (scans index).traversal.initial.direction)
      (fun index => (scans index).traversal.terminal.direction) (List.ofFn fun index : Fin count => index)
        (scans first).traversal.initial.direction (scans first).traversal.initial.direction)
    (winding : Int)
    (full : Lifted.sum input.positive (fun index => (scans index).traversal.turn)
      (List.ofFn fun index : Fin count => index) = Lifted.integerTurns input.positive winding) :
    NamedEquivalent whole.1.name (Additive.Multiple.intMultiple winding periodView.1).name := by
  let retained := input.multiple_from rows first last firstOriginal lastOriginal meetings closed
  let calibrated := closed_crossings input.positive first path winding full
  exact Eq.mp (congrArg (fun integer : Int => NamedEquivalent whole.1.name
    (Additive.Multiple.intMultiple integer periodView.1).name) calibrated) retained

/-- Genuine full-lift calibration pays the same physical period using the already derived original row vector.

The original scans and path prove their actual signed crossing count.
Both open endpoint observations remain retained until genuine closure
cancels their difference; no rows or paid source comparisons are rebuilt.
-/
@[noinline] def period_from
    (input : WordInputs roots scans programs observations canonical periodProgram periodView whole)
    (rows : input.Readings)
    (first last : Fin count) (firstOriginal : first.val = 0) (lastOriginal : last.val + 1 = count)
    (meetings : ∀ left right : Fin count, left.val + 1 = right.val →
      (scans left).traversal.terminal.direction = (scans right).traversal.initial.direction)
    (closed : (scans last).traversal.terminal.direction = (scans first).traversal.initial.direction)
    (path : Purelib.Topology.Chain.PathBoundary.PathEndpoints
      (fun index => (scans index).traversal.initial.direction)
      (fun index => (scans index).traversal.terminal.direction) (List.ofFn fun index : Fin count => index)
        (scans first).traversal.initial.direction (scans first).traversal.initial.direction)
    (full : Lifted.sum input.positive (fun index => (scans index).traversal.turn)
      (List.ofFn fun index : Fin count => index) = Lifted.fullTurn input.positive) :
    NamedEquivalent whole.1.name periodView.1.name :=
  (input.period_multiple_from rows first last firstOriginal lastOriginal meetings closed path 1 full).trans
    ((Additive.Multiple.intMultiple_mul periodView.1 1).trans (Mul.coherentMul_one_left periodView.1))

/-- Genuine retained operands derive the original word's open Reading without a source-output premise. -/
@[noinline] def reading (input : WordInputs roots scans programs observations canonical periodProgram periodView whole)
    (first last : Fin count) (firstOriginal : first.val = 0) (lastOriginal : last.val + 1 = count)
    (meetings : ∀ left right : Fin count, left.val + 1 = right.val →
      (scans left).traversal.terminal.direction = (scans right).traversal.initial.direction) :
    Endpoint.Reading whole.1 (input.initials first).fold.1 (input.terminals last).fold.1 periodView.1
      ((List.ofFn fun index => (scans index).traversal.crossings).foldr Int.add 0) :=
  match input.commonRanges with
  | some _ => input.reading_from input.readings first last firstOriginal lastOriginal meetings
  | none =>
    admitted_word_reading
      (positive := input.positive) (roots := roots) (scans := scans) (defined := input.defined) (proper := input.proper)
      (banks := input.banks) (chords := input.chords) (coverScans := input.coverScans)
      (coverIntervals := input.coverIntervals)
      (coverOriginal := input.coverOriginal) (rootPartials := input.rootPartials)
      (rootPartialsOriginal := input.rootPartialsOriginal) (rawOriginal := input.rawOriginal) (programs := programs)
      (admitted := input.admitted) (observations := observations) (leafObservations := input.leafObservations)
      (chordPrograms := input.chordPrograms) (chordAdmitted := input.chordAdmitted)
      (chordObservations := input.chordObservations)
      (partials := input.partials) (partialsOriginal := input.partialsOriginal) (pivots := input.pivots)
      (transverses := input.transverses)
      (pivotDerivatives := input.pivotDerivatives) (transverseDerivatives := input.transverseDerivatives)
      (pivotsOriginal := input.pivotsOriginal) (transversesOriginal := input.transversesOriginal)
      (pivotDerivativesOriginal := input.pivotDerivativesOriginal)
      (transverseDerivativesOriginal := input.transverseDerivativesOriginal) (values := input.values)
      (radii := input.radii)
      (factors := input.factors) (radiiOriginal := input.radiiOriginal) (factorsOriginal := input.factorsOriginal)
      (common := input.common)
      (commonAdmitted := input.commonAdmitted) (positions := input.positions)
      (positionsOriginal := input.positionsOriginal)
      (leafFolds := input.leafFolds) (chordFolds := input.chordFolds) (reciprocal := input.reciprocal)
      (reciprocalOriginal := input.reciprocalOriginal) (normalized := input.normalized)
      (occurrences := input.occurrences)
      (inventory := input.inventory) (normalizedOriginal := input.normalizedOriginal) (leafWords := input.leafWords)
      (leafWordsOriginal := input.leafWordsOriginal) (parts := input.parts) (radial := input.radial)
      (tables := input.tables)
      (cellPrograms := input.cellPrograms) (cellProgramsOriginal := input.cellProgramsOriginal)
      (cellObservations := input.cellObservations) (rowWords := input.rowWords)
      (rowWordsOriginal := input.rowWordsOriginal)
      (rowFolds := input.rowFolds) (cells := input.cells) (cellsOriginal := input.cellsOriginal)
      (cellFolds := input.cellFolds)
      (canonical := canonical) (periodProgram := periodProgram) (periodOriginal := input.periodOriginal)
      (periodView := periodView) (periodOutput := input.periodOutput) (periodGeometric := input.periodGeometric)
      (initials := input.initials) (terminals := input.terminals) (initialCompared := input.initialCompared)
      (terminalCompared := input.terminalCompared) (periodCompared := input.periodCompared) (whole := whole)
      first last firstOriginal lastOriginal meetings

/-- Genuine closure cancels only the original endpoint correction and keeps the independently computed multiple. -/
@[noinline] def multiple (input : WordInputs roots scans programs observations canonical periodProgram periodView whole)
    (first last : Fin count) (firstOriginal : first.val = 0) (lastOriginal : last.val + 1 = count)
    (meetings : ∀ left right : Fin count, left.val + 1 = right.val →
      (scans left).traversal.terminal.direction = (scans right).traversal.initial.direction)
    (closed : (scans last).traversal.terminal.direction = (scans first).traversal.initial.direction) :
    NamedEquivalent whole.1.name (Additive.Multiple.intMultiple
      ((List.ofFn fun index => (scans index).traversal.crossings).foldr Int.add 0) periodView.1).name :=
  match input.commonRanges with
  | some _ => input.multiple_from input.readings first last firstOriginal lastOriginal meetings closed
  | none =>
    admitted_word_multiple
      (positive := input.positive) (roots := roots) (scans := scans) (defined := input.defined) (proper := input.proper)
      (banks := input.banks) (chords := input.chords) (coverScans := input.coverScans)
      (coverIntervals := input.coverIntervals)
      (coverOriginal := input.coverOriginal) (rootPartials := input.rootPartials)
      (rootPartialsOriginal := input.rootPartialsOriginal) (rawOriginal := input.rawOriginal) (programs := programs)
      (admitted := input.admitted) (observations := observations) (leafObservations := input.leafObservations)
      (chordPrograms := input.chordPrograms) (chordAdmitted := input.chordAdmitted)
      (chordObservations := input.chordObservations)
      (partials := input.partials) (partialsOriginal := input.partialsOriginal) (pivots := input.pivots)
      (transverses := input.transverses)
      (pivotDerivatives := input.pivotDerivatives) (transverseDerivatives := input.transverseDerivatives)
      (pivotsOriginal := input.pivotsOriginal) (transversesOriginal := input.transversesOriginal)
      (pivotDerivativesOriginal := input.pivotDerivativesOriginal)
      (transverseDerivativesOriginal := input.transverseDerivativesOriginal) (values := input.values)
      (radii := input.radii)
      (factors := input.factors) (radiiOriginal := input.radiiOriginal) (factorsOriginal := input.factorsOriginal)
      (common := input.common)
      (commonAdmitted := input.commonAdmitted) (positions := input.positions)
      (positionsOriginal := input.positionsOriginal)
      (leafFolds := input.leafFolds) (chordFolds := input.chordFolds) (reciprocal := input.reciprocal)
      (reciprocalOriginal := input.reciprocalOriginal) (normalized := input.normalized)
      (occurrences := input.occurrences)
      (inventory := input.inventory) (normalizedOriginal := input.normalizedOriginal) (leafWords := input.leafWords)
      (leafWordsOriginal := input.leafWordsOriginal) (parts := input.parts) (radial := input.radial)
      (tables := input.tables)
      (cellPrograms := input.cellPrograms) (cellProgramsOriginal := input.cellProgramsOriginal)
      (cellObservations := input.cellObservations) (rowWords := input.rowWords)
      (rowWordsOriginal := input.rowWordsOriginal)
      (rowFolds := input.rowFolds) (cells := input.cells) (cellsOriginal := input.cellsOriginal)
      (cellFolds := input.cellFolds)
      (canonical := canonical) (periodProgram := periodProgram) (periodOriginal := input.periodOriginal)
      (periodView := periodView) (periodOutput := input.periodOutput) (periodGeometric := input.periodGeometric)
      (initials := input.initials) (terminals := input.terminals) (initialCompared := input.initialCompared)
      (terminalCompared := input.terminalCompared) (periodCompared := input.periodCompared) (whole := whole)
      first last firstOriginal lastOriginal meetings closed

/-- A genuine closed lift reads its signed multiple of the original common period.

The independently retained scans and the actual chronological path
determine the signed integer. The original observation route retains
its same cached operands for both source-reading alternatives.
-/
@[noinline] def period_multiple
    (input : WordInputs roots scans programs observations canonical periodProgram periodView whole)
    (first last : Fin count) (firstOriginal : first.val = 0) (lastOriginal : last.val + 1 = count)
    (meetings : ∀ left right : Fin count, left.val + 1 = right.val →
      (scans left).traversal.terminal.direction = (scans right).traversal.initial.direction)
    (closed : (scans last).traversal.terminal.direction = (scans first).traversal.initial.direction)
    (path : Purelib.Topology.Chain.PathBoundary.PathEndpoints
      (fun index => (scans index).traversal.initial.direction)
      (fun index => (scans index).traversal.terminal.direction) (List.ofFn fun index : Fin count => index)
        (scans first).traversal.initial.direction (scans first).traversal.initial.direction)
    (winding : Int)
    (full : Lifted.sum input.positive (fun index => (scans index).traversal.turn)
      (List.ofFn fun index : Fin count => index) = Lifted.integerTurns input.positive winding) :
    NamedEquivalent whole.1.name (Additive.Multiple.intMultiple winding periodView.1).name := by
  let retained := input.multiple first last firstOriginal lastOriginal meetings closed
  let calibrated := closed_crossings input.positive first path winding full
  exact Eq.mp (congrArg (fun integer : Int => NamedEquivalent whole.1.name
    (Additive.Multiple.intMultiple integer periodView.1).name) calibrated) retained

/-- A genuine closed full lift calibrates the same retained source word in its original period.

The path, meetings and full lift concern the original independent scanner
bank. Finite fold laws derive its actual crossing one before the original
endpoint correction cancels. No source reading, prescribed crossing
integer, period comparison or replacement observation is an input.
-/
@[noinline] def period (input : WordInputs roots scans programs observations canonical periodProgram periodView whole)
    (first last : Fin count) (firstOriginal : first.val = 0) (lastOriginal : last.val + 1 = count)
    (meetings : ∀ left right : Fin count, left.val + 1 = right.val →
      (scans left).traversal.terminal.direction = (scans right).traversal.initial.direction)
    (closed : (scans last).traversal.terminal.direction = (scans first).traversal.initial.direction)
    (path : Purelib.Topology.Chain.PathBoundary.PathEndpoints
      (fun index => (scans index).traversal.initial.direction)
      (fun index => (scans index).traversal.terminal.direction) (List.ofFn fun index : Fin count => index)
        (scans first).traversal.initial.direction (scans first).traversal.initial.direction)
    (full : Lifted.sum input.positive (fun index => (scans index).traversal.turn)
      (List.ofFn fun index : Fin count => index) = Lifted.fullTurn input.positive) :
    NamedEquivalent whole.1.name periodView.1.name :=
  (input.period_multiple first last firstOriginal lastOriginal meetings closed path 1 full).trans
    ((Additive.Multiple.intMultiple_mul periodView.1 1).trans (Mul.coherentMul_one_left periodView.1))

end WordInputs

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords

end

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Riemann.Periods
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds

variable {count : Nat} {parameter : Rational}
    {curves : Fin count → RationalCurve} {starts stops : Fin count → Rational}
    (positive : 0 < parameter) (roots : ∀ index, Prepared (curves index) (starts index) (stops index))
    (scans : ∀ index, Comparison (roots index).edge parameter)
    (defined : ∀ index time, (scans index).interval.Contains time → (curves index).denominatorAt time ≠ 0)
    (proper : ∀ index, starts index < stops index)

variable
  {intervals : Fin count → Interval.Bounds}
  {covers : ∀ index, Path.Cover (roots index).edge (intervals index)}
  {leaves : ∀ index, List (Path.Cover.Leaf (roots index).edge)}
  {physical : ∀ index, Fin (leaves index).length → Partition.Interval}
  {rawExpressions : Fin count → RationalPolynomial}
  {floors uppers numeratorFactors : Fin count → Rational}
  (banks : ∀ index, CoverSources (roots index) (intervals index) (covers index) (leaves index)
    (physical index) (rawExpressions index) (floors index) (uppers index) (numeratorFactors index))
  (chords : ∀ index, Chords (banks index) parameter)
  (coverScans : ∀ index, Comparison (roots index).edge parameter)
  (coverIntervals : ∀ index, (coverScans index).interval = intervals index)
  (coverOriginal : ∀ index, covers index = Eq.ndrec (motive := fun span => Path.Cover (roots index).edge span)
    (coverScans index).traversal.cover (coverIntervals index))
  (rootPartials : Fin count → VectorData CoordinatePolynomial 2)
  (rootPartialsOriginal : ∀ index, rootPartials index = (roots index).edge.derivatives)
  (rawOriginal : ∀ index, rawExpressions index = (roots index).turningExpression (rootPartials index) parameter)
  (programs : Fin count → RefinementProgram)
  (admitted : ∀ index, (programs index).Admits ((roots index).turningCoefficient parameter))
  (observations : ∀ index, (programs index).Observation)
  (leafObservations : ∀ index leaf, ((banks index).sources.get leaf).program.Observation)
  (chordPrograms : ∀ index, Fin (leaves index).length → RefinementProgram)
  (chordAdmitted : ∀ index leaf, (chordPrograms index leaf).Admits
    (((chords index).preparations.get leaf).turningCoefficient parameter))
  (chordObservations : ∀ index leaf, (chordPrograms index leaf).Observation)
  (partials : ∀ index, Fin (leaves index).length → Fin 2 → VectorData CoordinatePolynomial 2)
  (partialsOriginal : ∀ index leaf side,
    partials index leaf side = ((chords index).pairedPreparations leaf side).edge.derivatives)
  (pivots transverses pivotDerivatives transverseDerivatives :
    ∀ index, Fin (leaves index).length → Fin 2 → CoordinatePolynomial)
  (pivotsOriginal : ∀ index leaf side, pivots index leaf side = if ((chords index).cell leaf).axis then
    ((chords index).pairedPreparations leaf side).edge.imagPart else
      ((chords index).pairedPreparations leaf side).edge.realPart)
  (transversesOriginal : ∀ index leaf side, transverses index leaf side = if ((chords index).cell leaf).axis then
    DensePolynomial.scale (-1 / parameter) ((chords index).pairedPreparations leaf side).edge.realPart else
      ((chords index).pairedPreparations leaf side).edge.imagPart)
  (pivotDerivativesOriginal : ∀ index leaf side,
    pivotDerivatives index leaf side = Dense.Derivative.derivative (pivots index leaf side))
  (transverseDerivativesOriginal : ∀ index leaf side,
    transverseDerivatives index leaf side = Dense.Derivative.derivative (transverses index leaf side))
  (values : ∀ index leaf side, Quotient.Values (transverses index leaf side) (pivots index leaf side)
    (transverseDerivatives index leaf side) (pivotDerivatives index leaf side)
      ((chords index).pairedIntervals leaf side))
  (radii factors : ∀ index, Fin (leaves index).length → Rational)
  (radiiOriginal : ∀ index leaf, radii index leaf = (values index leaf 0).numeratorBounds.value /
    ((chords index).cell leaf).pivotCertificate.squaredFloor + 1)
  (factorsOriginal : ∀ index leaf, factors index leaf = 1 / (2 * radii index leaf))
  (common : ∀ index, Fin (leaves index).length → RefinementProgram)
  (commonAdmitted : ∀ index leaf, (common index leaf).Admits (fun time =>
    (⟨2 * radii index leaf / (1 + parameter * (-radii index leaf + 2 * radii index leaf * time) ^ 2), 0⟩ : Canonical)))
  (positions : ∀ index, List (Fin (leaves index).length))
  (positionsOriginal : ∀ index, positions index = (chords index).positions)
  (leafFolds : ∀ index, Additive.Sum.ObservedFold (fun leaf => (leafObservations index leaf).output)
    (fun leaf => (leafObservations index leaf).geometric) (positions index))
  (chordFolds : ∀ index, Additive.Sum.ObservedFold (fun leaf => (chordObservations index leaf).output)
    (fun leaf => (chordObservations index leaf).geometric) (positions index))
  (reciprocal : Fin count → Rational)
  (reciprocalOriginal : ∀ index, reciprocal index = (stops index - starts index)⁻¹)
  (normalized : Fin count → List Partition.Interval)
  (occurrences : ∀ index, Fin (normalized index).length → Fin (leaves index).length)
  (inventory : ∀ index, positions index = List.ofFn (occurrences index))
  (normalizedOriginal : ∀ index (leaf : Fin (normalized index).length),
    (normalized index)[leaf.val]'leaf.isLt = Partition.Affine.normalize ⟨starts index, stops index⟩ (reciprocal index)
      (reciprocalOriginal index) (physical index (occurrences index leaf)))
  (leafWords : Fin count → List RefinementProgram)
  (leafWordsOriginal : ∀ index,
    leafWords index = (positions index).map (fun leaf => ((banks index).sources.get leaf).program))
  (parts : ∀ index, DependentVector fun leaf : Fin (leaves index).length =>
    AxisPartition 0 1 (cuts ((chords index).first leaf) ((chords index).last leaf)))
  (radial : ∀ index, DependentVector fun leaf : Fin (leaves index).length =>
    CellPrograms ((chords index).curves leaf) ((chords index).first leaf) ((chords index).last leaf)
      parameter ((parts index).get leaf))
  (tables : ∀ index, CellPrograms.Tables (radial index))
  (cellPrograms : ∀ index, DependentVector fun leaf : Fin (leaves index).length =>
    VectorData RefinementProgram ((parts index).get leaf).count)
  (cellProgramsOriginal : ∀ index leaf,
    (cellPrograms index).get leaf = (CellPrograms.Tables.programs (radial index) (tables index)).get leaf)
  (cellObservations : ∀ index (cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
    (starts := (chords index).first) (finishes := (chords index).last) (parts index)),
      (((cellPrograms index).get cell.1) cell.2).Observation)
  (rowWords : ∀ index, Fin (leaves index).length → List RefinementProgram)
  (rowWordsOriginal : ∀ index leaf, rowWords index leaf = List.ofFn ((cellPrograms index).get leaf))
  (rowFolds : ∀ index leaf, Additive.Sum.ObservedFold (fun cell => (cellObservations index ⟨leaf, cell⟩).output)
    (fun cell => (cellObservations index ⟨leaf, cell⟩).geometric)
      (List.ofFn fun cell : Fin ((parts index).get leaf).count => cell))
  (cells : ∀ index, List (Primitive.CellOccurrence (point := fun point : Canonical => point)
    (starts := (chords index).first) (finishes := (chords index).last) (parts index)))
  (cellsOriginal : ∀ index, cells index = Primitive.wordCells (point := fun point : Canonical => point)
    (starts := (chords index).first) (finishes := (chords index).last) (parts index) (chords index).positions)
  (cellFolds : ∀ index, Additive.Sum.ObservedFold (fun cell => (cellObservations index cell).output)
    (fun cell => (cellObservations index cell).geometric) (cells index))
  (canonical : Source parameter) (periodProgram : CertifiedProgram.Program periodOperations)
  (periodOriginal : periodProgram = canonical.periodProgram)
  (periodView : CoherentNamed × GeometricApproximation)
  (periodOutput : periodView.1 = RefinementProgram.outputSum canonical.word)
  (periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word)
  (initials : ∀ index, Endpoint.Observation canonical periodView (scans index).traversal.initial.direction)
  (terminals : ∀ index, Endpoint.Observation canonical periodView (scans index).traversal.terminal.direction)
  (initialCompared : ∀ index, NamedEquivalent (initials index).fold.1.name
    (PeriodMatrix.geometricNamed (initials index).fold.2).name)
  (terminalCompared : ∀ index, NamedEquivalent (terminals index).fold.1.name
    (PeriodMatrix.geometricNamed (terminals index).fold.2).name)
  (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name)
  (whole : Additive.Sum.ObservedFold (fun index => (observations index).output)
    (fun index => (observations index).geometric) (List.ofFn fun index : Fin count => index))

include positive roots scans defined proper banks chords coverScans coverIntervals coverOriginal
  rootPartials rootPartialsOriginal rawOriginal programs admitted observations leafObservations chordPrograms
  chordAdmitted chordObservations partials partialsOriginal pivots transverses pivotDerivatives transverseDerivatives
  pivotsOriginal transversesOriginal pivotDerivativesOriginal transverseDerivativesOriginal values radii factors
  radiiOriginal factorsOriginal common commonAdmitted positions positionsOriginal leafFolds chordFolds reciprocal
  reciprocalOriginal normalized occurrences inventory normalizedOriginal leafWords leafWordsOriginal parts radial
  tables cellPrograms cellProgramsOriginal cellObservations rowWords rowWordsOriginal rowFolds cells cellsOriginal
  cellFolds canonical periodProgram periodOriginal periodView periodOutput periodGeometric initials terminals
  initialCompared terminalCompared periodCompared whole

namespace WordInputs

/-- Adopt the supplied word caches together with optional source-leaf range programmes. -/
@[noinline] private def ofCachesWithRanges (commonRanges : Option (∀ index leaf,
    SlopeRange parameter ((chords index).pairedIntervals leaf 0) (pivots index leaf 0) (transverses index leaf 0))) :
    WordInputs roots scans programs observations canonical periodProgram periodView whole where
  positive := positive
  defined := defined
  proper := proper
  intervals := intervals
  covers := covers
  leaves := leaves
  physical := physical
  rawExpressions := rawExpressions
  floors := floors
  uppers := uppers
  numeratorFactors := numeratorFactors
  banks := banks
  chords := chords
  coverScans := coverScans
  coverIntervals := coverIntervals
  coverOriginal := coverOriginal
  rootPartials := rootPartials
  rootPartialsOriginal := rootPartialsOriginal
  rawOriginal := rawOriginal
  admitted := admitted
  leafObservations := leafObservations
  chordPrograms := chordPrograms
  chordAdmitted := chordAdmitted
  chordObservations := chordObservations
  partials := partials
  partialsOriginal := partialsOriginal
  pivots := pivots
  transverses := transverses
  pivotDerivatives := pivotDerivatives
  transverseDerivatives := transverseDerivatives
  pivotsOriginal := pivotsOriginal
  transversesOriginal := transversesOriginal
  pivotDerivativesOriginal := pivotDerivativesOriginal
  transverseDerivativesOriginal := transverseDerivativesOriginal
  values := values
  radii := radii
  factors := factors
  radiiOriginal := radiiOriginal
  factorsOriginal := factorsOriginal
  common := common
  commonAdmitted := commonAdmitted
  positions := positions
  positionsOriginal := positionsOriginal
  leafFolds := leafFolds
  chordFolds := chordFolds
  reciprocal := reciprocal
  reciprocalOriginal := reciprocalOriginal
  normalized := normalized
  occurrences := occurrences
  inventory := inventory
  normalizedOriginal := normalizedOriginal
  leafWords := leafWords
  leafWordsOriginal := leafWordsOriginal
  parts := parts
  radial := radial
  tables := tables
  cellPrograms := cellPrograms
  cellProgramsOriginal := cellProgramsOriginal
  cellObservations := cellObservations
  rowWords := rowWords
  rowWordsOriginal := rowWordsOriginal
  rowFolds := rowFolds
  cells := cells
  cellsOriginal := cellsOriginal
  cellFolds := cellFolds
  periodOriginal := periodOriginal
  periodOutput := periodOutput
  periodGeometric := periodGeometric
  initials := initials
  terminals := terminals
  initialCompared := initialCompared
  terminalCompared := terminalCompared
  periodCompared := periodCompared
  commonRanges := commonRanges

/-- Adopt the complete original construction operands behind one executable cache boundary.

Every supplied value, proof and nominal parent is retained literally.
The constructor runs no preparation, scan, programme, observation or fold
operation. Its opaque noinline boundary lets concrete dependent owners
reuse this already checked record construction without expanding its
complete layout in their own emission.
-/
@[noinline] def ofCaches : WordInputs roots scans programs observations canonical periodProgram periodView whole :=
  ofCachesWithRanges
    (positive := positive) (roots := roots) (scans := scans) (defined := defined) (proper := proper)
    (banks := banks) (chords := chords) (coverScans := coverScans) (coverIntervals := coverIntervals)
    (coverOriginal := coverOriginal) (rootPartials := rootPartials)
    (rootPartialsOriginal := rootPartialsOriginal) (rawOriginal := rawOriginal) (programs := programs)
    (admitted := admitted) (observations := observations) (leafObservations := leafObservations)
    (chordPrograms := chordPrograms) (chordAdmitted := chordAdmitted) (chordObservations := chordObservations)
    (partials := partials) (partialsOriginal := partialsOriginal) (pivots := pivots) (transverses := transverses)
    (pivotDerivatives := pivotDerivatives) (transverseDerivatives := transverseDerivatives)
    (pivotsOriginal := pivotsOriginal) (transversesOriginal := transversesOriginal)
    (pivotDerivativesOriginal := pivotDerivativesOriginal)
    (transverseDerivativesOriginal := transverseDerivativesOriginal) (values := values) (radii := radii)
    (factors := factors) (radiiOriginal := radiiOriginal) (factorsOriginal := factorsOriginal) (common := common)
    (commonAdmitted := commonAdmitted) (positions := positions) (positionsOriginal := positionsOriginal)
    (leafFolds := leafFolds) (chordFolds := chordFolds) (reciprocal := reciprocal)
    (reciprocalOriginal := reciprocalOriginal) (normalized := normalized) (occurrences := occurrences)
    (inventory := inventory) (normalizedOriginal := normalizedOriginal) (leafWords := leafWords)
    (leafWordsOriginal := leafWordsOriginal) (parts := parts) (radial := radial) (tables := tables)
    (cellPrograms := cellPrograms) (cellProgramsOriginal := cellProgramsOriginal)
    (cellObservations := cellObservations) (rowWords := rowWords) (rowWordsOriginal := rowWordsOriginal)
    (rowFolds := rowFolds) (cells := cells) (cellsOriginal := cellsOriginal) (cellFolds := cellFolds)
    (canonical := canonical) (periodProgram := periodProgram) (periodOriginal := periodOriginal)
    (periodView := periodView) (periodOutput := periodOutput) (periodGeometric := periodGeometric)
    (initials := initials) (terminals := terminals) (initialCompared := initialCompared)
    (terminalCompared := terminalCompared) (periodCompared := periodCompared) (whole := whole) none

/-- Complete cache adoption is the exact original record of the supplied operands. -/
theorem ofCaches_original :
    ofCaches
    (positive := positive) (roots := roots) (scans := scans) (defined := defined) (proper := proper)
    (banks := banks) (chords := chords) (coverScans := coverScans) (coverIntervals := coverIntervals)
    (coverOriginal := coverOriginal) (rootPartials := rootPartials)
    (rootPartialsOriginal := rootPartialsOriginal) (rawOriginal := rawOriginal) (programs := programs)
    (admitted := admitted) (observations := observations) (leafObservations := leafObservations)
    (chordPrograms := chordPrograms) (chordAdmitted := chordAdmitted) (chordObservations := chordObservations)
    (partials := partials) (partialsOriginal := partialsOriginal) (pivots := pivots) (transverses := transverses)
    (pivotDerivatives := pivotDerivatives) (transverseDerivatives := transverseDerivatives)
    (pivotsOriginal := pivotsOriginal) (transversesOriginal := transversesOriginal)
    (pivotDerivativesOriginal := pivotDerivativesOriginal)
    (transverseDerivativesOriginal := transverseDerivativesOriginal) (values := values) (radii := radii)
    (factors := factors) (radiiOriginal := radiiOriginal) (factorsOriginal := factorsOriginal) (common := common)
    (commonAdmitted := commonAdmitted) (positions := positions) (positionsOriginal := positionsOriginal)
    (leafFolds := leafFolds) (chordFolds := chordFolds) (reciprocal := reciprocal)
    (reciprocalOriginal := reciprocalOriginal) (normalized := normalized) (occurrences := occurrences)
    (inventory := inventory) (normalizedOriginal := normalizedOriginal) (leafWords := leafWords)
    (leafWordsOriginal := leafWordsOriginal) (parts := parts) (radial := radial) (tables := tables)
    (cellPrograms := cellPrograms) (cellProgramsOriginal := cellProgramsOriginal)
    (cellObservations := cellObservations) (rowWords := rowWords) (rowWordsOriginal := rowWordsOriginal)
    (rowFolds := rowFolds) (cells := cells) (cellsOriginal := cellsOriginal) (cellFolds := cellFolds)
    (canonical := canonical) (periodProgram := periodProgram) (periodOriginal := periodOriginal)
    (periodView := periodView) (periodOutput := periodOutput) (periodGeometric := periodGeometric)
    (initials := initials) (terminals := terminals) (initialCompared := initialCompared)
    (terminalCompared := terminalCompared) (periodCompared := periodCompared) (whole := whole)
 =
      ({
        positive := positive
        defined := defined
        proper := proper
        intervals := intervals
        covers := covers
        leaves := leaves
        physical := physical
        rawExpressions := rawExpressions
        floors := floors
        uppers := uppers
        numeratorFactors := numeratorFactors
        banks := banks
        chords := chords
        coverScans := coverScans
        coverIntervals := coverIntervals
        coverOriginal := coverOriginal
        rootPartials := rootPartials
        rootPartialsOriginal := rootPartialsOriginal
        rawOriginal := rawOriginal
        admitted := admitted
        leafObservations := leafObservations
        chordPrograms := chordPrograms
        chordAdmitted := chordAdmitted
        chordObservations := chordObservations
        partials := partials
        partialsOriginal := partialsOriginal
        pivots := pivots
        transverses := transverses
        pivotDerivatives := pivotDerivatives
        transverseDerivatives := transverseDerivatives
        pivotsOriginal := pivotsOriginal
        transversesOriginal := transversesOriginal
        pivotDerivativesOriginal := pivotDerivativesOriginal
        transverseDerivativesOriginal := transverseDerivativesOriginal
        values := values
        radii := radii
        factors := factors
        radiiOriginal := radiiOriginal
        factorsOriginal := factorsOriginal
        common := common
        commonAdmitted := commonAdmitted
        positions := positions
        positionsOriginal := positionsOriginal
        leafFolds := leafFolds
        chordFolds := chordFolds
        reciprocal := reciprocal
        reciprocalOriginal := reciprocalOriginal
        normalized := normalized
        occurrences := occurrences
        inventory := inventory
        normalizedOriginal := normalizedOriginal
        leafWords := leafWords
        leafWordsOriginal := leafWordsOriginal
        parts := parts
        radial := radial
        tables := tables
        cellPrograms := cellPrograms
        cellProgramsOriginal := cellProgramsOriginal
        cellObservations := cellObservations
        rowWords := rowWords
        rowWordsOriginal := rowWordsOriginal
        rowFolds := rowFolds
        cells := cells
        cellsOriginal := cellsOriginal
        cellFolds := cellFolds
        periodOriginal := periodOriginal
        periodOutput := periodOutput
        periodGeometric := periodGeometric
        initials := initials
        terminals := terminals
        initialCompared := initialCompared
        terminalCompared := terminalCompared
        periodCompared := periodCompared
      } : WordInputs roots scans programs observations canonical periodProgram periodView whole) := by rfl

end WordInputs

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords

end

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords.WordInputs

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Riemann.Periods

/-- Read one scalar from the original materialized dependent column and its retained finite row. -/
private theorem column_get {outer : Nat} {length : Fin outer → Nat} {α : Type}
    (entries : (index : Fin outer) → Fin (length index) → α)
    (index : Fin outer) (slot : Fin (length index)) :
    ((DependentVector.ofFn fun index => vectorOfFn (entries index)).get index) slot = entries index slot :=
  (congrArg (fun row : VectorData α (length index) => row slot) (DependentVector.ofFn_get _ index)).trans
    (vectorOfFn_apply _ slot)

variable {count : Nat} {parameter : Rational}
  {curves : Fin count → RationalCurve} {starts stops : Fin count → Rational}
  (roots : ∀ index, Prepared (curves index) (starts index) (stops index))
  (scans : ∀ index, Comparison (roots index).edge parameter)
  (positive : 0 < parameter)
  (defined : ∀ index time, (scans index).interval.Contains time → (curves index).denominatorAt time ≠ 0)
  (proper : ∀ index, starts index < stops index)

/-- The independent original scan includes the preparation's same initial endpoint. -/
private theorem scan_initial (index : Fin count) : (scans index).interval.Contains (starts index) := by
  have endpoint := (scans index).start_eq.trans (roots index).edge_start
  exact ⟨endpoint.le, endpoint.symm.trans_le (scans index).interval.valid⟩

/-- The independent original scan includes the preparation's same terminal endpoint. -/
private theorem scan_terminal (index : Fin count) : (scans index).interval.Contains (stops index) := by
  have endpoint := (scans index).stop_eq.trans (roots index).edge_stop
  exact ⟨(scans index).interval.valid.trans_eq endpoint, endpoint.ge⟩

/-- The complete new source word remains indexed by the same supplied roots, independent scans and canonical period.

The existing sigma and observed-fold containers retain only genuinely
constructed programme and observation columns. All geometric certificates
stay in the original WordInputs object; no desired source reading is stored.
-/
abbrev Preparation (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation) :=
  (programs : Fin count → RefinementProgram) ×
  (observations : (index : Fin count) → (programs index).Observation) ×
  (whole : Sum.ObservedFold (fun index => (observations index).output)
    (fun index => (observations index).geometric) (List.ofFn fun index : Fin count => index)) ×
  WordInputs roots scans programs observations canonical canonical.periodProgram period whole

namespace Preparation

variable {canonical : Source parameter} {period : CoherentNamed × GeometricApproximation}

/-- Read the same completed positive-turning programme column. -/
abbrev programs (cached : Preparation roots scans canonical period) := cached.1

/-- Read the same complete programme observations. -/
abbrev observations (cached : Preparation roots scans canonical period) := cached.2.1

/-- Read the same original chronological whole observed fold. -/
abbrev whole (cached : Preparation roots scans canonical period) := cached.2.2.1

/-- Read the complete original canonical geometry and endpoint input without rebuilding a column. -/
abbrev input (cached : Preparation roots scans canonical period) := cached.2.2.2

end Preparation

/-- Complete only the missing geometric stream and controller beside the supplied original programme head. -/
private def observeHead (program : RefinementProgram) (head : CoherentNamed) (original : head = program.output) :
    program.Observation :=
  let geometric := program.geometric
  let compared := Program.Comparison.output_equivalent_geometric_ofObservations program head geometric original rfl
  RefinementProgram.Observation.ofCaches program head geometric original rfl compared rfl

/-- The canonical endpoint's actual normalized folds compare through its saved raw and period observations.

The original canonical quarter heads retain their programme equations.
The saved whole-period controller and endpoint observations then supply
the same normalized fold comparison without another observation.
-/
private def endpointCompared (canonical : Source parameter) (heads : VectorData CoherentNamed 4)
    (headsOriginal : ∀ index, heads index = (canonical.programs index).output)
    (period : CoherentNamed × GeometricApproximation)
    (periodCompared : NamedEquivalent period.1.name
      (PeriodMatrix.geometricNamed period.2).name)
    {phase : Direction parameter} (endpoint : Endpoint.Observation canonical period phase) :=
  Endpoint.equivalent endpoint.initial.quadrant endpoint.initial.time endpoint.raw period endpoint.fold endpoint.fold_eq
    (Endpoint.folds_equivalent canonical endpoint.initial.quadrant endpoint.initial.program heads endpoint.head
      headsOriginal endpoint.head_eq endpoint.raw endpoint.raw_output endpoint.raw_geometric) periodCompared

variable (canonical : Source parameter) (heads : VectorData CoherentNamed 4)
  (headsOriginal : ∀ index, heads index = (canonical.programs index).output)
  (period : CoherentNamed × GeometricApproximation)
  (periodOriginal : period.1 = RefinementProgram.outputSum canonical.word)
  (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)

/-- The original materialized source-bank column retains each saved scan cover and its actual scalar/table indices. -/
abbrev Covers (raw : Fin count → RationalPolynomial) (floors uppers numerators : Fin count → Rational) :=
  DependentVector fun index : Fin count => CoverSources (roots index) (scans index).interval
    (scans index).traversal.cover (scans index).traversal.cover.leaves
    (fun leaf => ((scans index).traversal.cover.leaves[leaf.val]'leaf.isLt).interval)
    (raw index) (floors index) (uppers index) (numerators index)

/-- The symmetric interval programme retains admission to its exact normalized coefficient. -/
private def commonProgramme (parameter : Rational) (positive : 0 < parameter) (radius : Rational) :
    {program : RefinementProgram // program.Admits (fun time =>
      (⟨2 * radius / (1 + parameter * (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical))} := by
  let source := Circle.Source.quadraticInterval parameter positive (-radius) radius
  let program := source.program.scale (⟨1 / 2, 0⟩ : Canonical)
  refine ⟨program, ?_⟩
  have admitted := Circle.Source.quadratic_interval_half_admits positive (-radius) radius
    1 (1 + 2 * parameter * ((-radius) ^ 2 + (radius - -radius) ^ 2))
    (4 * (radius - -radius) ^ 2) source program rfl
  apply admitted.congr
  intro time _ _
  rewrite [show radius - -radius = 2 * radius by ring1]
  rfl

/-- Complete chord, quotient, radial-cell and endpoint caches from the same retained cover-source column.

Each original scan cover supplies its actual bounded leaves. Selected chords
use their source-derived direct covers; the remaining chords use scans. The same
materialized chord and scalar columns feed the source, cell and endpoint
factories before the original WordInputs constructor adopts their folds.
The admitted programme column, complete observations and chronological
whole are supplied original operands and are not reconstructed here.
-/
@[noinline] private def ofCoversSelectingCore (enclose : Bool)
    (direct : ∀ index : Fin count, Fin (scans index).traversal.cover.leaves.length → Bool)
    {raw : Fin count → RationalPolynomial} {floors uppers numerators : Fin count → Rational}
    (banks : Covers roots scans raw floors uppers numerators)
    (partials : Fin count → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ index, partials index = (roots index).edge.derivatives)
    (rawOriginal : ∀ index, raw index = (roots index).turningExpression (partials index) parameter)
    (programs : Fin count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((roots index).turningCoefficient parameter))
    (observations : ∀ index, (programs index).Observation)
    (whole : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) (List.ofFn fun index : Fin count => index)) :
    WordInputs roots scans programs observations canonical canonical.periodProgram period whole :=
  let physical := fun index (leaf : Fin (scans index).traversal.cover.leaves.length) =>
    ((scans index).traversal.cover.leaves[leaf.val]'leaf.isLt).interval
  let initial := scan_initial roots scans
  let terminal := scan_terminal roots scans
  have leafDefined (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length)
      (time : Rational) (inside : ((scans index).traversal.cover.leaves[leaf.val]'leaf.isLt).1.Contains time) :
      (curves index).denominatorAt time ≠ 0 := by
    have bounds := (scans index).traversal.cover.leaves_bounds _ (List.getElem_mem leaf.isLt)
    exact defined index time ⟨bounds.1.trans inside.1, inside.2.trans bounds.2⟩
  let chords := DependentVector.ofFn fun index : Fin count =>
    Chords.prepareQuadraticSelecting (banks.get index) (direct index) parameter positive (leafDefined index)
  let chordExpressions := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    Line.turningExpression ((chords.get index).first leaf) ((chords.get index).last leaf) parameter 0 1
  have expressionOriginal (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      (chordExpressions.get index) leaf = Line.turningExpression ((chords.get index).first leaf)
        ((chords.get index).last leaf) parameter 0 1 :=
    column_get (fun index leaf => Line.turningExpression ((chords.get index).first leaf)
      ((chords.get index).last leaf) parameter 0 1) index leaf
  let ceilings := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    (⟨((chords.get index).first leaf).re, ((chords.get index).first leaf).im⟩ : Algebra.Quadratic.Pair Rational
      parameter).norm +
    (⟨((chords.get index).last leaf).re, ((chords.get index).last leaf).im⟩ : Algebra.Quadratic.Pair Rational
      parameter).norm
  have ceilingOriginal (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      (ceilings.get index) leaf =
        (⟨((chords.get index).first leaf).re, ((chords.get index).first leaf).im⟩ : Algebra.Quadratic.Pair Rational
          parameter).norm +
        (⟨((chords.get index).last leaf).re, ((chords.get index).last leaf).im⟩ : Algebra.Quadratic.Pair Rational
          parameter).norm :=
    column_get (fun index leaf =>
      (⟨((chords.get index).first leaf).re, ((chords.get index).first leaf).im⟩ : Algebra.Quadratic.Pair Rational
        parameter).norm +
      (⟨((chords.get index).last leaf).re, ((chords.get index).last leaf).im⟩ : Algebra.Quadratic.Pair Rational
        parameter).norm) index leaf
  let numerators := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    ((1 - 0) * (((chords.get index).first leaf).re * ((chords.get index).last leaf).im -
      ((chords.get index).first leaf).im * ((chords.get index).last leaf).re)) ^ 2
  let chordReciprocals := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    ((ceilings.get index) leaf)⁻¹
  let scaledNumerators := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    Ascending.Rational.Basic.scale ((chordReciprocals.get index) leaf) ((chordExpressions.get index) leaf).numerator
  let residuals := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    Ascending.Rational.Reciprocal.residual ((chordExpressions.get index) leaf).denominator
      ((chordReciprocals.get index) leaf)
  let chordBlocks := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    Data.Rat.Geometric.Contraction.block (min 1 parameter * (chords.get index).minima leaf)
      ((ceilings.get index) leaf)
  have numeratorOriginal (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      (numerators.get index) leaf =
        ((1 - 0) * (((chords.get index).first leaf).re * ((chords.get index).last leaf).im -
          ((chords.get index).first leaf).im * ((chords.get index).last leaf).re)) ^ 2 :=
    column_get (fun index leaf =>
      ((1 - 0) * (((chords.get index).first leaf).re * ((chords.get index).last leaf).im -
        ((chords.get index).first leaf).im * ((chords.get index).last leaf).re)) ^ 2) index leaf
  have reciprocalOriginal (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      (chordReciprocals.get index) leaf = ((ceilings.get index) leaf)⁻¹ :=
    column_get (fun index leaf => ((ceilings.get index) leaf)⁻¹) index leaf
  have scaledOriginal (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      (scaledNumerators.get index) leaf = Ascending.Rational.Basic.scale ((chordReciprocals.get index) leaf)
        ((chordExpressions.get index) leaf).numerator :=
    column_get (fun index leaf => Ascending.Rational.Basic.scale ((chordReciprocals.get index) leaf)
      ((chordExpressions.get index) leaf).numerator) index leaf
  have residualOriginal (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      (residuals.get index) leaf = Ascending.Rational.Reciprocal.residual
        ((chordExpressions.get index) leaf).denominator ((chordReciprocals.get index) leaf) :=
    column_get (fun index leaf => Ascending.Rational.Reciprocal.residual
      ((chordExpressions.get index) leaf).denominator ((chordReciprocals.get index) leaf)) index leaf
  have blockOriginal (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      (chordBlocks.get index) leaf = Data.Rat.Geometric.Contraction.block
        (min 1 parameter * (chords.get index).minima leaf) ((ceilings.get index) leaf) :=
    column_get (fun index leaf => Data.Rat.Geometric.Contraction.block
      (min 1 parameter * (chords.get index).minima leaf) ((ceilings.get index) leaf)) index leaf
  let chordSources := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn fun leaf =>
    (chords.get index).prepareQuadraticSource leaf positive (leafDefined index leaf)
      ((chordExpressions.get index) leaf) (expressionOriginal index leaf)
      ((ceilings.get index) leaf) (ceilingOriginal index leaf) ((numerators.get index) leaf)
      (numeratorOriginal index leaf) ((chordReciprocals.get index) leaf) (reciprocalOriginal index leaf)
      ((scaledNumerators.get index) leaf) ((residuals.get index) leaf)
      (scaledOriginal index leaf) (residualOriginal index leaf) ((chordBlocks.get index) leaf)
      (blockOriginal index leaf)
  have normBounds (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length)
      (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      min 1 parameter * (chords.get index).minima leaf ≤
        (((chords.get index).preparations.get leaf).position parameter time).norm ∧
      (((chords.get index).preparations.get leaf).position parameter time).norm ≤ (ceilings.get index) leaf := by
    have actual := quadratic_halfPlane_segment_norm ((chords.get index).source leaf) ((chords.get index).cell leaf)
      ((chords.get index).first leaf) ((chords.get index).last leaf)
      ((chords.get index).first_point leaf) ((chords.get index).last_point leaf) (leafDefined index leaf)
      ((chords.get index).curves leaf) ((chords.get index).curves_original leaf)
      ((chords.get index).preparations.get leaf) ((chords.get index).pivots leaf)
      ((chords.get index).pivots_source leaf) ((chords.get index).minima leaf)
      ((chords.get index).minima_source leaf) parameter positive time lower upper
    exact ⟨actual.1, actual.2.trans_eq (ceilingOriginal index leaf).symm⟩
  have lowerPositive (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      0 < min 1 parameter * (chords.get index).minima leaf := by
    exact (quadratic_halfPlane_segment_bounds ((chords.get index).source leaf) ((chords.get index).cell leaf)
      ((chords.get index).first leaf) ((chords.get index).last leaf)
      ((chords.get index).first_point leaf) ((chords.get index).last_point leaf) (leafDefined index leaf)
      ((chords.get index).curves leaf) ((chords.get index).curves_original leaf)
      ((chords.get index).preparations.get leaf) ((chords.get index).pivots leaf)
      ((chords.get index).pivots_source leaf) ((chords.get index).minima leaf)
      ((chords.get index).minima_source leaf) parameter positive ((chordExpressions.get index) leaf)
      (expressionOriginal index leaf) ((ceilings.get index) leaf) (ceilingOriginal index leaf)
      ((numerators.get index) leaf) (numeratorOriginal index leaf)).1
  let parts := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn fun leaf =>
    AxisPartition.build 0 1 (by decide) (cuts ((chords.get index).first leaf) ((chords.get index).last leaf))
  let radial := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn fun leaf =>
    CellPrograms.ofBounds ((chords.get index).curves leaf) ((chords.get index).first leaf)
      ((chords.get index).last leaf) ((chords.get index).curves_original leaf) parameter
      ((parts.get index).get leaf) ⟨(chords.get index).curves leaf, rfl⟩
      ((chords.get index).preparations.get leaf) (min 1 parameter * (chords.get index).minima leaf)
      ((ceilings.get index) leaf) ((chordReciprocals.get index) leaf) ((chordBlocks.get index) leaf)
      (lowerPositive index leaf) (normBounds index leaf) (reciprocalOriginal index leaf) (blockOriginal index leaf)
  let tables := DependentVector.ofFn fun index : Fin count =>
    CellPrograms.Tables.prepare (radial.get index) none (fun _ => none) (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ => none) (fun _ => none)
  let pairedPartials := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    vectorOfFn fun side : Fin 2 => ((chords.get index).pairedPreparations leaf side).edge.derivatives
  let pivots := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    vectorOfFn fun side : Fin 2 => if ((chords.get index).cell leaf).axis then
      ((chords.get index).pairedPreparations leaf side).edge.imagPart else
        ((chords.get index).pairedPreparations leaf side).edge.realPart
  let transverses := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    vectorOfFn fun side : Fin 2 => if ((chords.get index).cell leaf).axis then
      DensePolynomial.scale (-1 / parameter) ((chords.get index).pairedPreparations leaf side).edge.realPart else
        ((chords.get index).pairedPreparations leaf side).edge.imagPart
  let pivotDerivatives := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    vectorOfFn fun side : Fin 2 => Dense.Derivative.derivative (((pivots.get index) leaf) side)
  let transverseDerivatives := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    vectorOfFn fun side : Fin 2 => Dense.Derivative.derivative (((transverses.get index) leaf) side)
  let values := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn fun leaf =>
    DependentVector.ofFn fun side : Fin 2 => Quotient.Values.ofPolynomials
      (((transverses.get index) leaf) side) (((pivots.get index) leaf) side)
      (((transverseDerivatives.get index) leaf) side) (((pivotDerivatives.get index) leaf) side)
      ((chords.get index).pairedIntervals leaf side)
  let radii := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    (((values.get index).get leaf).get 0).numeratorBounds.value /
      ((chords.get index).cell leaf).pivotCertificate.squaredFloor + 1
  let factors := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    1 / (2 * (radii.get index) leaf)
  let commonFor := fun index leaf => commonProgramme parameter positive ((radii.get index) leaf)
  let common := if enclose then commonFor else
    let saved := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn (commonFor index)
    fun index leaf => (saved.get index).get leaf
  have selectedPivot (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      ((pivots.get index) leaf) 0 = ((chords.get index).cell leaf).pivot := by
    dsimp only [pivots]
    rewrite [DependentVector.ofFn_get, vectorOfFn_apply, vectorOfFn_apply]
    exact ((chords.get index).cell leaf).pivot_axis.symm
  let commonRanges : Option (∀ index leaf, SlopeRange parameter ((chords.get index).pairedIntervals leaf 0)
      (((pivots.get index) leaf) 0) (((transverses.get index) leaf) 0)) :=
    if enclose then
      let rows := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn fun leaf =>
        let certified := ((chords.get index).cell leaf).pivotCertificate.quotientRadius
          (((transverses.get index) leaf) 0)
        let retained := commonProgramme parameter positive certified.val
        show SlopeRange parameter ((chords.get index).pairedIntervals leaf 0)
            (((pivots.get index) leaf) 0) (((transverses.get index) leaf) 0) from
          ⟨certified.val, certified.property.1, by
            rw [selectedPivot index leaf]
            exact certified.property.2, 1 / (2 * certified.val), rfl, retained.val, retained.property⟩
      some (fun index leaf => (rows.get index).get leaf)
    else none
  let leafObservations := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn fun leaf =>
    observeHead ((banks.get index).sources.get leaf).program ((banks.get index).heads leaf)
      ((banks.get index).heads_original leaf)
  let chordObservations := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn fun leaf =>
    RefinementProgram.Observation.prepare ((chordSources.get index).get leaf).program
  let positions := fun index : Fin count => (chords.get index).positions
  let leafFolds := DependentVector.ofFn fun index : Fin count => Sum.observedFold
    (fun leaf => ((leafObservations.get index).get leaf).output)
    (fun leaf => ((leafObservations.get index).get leaf).geometric)
    (fun leaf => ((leafObservations.get index).get leaf).comparison) (positions index)
  let chordFolds := DependentVector.ofFn fun index : Fin count => Sum.observedFold
    (fun leaf => ((chordObservations.get index).get leaf).output)
    (fun leaf => ((chordObservations.get index).get leaf).geometric)
    (fun leaf => ((chordObservations.get index).get leaf).comparison) (positions index)
  let intervalReciprocals := vectorOfFn fun index : Fin count => (stops index - starts index)⁻¹
  let normalized := DependentVector.ofFn fun index : Fin count => List.ofFn fun leaf =>
    Partition.Affine.normalize ⟨starts index, stops index⟩ (intervalReciprocals index)
      (vectorOfFn_apply _ index) (physical index leaf)
  have normalizedLength (index : Fin count) :
      (normalized.get index).length = (scans index).traversal.cover.leaves.length :=
    (congrArg List.length (DependentVector.ofFn_get _ index)).trans OfFn.Basic.length_ofFn
  let leafWords := vectorOfFn fun index : Fin count => (positions index).map
    (fun leaf => ((banks.get index).sources.get leaf).program)
  let cellPrograms := fun index : Fin count => CellPrograms.Tables.programs (radial.get index) (tables.get index)
  let cellObservations := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn fun leaf =>
    DependentVector.ofFn fun cell => observeHead ((cellPrograms index).get leaf cell)
      (CellPrograms.head ((radial.get index).get leaf) cell)
      ((CellPrograms.head_original ((radial.get index).get leaf) cell).trans
        (congrArg RefinementProgram.output
          (((congrArg (fun row => row cell)
            (CellPrograms.Tables.programs_original (radial.get index) (tables.get index) leaf)).trans
            (CellPrograms.programs_get ((radial.get index).get leaf) cell)).symm)))
  let rowWords := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    List.ofFn ((cellPrograms index).get leaf)
  let rowFolds := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn fun leaf =>
    Sum.observedFold (fun cell => (((cellObservations.get index).get leaf).get cell).output)
      (fun cell => (((cellObservations.get index).get leaf).get cell).geometric)
      (fun cell => (((cellObservations.get index).get leaf).get cell).comparison)
      (List.ofFn fun cell => cell)
  let cells := DependentVector.ofFn fun index : Fin count => Primitive.wordCells
    (point := fun point : Canonical => point) (starts := (chords.get index).first)
    (finishes := (chords.get index).last) (parts.get index) (positions index)
  let cellFolds := DependentVector.ofFn fun index : Fin count => Sum.observedFold
    (fun cell => (((cellObservations.get index).get cell.1).get cell.2).output)
    (fun cell => (((cellObservations.get index).get cell.1).get cell.2).geometric)
    (fun cell => (((cellObservations.get index).get cell.1).get cell.2).comparison) (cells.get index)
  let initials := DependentVector.ofFn fun index : Fin count =>
    Endpoint.Observation.prepare canonical period heads headsOriginal (scans index).traversal.initial.direction
  let terminals := DependentVector.ofFn fun index : Fin count =>
    Endpoint.Observation.prepare canonical period heads headsOriginal (scans index).traversal.terminal.direction
  let periodCompared := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
    (fun entry => canonical.programs entry) heads headsOriginal [0, 1, 2, 3]
    period.1 period.2 periodOriginal periodGeometric
  have chordAdmitted (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      ((chordSources.get index).get leaf).program.Admits
        (((chords.get index).preparations.get leaf).turningCoefficient parameter) :=
    (chords.get index).quadraticSource_admitted leaf positive (leafDefined index leaf)
      ((chordExpressions.get index) leaf) (expressionOriginal index leaf)
      ((ceilings.get index) leaf) (ceilingOriginal index leaf)
      ((numerators.get index) leaf) (numeratorOriginal index leaf) ((chordSources.get index).get leaf)
  let input := ofCachesWithRanges (positive := positive) (roots := roots) (scans := scans)
    (defined := defined) (proper := proper)
    (banks := fun index => banks.get index) (chords := fun index => chords.get index)
    (coverScans := scans) (coverIntervals := fun _ => rfl) (coverOriginal := fun _ => rfl)
    (rootPartials := partials) (rootPartialsOriginal := partialsOriginal)
    (rawOriginal := rawOriginal) (programs := programs) (admitted := admitted)
    (observations := observations)
    (leafObservations := fun index leaf => (leafObservations.get index).get leaf)
    (chordPrograms := fun index leaf => ((chordSources.get index).get leaf).program)
    (chordAdmitted := chordAdmitted)
    (chordObservations := fun index leaf => (chordObservations.get index).get leaf)
    (partials := fun index leaf side => ((pairedPartials.get index) leaf) side)
    (partialsOriginal := fun index leaf side => by
      dsimp only [pairedPartials]
      rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
      exact vectorOfFn_apply _ side)
    (pivots := fun index leaf side => ((pivots.get index) leaf) side)
    (transverses := fun index leaf side => ((transverses.get index) leaf) side)
    (pivotDerivatives := fun index leaf side => ((pivotDerivatives.get index) leaf) side)
    (transverseDerivatives := fun index leaf side => ((transverseDerivatives.get index) leaf) side)
    (pivotsOriginal := fun index leaf side => by
      dsimp only [pivots]
      rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
      exact vectorOfFn_apply _ side)
    (transversesOriginal := fun index leaf side => by
      dsimp only [transverses]
      rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
      exact vectorOfFn_apply _ side)
    (pivotDerivativesOriginal := fun index leaf side => by
      dsimp only [pivotDerivatives]
      rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
      exact vectorOfFn_apply _ side)
    (transverseDerivativesOriginal := fun index leaf side => by
      dsimp only [transverseDerivatives]
      rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
      exact vectorOfFn_apply _ side)
    (values := fun index leaf side => ((values.get index).get leaf).get side)
    (radii := fun index leaf => (radii.get index) leaf) (factors := fun index leaf => (factors.get index) leaf)
    (radiiOriginal := column_get (fun index leaf =>
      (((values.get index).get leaf).get 0).numeratorBounds.value /
        ((chords.get index).cell leaf).pivotCertificate.squaredFloor + 1))
    (factorsOriginal := column_get (fun index leaf => 1 / (2 * (radii.get index) leaf)))
    (common := fun index leaf => (common index leaf).val)
    (commonAdmitted := fun index leaf => (common index leaf).property)
    (positions := positions) (positionsOriginal := fun _ => rfl)
    (leafFolds := fun index => leafFolds.get index) (chordFolds := fun index => chordFolds.get index)
    (reciprocal := intervalReciprocals) (reciprocalOriginal := vectorOfFn_apply _)
    (normalized := fun index => normalized.get index)
    (occurrences := fun index leaf => Fin.cast (normalizedLength index) leaf)
    (inventory := fun index => ((chords.get index).positions_original).trans
      (OfFn.Basic.ofFn_cast (normalizedLength index) (fun leaf => leaf)).symm)
    (normalizedOriginal := fun index leaf => by
      have original := DependentVector.ofFn_get
        (fun index : Fin count => List.ofFn fun leaf =>
          Partition.Affine.normalize ⟨starts index, stops index⟩ (intervalReciprocals index)
            (vectorOfFn_apply _ index) (physical index leaf)) index
      have bound : leaf.val < (List.ofFn fun slot =>
          Partition.Affine.normalize ⟨starts index, stops index⟩ (intervalReciprocals index)
            (vectorOfFn_apply _ index) (physical index slot)).length :=
        Eq.mp (congrArg (fun entries => leaf.val < entries.length) original) leaf.isLt
      exact (getElem_congr original rfl leaf.isLt).trans
        (OfFn.Basic.getElem_ofFn _ (Fin.cast (normalizedLength index) leaf) bound))
    (leafWords := leafWords) (leafWordsOriginal := vectorOfFn_apply _)
    (parts := fun index => parts.get index) (radial := fun index => radial.get index)
    (tables := fun index => tables.get index) (cellPrograms := cellPrograms)
    (cellProgramsOriginal := fun _ _ => rfl)
    (cellObservations := fun index cell => ((cellObservations.get index).get cell.1).get cell.2)
    (rowWords := fun index leaf => (rowWords.get index) leaf) (rowWordsOriginal := column_get
      (fun index leaf => List.ofFn ((cellPrograms index).get leaf)))
    (rowFolds := fun index leaf => (rowFolds.get index).get leaf)
    (cells := fun index => cells.get index) (cellsOriginal := DependentVector.ofFn_get _)
    (cellFolds := fun index => cellFolds.get index) (canonical := canonical)
    (periodProgram := canonical.periodProgram) (periodOriginal := rfl)
    (periodView := period) (periodOutput := periodOriginal) (periodGeometric := periodGeometric)
    (initials := fun index => initials.get index) (terminals := fun index => terminals.get index)
    (initialCompared := fun index => endpointCompared canonical heads headsOriginal period periodCompared
      (initials.get index))
    (terminalCompared := fun index => endpointCompared canonical heads headsOriginal period periodCompared
      (terminals.get index)) (periodCompared := periodCompared) (whole := whole) commonRanges
  input

/-- Complete chord, quotient, radial-cell and endpoint caches from the same retained cover-source column.

Each original scan cover supplies its actual bounded leaves. Selected chords
use their source-derived direct covers; the remaining chords use scans. The same
materialized chord and scalar columns feed the source, cell and endpoint
factories before the original WordInputs constructor adopts their folds.
The admitted programme column, complete observations and chronological
whole are supplied original operands and are not reconstructed here.
-/
@[noinline] def ofCoversSelecting
    (direct : ∀ index : Fin count, Fin (scans index).traversal.cover.leaves.length → Bool)
    {raw : Fin count → RationalPolynomial} {floors uppers numerators : Fin count → Rational}
    (banks : Covers roots scans raw floors uppers numerators)
    (partials : Fin count → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ index, partials index = (roots index).edge.derivatives)
    (rawOriginal : ∀ index, raw index = (roots index).turningExpression (partials index) parameter)
    (programs : Fin count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((roots index).turningCoefficient parameter))
    (observations : ∀ index, (programs index).Observation)
    (whole : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) (List.ofFn fun index : Fin count => index)) :
    WordInputs roots scans programs observations canonical canonical.periodProgram period whole :=
  ofCoversSelectingCore (roots := roots) (scans := scans) (positive := positive) (defined := defined)
    (proper := proper) (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal)
    (period := period) (periodOriginal := periodOriginal) (periodGeometric := periodGeometric)
    false direct banks partials partialsOriginal rawOriginal programs admitted observations whole

/-- Share every original covered-word cache and use certified local slope ranges for its common programmes.

The selection callback still chooses the original leaf's chord
construction. The actual pivot and transverse tables on each same
physical leaf determine the retained common interval.
-/
@[noinline] def ofCoversSelectingEnclosed
    (direct : ∀ index : Fin count, Fin (scans index).traversal.cover.leaves.length → Bool)
    {raw : Fin count → RationalPolynomial} {floors uppers numerators : Fin count → Rational}
    (banks : Covers roots scans raw floors uppers numerators)
    (partials : Fin count → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ index, partials index = (roots index).edge.derivatives)
    (rawOriginal : ∀ index, raw index = (roots index).turningExpression (partials index) parameter)
    (programs : Fin count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((roots index).turningCoefficient parameter))
    (observations : ∀ index, (programs index).Observation)
    (whole : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) (List.ofFn fun index : Fin count => index)) :
    WordInputs roots scans programs observations canonical canonical.periodProgram period whole :=
  ofCoversSelectingCore (roots := roots) (scans := scans) (positive := positive) (defined := defined)
    (proper := proper) (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal)
    (period := period) (periodOriginal := periodOriginal) (periodGeometric := periodGeometric)
    true direct banks partials partialsOriginal rawOriginal programs admitted observations whole

/-- Construct the original covered word with independently scanned endpoint chords. -/
def ofCovers
    {raw : Fin count → RationalPolynomial} {floors uppers numerators : Fin count → Rational}
    (banks : Covers roots scans raw floors uppers numerators)
    (partials : Fin count → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ index, partials index = (roots index).edge.derivatives)
    (rawOriginal : ∀ index, raw index = (roots index).turningExpression (partials index) parameter)
    (programs : Fin count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((roots index).turningCoefficient parameter))
    (observations : ∀ index, (programs index).Observation)
    (whole : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) (List.ofFn fun index : Fin count => index)) :
    WordInputs roots scans programs observations canonical canonical.periodProgram period whole :=
  ofCoversSelecting (roots := roots) (scans := scans) (positive := positive) (defined := defined)
    (proper := proper) (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal)
    (period := period) (periodOriginal := periodOriginal) (periodGeometric := periodGeometric)
    (fun _ _ => false) banks partials partialsOriginal rawOriginal programs admitted observations whole

/-- Each constructed word retains the supplied cover bank at its original occurrence. -/
theorem ofCovers_bank
    {raw : Fin count → RationalPolynomial} {floors uppers numerators : Fin count → Rational}
    (banks : Covers roots scans raw floors uppers numerators)
    (partials : Fin count → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ index, partials index = (roots index).edge.derivatives)
    (rawOriginal : ∀ index, raw index = (roots index).turningExpression (partials index) parameter)
    (programs : Fin count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((roots index).turningCoefficient parameter))
    (observations : ∀ index, (programs index).Observation)
    (whole : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) (List.ofFn fun index : Fin count => index))
    (index : Fin count) :
    HEq ((ofCovers (roots := roots) (scans := scans) (positive := positive) (defined := defined)
      (proper := proper) (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal)
      (period := period) (periodOriginal := periodOriginal) (periodGeometric := periodGeometric)
      banks partials partialsOriginal rawOriginal programs admitted observations whole).banks index)
      (banks.get index) := by
  rfl

/-- Each constructed word retains the supplied cover bank at its original occurrence. -/
theorem ofCoversSelecting_bank
    (direct : ∀ index : Fin count, Fin (scans index).traversal.cover.leaves.length → Bool)
    {raw : Fin count → RationalPolynomial} {floors uppers numerators : Fin count → Rational}
    (banks : Covers roots scans raw floors uppers numerators)
    (partials : Fin count → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ index, partials index = (roots index).edge.derivatives)
    (rawOriginal : ∀ index, raw index = (roots index).turningExpression (partials index) parameter)
    (programs : Fin count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((roots index).turningCoefficient parameter))
    (observations : ∀ index, (programs index).Observation)
    (whole : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) (List.ofFn fun index : Fin count => index))
    (index : Fin count) :
    HEq ((ofCoversSelecting (roots := roots) (scans := scans) (positive := positive) (defined := defined)
      (proper := proper) (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal)
      (period := period) (periodOriginal := periodOriginal) (periodGeometric := periodGeometric)
      direct banks partials partialsOriginal rawOriginal programs admitted observations whole).banks index)
      (banks.get index) := by
  rfl

/-- Construct the missing canonical source and endpoint family from the supplied original scans.

Every new column is materialized once outside downstream getters. The
original curves, preparations, source covers and independent comparisons
remain the parent objects of all quotient, chord and radial-cell caches.
The retained canonical quarter heads and period are adopted verbatim.
-/
@[noinline] def ofScans : Preparation roots scans canonical period :=
  let partials := vectorOfFn (fun index => (roots index).edge.derivatives)
  let real := vectorOfFn (fun index => Lipschitz.denseHornerSqBounds (roots index).edge.realPart
    (scans index).interval)
  let imaginary := vectorOfFn (fun index => Lipschitz.denseHornerSqBounds (roots index).edge.imagPart
    (scans index).interval)
  let realDerivative := vectorOfFn (fun index => Lipschitz.denseHornerSqBounds ((partials index).get 0)
    (scans index).interval)
  let imaginaryDerivative := vectorOfFn (fun index => Lipschitz.denseHornerSqBounds ((partials index).get 1)
    (scans index).interval)
  let floors := vectorOfFn (fun index => (scans index).traversal.cover.leaves.map
    (fun leaf => leaf.2.pivotCertificate.squaredFloor))
  let minimum := vectorOfFn (fun index => Data.Rat.List.Minimum.positiveMinimum (floors index))
  let raw := vectorOfFn (fun index => (roots index).turningExpression (partials index) parameter)
  let reciprocals := vectorOfFn (fun index => ((real index).value + parameter * (imaginary index).value)⁻¹)
  let blocks := vectorOfFn (fun index => Data.Rat.Geometric.Contraction.block (min 1 parameter * minimum index)
    ((real index).value + parameter * (imaginary index).value))
  let physical := fun index (leaf : Fin (scans index).traversal.cover.leaves.length) =>
    ((scans index).traversal.cover.leaves[leaf.val]'leaf.isLt).interval
  let initial := scan_initial roots scans
  let terminal := scan_terminal roots scans
  let banks := DependentVector.ofFn fun index : Fin count =>
    CoverSources.prepareQuadratic (roots index) (scans index).interval (scans index).traversal.cover
      (scans index).traversal.cover.leaves rfl (physical index) (fun _ => rfl) (partials index)
      (real index) (imaginary index) (realDerivative index) (imaginaryDerivative index)
      (vectorOfFn_apply _ index) (vectorOfFn_apply _ index) (vectorOfFn_apply _ index)
      (vectorOfFn_apply _ index) (initial index) (terminal index) (floors index) (vectorOfFn_apply _ index)
      (minimum index) (vectorOfFn_apply _ index) parameter positive (raw index) (vectorOfFn_apply _ index)
      (reciprocals index) (vectorOfFn_apply _ index) (blocks index) (vectorOfFn_apply _ index)
  let programs := fun index : Fin count => (banks.get index).whole.program
  let observations := DependentVector.ofFn fun index : Fin count =>
    observeHead (programs index) (banks.get index).output (banks.get index).output_original
  let whole := Sum.observedFold (fun index => (observations.get index).output)
    (fun index => (observations.get index).geometric) (fun index => (observations.get index).comparison)
    (List.ofFn fun index : Fin count => index)
  have rootDomain (index : Fin count) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      (curves index).denominatorAt (starts index + (stops index - starts index) * time) ≠ 0 := by
    have width := Arithmetic.sub_nonneg_direct (proper index).le
    have first := Arithmetic.add_le_add_direct (Basic.le_refl (starts index))
      (Arithmetic.mul_nonneg_direct width lower)
    have last := Arithmetic.add_le_add_direct (Basic.le_refl (starts index))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct upper width)
    have lowerAt : starts index ≤ starts index + (stops index - starts index) * time :=
      (show starts index = starts index + 0 by ring1).trans_le first
    have upperAt : starts index + (stops index - starts index) * time ≤ stops index :=
      last.trans_eq (by ring1)
    exact defined index _ ⟨(initial index).1.trans lowerAt, upperAt.trans (terminal index).2⟩
  have admitted (index : Fin count) : (programs index).Admits ((roots index).turningCoefficient parameter) :=
    (banks.get index).whole_admitted (partials index) (vectorOfFn_apply _ index) (vectorOfFn_apply _ index)
      (rootDomain index) positive
  let input := ofCovers (roots := roots) (scans := scans) (positive := positive) (defined := defined)
    (proper := proper) (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal) (period := period)
    (periodOriginal := periodOriginal) (periodGeometric := periodGeometric)
    banks partials (vectorOfFn_apply _) (vectorOfFn_apply _) programs admitted
    (fun index => observations.get index) whole
  ⟨programs, (fun index => observations.get index), whole, input⟩

/-- Adopt a completed family before constructing only a genuinely missing original-scan family. -/
@[noinline] def prepare (cached : Option (Preparation roots scans canonical period)) :
    Preparation roots scans canonical period :=
  match cached with
  | some retained => retained
  | none => ofScans (roots := roots) (scans := scans) (positive := positive) (defined := defined) (proper := proper)
      (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal) (period := period)
      (periodOriginal := periodOriginal) (periodGeometric := periodGeometric)

/-- A supplied complete family is retained before any source, observation or endpoint work. -/
theorem prepare_saved (retained : Preparation roots scans canonical period) :
    prepare (roots := roots) (scans := scans) (positive := positive) (defined := defined) (proper := proper)
      (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal) (period := period)
      (periodOriginal := periodOriginal) (periodGeometric := periodGeometric) (some retained) = retained := by rfl

/-- The missing branch invokes the same complete original-scan producer once. -/
theorem prepare_new :
    prepare (roots := roots) (scans := scans) (positive := positive) (defined := defined) (proper := proper)
      (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal) (period := period)
      (periodOriginal := periodOriginal) (periodGeometric := periodGeometric) none =
    ofScans (roots := roots) (scans := scans) (positive := positive) (defined := defined) (proper := proper)
      (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal) (period := period)
      (periodOriginal := periodOriginal) (periodGeometric := periodGeometric) := by rfl

open Purelib.Approximation.Gaussian.Coherent.Additive

section NegativeReading

variable (negativePrograms : Fin count → RefinementProgram)
  (negativeAdmitted : ∀ index, (negativePrograms index).Admits
    (fun time => (-1 : Canonical) * (roots index).turningCoefficient parameter time))
  (negativeObservations : ∀ index, (negativePrograms index).Observation)
  (negativeWhole : Sum.ObservedFold (fun index => (negativeObservations index).output)
    (fun index => (negativeObservations index).geometric) (List.ofFn fun index : Fin count => index))
  (first last : Fin count) (firstOriginal : first.val = 0) (lastOriginal : last.val + 1 = count)
  (meetings : ∀ left right : Fin count, left.val + 1 = right.val →
    (scans left).traversal.terminal.direction = (scans right).traversal.initial.direction)

/-- The retained canonical caches and signed source reading of one original ordered word. -/
abbrev NegativeReading :=
  canonical.PeriodInputs heads period ×
  (completed : Preparation roots scans canonical period) × completed.input.Readings ×
  Endpoint.Reading negativeWhole.1 (CoherentNamed.neg (completed.input.initials first).fold.1)
    (CoherentNamed.neg (completed.input.terminals last).fold.1) period.1
    (-((List.ofFn fun index => (scans index).traversal.crossings).foldr Int.add 0))

/-- Construct only missing canonical caches and derive the same negative admitted word's signed reading. -/
@[noinline] def NegativeReading.ofScans
    (state : canonical.periodProgram.State)
    (periodCached : Option (canonical.PeriodInputs heads period))
    (preparationCached : Option (Preparation roots scans canonical period)) :
    NegativeReading (roots := roots) (scans := scans) (canonical := canonical) (heads := heads)
      (period := period) (negativeWhole := negativeWhole) (first := first) (last := last) := by
  let periodInput := canonical.preparePeriodInputs heads period headsOriginal
    periodOriginal periodGeometric state periodCached
  let completed := prepare (roots := roots) (scans := scans) (positive := positive)
    (defined := defined) (proper := proper) (canonical := canonical) (heads := heads)
    (headsOriginal := headsOriginal) (period := period) (periodOriginal := periodOriginal)
    (periodGeometric := periodGeometric) preparationCached
  let rows := completed.input.readings
  let meaning := completed.input.negative_reading_from rows negativePrograms negativeAdmitted
    negativeObservations negativeWhole first last firstOriginal lastOriginal meetings
  exact ⟨periodInput, completed, rows, meaning⟩

/-- Adopt a whole signed reading before inspecting any period, programme or preparation operand. -/
@[noinline] def NegativeReading.prepare
    (state : canonical.periodProgram.State)
    (periodCached : Option (canonical.PeriodInputs heads period))
    (preparationCached : Option (Preparation roots scans canonical period))
    (cached : Option (NegativeReading (roots := roots) (scans := scans) (canonical := canonical) (heads := heads)
      (period := period) (negativeWhole := negativeWhole) (first := first) (last := last))) :
    NegativeReading (roots := roots) (scans := scans) (canonical := canonical) (heads := heads)
      (period := period) (negativeWhole := negativeWhole) (first := first) (last := last) :=
  match cached with
  | some retained => retained
  | none => NegativeReading.ofScans (roots := roots) (scans := scans) (positive := positive)
      (defined := defined) (proper := proper) (canonical := canonical) (heads := heads)
      (headsOriginal := headsOriginal) (period := period) (periodOriginal := periodOriginal)
      (periodGeometric := periodGeometric) negativePrograms negativeAdmitted negativeObservations negativeWhole
      first last firstOriginal lastOriginal meetings state periodCached preparationCached

/-- A supplied whole signed reading is returned unchanged before any missing work. -/
theorem NegativeReading.prepare_saved
    (state : canonical.periodProgram.State)
    (periodCached : Option (canonical.PeriodInputs heads period))
    (preparationCached : Option (Preparation roots scans canonical period))
    (retained : NegativeReading (roots := roots) (scans := scans) (canonical := canonical) (heads := heads)
      (period := period) (negativeWhole := negativeWhole) (first := first) (last := last)) :
    NegativeReading.prepare (roots := roots) (scans := scans) (positive := positive)
      (defined := defined) (proper := proper) (canonical := canonical) (heads := heads)
      (headsOriginal := headsOriginal) (period := period) (periodOriginal := periodOriginal)
      (periodGeometric := periodGeometric) negativePrograms negativeAdmitted negativeObservations negativeWhole
      first last firstOriginal lastOriginal meetings state periodCached preparationCached (some retained) = retained :=
  by rfl

/-- The missing branch calls the one retained-scan construction once. -/
theorem NegativeReading.prepare_new
    (state : canonical.periodProgram.State)
    (periodCached : Option (canonical.PeriodInputs heads period))
    (preparationCached : Option (Preparation roots scans canonical period)) :
    NegativeReading.prepare (roots := roots) (scans := scans) (positive := positive)
      (defined := defined) (proper := proper) (canonical := canonical) (heads := heads)
      (headsOriginal := headsOriginal) (period := period) (periodOriginal := periodOriginal)
      (periodGeometric := periodGeometric) negativePrograms negativeAdmitted negativeObservations negativeWhole
      first last firstOriginal lastOriginal meetings state periodCached preparationCached none =
    NegativeReading.ofScans (roots := roots) (scans := scans) (positive := positive)
      (defined := defined) (proper := proper) (canonical := canonical) (heads := heads)
      (headsOriginal := headsOriginal) (period := period) (periodOriginal := periodOriginal)
      (periodGeometric := periodGeometric) negativePrograms negativeAdmitted negativeObservations negativeWhole
      first last firstOriginal lastOriginal meetings state periodCached preparationCached := by rfl

/-- The complete original period input is read from the retained signed word. -/
abbrev NegativeReading.periodInputs
    (completed : NegativeReading (roots := roots) (scans := scans) (canonical := canonical) (heads := heads)
      (period := period) (negativeWhole := negativeWhole) (first := first) (last := last)) := completed.1

/-- The original canonical source and endpoint family is read without replay. -/
abbrev NegativeReading.preparation
    (completed : NegativeReading (roots := roots) (scans := scans) (canonical := canonical) (heads := heads)
      (period := period) (negativeWhole := negativeWhole) (first := first) (last := last)) := completed.2.1

/-- The same derived per-entry source readings are retained for local and whole-word use. -/
abbrev NegativeReading.rows
    (completed : NegativeReading (roots := roots) (scans := scans) (canonical := canonical) (heads := heads)
      (period := period) (negativeWhole := negativeWhole) (first := first) (last := last)) := completed.2.2.1

/-- The actual negative source fold has its retained signed open-endpoint and computed-crossing reading. -/
abbrev NegativeReading.meaning
    (completed : NegativeReading (roots := roots) (scans := scans) (canonical := canonical) (heads := heads)
      (period := period) (negativeWhole := negativeWhole) (first := first) (last := last)) := completed.2.2.2

end NegativeReading

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords.WordInputs

end
