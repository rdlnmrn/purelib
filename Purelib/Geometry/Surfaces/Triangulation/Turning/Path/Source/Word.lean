module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Path.Source
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing.Exterior.Green
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
import Purelib.Geometry.Plane.RationalForm.Curve
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Data.List.Permutation
import Purelib.Data.List.OfFn.Basic

/-!
# Physical face sources on independent original coframe words

The original side and corner preparations retain their independent parents.
Actual full-lift geometry calibrates their scanned word; original source,
chord, cell, endpoint and complete observation caches derive its period.
The genuine curvature-bank and framed side operations then derive excess.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Face.CoframeSources

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Triangles.Metric (Dissection)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Topology.Chain
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat (Interval)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Riemann.Periods
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared (CoverSources)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources (Chords)

variable {parameter : Rational} (positive : 0 < parameter)
  {curves : Fin 6 → RationalCurve} (targets : ∀ index, Prepared (curves index) 0 1)
  (scans : ∀ index, Comparison (targets index).edge parameter)
  (domains : ∀ index time, (scans index).interval.Contains time → (curves index).denominatorAt time ≠ 0)
  (path : PathBoundary.PathEndpoints (fun index => (scans index).traversal.initial.direction)
    (fun index => (scans index).traversal.terminal.direction) JacobianTriangle.word
      (scans 0).traversal.initial.direction (scans 0).traversal.initial.direction)
  (full : Lifted.sum positive (fun index => (scans index).traversal.turn) JacobianTriangle.word =
    Lifted.fullTurn positive)

variable
  {intervals : Fin 6 → Interval.Bounds}
  {covers : ∀ index, Path.Cover (targets index).edge (intervals index)}
  {leaves : ∀ index, List (Path.Cover.Leaf (targets index).edge)}
  {physical : ∀ index, Fin (leaves index).length → Partition.Interval}
  {rawExpressions : Fin 6 → RationalPolynomial}
  {floors uppers numeratorFactors : Fin 6 → Rational}
  (banks : ∀ index, CoverSources (targets index) (intervals index) (covers index) (leaves index)
    (physical index) (rawExpressions index) (floors index) (uppers index) (numeratorFactors index))
  (chords : ∀ index, Chords (banks index) parameter)
  (coverScans : ∀ index, Comparison (targets index).edge parameter)
  (coverIntervals : ∀ index, (coverScans index).interval = intervals index)
  (coverOriginal : ∀ index, covers index = Eq.ndrec (motive := fun span => Path.Cover (targets index).edge span)
    (coverScans index).traversal.cover (coverIntervals index))
  (rootPartials : Fin 6 → VectorData CoordinatePolynomial 2)
  (rootPartialsOriginal : ∀ index, rootPartials index = (targets index).edge.derivatives)
  (rawOriginal : ∀ index, rawExpressions index = (targets index).turningExpression (rootPartials index) parameter)
  (programs : Fin 6 → RefinementProgram)
  (admitted : ∀ index, (programs index).Admits ((targets index).turningCoefficient parameter))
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
  (leafFolds : ∀ index, Sum.ObservedFold (fun leaf => (leafObservations index leaf).output)
    (fun leaf => (leafObservations index leaf).geometric) (positions index))
  (chordFolds : ∀ index, Sum.ObservedFold (fun leaf => (chordObservations index leaf).output)
    (fun leaf => (chordObservations index leaf).geometric) (positions index))
  (reciprocal : Rational) (reciprocalOriginal : reciprocal = (1 - 0 : Rational)⁻¹)
  (normalized : Fin 6 → List Partition.Interval)
  (occurrences : ∀ index, Fin (normalized index).length → Fin (leaves index).length)
  (inventory : ∀ index, positions index = List.ofFn (occurrences index))
  (normalizedOriginal : ∀ index (leaf : Fin (normalized index).length),
    (normalized index)[leaf.val]'leaf.isLt = Partition.Affine.normalize ⟨0, 1⟩ reciprocal reciprocalOriginal
      (physical index (occurrences index leaf)))
  (leafWords : Fin 6 → List RefinementProgram)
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
  (rowFolds : ∀ index leaf, Sum.ObservedFold (fun cell => (cellObservations index ⟨leaf, cell⟩).output)
    (fun cell => (cellObservations index ⟨leaf, cell⟩).geometric)
      (List.ofFn fun cell : Fin ((parts index).get leaf).count => cell))
  (cells : ∀ index, List (Primitive.CellOccurrence (point := fun point : Canonical => point)
    (starts := (chords index).first) (finishes := (chords index).last) (parts index)))
  (cellsOriginal : ∀ index, cells index = Primitive.wordCells (point := fun point : Canonical => point)
    (starts := (chords index).first) (finishes := (chords index).last) (parts index) (chords index).positions)
  (cellFolds : ∀ index, Sum.ObservedFold (fun cell => (cellObservations index cell).output)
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
  (whole : Sum.ObservedFold (fun index => (observations index).output)
    (fun index => (observations index).geometric) JacobianTriangle.word)

include banks chords coverScans coverIntervals coverOriginal rootPartials rootPartialsOriginal rawOriginal
  programs admitted observations leafObservations chordPrograms chordAdmitted chordObservations partials
  partialsOriginal pivots transverses pivotDerivatives transverseDerivatives pivotsOriginal transversesOriginal
  pivotDerivativesOriginal transverseDerivativesOriginal values radii factors radiiOriginal factorsOriginal
  common commonAdmitted positions positionsOriginal leafFolds chordFolds reciprocal reciprocalOriginal normalized
  occurrences inventory normalizedOriginal leafWords leafWordsOriginal parts radial tables cellPrograms
  cellProgramsOriginal cellObservations rowWords rowWordsOriginal rowFolds cells cellsOriginal cellFolds canonical
  periodProgram periodOriginal periodView periodOutput periodGeometric initials terminals initialCompared
  terminalCompared periodCompared whole

/-- Genuine closed full-lift geometry calibrates the same independent source word in its retained period. -/
@[noinline] def word_period : NamedEquivalent whole.1.name periodView.1.name := by
  have meetings (left right : Fin 6) (adjacent : left.val + 1 = right.val) :
      (scans left).traversal.terminal.direction = (scans right).traversal.initial.direction := by
    have finite : left = 0 ∧ right = 1 ∨ left = 1 ∧ right = 2 ∨ left = 2 ∧ right = 3 ∨
        left = 3 ∧ right = 4 ∨ left = 4 ∧ right = 5 :=
      (by decide : ∀ left right : Fin 6, left.val + 1 = right.val →
        left = 0 ∧ right = 1 ∨ left = 1 ∧ right = 2 ∨ left = 2 ∧ right = 3 ∨
          left = 3 ∧ right = 4 ∨ left = 4 ∧ right = 5) left right adjacent
    rcases finite with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact path.cons_tail.cons_start
    · exact path.cons_tail.cons_tail.cons_start
    · exact path.cons_tail.cons_tail.cons_tail.cons_start
    · exact path.cons_tail.cons_tail.cons_tail.cons_tail.cons_start
    · exact path.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_start
  have closed : (scans 5).traversal.terminal.direction = (scans 0).traversal.initial.direction :=
    path.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.nil_eq
  let retained := Chords.admitted_word_multiple
    (positive := positive) (roots := targets) (scans := scans) (defined := domains) (proper := fun _ => by decide)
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
    (leafFolds := leafFolds) (chordFolds := chordFolds) (reciprocal := fun _ => reciprocal)
    (reciprocalOriginal := fun _ => reciprocalOriginal) (normalized := normalized) (occurrences := occurrences)
    (inventory := inventory) (normalizedOriginal := normalizedOriginal) (leafWords := leafWords)
    (leafWordsOriginal := leafWordsOriginal) (parts := parts) (radial := radial) (tables := tables)
    (cellPrograms := cellPrograms) (cellProgramsOriginal := cellProgramsOriginal)
    (cellObservations := cellObservations) (rowWords := rowWords) (rowWordsOriginal := rowWordsOriginal)
    (rowFolds := rowFolds) (cells := cells) (cellsOriginal := cellsOriginal) (cellFolds := cellFolds)
    (canonical := canonical) (periodProgram := periodProgram) (periodOriginal := periodOriginal)
    (periodView := periodView) (periodOutput := periodOutput) (periodGeometric := periodGeometric)
    (initials := initials) (terminals := terminals) (initialCompared := initialCompared)
    (terminalCompared := terminalCompared) (periodCompared := periodCompared) (whole := whole)
    0 5 rfl rfl meetings closed
  have counted := Comparison.sum_winding_of_path scans positive JacobianTriangle.word path
  have lifted := congrArg Lifted.winding full
  have same : Direction.branchCarry (scans 0).traversal.initial.direction
      (scans 0).traversal.initial.direction = 0 := by
    have actual := Direction.carry_one_right positive (scans 0).traversal.initial.direction
    change Direction.branchCarry (scans 0).traversal.initial.direction
      (Direction.multiply positive (scans 0).traversal.initial.direction Direction.one) = 0 at actual
    rewrite [Direction.multiply_one] at actual
    exact actual
  rewrite [same] at counted
  change (Lifted.sum positive (fun index => (scans index).traversal.turn) JacobianTriangle.word).winding = 1 at lifted
  have actual : ((List.ofFn fun index : Fin 6 => (scans index).traversal.crossings).foldr Int.add 0) = 1 := by
    change (Lifted.sum positive (fun index => (scans index).traversal.turn) JacobianTriangle.word).winding =
      ((((((0 + (scans 0).traversal.crossings) + (scans 1).traversal.crossings) +
        (scans 2).traversal.crossings) + (scans 3).traversal.crossings) + (scans 4).traversal.crossings) +
          (scans 5).traversal.crossings) - 0 at counted
    change (scans 0).traversal.crossings + ((scans 1).traversal.crossings +
      ((scans 2).traversal.crossings + ((scans 3).traversal.crossings +
        ((scans 4).traversal.crossings + ((scans 5).traversal.crossings + 0))))) = 1
    omega0
  let calibrated := Eq.mp (congrArg (fun count : Int => NamedEquivalent whole.1.name
    (Multiple.intMultiple count periodView.1).name) actual) retained
  exact calibrated.trans ((Multiple.intMultiple_mul periodView.1 1).trans
    (Mul.coherentMul_one_left periodView.1))

open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Plane.Metric.Field

open Purelib.Geometry.Plane
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Data.List

section Curvature

variable {cellCount : Nat}
  {cellMetrics : Fin cellCount → Metric.Field}
  {cellPartials : ∀ cell, Metric.Field.Expressions (cellMetrics cell)}
  {cellConnections : ∀ cell, Metric.Connection.Expressions (cellMetrics cell) (cellPartials cell)}
  {cellCurvatures : ∀ cell, Metric.Curvature.Expressions (cellConnections cell)}
  {cellParameters : Fin cellCount → Rational} {cellDensities : Fin cellCount → RationalFunction 2}
  {cellFactors : ∀ cell, DeterminantFactor.Factorization
    (cellMetrics cell) (cellParameters cell) (cellDensities cell)}
  (cellScaled : ∀ cell, Metric.Connection.Scaled (cellCurvatures cell) (cellFactors cell))
  (boxes : Fin cellCount → Box) (horizontal vertical : Fin cellCount → Nat → Sparse Rational 2)
  (regions : Fin cellCount → RationalMap) (regionPartials : ∀ cell, RationalMap.Expressions (regions cell))
  (families : ∀ cell, Family (box := boxes cell) (horizontal cell) (vertical cell))
  (areaScales : Fin cellCount → Rational) (areaPrograms : VectorData CachedProgram cellCount)
  (sidePrograms : VectorData (VectorData RefinementProgram 4) cellCount)
  (curvatureSources : Metric.Connection.Scaled.Sources cellScaled boxes horizontal vertical regions regionPartials
    families areaScales areaPrograms sidePrograms)
  {vertexCount : Nat} (meshCells : VectorData (IndexedQuadrilateral vertexCount) cellCount)
  {cellWord : List (Fin cellCount)}
  (area : Family.SourceComparison.SumComparison curvatureSources.bank cellWord)
  (cellCurves : VectorData (VectorData RationalCurve 4) cellCount)
  (cellDifferentials : Family.SourceComparison.Differentials cellCurves)
  (cellHeads : VectorData (VectorData CoherentNamed 4) cellCount)
  (cellHeadOriginal : ∀ cell slot, (cellHeads.get cell).get slot = ((sidePrograms.get cell).get slot).output)
  (cellViews : VectorData (VectorData GeometricApproximation 4) cellCount)
  (cellViewsOriginal : ∀ cell slot, (cellViews.get cell).get slot = ((sidePrograms.get cell).get slot).geometric)
  {Vertex : Type} {Step : Vertex → Vertex → Type} {Included : Vertex → Prop}
  {start : Vertex} {vertices : List Vertex} (walk : Purelib.Data.List.Path Step Included start vertices)
  (active : ∀ {first last}, Step first last → Fin cellCount × Fin 4)
  (labels : Fin 3 → Fin cellCount × Fin 4)
  (walkOriginal : walk.readSteps active = List.ofFn labels)
  (collapsed : List (Fin cellCount × Fin 4))
  (collapsedGeometry : ∀ occurrence ∈ collapsed,
    Metric.Connection.Scaled.Sources.CollapsedGeometry (boxes := boxes) (maps := regions)
      (expressions := regionPartials) occurrence.1 occurrence.2)
  (collapsedAdmitted : ∀ occurrence ∈ collapsed,
    (Family.SourceComparison.occurrenceProgram sidePrograms occurrence).Admits (fun _ => 0))
  (pairs : List ((Fin cellCount × Fin 4) × (Fin cellCount × Fin 4)))
  (incidence : List.Perm (Family.SourceComparison.occurrences meshCells cellWord)
    ((walk.readSteps active ++ collapsed) ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
  (seamOpposite : ∀ pair ∈ pairs, Family.SourceComparison.Opposite meshCells cellCurves cellDifferentials pair)
  {metric : Metric.Field} {metricPartials : Metric.Field.Expressions metric}
  {connectionExpressions : Metric.Connection.Expressions metric metricPartials}
  {curvature : Metric.Curvature.Expressions connectionExpressions} {density : RationalFunction 2}
  (factor : DeterminantFactor.Factorization metric parameter density)
  (scaled : Metric.Connection.Scaled curvature factor)
  (cellAdmitted : ∀ cell slot, ((sidePrograms.get cell).get slot).Admits
    (RationalForm.coefficient scaled.forms ((cellCurves.get cell).get slot) ((cellDifferentials.get cell).get slot)))
  (sideCurves : Fin 3 → RationalCurve) (sideData : ∀ position, (sideCurves position).Differential)
  (accelerations : ∀ position, (sideData position).tangentCurve.Differential)
  (cellPoint : ∀ position time, 0 ≤ time → time ≤ 1 →
    (sideCurves position).point time = ((cellCurves.get (labels position).1).get (labels position).2).point time)
  (cellTangent : ∀ position time, 0 ≤ time → time ≤ 1 → (sideData position).tangent time =
    ((cellDifferentials.get (labels position).1).get (labels position).2).tangent time)
  (points : Fin 3 → Rational → Point Rational)
  (pointOriginal : ∀ position unit, 0 ≤ unit → unit ≤ 1 →
    (⟨((sideCurves position).point (0 + (1 - 0) * unit)).re,
      ((sideCurves position).point (0 + (1 - 0) * unit)).im⟩ : Point Rational) = points position unit)
  (sideDomains : ∀ position unit, 0 ≤ unit → unit ≤ 1 →
    (sideCurves position).denominatorAt (0 + (1 - 0) * unit) ≠ 0)
  (sideNonzero : ∀ position unit, 0 ≤ unit → unit ≤ 1 →
    (sideData position).tangent (0 + (1 - 0) * unit) ≠ 0)
  (metricDomains : ∀ position unit, 0 ≤ unit → unit ≤ 1 → metric.Admitted (points position unit))
  (pointData : ∀ position unit lower upper,
    Metric.Field.Differential metric (points position unit) (metricDomains position unit lower upper))
  (partialsRetained : ∀ position unit lower upper, (pointData position unit lower upper).expressions = metricPartials)
  (connections : ∀ position unit lower upper, Metric.Connection (pointData position unit lower upper))
  (differentials : ∀ position unit lower upper, Metric.Connection.Differential connectionExpressions
    (pointData position unit lower upper) (partialsRetained position unit lower upper)
      (connections position unit lower upper))
  (sideChanges : ∀ position unit lower upper,
    Pair.ParameterMap Rational (pointData position unit lower upper).form.determinant parameter)
  (sideFrames : ∀ position unit lower upper,
    Gram.Frame (pointData position unit lower upper).form (sideChanges position unit lower upper)
      (⟨1, 0⟩ : Point Rational))
  (sideParameter : ∀ position unit lower upper,
    (sideChanges position unit lower upper).factor = density.eval (Point.environment (points position unit)))
  (sidePositions : ∀ position unit lower upper,
    Geodesic.Source.Framed.PositionEquation (sideData position) (targets (side position))
      (sideFrames position unit lower upper) unit)
  (sideTangents : ∀ position unit lower upper,
    Geodesic.Source.Framed.TangentEquation (sideData position) (accelerations position)
      (targets (side position)) (connections position unit lower upper) (sideFrames position unit lower upper) unit)
  (intrinsicPrograms : Fin 3 → RefinementProgram)
  (intrinsicAdmitted : ∀ position, (intrinsicPrograms position).Admits
    (Geodesic.curveExpression factor connectionExpressions (sideData position)
      (accelerations position) 0 1))
  (intrinsicObservations : ∀ position, (intrinsicPrograms position).Observation)
  (connectionObservations : ∀ position,
    (Family.SourceComparison.occurrenceProgram sidePrograms (labels position)).Observation)
  (intrinsicWhole : Sum.ObservedFold (fun position => (intrinsicObservations position).output)
    (fun position => (intrinsicObservations position).geometric) [0, 1, 2])
  (angularSides : Sum.ObservedFold (fun position => (observations (side position)).output)
    (fun position => (observations (side position)).geometric) [0, 1, 2])
  (connectionWhole : Sum.ObservedFold (fun position => (connectionObservations position).output)
    (fun position => (connectionObservations position).geometric) [0, 1, 2])
  (exteriorWhole : Sum.ObservedFold (fun position => (observations (exterior position)).output)
    (fun position => (observations (exterior position)).geometric) [0, 1, 2])
  (positiveCurvature : CoherentNamed) (positiveOriginal : positiveCurvature = CoherentNamed.neg area.area)
  (half : CoherentNamed) (twiceHalf : NamedEquivalent (CoherentNamed.add half half).name periodView.1.name)
  (cornerHeads : Fin 3 → CoherentNamed) (cornerViews : Fin 3 → GeometricApproximation)
  (cornerOriginal : ∀ position, cornerHeads position =
    CoherentNamed.add half (CoherentNamed.neg (observations (exterior position)).output))
  (cornerWhole : Sum.ObservedFold cornerHeads cornerViews [0, 1, 2])
  (excess : CoherentNamed) (excessOriginal : excess = CoherentNamed.add cornerWhole.1 (CoherentNamed.neg half))

include targets scans domains programs admitted observations periodView whole factor scaled sideCurves sideData
  accelerations points pointOriginal sideDomains sideNonzero metricDomains pointData partialsRetained connections
  differentials sideChanges sideFrames sideParameter sidePositions sideTangents intrinsicPrograms intrinsicAdmitted
  intrinsicObservations intrinsicWhole angularSides exteriorWhole positiveCurvature half twiceHalf cornerHeads
  cornerViews cornerOriginal cornerWhole excess excessOriginal in
/-- Join the independently checked coarse connection and angular readings with the signed Green area.

The coarse observations use their actual physical side curves. The Green
comparison relates the supplied original area head to the very same coarse
whole, whether the cell boundary is directly indexed or subdivided.
-/
@[noinline] private def excess_from_connections
    (connectionPrograms : Fin 3 → RefinementProgram)
    (coarseObservations : ∀ position, (connectionPrograms position).Observation)
    (coarseWhole : Sum.ObservedFold (fun position => (coarseObservations position).output)
      (fun position => (coarseObservations position).geometric) [0, 1, 2])
    (connectionAdmitted : ∀ position, (connectionPrograms position).Admits (fun unit =>
      RationalForm.coefficient scaled.forms (sideCurves position) (sideData position)
        (0 + (1 - 0) * unit) * (⟨1 - 0, 0⟩ : Canonical)))
    (areaHead : CoherentNamed) (areaOriginal : positiveCurvature = CoherentNamed.neg areaHead)
    (stokes : NamedEquivalent areaHead.name coarseWhole.1.name)
    (sourcePeriod : NamedEquivalent whole.1.name periodView.1.name) :
    NamedEquivalent excess.name (CoherentNamed.add positiveCurvature intrinsicWhole.1).name := by
  have intrinsicOriginal := RefinementProgram.observedFold_output intrinsicPrograms intrinsicObservations
    ([0, 1, 2] : List (Fin 3)) intrinsicWhole
  have angularOriginal := RefinementProgram.observedFold_output (fun position => programs (side position))
    (fun position => observations (side position)) ([0, 1, 2] : List (Fin 3)) angularSides
  have connectionOriginal := RefinementProgram.observedFold_output connectionPrograms coarseObservations
    ([0, 1, 2] : List (Fin 3)) coarseWhole
  have imageDomains (position : Fin 3) (unit : Rational) (lower : 0 ≤ unit) (upper : unit ≤ 1) :
      (curves (side position)).denominatorAt (0 + (1 - 0) * unit) ≠ 0 := by
    have timeOriginal : (0 + (1 - 0) * unit : Rational) = unit := by ring1
    rewrite [timeOriginal]
    have bounds : (scans (side position)).interval.lower = 0 ∧
        (scans (side position)).interval.upper = 1 :=
      ⟨(scans (side position)).start_eq.trans (targets (side position)).edge_start,
        (scans (side position)).stop_eq.trans (targets (side position)).edge_stop⟩
    apply domains (side position) unit
    exact ⟨bounds.1.le.trans lower, upper.trans bounds.2.symm.le⟩
  let boundary := Geodesic.Source.Framed.sum (fun _ : Fin 3 => metric)
    (fun _ => metricPartials) (fun _ => connectionExpressions) (fun _ => curvature) (fun _ => density)
    (fun _ => factor) sideCurves (fun position => curves (side position)) sideData accelerations
    (fun _ => 0) (fun _ => 1) (fun position => targets (side position)) points pointOriginal sideDomains
    imageDomains sideNonzero metricDomains pointData partialsRetained connections differentials sideChanges
    sideFrames sideParameter sidePositions sideTangents (fun _ => scaled) intrinsicPrograms
    (fun position => programs (side position)) connectionPrograms intrinsicAdmitted
    (fun position => admitted (side position)) connectionAdmitted intrinsicObservations
    (fun position => observations (side position)) coarseObservations [0, 1, 2]
    intrinsicWhole.1 angularSides.1 coarseWhole.1 intrinsicOriginal angularOriginal connectionOriginal
  have addition : NamedEquivalent intrinsicWhole.1.name
      (CoherentNamed.add angularSides.1 coarseWhole.1).name :=
    Eq.mp (congrArg₂ (fun first last : CoherentNamed => NamedEquivalent first.name last.name)
      boundary.property.1 (congrArg₂ CoherentNamed.add boundary.property.2.1 boundary.property.2.2))
        boundary.val.equivalent
  have zero : NamedEquivalent (CoherentNamed.add positiveCurvature coarseWhole.1).name
      (CoherentNamed.Coherence.exact 0).name := by
    have negative := Eq.ndrec (motive := fun head : CoherentNamed =>
      NamedEquivalent positiveCurvature.name head.name) (NamedEquivalent.refl _) areaOriginal
    exact (Congruence.coherentAdd_respects positiveCurvature (CoherentNamed.neg areaHead)
      coarseWhole.1 areaHead negative stokes.symm).trans (Neg.coherentAdd_neg_left areaHead)
  let physicalAngular :=
    (Congruence.coherentAdd_respects positiveCurvature positiveCurvature intrinsicWhole.1
      (CoherentNamed.add angularSides.1 coarseWhole.1) (NamedEquivalent.refl _) addition).trans
      ((Congruence.coherentAdd_respects positiveCurvature positiveCurvature
        (CoherentNamed.add angularSides.1 coarseWhole.1) (CoherentNamed.add coarseWhole.1 angularSides.1)
        (NamedEquivalent.refl _) (Add.coherentAdd_comm angularSides.1 coarseWhole.1)).trans
        ((Add.coherentAdd_assoc positiveCurvature coarseWhole.1 angularSides.1).symm.trans
          ((Congruence.coherentAdd_respects (CoherentNamed.add positiveCurvature coarseWhole.1)
            (CoherentNamed.Coherence.exact 0) angularSides.1 angularSides.1 zero (NamedEquivalent.refl _)).trans
              (Add.coherentAdd_zero_left angularSides.1))))
  let heads := fun index => (observations index).output
  let views := fun index => (observations index).geometric
  let groupedWord : List (Fin 6) := [0, 2, 4, 5, 1, 3]
  let grouped := Sum.sumList (groupedWord.map heads)
  let groupedView := Sum.geometricList (groupedWord.map views)
  have permutation : List.Perm JacobianTriangle.word groupedWord := by
    let checked := Permutation.certify ([0, 1, 2, 3, 4, 5] : List (Fin 6)) [0, 2, 4, 5, 1, 3]
    have success : (match checked with | .ok _ => true | .error _ => false) = true := by decide
    cases outcome : checked with
    | ok certificate => exact certificate.permutation
    | error invalid => rewrite [outcome] at success; cases success
  let groupedCompared := Sum.equivalent_geometric_ofHeadComparisons heads views
    (fun index => (observations index).comparison) groupedWord grouped groupedView rfl rfl
  let reordered := Sum.reordering_ofComparisons heads views permutation whole.1 grouped whole.2.1 groupedView
    whole.2.2.property.1 rfl whole.2.2.property.2 rfl whole.2.2.val groupedCompared
  let split := Sum.append_ofObservations heads [0, 2, 4] [5, 1, 3] angularSides.1 exteriorWhole.1 grouped
    angularSides.2.2.property.1 exteriorWhole.2.2.property.1 rfl
  let geometric := (Congruence.coherentAdd_respects
    (CoherentNamed.add positiveCurvature intrinsicWhole.1) angularSides.1 exteriorWhole.1 exteriorWhole.1
    physicalAngular (NamedEquivalent.refl _)).trans ((reordered.trans split).symm.trans sourcePeriod)
  have ordered : NamedEquivalent (Sum.sumList (([0, 1, 2] : List (Fin 3)).map
      (fun position => (observations (exterior position)).output))).name exteriorWhole.1.name :=
    Eq.mpr (congrArg (fun head : CoherentNamed => NamedEquivalent
      (Sum.sumList (([0, 1, 2] : List (Fin 3)).map
        (fun position => (observations (exterior position)).output))).name head.name)
      exteriorWhole.2.2.property.1) (NamedEquivalent.refl _)
  exact Geodesic.Source.excess_of_period
    (CoherentNamed.add positiveCurvature intrinsicWhole.1) exteriorWhole.1 half periodView.1
    twiceHalf geometric (fun position => (observations (exterior position)).output)
    cornerHeads ordered cornerOriginal cornerWhole.1 cornerWhole.2.2.property.1 excess excessOriginal

include cellScaled boxes horizontal vertical regions regionPartials families areaScales areaPrograms sidePrograms
  curvatureSources meshCells area cellCurves cellDifferentials cellHeads cellHeadOriginal cellViews cellViewsOriginal
  walk active labels walkOriginal collapsed collapsedGeometry collapsedAdmitted pairs incidence seamOpposite factor
  scaled cellAdmitted sideCurves sideData accelerations cellPoint cellTangent points pointOriginal sideDomains
  sideNonzero metricDomains pointData partialsRetained connections differentials sideChanges sideFrames sideParameter
  sidePositions sideTangents intrinsicPrograms intrinsicAdmitted intrinsicObservations connectionObservations
  intrinsicWhole angularSides connectionWhole exteriorWhole positiveCurvature positiveOriginal half twiceHalf
  cornerHeads cornerViews cornerOriginal cornerWhole excess excessOriginal

omit banks chords coverScans coverIntervals coverOriginal rootPartials rootPartialsOriginal rawOriginal
  programs admitted observations leafObservations chordPrograms chordAdmitted chordObservations partials
  partialsOriginal pivots transverses pivotDerivatives transverseDerivatives pivotsOriginal transversesOriginal
  pivotDerivativesOriginal transverseDerivativesOriginal values radii factors radiiOriginal factorsOriginal
  common commonAdmitted positions positionsOriginal leafFolds chordFolds reciprocal reciprocalOriginal normalized
  occurrences inventory normalizedOriginal leafWords leafWordsOriginal parts radial tables cellPrograms
  cellProgramsOriginal cellObservations rowWords rowWordsOriginal rowFolds cells cellsOriginal cellFolds canonical
  periodProgram periodOriginal periodView periodOutput periodGeometric initials terminals initialCompared
  terminalCompared periodCompared whole in
/-- One genuine angular source period joins the same original Green cells, moving frames and corner complements.

The original cell and physical side programmes retain their actual
admissions and complete observations. This internal schema consumes the
already derived angular period and shares all Green/frame arithmetic
between raw-cache and retained-reading construction routes.
-/
@[noinline] private def excess_from_period
    (sourcePeriod : NamedEquivalent whole.1.name periodView.1.name) :
    NamedEquivalent excess.name (CoherentNamed.add positiveCurvature intrinsicWhole.1).name := by
  let connectionPrograms := fun position => Family.SourceComparison.occurrenceProgram sidePrograms (labels position)
  have connectionAdmitted (position : Fin 3) : (connectionPrograms position).Admits (fun unit =>
      RationalForm.coefficient scaled.forms (sideCurves position) (sideData position)
        (0 + (1 - 0) * unit) * (⟨1 - 0, 0⟩ : Canonical)) := by
    apply (cellAdmitted (labels position).1 (labels position).2).congr
    intro time lower upper
    have value := RationalForm.coefficient_of_point_scaled_tangent scaled.forms
      ((cellDifferentials.get (labels position).1).get (labels position).2) (sideData position) time time 1
      (cellPoint position time lower upper) ((cellTangent position time lower upper).trans
        (Purelib.Data.Gaussian.Basic.mul_one _).symm)
    have timeOriginal : (0 + (1 - 0) * time : Rational) = time := by ring1
    have width : (⟨1 - 0, 0⟩ : Canonical) = 1 := by decide
    rewrite [timeOriginal, width]
    exact (value.trans (Purelib.Data.Gaussian.Basic.mul_one _)).symm.trans
      (Purelib.Data.Gaussian.Basic.mul_one _).symm

  have connectionOriginal := RefinementProgram.observedFold_output connectionPrograms connectionObservations
    ([0, 1, 2] : List (Fin 3)) connectionWhole
  have sourceOriginal : connectionWhole.1 = RefinementProgram.outputSum
      ((walk.readSteps active).map (Family.SourceComparison.occurrenceProgram sidePrograms)) := by
    rewrite [walkOriginal, Purelib.Data.List.OfFn.Basic.map_ofFn]
    exact connectionOriginal
  let stokes := curvatureSources.sewn_path_ofObservations meshCells area scaled.forms cellCurves cellDifferentials
    cellAdmitted cellHeads cellHeadOriginal cellViews cellViewsOriginal walk active collapsed collapsedGeometry
    collapsedAdmitted pairs incidence seamOpposite connectionWhole.1 sourceOriginal
  exact excess_from_connections (targets := targets) (scans := scans) (domains := domains)
    (programs := programs) (admitted := admitted) (observations := observations) (periodView := periodView)
    (whole := whole) (factor := factor) (scaled := scaled) (sideCurves := sideCurves) (sideData := sideData)
    (accelerations := accelerations) (points := points) (pointOriginal := pointOriginal) (sideDomains := sideDomains)
    (sideNonzero := sideNonzero) (metricDomains := metricDomains) (pointData := pointData)
    (partialsRetained := partialsRetained) (connections := connections) (differentials := differentials)
    (sideChanges := sideChanges) (sideFrames := sideFrames) (sideParameter := sideParameter)
    (sidePositions := sidePositions) (sideTangents := sideTangents) (intrinsicPrograms := intrinsicPrograms)
    (intrinsicAdmitted := intrinsicAdmitted) (intrinsicObservations := intrinsicObservations)
    (intrinsicWhole := intrinsicWhole) (angularSides := angularSides) (exteriorWhole := exteriorWhole)
    (positiveCurvature := positiveCurvature) (half := half) (twiceHalf := twiceHalf)
    (cornerHeads := cornerHeads) (cornerViews := cornerViews) (cornerOriginal := cornerOriginal)
    (cornerWhole := cornerWhole) (excess := excess) (excessOriginal := excessOriginal)
    connectionPrograms connectionObservations connectionWhole connectionAdmitted
    area.area positiveOriginal stokes sourcePeriod

/-- Actual independent image readings, curvature sources and framed side jets derive their original corner excess.

Every original region, programme, observation and fold is retained. The
source period is derived from these same covered scanners and genuine
full-lift/path evidence; no source comparison or prescribed crossing count
is supplied. Actual side jets and the original Green/seam operation supply
the physical comparison. Area unit and coverage restrictions remain
exactly those of the original source banks.
-/
@[noinline] def curvature_geodesic_excess_of_word :
    NamedEquivalent excess.name (CoherentNamed.add positiveCurvature intrinsicWhole.1).name := by
  let period := word_period
    (positive := positive) (targets := targets) (scans := scans) (domains := domains) (path := path) (full := full)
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
  exact excess_from_period
    (parameter := parameter)
    (curves := curves)
    (targets := targets)
    (scans := scans)
    (domains := domains)
    (programs := programs)
    (admitted := admitted)
    (observations := observations)
    (periodView := periodView)
    (whole := whole)
    (cellCount := cellCount)
    (cellMetrics := cellMetrics)
    (cellPartials := cellPartials)
    (cellConnections := cellConnections)
    (cellCurvatures := cellCurvatures)
    (cellParameters := cellParameters)
    (cellDensities := cellDensities)
    (cellFactors := cellFactors)
    (cellScaled := cellScaled)
    (boxes := boxes)
    (horizontal := horizontal)
    (vertical := vertical)
    (regions := regions)
    (regionPartials := regionPartials)
    (families := families)
    (areaScales := areaScales)
    (areaPrograms := areaPrograms)
    (sidePrograms := sidePrograms)
    (curvatureSources := curvatureSources)
    (vertexCount := vertexCount)
    (meshCells := meshCells)
    (cellWord := cellWord)
    (area := area)
    (cellCurves := cellCurves)
    (cellDifferentials := cellDifferentials)
    (cellHeads := cellHeads)
    (cellHeadOriginal := cellHeadOriginal)
    (cellViews := cellViews)
    (cellViewsOriginal := cellViewsOriginal)
    (Vertex := Vertex)
    (Step := Step)
    (Included := Included)
    (start := start)
    (vertices := vertices)
    (walk := walk)
    (active := active)
    (labels := labels)
    (walkOriginal := walkOriginal)
    (collapsed := collapsed)
    (collapsedGeometry := collapsedGeometry)
    (collapsedAdmitted := collapsedAdmitted)
    (pairs := pairs)
    (incidence := incidence)
    (seamOpposite := seamOpposite)
    (metric := metric)
    (metricPartials := metricPartials)
    (connectionExpressions := connectionExpressions)
    (curvature := curvature)
    (density := density)
    (factor := factor)
    (scaled := scaled)
    (cellAdmitted := cellAdmitted)
    (sideCurves := sideCurves)
    (sideData := sideData)
    (accelerations := accelerations)
    (cellPoint := cellPoint)
    (cellTangent := cellTangent)
    (points := points)
    (pointOriginal := pointOriginal)
    (sideDomains := sideDomains)
    (sideNonzero := sideNonzero)
    (metricDomains := metricDomains)
    (pointData := pointData)
    (partialsRetained := partialsRetained)
    (connections := connections)
    (differentials := differentials)
    (sideChanges := sideChanges)
    (sideFrames := sideFrames)
    (sideParameter := sideParameter)
    (sidePositions := sidePositions)
    (sideTangents := sideTangents)
    (intrinsicPrograms := intrinsicPrograms)
    (intrinsicAdmitted := intrinsicAdmitted)
    (intrinsicObservations := intrinsicObservations)
    (connectionObservations := connectionObservations)
    (intrinsicWhole := intrinsicWhole)
    (angularSides := angularSides)
    (connectionWhole := connectionWhole)
    (exteriorWhole := exteriorWhole)
    (positiveCurvature := positiveCurvature)
    (positiveOriginal := positiveOriginal)
    (half := half)
    (twiceHalf := twiceHalf)
    (cornerHeads := cornerHeads)
    (cornerViews := cornerViews)
    (cornerOriginal := cornerOriginal)
    (cornerWhole := cornerWhole)
    (excess := excess)
    (excessOriginal := excessOriginal)
    (sourcePeriod := period)

end Curvature

namespace WordPhysicalInputs

open Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.SourceComparison
open Purelib.Topology.Polygon.Stokes (Triangulation)

/-- The three coarse connections either read one original cell side each or read a directed subdivision. -/
inductive BoundaryKind where
  /-- Each coarse side reads one original fine occurrence. -/
  | singleton
  /-- Each coarse side reads the original directed group of fine occurrences. -/
  | grouped

set_option genInjectivity false in
/-- The original coarse face and its executable subdivision retain the same fine mesh and cell word. -/
structure Subdivision {vertexCount count : Nat} (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    (word : List (Fin count)) where
  /-- Number of vertices in the original coarse triangulation. -/
  coarseCount : Nat
  /-- Number of original coarse faces. -/
  faceCount : Nat
  /-- The original coarse triangulation. -/
  owner : Triangulation coarseCount faceCount
  /-- The selected original coarse face. -/
  face : Fin faceCount
  /-- Embed the actual original vertices into the fine cell indices. -/
  vertex : Fin coarseCount → Fin vertexCount
  /-- The original directed grouping and whole-filling incidence. -/
  exterior : ExteriorSubdivision owner face vertex cells word

/-- Adopt the original directed subdivision and keep its same coarse and fine indices. -/
@[expose] def Subdivision.ofExterior {coarseCount faceCount vertexCount count : Nat}
    {owner : Triangulation coarseCount faceCount} {face : Fin faceCount}
    {vertex : Fin coarseCount → Fin vertexCount}
    {cells : VectorData (IndexedQuadrilateral vertexCount) count} {word : List (Fin count)}
    (original : ExteriorSubdivision owner face vertex cells word) : Subdivision cells word :=
  ⟨coarseCount, faceCount, owner, face, vertex, original⟩

namespace BoundaryKind

/-- Singleton boundaries retain their original direct cell lookup, and grouped boundaries their original subdivision. -/
@[expose] def Labels (kind : BoundaryKind) {vertexCount count : Nat}
    (cells : VectorData (IndexedQuadrilateral vertexCount) count) (word : List (Fin count)) : Type :=
  match kind with
  | .singleton => Fin 3 → Fin count × Fin 4
  | .grouped => Subdivision cells word

/-- Read every original directed cell side in the selected exterior order. -/
@[expose] def exterior (kind : BoundaryKind) {vertexCount count : Nat}
    {cells : VectorData (IndexedQuadrilateral vertexCount) count} {word : List (Fin count)}
    (labels : kind.Labels cells word) : List (Fin count × Fin 4) :=
  match kind with
  | .singleton => List.ofFn labels
  | .grouped => labels.exterior.exterior

/-- Read the actual original cell-side group along one of the three coarse side positions. -/
@[expose] def sides (kind : BoundaryKind) {vertexCount count : Nat}
    {cells : VectorData (IndexedQuadrilateral vertexCount) count} {word : List (Fin count)}
    (labels : kind.Labels cells word) (position : Fin 3) : List (Fin count × Fin 4) :=
  match kind with
  | .singleton => [labels position]
  | .grouped => labels.exterior.sides position

/-- Only an independently grouped boundary needs separate original coarse programmes. -/
@[expose] def CoarsePrograms (kind : BoundaryKind) : Type :=
  match kind with
  | .singleton => Unit
  | .grouped => Fin 3 → RefinementProgram

/-- Read the original physical source of one coarse connection. -/
@[expose] def program (kind : BoundaryKind) {vertexCount count : Nat}
    {cells : VectorData (IndexedQuadrilateral vertexCount) count} {word : List (Fin count)}
    (labels : kind.Labels cells word) (fine : VectorData (VectorData RefinementProgram 4) count)
    (coarse : kind.CoarsePrograms) (position : Fin 3) : RefinementProgram :=
  match kind with
  | .singleton => occurrenceProgram fine (labels position)
  | .grouped => coarse position

end BoundaryKind

set_option genInjectivity false in
/-- Compare independently retained connection programmes to their actual grouped fine paths. -/
structure GroupedObservations {vertexCount count : Nat}
    {cells : VectorData (IndexedQuadrilateral vertexCount) count} {word : List (Fin count)}
    (labels : Subdivision cells word) (programs : VectorData (VectorData RefinementProgram 4) count)
    (forms : VectorData (RationalFunction 2) 2) (sideCurves : Fin 3 → RationalCurve)
    (sideData : ∀ position, (sideCurves position).Differential)
    (coarsePrograms : Fin 3 → RefinementProgram)
    (coarse : ∀ position, (coarsePrograms position).Observation)
    (collapsed : List (Fin count × Fin 4))
    (pairs : List ((Fin count × Fin 4) × (Fin count × Fin 4))) where
  /-- Each physical coarse programme admits its own actual scaled connection. -/
  admitted : ∀ position, (coarsePrograms position).Admits
    (RationalForm.coefficient forms (sideCurves position) (sideData position))
  /-- The complete original observations of every original fine side. -/
  observations : ∀ side, (occurrenceProgram programs side).Observation
  /-- The whole fine observation follows the same original directed exterior. -/
  fine : Sum.ObservedFold (fun side => (observations side).output)
    (fun side => (observations side).geometric) labels.exterior.exterior
  /-- All three original coarse positions retain the observations of their exact dependent paths. -/
  rows : ∀ position, ExteriorSubdivision.ObservedSide labels.exterior position observations
  /-- Each original coarse connection compares to the exact saved directed subarc sum. -/
  compared : ∀ position, NamedEquivalent (coarse position).output.name (rows position).2.1.name
  /-- The native and grouped incidence use exactly the same original internal pairs. -/
  pairs_original : pairs = labels.exterior.pairs
  /-- A proper exterior subdivision accounts for these original sides without a collapsed tail. -/
  proper : collapsed = []

/-- Sew the original mapped Green word through the exact saved fine exterior to its three original coarse sources.

The supplied area and local opposite jets use the same original fine
incidence. The complete fine and coarse folds consume the same original
observations as the saved per-side comparisons.
-/
def GroupedObservations.sew {vertexCount count : Nat}
    {cells : VectorData (IndexedQuadrilateral vertexCount) count} {word : List (Fin count)}
    {labels : Subdivision cells word} {programs : VectorData (VectorData RefinementProgram 4) count}
    {forms : VectorData (RationalFunction 2) 2} {sideCurves : Fin 3 → RationalCurve}
    {sideData : ∀ position, (sideCurves position).Differential}
    {coarsePrograms : Fin 3 → RefinementProgram} {coarse : ∀ position, (coarsePrograms position).Observation}
    {collapsed : List (Fin count × Fin 4)} {pairs : List ((Fin count × Fin 4) × (Fin count × Fin 4))}
    (saved : GroupedObservations labels programs forms sideCurves sideData coarsePrograms coarse collapsed pairs)
    {areas : VectorData CachedProgram count} {locals : Bank areas programs} (area : SumComparison locals word)
    (curves : VectorData (VectorData RationalCurve 4) count) (differentials : Differentials curves)
    (admitted : ∀ cell side, ((programs.get cell).get side).Admits
      (RationalForm.coefficient forms ((curves.get cell).get side) ((differentials.get cell).get side)))
    (opposite : ∀ pair ∈ pairs, Opposite cells curves differentials pair)
    (coarseWhole : Sum.ObservedFold (fun position => (coarse position).output)
      (fun position => (coarse position).geometric) [0, 1, 2]) :
    NamedEquivalent area.area.name coarseWhole.1.name :=
  labels.exterior.sewObserved area forms curves differentials admitted
    (fun pair member => opposite pair (Eq.mpr (congrArg (fun word => pair ∈ word) saved.pairs_original) member))
    coarsePrograms coarse saved.observations coarseWhole saved.fine saved.rows saved.compared

end WordPhysicalInputs

set_option genInjectivity false in
/-- Independent original coframe-word and physical face construction inputs.

The retained word source caches derive the endpoint-period reading from
actual closed full-lift geometry. Original Green cells, side metric jets,
programmes, complete observations and folds derive the physical excess;
no period, Stokes or local excess conclusion is stored. Unit transport,
physical coverage and signed region multiplicity remain separate evidence.
-/
structure WordPhysicalInputs (parameter : Rational)
    (kind : WordPhysicalInputs.BoundaryKind := .singleton) where
  /-- The six independent original coframe-image curve parents. -/
  curves : Fin 6 → RationalCurve
  /-- The retained original preparations of those same curves. -/
  targets : ∀ index, Prepared (curves index) 0 1
  /-- The independent original comparisons, including their complete signed lifts. -/
  scans : ∀ index, Comparison (targets index).edge parameter
  /-- The original six angular and exterior source programmes. -/
  programs : Fin 6 → RefinementProgram
  /-- Their complete original observations, including the retained comparison controllers. -/
  observations : ∀ index, (programs index).Observation
  /-- The original canonical source in the same actual quadratic units. -/
  canonical : Source parameter
  /-- The original retained canonical period programme. -/
  periodProgram : CertifiedProgram.Program periodOperations
  /-- The original period output and geometric stream. -/
  periodView : CoherentNamed × GeometricApproximation
  /-- The complete original six-programme observation fold in chronological order. -/
  whole : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) (List.ofFn fun index : Fin 6 => index)
  /-- The actual source, chord, cell and endpoint cache inputs for those same indexed owners. -/
  wordInputs : Chords.WordInputs targets scans programs observations canonical periodProgram periodView whole
  /-- Actual successive endpoint meetings close the same chronological original word. -/
  path : PathBoundary.PathEndpoints (fun index => (scans index).traversal.initial.direction)
      (fun index => (scans index).traversal.terminal.direction) JacobianTriangle.word
        (scans 0).traversal.initial.direction (scans 0).traversal.initial.direction
  /-- The independently derived full lifted turn retains all open carries and endpoint terms. -/
  full : Lifted.sum wordInputs.positive (fun index => (scans index).traversal.turn) JacobianTriangle.word =
      Lifted.fullTurn wordInputs.positive
  /-- The original finite number of Green cells in this local filling. -/
  cellCount : Nat
  /-- The original metric fields of the retained Green cells. -/
  cellMetrics : Fin cellCount → Metric.Field
  /-- The retained original cell partials. -/
  cellPartials : ∀ cell, Metric.Field.Expressions (cellMetrics cell)
  /-- The retained original cell connections. -/
  cellConnections : ∀ cell, Metric.Connection.Expressions (cellMetrics cell) (cellPartials cell)
  /-- The retained original cell curvatures. -/
  cellCurvatures : ∀ cell, Metric.Curvature.Expressions (cellConnections cell)
  /-- The retained original cell parameters. -/
  cellParameters : Fin cellCount → Rational
  /-- The retained original cell densities. -/
  cellDensities : Fin cellCount → RationalFunction 2
  /-- The retained original cell factors. -/
  cellFactors : ∀ cell, DeterminantFactor.Factorization
      (cellMetrics cell) (cellParameters cell) (cellDensities cell)
  /-- The original scaled connection constructions over their same curvature and density parents. -/
  cellScaled : ∀ cell, Metric.Connection.Scaled (cellCurvatures cell) (cellFactors cell)
  /-- The original Green-cell parameter boxes. -/
  boxes : Fin cellCount → Box
  /-- The retained original horizontal. -/
  horizontal : Fin cellCount → Nat → Sparse Rational 2
  /-- The retained original vertical. -/
  vertical : Fin cellCount → Nat → Sparse Rational 2
  /-- The original rational Green-cell region maps. -/
  regions : Fin cellCount → RationalMap
  /-- The supplied original derivative tables of those same region maps. -/
  regionPartials : ∀ cell, RationalMap.Expressions (regions cell)
  /-- The original polynomial-boundary integral families. -/
  families : ∀ cell, Family (box := boxes cell) (horizontal cell) (vertical cell)
  /-- The retained original area scales. -/
  areaScales : Fin cellCount → Rational
  /-- The original cached finite area programmes. -/
  areaPrograms : VectorData CachedProgram cellCount
  /-- The original four-side connection programme banks of the same cells. -/
  sidePrograms : VectorData (VectorData RefinementProgram 4) cellCount
  /-- The same mapped-curvature source bank, retaining every original Green factor. -/
  curvatureSources : Metric.Connection.Scaled.Sources cellScaled boxes horizontal vertical regions regionPartials
      families areaScales areaPrograms sidePrograms
  /-- The retained original vertex count. -/
  vertexCount : Nat
  /-- The original local cell-incidence mesh. -/
  meshCells : VectorData (IndexedQuadrilateral vertexCount) cellCount
  /-- The retained original cell word. -/
  cellWord : List (Fin cellCount)
  /-- The original retained signed area-source whole and its actual Green comparison. -/
  area : Family.SourceComparison.SumComparison curvatureSources.bank cellWord
  /-- The original four boundary curves of each retained Green cell. -/
  cellCurves : VectorData (VectorData RationalCurve 4) cellCount
  /-- The supplied original differentials of those same cell curves. -/
  cellDifferentials : Family.SourceComparison.Differentials cellCurves
  /-- The original retained cell connection output heads. -/
  cellHeads : VectorData (VectorData CoherentNamed 4) cellCount
  /-- The exact original construction equation for the retained cell head. -/
  cellHeadOriginal : ∀ cell slot, (cellHeads.get cell).get slot = ((sidePrograms.get cell).get slot).output
  /-- The original retained cell connection geometric caches. -/
  cellViews : VectorData (VectorData GeometricApproximation 4) cellCount
  /-- The exact original construction equation for the retained cell views. -/
  cellViewsOriginal : ∀ cell slot, (cellViews.get cell).get slot = ((sidePrograms.get cell).get slot).geometric
  /-- The original label type of the active boundary path. -/
  Vertex : Type
  /-- The original typed boundary-step family. -/
  Step : Vertex → Vertex → Type
  /-- The original inclusion predicate on the retained boundary labels. -/
  Included : Vertex → Prop
  /-- The retained original start. -/
  start : Vertex
  /-- The retained original vertices. -/
  vertices : List Vertex
  /-- The original ordered active boundary path. -/
  walk : Purelib.Data.List.Path Step Included start vertices
  /-- The original boundary-step to cell-side occurrence assignment. -/
  active : ∀ {first last}, Step first last → Fin cellCount × Fin 4
  /-- The original active singleton labels or the original directed exterior subdivision. -/
  labels : kind.Labels meshCells cellWord
  /-- The exact original construction equation for the retained walk. -/
  walkReadback : walk.readSteps active = kind.exterior labels
  /-- The original ordered collapsed cell-side occurrences. -/
  collapsed : List (Fin cellCount × Fin 4)
  /-- Genuine zero-velocity geometry for those same collapsed occurrences. -/
  collapsedGeometry : ∀ occurrence ∈ collapsed,
      Metric.Connection.Scaled.Sources.CollapsedGeometry (boxes := boxes) (maps := regions)
        (expressions := regionPartials) occurrence.1 occurrence.2
  /-- The original collapsed programmes admit the actual zero coefficient. -/
  collapsedAdmitted : ∀ occurrence ∈ collapsed,
      (Family.SourceComparison.occurrenceProgram sidePrograms occurrence).Admits (fun _ => 0)
  /-- The original ordered internal cell-side pairs. -/
  pairs : List ((Fin cellCount × Fin 4) × (Fin cellCount × Fin 4))
  /-- The exact permutation of active, collapsed and internally paired original occurrences. -/
  incidence : List.Perm (Family.SourceComparison.occurrences meshCells cellWord)
      ((walk.readSteps active ++ collapsed) ++ pairs.flatMap (fun pair => [pair.1, pair.2]))
  /-- Genuine opposite point and jet geometry of every original internal pair. -/
  seamOpposite : ∀ pair ∈ pairs, Family.SourceComparison.Opposite meshCells cellCurves cellDifferentials pair
  /-- The original physical metric of the active three-side word. -/
  metric : Metric.Field
  /-- The retained original first derivative expressions of that metric. -/
  metricPartials : Metric.Field.Expressions metric
  /-- The original connection expressions over those same metric tables. -/
  connectionExpressions : Metric.Connection.Expressions metric metricPartials
  /-- The original curvature expressions over that same connection. -/
  curvature : Metric.Curvature.Expressions connectionExpressions
  /-- The original signed determinant-density expression. -/
  density : RationalFunction 2
  /-- The original algebraic determinant factorization, without a global positivity extension. -/
  factor : DeterminantFactor.Factorization metric parameter density
  /-- The same original scaled connection and curvature construction. -/
  scaled : Metric.Connection.Scaled curvature factor
  /-- The original cell-side programmes admit the same physical connection form coefficient. -/
  cellAdmitted : ∀ cell slot, ((sidePrograms.get cell).get slot).Admits
      (RationalForm.coefficient scaled.forms ((cellCurves.get cell).get slot) ((cellDifferentials.get cell).get slot))
  /-- The actual three original physical positional curves. -/
  sideCurves : Fin 3 → RationalCurve
  /-- The retained first differentials of those same positional curves. -/
  sideData : ∀ position, (sideCurves position).Differential
  /-- The retained acceleration differentials of the original velocity-curve parents. -/
  accelerations : ∀ position, (sideData position).tangentCurve.Differential
  /-- In the singleton case the original cell-side and physical side have the same actual points. -/
  cellPoint : match kind with
    | .singleton => ∀ position time, 0 ≤ time → time ≤ 1 →
        (sideCurves position).point time = ((cellCurves.get (labels position).1).get (labels position).2).point time
    | .grouped => True
  /-- In the singleton case the original cell-side and physical side have the same actual first jets. -/
  cellTangent : match kind with
    | .singleton => ∀ position time, 0 ≤ time → time ≤ 1 → (sideData position).tangent time =
        ((cellDifferentials.get (labels position).1).get (labels position).2).tangent time
    | .grouped => True
  /-- The original physical metric evaluation points along the active sides. -/
  points : Fin 3 → Rational → Point Rational
  /-- The exact original construction equation for the retained point. -/
  pointOriginal : ∀ position unit, 0 ≤ unit → unit ≤ 1 →
      (⟨((sideCurves position).point (0 + (1 - 0) * unit)).re,
        ((sideCurves position).point (0 + (1 - 0) * unit)).im⟩ : Point Rational) = points position unit
  /-- The genuine original side-curve denominator domains on the unit interval. -/
  sideDomains : ∀ position unit, 0 ≤ unit → unit ≤ 1 →
      (sideCurves position).denominatorAt (0 + (1 - 0) * unit) ≠ 0
  /-- The actual original side velocities are nonzero on the admitted interval. -/
  sideNonzero : ∀ position unit, 0 ≤ unit → unit ≤ 1 →
      (sideData position).tangent (0 + (1 - 0) * unit) ≠ 0
  /-- The original metric is admitted at each actual side point. -/
  metricDomains : ∀ position unit, 0 ≤ unit → unit ≤ 1 → metric.Admitted (points position unit)
  /-- The retained original metric differential data at those same points. -/
  pointData : ∀ position unit lower upper,
      Metric.Field.Differential metric (points position unit) (metricDomains position unit lower upper)
  /-- The retained original partials retained. -/
  partialsRetained : ∀ position unit lower upper, (pointData position unit lower upper).expressions = metricPartials
  /-- The original pointwise connections over those same metric datums. -/
  connections : ∀ position unit lower upper, Metric.Connection (pointData position unit lower upper)
  /-- The retained original connection differentials over their actual expression tables. -/
  differentials : ∀ position unit lower upper, Metric.Connection.Differential connectionExpressions
      (pointData position unit lower upper) (partialsRetained position unit lower upper)
        (connections position unit lower upper)
  /-- The genuine pointwise determinant-parameter maps along the physical sides. -/
  sideChanges : ∀ position unit lower upper,
      Pair.ParameterMap Rational (pointData position unit lower upper).form.determinant parameter
  /-- The retained original aligned metric frames at those same side points. -/
  sideFrames : ∀ position unit lower upper,
      Gram.Frame (pointData position unit lower upper).form (sideChanges position unit lower upper)
        (⟨1, 0⟩ : Point Rational)
  /-- The frame scale is the same actual signed density evaluation. -/
  sideParameter : ∀ position unit lower upper,
      (sideChanges position unit lower upper).factor = density.eval (Point.environment (points position unit))
  /-- Actual coframe-image position equations for the original physical velocities. -/
  sidePositions : ∀ position unit lower upper,
      Geodesic.Source.Framed.PositionEquation (sideData position) (targets (side position))
        (sideFrames position unit lower upper) unit
  /-- Actual coframe-image first-jet equations for the original velocities and accelerations. -/
  sideTangents : ∀ position unit lower upper,
      Geodesic.Source.Framed.TangentEquation (sideData position) (accelerations position)
        (targets (side position)) (connections position unit lower upper) (sideFrames position unit lower upper) unit
  /-- The three original intrinsic geodesic programmes. -/
  intrinsicPrograms : Fin 3 → RefinementProgram
  /-- The original intrinsic programmes admit the true metric geodesic coefficients. -/
  intrinsicAdmitted : ∀ position, (intrinsicPrograms position).Admits
      (Geodesic.curveExpression factor connectionExpressions (sideData position)
        (accelerations position) 0 1)
  /-- The complete original intrinsic programme observations. -/
  intrinsicObservations : ∀ position, (intrinsicPrograms position).Observation
  /-- The independent coarse connection programmes when the original external sides are grouped. -/
  coarsePrograms : kind.CoarsePrograms
  /-- The complete original active connection-programme observations. -/
  connectionObservations : ∀ position, (kind.program labels sidePrograms coarsePrograms position).Observation
  /-- The same actual grouped fine observations and coarse comparisons, when needed. -/
  groupedObservations : match kind with
    | .singleton => PUnit.{2}
    | .grouped => WordPhysicalInputs.GroupedObservations labels sidePrograms scaled.forms
        sideCurves sideData coarsePrograms connectionObservations collapsed pairs
  /-- The retained original three-entry intrinsic observation fold. -/
  intrinsicWhole : Sum.ObservedFold (fun position => (intrinsicObservations position).output)
      (fun position => (intrinsicObservations position).geometric) [0, 1, 2]
  /-- The retained original three-entry angular observation fold. -/
  angularSides : Sum.ObservedFold (fun position => (observations (side position)).output)
      (fun position => (observations (side position)).geometric) [0, 1, 2]
  /-- The retained original three-entry active connection observation fold. -/
  connectionWhole : Sum.ObservedFold (fun position => (connectionObservations position).output)
      (fun position => (connectionObservations position).geometric) [0, 1, 2]
  /-- The retained original three-entry exterior observation fold. -/
  exteriorWhole : Sum.ObservedFold (fun position => (observations (exterior position)).output)
      (fun position => (observations (exterior position)).geometric) [0, 1, 2]
  /-- The supplied original positive-curvature head. -/
  positiveCurvature : CoherentNamed
  /-- The exact original construction equation for the retained positive. -/
  positiveOriginal : positiveCurvature = CoherentNamed.neg area.area
  /-- The same retained original physical half-unit head. -/
  half : CoherentNamed
  /-- The genuine retained twice-half comparison to the same original period. -/
  twiceHalf : NamedEquivalent (CoherentNamed.add half half).name periodView.1.name
  /-- The three original physical corner heads in vertex order. -/
  cornerHeads : Fin 3 → CoherentNamed
  /-- The original geometric caches of those same corner heads. -/
  cornerViews : Fin 3 → GeometricApproximation
  /-- The exact original construction equation for the retained corner. -/
  cornerOriginal : ∀ position, cornerHeads position =
      CoherentNamed.add half (CoherentNamed.neg (observations (exterior position)).output)
  /-- The retained original three-corner observation fold. -/
  cornerWhole : Sum.ObservedFold cornerHeads cornerViews [0, 1, 2]
  /-- The same original face-excess head. -/
  excess : CoherentNamed
  /-- The exact original construction equation for the retained excess. -/
  excessOriginal : excess = CoherentNamed.add cornerWhole.1 (CoherentNamed.neg half)

namespace WordPhysicalInputs

variable {parameter : Rational} {kind : BoundaryKind}

/-- Read the same retained signed area whole from its original Green comparison. -/
@[expose] def areaHead (input : WordPhysicalInputs parameter kind) : CoherentNamed := input.area.area

/-- Read the same retained positive-curvature head. -/
@[expose] def curvatureHead (input : WordPhysicalInputs parameter kind) : CoherentNamed := input.positiveCurvature

/-- Read the same intrinsic whole head from its original complete observation fold. -/
@[expose] def intrinsicHead (input : WordPhysicalInputs parameter kind) : CoherentNamed := input.intrinsicWhole.1

/-- Read one original intrinsic side output from its complete programme observation. -/
@[expose] def sideHead (input : WordPhysicalInputs parameter kind) (position : Fin 3) : CoherentNamed :=
  (input.intrinsicObservations position).output

/-- Read one original intrinsic side geometric cache from that same complete observation. -/
@[expose] def sideView (input : WordPhysicalInputs parameter kind) (position : Fin 3) : GeometricApproximation :=
  (input.intrinsicObservations position).geometric

/-- Adopt the complete original intrinsic side fold at its exact exposed head and view aliases. -/
@[expose] def sideFold (input : WordPhysicalInputs parameter kind) :
    Sum.ObservedFold input.sideHead input.sideView [0, 1, 2] := input.intrinsicWhole

/-- Read the same original physical corner head at its genuine vertex position. -/
@[expose] def cornerHead (input : WordPhysicalInputs parameter kind) (position : Fin 3) : CoherentNamed :=
  input.cornerHeads position

/-- Read the same corner whole head from its original complete observation fold. -/
@[expose] def cornerSum (input : WordPhysicalInputs parameter kind) : CoherentNamed := input.cornerWhole.1

/-- Read the original geometric cache of a physical corner at its genuine vertex position. -/
@[expose] def cornerView (input : WordPhysicalInputs parameter kind) (position : Fin 3) : GeometricApproximation :=
  input.cornerViews position

/-- Adopt the complete original corner fold at its exact exposed head and view aliases. -/
@[expose] def cornerFold (input : WordPhysicalInputs parameter kind) :
    Sum.ObservedFold input.cornerHead input.cornerView [0, 1, 2] := input.cornerWhole

/-- Read the same retained face-excess head. -/
@[expose] def excessHead (input : WordPhysicalInputs parameter kind) : CoherentNamed := input.excess

omit banks chords coverScans coverIntervals coverOriginal rootPartials rootPartialsOriginal rawOriginal
  programs admitted observations leafObservations chordPrograms chordAdmitted chordObservations partials
  partialsOriginal pivots transverses pivotDerivatives transverseDerivatives pivotsOriginal transversesOriginal
  pivotDerivativesOriginal transverseDerivativesOriginal values radii factors radiiOriginal factorsOriginal
  common commonAdmitted positions positionsOriginal leafFolds chordFolds reciprocal reciprocalOriginal normalized
  occurrences inventory normalizedOriginal leafWords leafWordsOriginal parts radial tables cellPrograms
  cellProgramsOriginal cellObservations rowWords rowWordsOriginal rowFolds cells cellsOriginal cellFolds canonical
  periodProgram periodOriginal periodView periodOutput periodGeometric initials terminals initialCompared
  terminalCompared periodCompared whole in
/-- The original singleton walk reads its three original cell-side occurrences in order. -/
theorem walkOriginal (input : WordPhysicalInputs parameter) :
    input.walk.readSteps input.active = List.ofFn input.labels := input.walkReadback

/-- Derive local physical excess from the same retained independent word and physical construction inputs.

The original endpoint reader and Green/Framed operations consume the
saved owners directly. No preparation, programme, observation, scan,
whole fold or desired source comparison is reconstructed or supplied.
-/
@[noinline] def curvature_geodesic_excess (input : WordPhysicalInputs parameter) :
    NamedEquivalent input.excessHead.name (CoherentNamed.add input.curvatureHead input.intrinsicHead).name :=
  CoframeSources.curvature_geodesic_excess_of_word
    (parameter := parameter)
    (positive := input.wordInputs.positive)
    (curves := input.curves)
    (targets := input.targets)
    (scans := input.scans)
    (domains := input.wordInputs.defined)
    (path := input.path)
    (full := input.full)
    (intervals := input.wordInputs.intervals)
    (covers := input.wordInputs.covers)
    (leaves := input.wordInputs.leaves)
    (physical := input.wordInputs.physical)
    (rawExpressions := input.wordInputs.rawExpressions)
    (floors := input.wordInputs.floors)
    (uppers := input.wordInputs.uppers)
    (numeratorFactors := input.wordInputs.numeratorFactors)
    (banks := input.wordInputs.banks)
    (chords := input.wordInputs.chords)
    (coverScans := input.wordInputs.coverScans)
    (coverIntervals := input.wordInputs.coverIntervals)
    (coverOriginal := input.wordInputs.coverOriginal)
    (rootPartials := input.wordInputs.rootPartials)
    (rootPartialsOriginal := input.wordInputs.rootPartialsOriginal)
    (rawOriginal := input.wordInputs.rawOriginal)
    (programs := input.programs)
    (admitted := input.wordInputs.admitted)
    (observations := input.observations)
    (leafObservations := input.wordInputs.leafObservations)
    (chordPrograms := input.wordInputs.chordPrograms)
    (chordAdmitted := input.wordInputs.chordAdmitted)
    (chordObservations := input.wordInputs.chordObservations)
    (partials := input.wordInputs.partials)
    (partialsOriginal := input.wordInputs.partialsOriginal)
    (pivots := input.wordInputs.pivots)
    (transverses := input.wordInputs.transverses)
    (pivotDerivatives := input.wordInputs.pivotDerivatives)
    (transverseDerivatives := input.wordInputs.transverseDerivatives)
    (pivotsOriginal := input.wordInputs.pivotsOriginal)
    (transversesOriginal := input.wordInputs.transversesOriginal)
    (pivotDerivativesOriginal := input.wordInputs.pivotDerivativesOriginal)
    (transverseDerivativesOriginal := input.wordInputs.transverseDerivativesOriginal)
    (values := input.wordInputs.values)
    (radii := input.wordInputs.radii)
    (factors := input.wordInputs.factors)
    (radiiOriginal := input.wordInputs.radiiOriginal)
    (factorsOriginal := input.wordInputs.factorsOriginal)
    (common := input.wordInputs.common)
    (commonAdmitted := input.wordInputs.commonAdmitted)
    (positions := input.wordInputs.positions)
    (positionsOriginal := input.wordInputs.positionsOriginal)
    (leafFolds := input.wordInputs.leafFolds)
    (chordFolds := input.wordInputs.chordFolds)
    (reciprocal := (1 - 0 : Rational)⁻¹)
    (reciprocalOriginal := rfl)
    (normalized := input.wordInputs.normalized)
    (occurrences := input.wordInputs.occurrences)
    (inventory := input.wordInputs.inventory)
    (normalizedOriginal := by
      intro index leaf
      have actual := input.wordInputs.normalizedOriginal index leaf
      have retained (value : Rational) (original : value = (1 - 0 : Rational)⁻¹) :
          Partition.Affine.normalize ⟨0, 1⟩ value original
              (input.wordInputs.physical index (input.wordInputs.occurrences index leaf)) =
            Partition.Affine.normalize ⟨0, 1⟩ (1 - 0 : Rational)⁻¹ rfl
              (input.wordInputs.physical index (input.wordInputs.occurrences index leaf)) := by
        cases original
        rfl
      exact actual.trans (retained _ (input.wordInputs.reciprocalOriginal index)))
    (leafWords := input.wordInputs.leafWords)
    (leafWordsOriginal := input.wordInputs.leafWordsOriginal)
    (parts := input.wordInputs.parts)
    (radial := input.wordInputs.radial)
    (tables := input.wordInputs.tables)
    (cellPrograms := input.wordInputs.cellPrograms)
    (cellProgramsOriginal := input.wordInputs.cellProgramsOriginal)
    (cellObservations := input.wordInputs.cellObservations)
    (rowWords := input.wordInputs.rowWords)
    (rowWordsOriginal := input.wordInputs.rowWordsOriginal)
    (rowFolds := input.wordInputs.rowFolds)
    (cells := input.wordInputs.cells)
    (cellsOriginal := input.wordInputs.cellsOriginal)
    (cellFolds := input.wordInputs.cellFolds)
    (canonical := input.canonical)
    (periodProgram := input.periodProgram)
    (periodOriginal := input.wordInputs.periodOriginal)
    (periodView := input.periodView)
    (periodOutput := input.wordInputs.periodOutput)
    (periodGeometric := input.wordInputs.periodGeometric)
    (initials := input.wordInputs.initials)
    (terminals := input.wordInputs.terminals)
    (initialCompared := input.wordInputs.initialCompared)
    (terminalCompared := input.wordInputs.terminalCompared)
    (periodCompared := input.wordInputs.periodCompared)
    (whole := input.whole)
    (cellCount := input.cellCount)
    (cellMetrics := input.cellMetrics)
    (cellPartials := input.cellPartials)
    (cellConnections := input.cellConnections)
    (cellCurvatures := input.cellCurvatures)
    (cellParameters := input.cellParameters)
    (cellDensities := input.cellDensities)
    (cellFactors := input.cellFactors)
    (cellScaled := input.cellScaled)
    (boxes := input.boxes)
    (horizontal := input.horizontal)
    (vertical := input.vertical)
    (regions := input.regions)
    (regionPartials := input.regionPartials)
    (families := input.families)
    (areaScales := input.areaScales)
    (areaPrograms := input.areaPrograms)
    (sidePrograms := input.sidePrograms)
    (curvatureSources := input.curvatureSources)
    (vertexCount := input.vertexCount)
    (meshCells := input.meshCells)
    (cellWord := input.cellWord)
    (area := input.area)
    (cellCurves := input.cellCurves)
    (cellDifferentials := input.cellDifferentials)
    (cellHeads := input.cellHeads)
    (cellHeadOriginal := input.cellHeadOriginal)
    (cellViews := input.cellViews)
    (cellViewsOriginal := input.cellViewsOriginal)
    (Vertex := input.Vertex)
    (Step := input.Step)
    (Included := input.Included)
    (start := input.start)
    (vertices := input.vertices)
    (walk := input.walk)
    (active := input.active)
    (labels := input.labels)
    (walkOriginal := input.walkOriginal)
    (collapsed := input.collapsed)
    (collapsedGeometry := input.collapsedGeometry)
    (collapsedAdmitted := input.collapsedAdmitted)
    (pairs := input.pairs)
    (incidence := input.incidence)
    (seamOpposite := input.seamOpposite)
    (metric := input.metric)
    (metricPartials := input.metricPartials)
    (connectionExpressions := input.connectionExpressions)
    (curvature := input.curvature)
    (density := input.density)
    (factor := input.factor)
    (scaled := input.scaled)
    (cellAdmitted := input.cellAdmitted)
    (sideCurves := input.sideCurves)
    (sideData := input.sideData)
    (accelerations := input.accelerations)
    (cellPoint := input.cellPoint)
    (cellTangent := input.cellTangent)
    (points := input.points)
    (pointOriginal := input.pointOriginal)
    (sideDomains := input.sideDomains)
    (sideNonzero := input.sideNonzero)
    (metricDomains := input.metricDomains)
    (pointData := input.pointData)
    (partialsRetained := input.partialsRetained)
    (connections := input.connections)
    (differentials := input.differentials)
    (sideChanges := input.sideChanges)
    (sideFrames := input.sideFrames)
    (sideParameter := input.sideParameter)
    (sidePositions := input.sidePositions)
    (sideTangents := input.sideTangents)
    (intrinsicPrograms := input.intrinsicPrograms)
    (intrinsicAdmitted := input.intrinsicAdmitted)
    (intrinsicObservations := input.intrinsicObservations)
    (connectionObservations := input.connectionObservations)
    (intrinsicWhole := input.intrinsicWhole)
    (angularSides := input.angularSides)
    (connectionWhole := input.connectionWhole)
    (exteriorWhole := input.exteriorWhole)
    (positiveCurvature := input.positiveCurvature)
    (positiveOriginal := input.positiveOriginal)
    (half := input.half)
    (twiceHalf := input.twiceHalf)
    (cornerHeads := input.cornerHeads)
    (cornerViews := input.cornerViews)
    (cornerOriginal := input.cornerOriginal)
    (cornerWhole := input.cornerWhole)
    (excess := input.excess)
    (excessOriginal := input.excessOriginal)

/-- Actual original endpoint meetings and full lift calibrate the saved angular readings. -/
@[noinline] private def coframePeriodFrom (input : WordPhysicalInputs parameter kind)
    (rows : input.wordInputs.Readings) :
    NamedEquivalent input.whole.1.name input.periodView.1.name := by
  have meetings (left right : Fin 6) (adjacent : left.val + 1 = right.val) :
      (input.scans left).traversal.terminal.direction = (input.scans right).traversal.initial.direction := by
    have finite : left = 0 ∧ right = 1 ∨ left = 1 ∧ right = 2 ∨ left = 2 ∧ right = 3 ∨
        left = 3 ∧ right = 4 ∨ left = 4 ∧ right = 5 :=
      (by decide : ∀ left right : Fin 6, left.val + 1 = right.val →
        left = 0 ∧ right = 1 ∨ left = 1 ∧ right = 2 ∨ left = 2 ∧ right = 3 ∨
          left = 3 ∧ right = 4 ∨ left = 4 ∧ right = 5) left right adjacent
    rcases finite with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact input.path.cons_tail.cons_start
    · exact input.path.cons_tail.cons_tail.cons_start
    · exact input.path.cons_tail.cons_tail.cons_tail.cons_start
    · exact input.path.cons_tail.cons_tail.cons_tail.cons_tail.cons_start
    · exact input.path.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_start
  have closed : (input.scans 5).traversal.terminal.direction = (input.scans 0).traversal.initial.direction :=
    input.path.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.nil_eq
  exact input.wordInputs.period_from rows 0 5 rfl rfl meetings closed input.path input.full

/-- The same original physical input adopts its certified entry-reading vector for both local and whole consumers.

The vector retains the exact per-entry source-reading factory equation.
Actual path and full-lift evidence derive its angular period, then the
single original Green/frame schema derives the same physical excess.
No source-period, local excess or arbitrary Reading result is a premise.
-/
@[noinline] def curvature_geodesic_excess_from (input : WordPhysicalInputs parameter)
    (rows : input.wordInputs.Readings) :
    NamedEquivalent input.excessHead.name (CoherentNamed.add input.curvatureHead input.intrinsicHead).name := by
  let period := input.coframePeriodFrom rows
  exact CoframeSources.excess_from_period
    (parameter := parameter)
    (curves := input.curves)
    (targets := input.targets)
    (scans := input.scans)
    (domains := input.wordInputs.defined)
    (programs := input.programs)
    (admitted := input.wordInputs.admitted)
    (observations := input.observations)
    (periodView := input.periodView)
    (whole := input.whole)
    (cellCount := input.cellCount)
    (cellMetrics := input.cellMetrics)
    (cellPartials := input.cellPartials)
    (cellConnections := input.cellConnections)
    (cellCurvatures := input.cellCurvatures)
    (cellParameters := input.cellParameters)
    (cellDensities := input.cellDensities)
    (cellFactors := input.cellFactors)
    (cellScaled := input.cellScaled)
    (boxes := input.boxes)
    (horizontal := input.horizontal)
    (vertical := input.vertical)
    (regions := input.regions)
    (regionPartials := input.regionPartials)
    (families := input.families)
    (areaScales := input.areaScales)
    (areaPrograms := input.areaPrograms)
    (sidePrograms := input.sidePrograms)
    (curvatureSources := input.curvatureSources)
    (vertexCount := input.vertexCount)
    (meshCells := input.meshCells)
    (cellWord := input.cellWord)
    (area := input.area)
    (cellCurves := input.cellCurves)
    (cellDifferentials := input.cellDifferentials)
    (cellHeads := input.cellHeads)
    (cellHeadOriginal := input.cellHeadOriginal)
    (cellViews := input.cellViews)
    (cellViewsOriginal := input.cellViewsOriginal)
    (Vertex := input.Vertex)
    (Step := input.Step)
    (Included := input.Included)
    (start := input.start)
    (vertices := input.vertices)
    (walk := input.walk)
    (active := input.active)
    (labels := input.labels)
    (walkOriginal := input.walkOriginal)
    (collapsed := input.collapsed)
    (collapsedGeometry := input.collapsedGeometry)
    (collapsedAdmitted := input.collapsedAdmitted)
    (pairs := input.pairs)
    (incidence := input.incidence)
    (seamOpposite := input.seamOpposite)
    (metric := input.metric)
    (metricPartials := input.metricPartials)
    (connectionExpressions := input.connectionExpressions)
    (curvature := input.curvature)
    (density := input.density)
    (factor := input.factor)
    (scaled := input.scaled)
    (cellAdmitted := input.cellAdmitted)
    (sideCurves := input.sideCurves)
    (sideData := input.sideData)
    (accelerations := input.accelerations)
    (cellPoint := input.cellPoint)
    (cellTangent := input.cellTangent)
    (points := input.points)
    (pointOriginal := input.pointOriginal)
    (sideDomains := input.sideDomains)
    (sideNonzero := input.sideNonzero)
    (metricDomains := input.metricDomains)
    (pointData := input.pointData)
    (partialsRetained := input.partialsRetained)
    (connections := input.connections)
    (differentials := input.differentials)
    (sideChanges := input.sideChanges)
    (sideFrames := input.sideFrames)
    (sideParameter := input.sideParameter)
    (sidePositions := input.sidePositions)
    (sideTangents := input.sideTangents)
    (intrinsicPrograms := input.intrinsicPrograms)
    (intrinsicAdmitted := input.intrinsicAdmitted)
    (intrinsicObservations := input.intrinsicObservations)
    (connectionObservations := input.connectionObservations)
    (intrinsicWhole := input.intrinsicWhole)
    (angularSides := input.angularSides)
    (connectionWhole := input.connectionWhole)
    (exteriorWhole := input.exteriorWhole)
    (positiveCurvature := input.positiveCurvature)
    (positiveOriginal := input.positiveOriginal)
    (half := input.half)
    (twiceHalf := input.twiceHalf)
    (cornerHeads := input.cornerHeads)
    (cornerViews := input.cornerViews)
    (cornerOriginal := input.cornerOriginal)
    (cornerWhole := input.cornerWhole)
    (excess := input.excess)
    (excessOriginal := input.excessOriginal)
    (sourcePeriod := period)

/-- The physical exterior uses the actual original cell-side group for each coarse side. -/
@[expose] def boundarySides (input : WordPhysicalInputs parameter kind) (position : Fin 3) :
    List (Fin input.cellCount × Fin 4) := kind.sides input.labels position

/-- Read the exact coarse connection programme from its original singleton or independent bank. -/
@[expose] def connectionProgram (input : WordPhysicalInputs parameter kind) (position : Fin 3) :
    RefinementProgram := kind.program input.labels input.sidePrograms input.coarsePrograms position

/-- Sew the original fine Green cells through their directed exterior to the original coarse physical fold. -/
@[noinline] def grouped_area_boundary (input : WordPhysicalInputs parameter .grouped) :
    NamedEquivalent input.areaHead.name input.connectionWhole.1.name :=
  input.groupedObservations.sew input.area input.cellCurves input.cellDifferentials input.cellAdmitted
    input.seamOpposite input.connectionWhole

/-- Original angular readings and the actual grouped Green boundary derive the original physical excess.

The three independent coarse connection programmes admit their own
physical curves. The original fine Green word is sewn through its actual
subdivision before the original full-lift period and corner fold are used.
-/
@[noinline] def curvature_geodesic_excess_grouped_from (input : WordPhysicalInputs parameter .grouped)
    (rows : input.wordInputs.Readings) :
    NamedEquivalent input.excessHead.name (CoherentNamed.add input.curvatureHead input.intrinsicHead).name := by
  have admitted (position : Fin 3) : (input.connectionProgram position).Admits (fun unit =>
      RationalForm.coefficient input.scaled.forms (input.sideCurves position) (input.sideData position)
        (0 + (1 - 0) * unit) * (⟨1 - 0, 0⟩ : Canonical)) := by
    apply (input.groupedObservations.admitted position).congr
    intro unit _ _
    have original : (0 + (1 - 0) * unit : Rational) = unit := by ring1
    have width : (⟨1 - 0, 0⟩ : Canonical) = 1 := by decide
    rw [original, width]
    exact (Purelib.Data.Gaussian.Basic.mul_one _).symm
  exact CoframeSources.excess_from_connections
    (targets := input.targets) (scans := input.scans) (domains := input.wordInputs.defined)
    (programs := input.programs) (admitted := input.wordInputs.admitted) (observations := input.observations)
    (periodView := input.periodView) (whole := input.whole) (factor := input.factor) (scaled := input.scaled)
    (sideCurves := input.sideCurves) (sideData := input.sideData) (accelerations := input.accelerations)
    (points := input.points) (pointOriginal := input.pointOriginal) (sideDomains := input.sideDomains)
    (sideNonzero := input.sideNonzero) (metricDomains := input.metricDomains) (pointData := input.pointData)
    (partialsRetained := input.partialsRetained) (connections := input.connections)
    (differentials := input.differentials) (sideChanges := input.sideChanges)
    (sideFrames := input.sideFrames) (sideParameter := input.sideParameter)
    (sidePositions := input.sidePositions) (sideTangents := input.sideTangents)
    (intrinsicPrograms := input.intrinsicPrograms) (intrinsicAdmitted := input.intrinsicAdmitted)
    (intrinsicObservations := input.intrinsicObservations)
    (intrinsicWhole := input.intrinsicWhole) (angularSides := input.angularSides) (exteriorWhole := input.exteriorWhole)
    (positiveCurvature := input.positiveCurvature) (half := input.half) (twiceHalf := input.twiceHalf)
    (cornerHeads := input.cornerHeads) (cornerViews := input.cornerViews) (cornerOriginal := input.cornerOriginal)
    (cornerWhole := input.cornerWhole) (excess := input.excess) (excessOriginal := input.excessOriginal)
    input.connectionProgram input.connectionObservations input.connectionWhole admitted input.areaHead
    input.positiveOriginal input.grouped_area_boundary (input.coframePeriodFrom rows)

open Purelib.Approximation.Gaussian

/-- Saved independent-word readings derive a physical exterior reading at its original turn-observation anchors.

The supplied certified row vector retains the exact original six
programme observations and endpoint caches. Actual canonical-source
identity and factory readbacks identify the same period pair, while
original endpoint controllers pay reanchoring. No entry reader, source,
programme observation or scan is reconstructed.
-/
@[noinline] def exterior_reading_ofComparisons_from (input : WordPhysicalInputs parameter kind)
    (rows : input.wordInputs.Readings) (position : Fin 3)
    {canonical : Diamond.Source parameter} (canonicalOriginal : canonical = input.canonical)
    {word : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison word canonical.word)
    (outputs : VectorData CoherentNamed 4) (period : CoherentNamed × GeometricApproximation)
    (denominator : Division.Prepared comparison.first)
    (first : TurnObservation canonical
      (Lifted.positiveTurn canonical.positive (input.scans (exterior position)).traversal.initial.direction)
      comparison outputs period denominator)
    (product : TurnObservation canonical
      (Lifted.compose
        (Lifted.positiveTurn canonical.positive (input.scans (exterior position)).traversal.initial.direction)
        (input.scans (exterior position)).traversal.turn) comparison outputs period denominator)
    (firstCompared : NamedEquivalent first.endpoint.1.name (PeriodMatrix.geometricNamed first.endpoint.2).name)
    (productCompared : NamedEquivalent product.endpoint.1.name (PeriodMatrix.geometricNamed product.endpoint.2).name) :
    Endpoint.Reading (input.observations (exterior position)).output first.endpoint.1 product.endpoint.1 period.1
      (input.scans (exterior position)).traversal.crossings := by
  cases canonicalOriginal
  have samePeriod : period = input.periodView := Prod.ext
    ((first.period_output_eq.trans comparison.target_eq).trans input.wordInputs.periodOutput.symm)
    (first.period_geometric_eq.trans input.wordInputs.periodGeometric.symm)
  cases samePeriod
  let initial := first.endpointObservation
  let terminal := product.endpointObservation
  have initialFold := (TurnObservation.endpointObservation_readback first).2.2.2
  have terminalFold := (TurnObservation.endpointObservation_readback product).2.2.2
  have initialGeometry : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name :=
    Eq.mpr (congrArg (fun retained : CoherentNamed × GeometricApproximation =>
      NamedEquivalent retained.1.name (PeriodMatrix.geometricNamed retained.2).name) initialFold) firstCompared
  have terminalGeometry : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name :=
    Eq.mpr (congrArg (fun retained : CoherentNamed × GeometricApproximation =>
      NamedEquivalent retained.1.name (PeriodMatrix.geometricNamed retained.2).name) terminalFold) productCompared
  have endpoint : (Lifted.compose
      (Lifted.positiveTurn input.canonical.positive
        (input.scans (exterior position)).traversal.initial.direction)
      (input.scans (exterior position)).traversal.turn).direction =
        (input.scans (exterior position)).traversal.terminal.direction := by
    have actual := congrArg Lifted.direction (input.scans (exterior position)).traversal.initial_compose_turn
    change (Lifted.compose (Lifted.positiveTurn input.canonical.positive
      (input.scans (exterior position)).traversal.initial.direction)
      (input.scans (exterior position)).traversal.turn).direction =
        Direction.multiply (input.scans (exterior position)).traversal.positive
          (input.scans (exterior position)).traversal.terminal.direction Direction.one at actual
    exact actual.trans (Direction.multiply_one (input.scans (exterior position)).traversal.positive _)
  have before := Endpoint.Observation.equivalent_ofComparisons input.canonical input.periodProgram
    input.wordInputs.periodOriginal input.periodView input.wordInputs.periodGeometric _ _ rfl
    (input.wordInputs.initials (exterior position)) initial (input.wordInputs.initialCompared (exterior position))
    initialGeometry
  have after := Endpoint.Observation.equivalent_ofComparisons input.canonical input.periodProgram
    input.wordInputs.periodOriginal input.periodView input.wordInputs.periodGeometric _ _ endpoint.symm
    (input.wordInputs.terminals (exterior position)) terminal (input.wordInputs.terminalCompared (exterior position))
    terminalGeometry
  have initialCompared : NamedEquivalent (input.wordInputs.initials (exterior position)).fold.1.name
      first.endpoint.1.name :=
    Eq.mp (congrArg (fun retained : CoherentNamed × GeometricApproximation =>
      NamedEquivalent (input.wordInputs.initials (exterior position)).fold.1.name retained.1.name) initialFold) before
  have terminalCompared : NamedEquivalent (input.wordInputs.terminals (exterior position)).fold.1.name
      product.endpoint.1.name :=
    Eq.mp (congrArg (fun retained : CoherentNamed × GeometricApproximation =>
      NamedEquivalent (input.wordInputs.terminals (exterior position)).fold.1.name retained.1.name) terminalFold) after
  exact Endpoint.Reading.reanchor (input.observations (exterior position)).output
    (input.wordInputs.initials (exterior position)).fold.1 (input.wordInputs.terminals (exterior position)).fold.1
    first.endpoint.1 product.endpoint.1 input.periodView.1 (input.scans (exterior position)).traversal.crossings
    (rows.val.get (exterior position)) initialCompared terminalCompared

end WordPhysicalInputs

end Purelib.Geometry.Surfaces.Triangulation.Face.CoframeSources

end
