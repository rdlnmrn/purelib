module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Winding
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.QuarterRadius

/-!
# Admitted physical source samples on original affine words

The actual original edge and bounded-cell indices enumerate every ordered
source occurrence. Supplied geometry, preparation and admitted program banks
pay their true cell discrepancies against one retained period preparation.
The independent scanner supplies the signed period count; it supplies no
source admission or operational observation comparison.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Projective.Homography
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Algebra.FiniteSum.Rational
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Topology.Chain

variable {Vertex : Type} {count : Nat} {point : Vertex → Canonical} {starts finishes : Fin count → Vertex}

/-- An original bounded cell retains both its nominal original edge and its exact original partition bound. -/
abbrev CellOccurrence (partitions : DependentVector fun entry : Fin count =>
    AxisPartition 0 1 (cuts (point (starts entry)) (point (finishes entry)))) :=
  (entry : Fin count) × Fin (partitions.get entry).count

/-- Enumerate every actual original cell in the same supplied ordered physical word.

Each original edge occurrence contributes its complete original bounded-cell
enumeration. Repeated edges remain repeated source occurrences, with the same
original edge and partition parents and no new graph or path owner.
-/
def wordCells (partitions : DependentVector fun entry : Fin count =>
    AxisPartition 0 1 (cuts (point (starts entry)) (point (finishes entry))))
    (word : List (Fin count)) : List (CellOccurrence partitions) :=
  word.flatMap fun entry => List.ofFn fun cell : Fin (partitions.get entry).count => ⟨entry, cell⟩

/-- The opaque occurrence producer reads its literal original bounded enumeration. -/
private theorem wordCells_readback (partitions : DependentVector fun entry : Fin count =>
    AxisPartition 0 1 (cuts (point (starts entry)) (point (finishes entry))))
    (word : List (Fin count)) : wordCells partitions word =
      word.flatMap (fun entry => List.ofFn fun cell : Fin (partitions.get entry).count => ⟨entry, cell⟩) := rfl

/-- Read the original complete bounded occurrence enumeration, retaining its same edge and cell indices. -/
theorem wordCells_eq (partitions : DependentVector fun entry : Fin count =>
    AxisPartition 0 1 (cuts (point (starts entry)) (point (finishes entry))))
    (word : List (Fin count)) : wordCells partitions word =
      word.flatMap (fun entry => List.ofFn fun cell : Fin (partitions.get entry).count => ⟨entry, cell⟩) :=
  wordCells_readback partitions word

/-- The same retained bounded-cell word has precisely its stored canonical row sum. -/
private theorem cells_sum {cells : Cells} (bank : Bank cells)
    (partitions : DependentVector fun entry : Fin count =>
      AxisPartition 0 1 (cuts (point (starts entry)) (point (finishes entry))))
    (word : List (Fin count)) (occurrences : List (CellOccurrence partitions))
    (occurrences_original : occurrences = wordCells partitions word) (rows : VectorData Canonical count)
    (rows_original : ∀ entry, rows entry = Norm.Sum.Basic.gaussianSum
      ((partitions.get entry).intervals.map (cellValue bank (point (starts entry)) (point (finishes entry))))) :
    Norm.Sum.Basic.gaussianSum (occurrences.map (fun occurrence =>
      cellValue bank (point (starts occurrence.1)) (point (finishes occurrence.1))
        (cellAt (partitions.get occurrence.1) occurrence.2))) = Norm.Sum.Basic.gaussianSum (word.map rows) := by
  rewrite [occurrences_original, wordCells_eq, Norm.Sum.Basic.gaussianSum_map_flatMap]
  apply congrArg Norm.Sum.Basic.gaussianSum
  apply Map.map_congr_left
  intro entry _
  rewrite [map_ofFn]
  have original := rows_original entry
  rewrite [← cellAt_word (partitions.get entry), Map.map_map, map_ofFn] at original
  exact original.symm

section PhysicalWord

variable {parameter : Rational} (canonical : Source parameter)
  (period : CertifiedProgram.Program periodOperations) (period_original : period = canonical.periodProgram)
  {request : CertifiedProgram.Request} (prepared : period.Prepared request)
  (cells : Cells) (cells_original : ∀ entry, cells entry = canonical.preparedCell period period_original prepared entry)
  (bank : Bank cells) (bank_original : ∀ entry, bank.get entry =
    Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive.ofPolynomial
      (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)

include canonical period_original cells_original bank_original

/-- Genuine original cell admissions pay a finite physical word's endpoint residual and same-scanner period count.

Both original edge and cell indices retain every matrix, denominator floor,
physical/projected preparation and actual program. The supplied geometric
fold retains the same flattened source word. The bound counts actual repeated
cell occurrences and their heterogeneous payments at the supplied period
preparation's stage. It is separate from any operational observation payment.
-/
theorem word_sample_le (point : Vertex → Canonical) (starts finishes : Fin count → Vertex)
    (curves : VectorData RationalCurve count)
    (curves_original : ∀ entry, curves entry = segment (point (starts entry)) (point (finishes entry)))
    (whole : DependentVector fun entry : Fin count => Prepared (curves entry) 0 1)
    (comparisons : DependentVector fun entry : Fin count => Path.Winding.Comparison (whole.get entry).edge parameter)
    (partitions : DependentVector fun entry : Fin count =>
      AxisPartition 0 1 (cuts (point (starts entry)) (point (finishes entry))))
    (matrices restricted : DependentVector fun entry : Fin count => VectorData (Matrix2 Rational)
      (partitions.get entry).count)
    (minimum : DependentVector fun entry : Fin count => VectorData Rational (partitions.get entry).count)
    (matrices_original : ∀ entry cell, (matrices.get entry) cell = parameterMatrix
      (quadrant (point (starts entry)) (point (finishes entry)) (cellAt (partitions.get entry) cell))
      (point (starts entry)) (point (finishes entry)))
    (restricted_original : ∀ entry cell, (restricted.get entry) cell = Parameter.restrict ((matrices.get entry) cell)
      (cellAt (partitions.get entry) cell).lower (cellAt (partitions.get entry) cell).upper)
    (minimum_original : ∀ entry cell, (minimum.get entry) cell = Radial.floor
      (quadrant (point (starts entry)) (point (finishes entry)) (cellAt (partitions.get entry) cell))
      (point (starts entry)) (point (finishes entry)) (cellAt (partitions.get entry) cell))
    (physical : DependentVector fun entry : Fin count => DependentVector fun cell : Fin (partitions.get entry).count =>
      Prepared (curves entry) (cellAt (partitions.get entry) cell).lower (cellAt (partitions.get entry) cell).upper)
    (projected : DependentVector fun entry : Fin count => DependentVector fun cell : Fin (partitions.get entry).count =>
      Prepared (project (curves entry) ((matrices.get entry) cell))
        (cellAt (partitions.get entry) cell).lower (cellAt (partitions.get entry) cell).upper)
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count)
    (admitted : ∀ entry cell, ((programs.get entry) cell).Admits
      (((physical.get entry).get cell).turningCoefficient parameter))
    (rows : VectorData Canonical count)
    (rows_original : ∀ entry, rows entry = Norm.Sum.Basic.gaussianSum
      ((partitions.get entry).intervals.map (cellValue bank (point (starts entry)) (point (finishes entry)))))
    {word : List (Fin count)} {first last : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word first last)
    (occurrences : List (CellOccurrence partitions)) (occurrences_original : occurrences = wordCells partitions word)
    (geometric : GeometricApproximation)
    (geometric_original : geometric = RefinementProgram.geometricSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2))) :
    Norm.Basic.normSq
      (pointValue bank prepared ⟨(point last).re, (point last).im⟩ -
        pointValue bank prepared ⟨(point first).re, (point first).im⟩ +
        (wordCrossings comparisons word : Canonical) * prepared.cache.sample - geometric.sample prepared.index) ≤
      (occurrences.length : Rational) * Squares.coordinateSum
        (occurrences.map (fun occurrence => quarterRadius
          (4 * (((restricted.get occurrence.1) occurrence.2).determinant ^ 2 /
              (minimum.get occurrence.1) occurrence.2 ^ 4 *
            (canonical.programs (quadrant (point (starts occurrence.1)) (point (finishes occurrence.1))
              (cellAt (partitions.get occurrence.1) occurrence.2))).errorScale +
              ((programs.get occurrence.1) occurrence.2).errorScale)) prepared.index)) := by
  let reading := fun occurrence : CellOccurrence partitions =>
    cellValue bank (point (starts occurrence.1)) (point (finishes occurrence.1))
      (cellAt (partitions.get occurrence.1) occurrence.2)
  let samples := fun occurrence : CellOccurrence partitions =>
    (((programs.get occurrence.1) occurrence.2).model prepared.index).integralSample
  let budgets := fun occurrence : CellOccurrence partitions => quarterRadius
    (4 * (((restricted.get occurrence.1) occurrence.2).determinant ^ 2 /
        (minimum.get occurrence.1) occurrence.2 ^ 4 *
      (canonical.programs (quadrant (point (starts occurrence.1)) (point (finishes occurrence.1))
        (cellAt (partitions.get occurrence.1) occurrence.2))).errorScale +
        ((programs.get occurrence.1) occurrence.2).errorScale)) prepared.index
  have paid (occurrence : CellOccurrence partitions) (_ : occurrence ∈ occurrences) :
      Norm.Basic.normSq (reading occurrence - samples occurrence) ≤ budgets occurrence := by
    have estimate := sample_le canonical period period_original prepared cells cells_original bank bank_original
      (point (starts occurrence.1)) (point (finishes occurrence.1)) (partitions.get occurrence.1)
      (cellAt_mem (partitions.get occurrence.1) occurrence.2) (curves occurrence.1) (curves_original occurrence.1)
      ((matrices.get occurrence.1) occurrence.2) ((restricted.get occurrence.1) occurrence.2)
      ((minimum.get occurrence.1) occurrence.2) (matrices_original occurrence.1 occurrence.2)
      (restricted_original occurrence.1 occurrence.2) (minimum_original occurrence.1 occurrence.2)
      (whole.get occurrence.1) ((physical.get occurrence.1).get occurrence.2)
      ((projected.get occurrence.1).get occurrence.2) (comparisons.get occurrence.1)
      ((programs.get occurrence.1) occurrence.2) (admitted occurrence.1 occurrence.2)
    dsimp only at estimate
    rewrite [matrices_original occurrence.1 occurrence.2] at estimate
    dsimp only [reading, samples, budgets]
    rewrite [cellValue_eq]
    exact estimate
  have bound := Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le_sum occurrences reading samples budgets paid
  have primitiveSum := (cells_sum bank partitions word occurrences occurrences_original rows rows_original).trans
    (word_increment canonical period period_original prepared cells cells_original bank bank_original
      point starts finishes curves curves_original whole comparisons partitions rows rows_original path)
  have sourceSamples := RefinementProgram.geometricSum_sample_eq_gaussianSum
    (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)) prepared.index
  rewrite [Map.map_map] at sourceSamples
  have actualSource := (congrArg (fun original : GeometricApproximation => original.sample prepared.index)
    geometric_original).trans sourceSamples
  change geometric.sample prepared.index = Norm.Sum.Basic.gaussianSum (occurrences.map samples) at actualSource
  change Norm.Basic.normSq (Norm.Sum.Basic.gaussianSum (occurrences.map reading) -
    Norm.Sum.Basic.gaussianSum (occurrences.map samples)) ≤ _ at bound
  rewrite [primitiveSum, ← actualSource] at bound
  exact bound

end PhysicalWord

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive
