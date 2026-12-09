module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Sample
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Turning
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Prefix
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Algebra.Ring.IntCast
import Purelib.Integration.CertifiedProgram
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Period
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Plane.Point.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Tactic.Ring

/-!
# Operational closed-word source comparisons

The actual original stage cache gives a genuine sufficient preparation at
every finite stage. Original cell admissions therefore pay a uniform
all-stage estimate. Closed nominal endpoint paths cancel their same point
potential and compare actual source outputs with the independently scanned
signed multiplicity of the same retained canonical period source.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Projective.Homography
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
  (geometricExact_equivalent_exact coherentAdd_equivalent_geometricAdd
    coherentSub_equivalent_geometricSub)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Algebra.FiniteSum.Rational
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Topology.Chain
open Purelib.Riemann.Periods

variable {Vertex : Type} {count : Nat} {parameter : Rational}

/-- The genuine cellwise error scale of the same original ordered physical source occurrences.

Every occurrence retains its actual edge, bounded partition cell,
restricted parameter matrix, denominator floor and source program. Repeated
occurrences contribute repeatedly to the finite squared-sum payment.
-/
def wordScale (canonical : Source parameter) (point : Vertex → Canonical)
    (starts finishes : Fin count → Vertex)
    (partitions : DependentVector fun entry : Fin count =>
      AxisPartition 0 1 (cuts (point (starts entry)) (point (finishes entry))))
    (restricted : DependentVector fun entry : Fin count => VectorData (Matrix2 Rational)
      (partitions.get entry).count)
    (minimum : DependentVector fun entry : Fin count => VectorData Rational (partitions.get entry).count)
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count)
    (occurrences : List (CellOccurrence partitions)) : Rational :=
  (occurrences.length : Rational) * Squares.coordinateSum (occurrences.map (fun occurrence =>
    4 * (((restricted.get occurrence.1) occurrence.2).determinant ^ 2 /
      (minimum.get occurrence.1) occurrence.2 ^ 4 *
      (canonical.programs (quadrant (point (starts occurrence.1)) (point (finishes occurrence.1))
        (cellAt (partitions.get occurrence.1) occurrence.2))).errorScale +
      ((programs.get occurrence.1) occurrence.2).errorScale)))

/-- The same closed nominal path pays its true independently scanned period multiple at every finite stage.

A sufficient request adopts each supplied original stage cache. The actual
four source cells and their polynomial primitives are used only in the
proof of the all-stage estimate; no desired output or period equality is
assumed, including for empty or repeated closed words.
-/
theorem closed_word_samples_le (canonical : Source parameter)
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
    {word : List (Fin count)} {base : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word base base)
    (occurrences : List (CellOccurrence partitions)) (occurrences_original : occurrences = wordCells partitions word)
    (geometric : GeometricApproximation)
    (geometric_original : geometric = RefinementProgram.geometricSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2))) (stage : Nat) :
    Norm.Basic.normSq ((wordCrossings comparisons word : Canonical) * (period.stage stage).sample -
      geometric.sample stage) ≤
      quarterRadius
        (wordScale canonical point starts finishes partitions restricted minimum programs occurrences) stage := by
  let cache := period.stage stage
  let radius := quarterRadius period.errorScale stage
  have fine : radius < radius + 1 := by
    have actual := Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) radius
    exact (show radius = radius + 0 by ring1).trans_lt actual
  have positive : 0 < radius + 1 :=
    (quarterRadius_nonneg period.errorScale_nonneg stage).trans_lt fine
  let prepared := CertifiedProgram.Program.Prepared.ofCache period stage cache rfl (radius + 1) positive fine
  let primitive := ofPrepared canonical period period_original prepared
  let rows := rowValues point starts finishes partitions primitive.2
  have paid := word_sample_le canonical period period_original prepared primitive.1
    (ofPrepared_cells canonical period period_original prepared) primitive.2
    (ofPrepared_bank canonical period period_original prepared)
    point starts finishes curves curves_original whole comparisons partitions matrices restricted minimum
    matrices_original restricted_original minimum_original physical projected programs admitted rows
    (rowValues_get point starts finishes partitions primitive.2) path occurrences occurrences_original
    geometric geometric_original
  have cancel : pointValue primitive.2 prepared ⟨(point base).re, (point base).im⟩ -
      pointValue primitive.2 prepared ⟨(point base).re, (point base).im⟩ +
      (wordCrossings comparisons word : Canonical) * prepared.cache.sample =
        (wordCrossings comparisons word : Canonical) * prepared.cache.sample := by ring1
  rewrite [cancel] at paid
  change Norm.Basic.normSq ((wordCrossings comparisons word : Canonical) * (period.stage stage).sample -
    geometric.sample stage) ≤ _ at paid
  exact paid.trans_eq (by
    rewrite [sum_decay]
    change (occurrences.length : Rational) *
      quarterRadius (Squares.coordinateSum (occurrences.map (fun occurrence =>
        4 * (((restricted.get occurrence.1) occurrence.2).determinant ^ 2 /
          (minimum.get occurrence.1) occurrence.2 ^ 4 *
          (canonical.programs (quadrant (point (starts occurrence.1)) (point (finishes occurrence.1))
            (cellAt (partitions.get occurrence.1) occurrence.2))).errorScale +
          ((programs.get occurrence.1) occurrence.2).errorScale)))) stage =
      quarterRadius (wordScale canonical point starts finishes partitions restricted minimum programs occurrences) stage
    dsimp only [wordScale]
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    generalize (1 / 4 : Rational) ^ stage = decay
    ring1)

/-- Compare a closed source word through both retained whole-output observation controllers.

The original finite primitive estimate derives the signed period multiple
from the same independently scanned ordered word. Source and canonical
whole outputs, their geometric folds and both completed observation
controllers stay supplied; only the missing cross-source comparison is
constructed. Empty words, repeated entries and complete circuits retain
their original incidence and computed signed count.
-/
def closed_word_output_equivalent_ofComparisons (canonical : Source parameter)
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
    {word : List (Fin count)} {base : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word base base)
    (occurrences : List (CellOccurrence (point := point) (starts := starts) (finishes := finishes) partitions))
    (occurrences_original : occurrences =
      wordCells (point := point) (starts := starts) (finishes := finishes) partitions word)
    (sourceOutput periodOutput : CoherentNamed) (sourceGeometric periodGeometric : GeometricApproximation)
    (_sourceOutput_original : sourceOutput = RefinementProgram.outputSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (sourceGeometric_original : sourceGeometric = RefinementProgram.geometricSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (_periodOutput_original : periodOutput = RefinementProgram.outputSum canonical.word)
    (periodGeometric_original : periodGeometric = RefinementProgram.geometricSum canonical.word)
    (sourceCompared : NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name)
    (periodCompared : NamedEquivalent periodOutput.name (PeriodMatrix.geometricNamed periodGeometric).name) :
    NamedEquivalent sourceOutput.name
      (CoherentNamed.mul
        (CoherentNamed.Coherence.exact (wordCrossings comparisons word : Canonical)) periodOutput).name := by
  let factor : Canonical := (wordCrossings comparisons word : Canonical)
  let exact := GeometricApproximation.exact factor
  let product := exact.mul periodGeometric
  let scale := wordScale canonical point starts finishes partitions restricted minimum programs occurrences
  have paid (stage : Nat) : Norm.Basic.normSq
      (product.sample stage - sourceGeometric.sample stage) ≤ quarterRadius scale stage := by
    have bound := closed_word_samples_le canonical period period_original
      point starts finishes curves curves_original whole comparisons partitions matrices restricted minimum
      matrices_original restricted_original minimum_original physical projected programs admitted path
      occurrences occurrences_original sourceGeometric sourceGeometric_original stage
    have same : (period.stage stage).sample =
        (RefinementProgram.geometricSum canonical.word).sample stage :=
      (congrArg (fun original : CertifiedProgram.Program periodOperations => (original.stage stage).sample)
        period_original).trans (canonical.periodProgram_sample stage)
    change Norm.Basic.normSq (factor * periodGeometric.sample stage - sourceGeometric.sample stage) ≤ _
    rewrite [periodGeometric_original, ← same]
    exact bound
  have nonnegative : 0 ≤ scale := by
    have initial := (Norm.Basic.normSq_nonneg (product.sample 0 - sourceGeometric.sample 0)).trans (paid 0)
    rewrite [quarterRadius_eq_mul_pow] at initial
    exact initial.trans_eq (by ring1)
  let multiplication := PeriodMatrix.ScaledInverseCertificate.coherentMul_equivalent_geometricMul
    (CoherentNamed.Coherence.exact factor) periodOutput exact periodGeometric
    (geometricExact_equivalent_exact factor).symm
    periodCompared
  let comparison := Program.Comparison.geometricNamed_equivalent_of_samples_close
    product sourceGeometric scale nonnegative paid
  exact sourceCompared.trans (comparison.symm.trans multiplication.symm)

/-- Actual closed physical source outputs realize their independent scanner multiple of the same original period source.

Both actual output folds and both actual geometric folds are supplied with
literal original provenance. Genuine whole-cell admissions derive finite
all-stage discrepancy payments. The operational comparison preserves these
input names and derives its own finite requests; no output, winding or
period reading equality is assumed.
-/
def closed_word_output_equivalent (canonical : Source parameter)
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
    {word : List (Fin count)} {base : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word base base)
    (occurrences : List (CellOccurrence partitions)) (occurrences_original : occurrences = wordCells partitions word)
    (sourceOutput periodOutput : CoherentNamed) (sourceGeometric periodGeometric : GeometricApproximation)
    (sourceOutput_original : sourceOutput = RefinementProgram.outputSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (sourceGeometric_original : sourceGeometric = RefinementProgram.geometricSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (periodOutput_original : periodOutput = RefinementProgram.outputSum canonical.word)
    (periodGeometric_original : periodGeometric = RefinementProgram.geometricSum canonical.word) :
    NamedEquivalent sourceOutput.name
      (CoherentNamed.mul
        (CoherentNamed.Coherence.exact (wordCrossings comparisons word : Canonical)) periodOutput).name :=
  closed_word_output_equivalent_ofComparisons canonical period period_original point starts finishes
    curves curves_original whole comparisons
    partitions matrices restricted minimum matrices_original restricted_original minimum_original
    physical projected programs admitted path occurrences occurrences_original sourceOutput periodOutput
    sourceGeometric periodGeometric sourceOutput_original sourceGeometric_original periodOutput_original
    periodGeometric_original
    (RefinementProgram.outputSum_equivalent_geometricSum_ofOutputs _ sourceOutput sourceGeometric
      sourceOutput_original sourceGeometric_original)
    (RefinementProgram.outputSum_equivalent_geometricSum_ofOutputs _ periodOutput periodGeometric
      periodOutput_original periodGeometric_original)

/-- Adopting the exact original observation controllers preserves the complete closed-word factory value.

The two equations identify only the original output-to-own-geometry
controllers. The signed period count remains derived from the independent
scanners and actual closed word; no source-period relation is supplied.
-/
theorem closed_word_output_equivalent_ofComparisons_original (canonical : Source parameter)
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
    {word : List (Fin count)} {base : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word base base)
    (occurrences : List (CellOccurrence partitions)) (occurrences_original : occurrences = wordCells partitions word)
    (sourceOutput periodOutput : CoherentNamed) (sourceGeometric periodGeometric : GeometricApproximation)
    (sourceOutput_original : sourceOutput = RefinementProgram.outputSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (sourceGeometric_original : sourceGeometric = RefinementProgram.geometricSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (periodOutput_original : periodOutput = RefinementProgram.outputSum canonical.word)
    (periodGeometric_original : periodGeometric = RefinementProgram.geometricSum canonical.word)
    (sourceCompared : NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name)
    (periodCompared : NamedEquivalent periodOutput.name (PeriodMatrix.geometricNamed periodGeometric).name)
    (sourceComparedOriginal : sourceCompared = RefinementProgram.outputSum_equivalent_geometricSum_ofOutputs
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2))
      sourceOutput sourceGeometric sourceOutput_original sourceGeometric_original)
    (periodComparedOriginal : periodCompared = RefinementProgram.outputSum_equivalent_geometricSum_ofOutputs
      canonical.word periodOutput periodGeometric periodOutput_original periodGeometric_original) :
    closed_word_output_equivalent_ofComparisons canonical period period_original point starts finishes
    curves curves_original whole comparisons
    partitions matrices restricted minimum matrices_original restricted_original minimum_original
    physical projected programs admitted path occurrences occurrences_original sourceOutput periodOutput
    sourceGeometric periodGeometric sourceOutput_original sourceGeometric_original periodOutput_original
    periodGeometric_original
      sourceCompared periodCompared =
    closed_word_output_equivalent canonical period period_original point starts finishes
      curves curves_original whole comparisons
    partitions matrices restricted minimum matrices_original restricted_original minimum_original
    physical projected programs admitted path occurrences occurrences_original sourceOutput periodOutput
    sourceGeometric periodGeometric sourceOutput_original sourceGeometric_original periodOutput_original
    periodGeometric_original := by
  cases sourceComparedOriginal
  cases periodComparedOriginal
  rfl

/-- The shared closed-word branch preserves the complete previous factory value.

The right side is the original whole construction expression with its same
supplied programmes, geometric folds, observations and finite payment.
Only the two original output-to-geometry controllers are delegated to the
shared branch; no source observation is replaced or recomputed.
-/
theorem closed_word_output_equivalent_original (canonical : Source parameter)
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
    {word : List (Fin count)} {base : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word base base)
    (occurrences : List (CellOccurrence partitions)) (occurrences_original : occurrences = wordCells partitions word)
    (sourceOutput periodOutput : CoherentNamed) (sourceGeometric periodGeometric : GeometricApproximation)
    (sourceOutput_original : sourceOutput = RefinementProgram.outputSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (sourceGeometric_original : sourceGeometric = RefinementProgram.geometricSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (periodOutput_original : periodOutput = RefinementProgram.outputSum canonical.word)
    (periodGeometric_original : periodGeometric = RefinementProgram.geometricSum canonical.word) :
    closed_word_output_equivalent canonical period period_original point starts finishes
      curves curves_original whole comparisons
    partitions matrices restricted minimum matrices_original restricted_original minimum_original
    physical projected programs admitted path occurrences occurrences_original sourceOutput periodOutput
    sourceGeometric periodGeometric sourceOutput_original sourceGeometric_original periodOutput_original
    periodGeometric_original =
      (show NamedEquivalent sourceOutput.name
      (CoherentNamed.mul
        (CoherentNamed.Coherence.exact (wordCrossings comparisons word : Canonical)) periodOutput).name from by
        let factor : Canonical := (wordCrossings comparisons word : Canonical)
        let exact := GeometricApproximation.exact factor
        let product := exact.mul periodGeometric
        let scale := wordScale canonical point starts finishes partitions restricted minimum programs occurrences
        have paid (stage : Nat) : Norm.Basic.normSq
            (product.sample stage - sourceGeometric.sample stage) ≤ quarterRadius scale stage := by
          have bound := closed_word_samples_le canonical period period_original
            point starts finishes curves curves_original whole comparisons partitions matrices restricted minimum
            matrices_original restricted_original minimum_original physical projected programs admitted path
            occurrences occurrences_original sourceGeometric sourceGeometric_original stage
          have same : (period.stage stage).sample =
              (RefinementProgram.geometricSum canonical.word).sample stage :=
            (congrArg (fun original : CertifiedProgram.Program periodOperations => (original.stage stage).sample)
              period_original).trans (canonical.periodProgram_sample stage)
          change Norm.Basic.normSq (factor * periodGeometric.sample stage - sourceGeometric.sample stage) ≤ _
          rewrite [periodGeometric_original, ← same]
          exact bound
        have nonnegative : 0 ≤ scale := by
          have initial := (Norm.Basic.normSq_nonneg (product.sample 0 - sourceGeometric.sample 0)).trans (paid 0)
          rewrite [quarterRadius_eq_mul_pow] at initial
          exact initial.trans_eq (by ring1)
        let source := RefinementProgram.outputSum_equivalent_geometricSum_ofOutputs _
          sourceOutput sourceGeometric sourceOutput_original sourceGeometric_original
        let canonicalSource := RefinementProgram.outputSum_equivalent_geometricSum_ofOutputs _
          periodOutput periodGeometric periodOutput_original periodGeometric_original
        let multiplication := PeriodMatrix.ScaledInverseCertificate.coherentMul_equivalent_geometricMul
          (CoherentNamed.Coherence.exact factor) periodOutput exact periodGeometric
          (geometricExact_equivalent_exact factor).symm
          canonicalSource
        let comparison := Program.Comparison.geometricNamed_equivalent_of_samples_close
          product sourceGeometric scale nonnegative paid
        exact source.trans (comparison.symm.trans multiplication.symm)
        ) := by
  rfl

/-- Read a retained closed source comparison at its own geometry-derived initial correction.

The same completed source-period controller is supplied with its exact
original factory equation. Genuine closed-word geometry identifies the
actual initial correction with the independently scanned count; only its
result index is transported. Every source, period, head, whole fold and
completed observation controller remains unchanged and no factory runs.
-/
def closed_word_output_equivalent_ofCorrection (canonical : Source parameter)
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
    {word : List (Fin count)} {base : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word base base)
    (occurrences : List (CellOccurrence (point := point) (starts := starts) (finishes := finishes) partitions))
    (occurrences_original : occurrences =
      wordCells (point := point) (starts := starts) (finishes := finishes) partitions word)
    (sourceOutput periodOutput : CoherentNamed) (sourceGeometric periodGeometric : GeometricApproximation)
    (_sourceOutput_original : sourceOutput = RefinementProgram.outputSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (sourceGeometric_original : sourceGeometric = RefinementProgram.geometricSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (_periodOutput_original : periodOutput = RefinementProgram.outputSum canonical.word)
    (periodGeometric_original : periodGeometric = RefinementProgram.geometricSum canonical.word)
    (sourceCompared : NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name)
    (periodCompared : NamedEquivalent periodOutput.name (PeriodMatrix.geometricNamed periodGeometric).name)
    (positive : 0 < parameter) (turns : VectorData (Lifted parameter) count)
    (turns_original : ∀ entry, turns entry = (comparisons.get entry).traversal.turn)
    (displacement : Lifted parameter) (displacementOriginal : displacement = Lifted.sum positive turns word)
    (initial terminal : Lifted parameter)
    (initialOriginal : initial.direction.value =
      Direction.normalizedPair (⟨(point base).re, (point base).im⟩ : Pair Rational parameter))
    (terminalOriginal : terminal = Lifted.compose initial displacement)
    (correction : Lifted.Correction initial terminal)
    (correctionOriginal : correction =
      closed_word_correction point starts finishes curves curves_original whole comparisons positive turns
      turns_original path displacement displacementOriginal initial terminal initialOriginal terminalOriginal)
    (controller : NamedEquivalent sourceOutput.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (wordCrossings comparisons word : Canonical))
        periodOutput).name)
    (controllerOriginal : controller =
      closed_word_output_equivalent_ofComparisons canonical period period_original point starts finishes
        curves curves_original whole comparisons
      partitions matrices restricted minimum matrices_original restricted_original minimum_original
      physical projected programs admitted path occurrences occurrences_original sourceOutput periodOutput
      sourceGeometric periodGeometric _sourceOutput_original sourceGeometric_original _periodOutput_original
      periodGeometric_original sourceCompared periodCompared) :
    NamedEquivalent sourceOutput.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (correction.value : Canonical)) periodOutput).name := by
  let retained := Eq.ndrec (motive := fun _ => NamedEquivalent sourceOutput.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (wordCrossings comparisons word : Canonical))
      periodOutput).name) controller controllerOriginal
  have coefficient := (congrArg (fun actual : Lifted.Correction initial terminal => actual.value)
    correctionOriginal).trans (closed_word_correction_value point starts finishes curves curves_original whole
      comparisons positive turns
      turns_original path displacement displacementOriginal initial terminal initialOriginal terminalOriginal)
  exact Eq.ndrec (motive := fun integer : Int => NamedEquivalent sourceOutput.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (integer : Canonical)) periodOutput).name)
    retained coefficient.symm

/-- Correction-index transport retains the complete same supplied closed-source controller value.

The scalar equation identifies a retained presentation of that transport;
the constructor itself derives the correction through genuine original
geometry. It is not an input assumption of a desired count or source
reading, and both original observation controllers remain operands.
-/
theorem closed_word_output_equivalent_ofCorrection_original (canonical : Source parameter)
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
    {word : List (Fin count)} {base : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word base base)
    (occurrences : List (CellOccurrence (point := point) (starts := starts) (finishes := finishes) partitions))
    (occurrences_original : occurrences =
      wordCells (point := point) (starts := starts) (finishes := finishes) partitions word)
    (sourceOutput periodOutput : CoherentNamed) (sourceGeometric periodGeometric : GeometricApproximation)
    (_sourceOutput_original : sourceOutput = RefinementProgram.outputSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (sourceGeometric_original : sourceGeometric = RefinementProgram.geometricSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (_periodOutput_original : periodOutput = RefinementProgram.outputSum canonical.word)
    (periodGeometric_original : periodGeometric = RefinementProgram.geometricSum canonical.word)
    (sourceCompared : NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name)
    (periodCompared : NamedEquivalent periodOutput.name (PeriodMatrix.geometricNamed periodGeometric).name)
    (positive : 0 < parameter) (turns : VectorData (Lifted parameter) count)
    (turns_original : ∀ entry, turns entry = (comparisons.get entry).traversal.turn)
    (displacement : Lifted parameter) (displacementOriginal : displacement = Lifted.sum positive turns word)
    (initial terminal : Lifted parameter)
    (initialOriginal : initial.direction.value =
      Direction.normalizedPair (⟨(point base).re, (point base).im⟩ : Pair Rational parameter))
    (terminalOriginal : terminal = Lifted.compose initial displacement)
    (correction : Lifted.Correction initial terminal)
    (correctionOriginal : correction =
      closed_word_correction point starts finishes curves curves_original whole comparisons positive turns
      turns_original path displacement displacementOriginal initial terminal initialOriginal terminalOriginal)
    (controller : NamedEquivalent sourceOutput.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (wordCrossings comparisons word : Canonical))
        periodOutput).name)
    (controllerOriginal : controller =
      closed_word_output_equivalent_ofComparisons canonical period period_original point starts finishes
        curves curves_original whole comparisons
      partitions matrices restricted minimum matrices_original restricted_original minimum_original
      physical projected programs admitted path occurrences occurrences_original sourceOutput periodOutput
      sourceGeometric periodGeometric _sourceOutput_original sourceGeometric_original _periodOutput_original
      periodGeometric_original sourceCompared periodCompared)
    (coefficientOriginal : correction.value = wordCrossings comparisons word) :
    closed_word_output_equivalent_ofCorrection canonical period period_original point starts finishes
      curves curves_original whole comparisons
      partitions matrices restricted minimum matrices_original restricted_original minimum_original
      physical projected programs admitted path occurrences occurrences_original sourceOutput periodOutput
      sourceGeometric periodGeometric _sourceOutput_original sourceGeometric_original _periodOutput_original
      periodGeometric_original sourceCompared periodCompared
      positive turns turns_original displacement displacementOriginal initial terminal initialOriginal terminalOriginal
      correction correctionOriginal controller controllerOriginal =
      Eq.ndrec (motive := fun integer : Int => NamedEquivalent sourceOutput.name
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (integer : Canonical)) periodOutput).name)
        controller coefficientOriginal.symm := by
  cases controllerOriginal
  rfl

/-- Actual endpoint source banks and the original scan derive a general open-word sample comparison.

The two genuine prefix admissions use the same four cached period primitives
as all physical cells. Shared original endpoints telescope those primitives;
the actual independent cover supplies the signed period multiplicity. The
finite payment includes both real endpoint-source errors, with no desired
source equality, arbitrary integer or endpoint phase replacement.
-/
theorem word_samples_le (canonical : Source parameter)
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
    {word : List (Fin count)} {first last : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word first last)
    (occurrences : List (CellOccurrence partitions)) (occurrences_original : occurrences = wordCells partitions word)
    (geometric : GeometricApproximation)
    (geometric_original : geometric = RefinementProgram.geometricSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (firstEntry lastEntry : Quadrant)
    (firstContains : Quadrant.Contains firstEntry ⟨(point first).re, (point first).im⟩)
    (lastContains : Quadrant.Contains lastEntry ⟨(point last).re, (point last).im⟩)
    (firstNonzero : (⟨(point first).re, (point first).im⟩ : Purelib.Geometry.Plane.Point Rational) ≠ ⟨0, 0⟩)
    (lastNonzero : (⟨(point last).re, (point last).im⟩ : Purelib.Geometry.Plane.Point Rational) ≠ ⟨0, 0⟩)
    (firstTime lastTime : Rational)
    (firstTime_original : firstTime =
      (Quadrant.unrotate firstEntry ⟨(point first).re, (point first).im⟩).y /
        ((Quadrant.unrotate firstEntry ⟨(point first).re, (point first).im⟩).x +
          (Quadrant.unrotate firstEntry ⟨(point first).re, (point first).im⟩).y))
    (lastTime_original : lastTime =
      (Quadrant.unrotate lastEntry ⟨(point last).re, (point last).im⟩).y /
        ((Quadrant.unrotate lastEntry ⟨(point last).re, (point last).im⟩).x +
          (Quadrant.unrotate lastEntry ⟨(point last).re, (point last).im⟩).y))
    (firstInterval : Prepared (canonical.curves firstEntry) 0 firstTime)
    (lastInterval : Prepared (canonical.curves lastEntry) 0 lastTime)
    (firstProgram lastProgram : RefinementProgram)
    (firstAdmitted : firstProgram.Admits (firstInterval.turningCoefficient parameter))
    (lastAdmitted : lastProgram.Admits (lastInterval.turningCoefficient parameter))
    (firstRaw lastRaw periodFold firstFold lastFold : CoherentNamed × GeometricApproximation)
    (firstRaw_original : firstRaw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences firstEntry).map (Endpoint.program canonical firstProgram)))
    (lastRaw_original : lastRaw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences lastEntry).map (Endpoint.program canonical lastProgram)))
    (periodGeometric_original : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (firstFold_original : firstFold = Endpoint.ofFolds firstEntry firstTime firstRaw periodFold)
    (lastFold_original : lastFold = Endpoint.ofFolds lastEntry lastTime lastRaw periodFold)
    (stage : Nat) :
    Norm.Basic.normSq (lastFold.2.sample stage - firstFold.2.sample stage +
      (wordCrossings comparisons word : Canonical) * periodFold.2.sample stage - geometric.sample stage) ≤
      quarterRadius (2 * wordScale canonical point starts finishes partitions restricted minimum programs occurrences +
        4 * (4 * ((lastTime - 0) ^ 2 * (canonical.programs lastEntry).errorScale + lastProgram.errorScale) +
          4 * ((firstTime - 0) ^ 2 * (canonical.programs firstEntry).errorScale + firstProgram.errorScale))) stage := by
  let cache := period.stage stage
  let radius := quarterRadius period.errorScale stage
  have fine : radius < radius + 1 := by
    have actual := Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) radius
    exact (show radius = radius + 0 by ring1).trans_lt actual
  have positive : 0 < radius + 1 :=
    (quarterRadius_nonneg period.errorScale_nonneg stage).trans_lt fine
  let prepared := CertifiedProgram.Program.Prepared.ofCache period stage cache rfl (radius + 1) positive fine
  let primitive := ofPrepared canonical period period_original prepared
  let rows := rowValues point starts finishes partitions primitive.2
  have periodSample : periodFold.2.sample prepared.index = prepared.cache.sample := by
    change periodFold.2.sample stage = (period.stage stage).sample
    rewrite [periodGeometric_original]
    exact ((congrArg (fun original : CertifiedProgram.Program periodOperations => (original.stage stage).sample)
      period_original).trans (canonical.periodProgram_sample stage)).symm
  have initialPaid := Endpoint.point_sample_le canonical period period_original prepared primitive.1
    (ofPrepared_cells canonical period period_original prepared) primitive.2
    (ofPrepared_bank canonical period period_original prepared)
    ⟨(point first).re, (point first).im⟩ firstEntry firstContains firstNonzero firstTime firstTime_original
    firstInterval firstProgram firstAdmitted firstRaw periodFold firstFold firstRaw_original periodSample
    firstFold_original
  have terminalPaid := Endpoint.point_sample_le canonical period period_original prepared primitive.1
    (ofPrepared_cells canonical period period_original prepared) primitive.2
    (ofPrepared_bank canonical period period_original prepared)
    ⟨(point last).re, (point last).im⟩ lastEntry lastContains lastNonzero lastTime lastTime_original
    lastInterval lastProgram lastAdmitted lastRaw periodFold lastFold lastRaw_original periodSample lastFold_original
  change Norm.Basic.normSq (pointValue primitive.2 prepared ⟨(point first).re, (point first).im⟩ -
    firstFold.2.sample stage) ≤ quarterRadius
      (4 * ((firstTime - 0) ^ 2 * (canonical.programs firstEntry).errorScale + firstProgram.errorScale)) stage
      at initialPaid
  change Norm.Basic.normSq (pointValue primitive.2 prepared ⟨(point last).re, (point last).im⟩ -
    lastFold.2.sample stage) ≤ quarterRadius
      (4 * ((lastTime - 0) ^ 2 * (canonical.programs lastEntry).errorScale + lastProgram.errorScale)) stage
      at terminalPaid
  have physicalPaid := word_sample_le canonical period period_original prepared primitive.1
    (ofPrepared_cells canonical period period_original prepared) primitive.2
    (ofPrepared_bank canonical period period_original prepared)
    point starts finishes curves curves_original whole comparisons partitions matrices restricted minimum
    matrices_original restricted_original minimum_original physical projected programs admitted rows
    (rowValues_get point starts finishes partitions primitive.2) path occurrences occurrences_original
    geometric geometric_original
  have wordPaid : Norm.Basic.normSq
      (pointValue primitive.2 prepared ⟨(point last).re, (point last).im⟩ -
        pointValue primitive.2 prepared ⟨(point first).re, (point first).im⟩ +
        (wordCrossings comparisons word : Canonical) * prepared.cache.sample - geometric.sample prepared.index) ≤
      quarterRadius (wordScale canonical point starts finishes partitions restricted minimum programs occurrences)
        stage :=
    physicalPaid.trans_eq (by
      rewrite [sum_decay]
      change (occurrences.length : Rational) * quarterRadius
        (Squares.coordinateSum (occurrences.map (fun occurrence =>
          4 * (((restricted.get occurrence.1) occurrence.2).determinant ^ 2 /
            (minimum.get occurrence.1) occurrence.2 ^ 4 *
            (canonical.programs (quadrant (point (starts occurrence.1)) (point (finishes occurrence.1))
              (cellAt (partitions.get occurrence.1) occurrence.2))).errorScale +
            ((programs.get occurrence.1) occurrence.2).errorScale)))) stage = _
      dsimp only [wordScale]
      rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      generalize (1 / 4 : Rational) ^ stage = decay
      ring1)
  let firstError := pointValue primitive.2 prepared ⟨(point first).re, (point first).im⟩ - firstFold.2.sample stage
  let lastError := pointValue primitive.2 prepared ⟨(point last).re, (point last).im⟩ - lastFold.2.sample stage
  let wordError := pointValue primitive.2 prepared ⟨(point last).re, (point last).im⟩ -
    pointValue primitive.2 prepared ⟨(point first).re, (point first).im⟩ +
    (wordCrossings comparisons word : Canonical) * prepared.cache.sample - geometric.sample stage
  have endpointPaid := (Norm.Bounds.normSq_sub_le_two lastError firstError).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct terminalPaid initialPaid) (by decide : (0 : Rational) ≤ 2))
  have totalPaid := (Norm.Bounds.normSq_sub_le_two wordError (lastError - firstError)).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct wordPaid endpointPaid) (by decide : (0 : Rational) ≤ 2))
  have same : lastFold.2.sample stage - firstFold.2.sample stage +
      (wordCrossings comparisons word : Canonical) * periodFold.2.sample stage - geometric.sample stage =
        wordError - (lastError - firstError) := by
    have stageSample : periodFold.2.sample stage = prepared.cache.sample := periodSample
    rewrite [stageSample]
    dsimp only [wordError, lastError, firstError]
    ring1
  exact (congrArg Norm.Basic.normSq same).trans_le (totalPaid.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    generalize (1 / 4 : Rational) ^ stage = decay
    ring1))

/-- Actual open physical sources realize their two genuine endpoint sources and independent signed period count.

All source heads, endpoint prefixes, four canonical quarters and whole folds
retain their original observations. True admissions derive the uniform
sample payment, and its operational requests are constructed from that
payment. The signed count comes from the supplied original scans, while
both endpoint source readings retain their true included-cut subtraction.
-/
def word_output_equivalent (canonical : Source parameter)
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
    {word : List (Fin count)} {first last : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word first last)
    (occurrences : List (CellOccurrence partitions)) (occurrences_original : occurrences = wordCells partitions word)
    (geometric : GeometricApproximation)
    (geometric_original : geometric = RefinementProgram.geometricSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (firstEntry lastEntry : Quadrant)
    (firstContains : Quadrant.Contains firstEntry ⟨(point first).re, (point first).im⟩)
    (lastContains : Quadrant.Contains lastEntry ⟨(point last).re, (point last).im⟩)
    (firstNonzero : (⟨(point first).re, (point first).im⟩ : Purelib.Geometry.Plane.Point Rational) ≠ ⟨0, 0⟩)
    (lastNonzero : (⟨(point last).re, (point last).im⟩ : Purelib.Geometry.Plane.Point Rational) ≠ ⟨0, 0⟩)
    (firstTime lastTime : Rational)
    (firstTime_original : firstTime =
      (Quadrant.unrotate firstEntry ⟨(point first).re, (point first).im⟩).y /
        ((Quadrant.unrotate firstEntry ⟨(point first).re, (point first).im⟩).x +
          (Quadrant.unrotate firstEntry ⟨(point first).re, (point first).im⟩).y))
    (lastTime_original : lastTime =
      (Quadrant.unrotate lastEntry ⟨(point last).re, (point last).im⟩).y /
        ((Quadrant.unrotate lastEntry ⟨(point last).re, (point last).im⟩).x +
          (Quadrant.unrotate lastEntry ⟨(point last).re, (point last).im⟩).y))
    (firstInterval : Prepared (canonical.curves firstEntry) 0 firstTime)
    (lastInterval : Prepared (canonical.curves lastEntry) 0 lastTime)
    (firstProgram lastProgram : RefinementProgram)
    (firstAdmitted : firstProgram.Admits (firstInterval.turningCoefficient parameter))
    (lastAdmitted : lastProgram.Admits (lastInterval.turningCoefficient parameter))
    (firstRaw lastRaw periodFold firstFold lastFold : CoherentNamed × GeometricApproximation)
    (firstRaw_original : firstRaw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences firstEntry).map (Endpoint.program canonical firstProgram)))
    (lastRaw_original : lastRaw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences lastEntry).map (Endpoint.program canonical lastProgram)))
    (periodGeometric_original : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (firstFold_original : firstFold = Endpoint.ofFolds firstEntry firstTime firstRaw periodFold)
    (lastFold_original : lastFold = Endpoint.ofFolds lastEntry lastTime lastRaw periodFold)
    (headOutputs : CellOccurrence partitions → CoherentNamed)
    (heads_original : ∀ occurrence, headOutputs occurrence =
      ((programs.get occurrence.1) occurrence.2).output)
    (quarterOutputs : VectorData CoherentNamed 4)
    (quarters_original : ∀ entry, quarterOutputs entry = (canonical.programs entry).output)
    (firstOutput lastOutput : CoherentNamed)
    (firstOutput_original : firstOutput = firstProgram.output)
    (lastOutput_original : lastOutput = lastProgram.output)
    (sourceOutput : CoherentNamed)
    (sourceOutput_original : sourceOutput = RefinementProgram.outputSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (firstRaw_output : firstRaw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences firstEntry).map (Endpoint.program canonical firstProgram)))
    (lastRaw_output : lastRaw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences lastEntry).map (Endpoint.program canonical lastProgram)))
    (periodOutput_original : periodFold.1 = RefinementProgram.outputSum canonical.word) :
    NamedEquivalent sourceOutput.name
      (CoherentNamed.add
        (Purelib.Approximation.Gaussian.Coherent.Additive.subtractName lastFold.1 firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (wordCrossings comparisons word : Canonical))
          periodFold.1)).name := by
  let factor : Canonical := (wordCrossings comparisons word : Canonical)
  let exact := GeometricApproximation.exact factor
  let product := exact.mul periodFold.2
  let difference := lastFold.2.sub firstFold.2
  let result := difference.add product
  let scale := 2 * wordScale canonical point starts finishes partitions restricted minimum programs occurrences +
    4 * (4 * ((lastTime - 0) ^ 2 * (canonical.programs lastEntry).errorScale + lastProgram.errorScale) +
      4 * ((firstTime - 0) ^ 2 * (canonical.programs firstEntry).errorScale + firstProgram.errorScale))
  have paid (stage : Nat) : Norm.Basic.normSq (result.sample stage - geometric.sample stage) ≤
      quarterRadius scale stage :=
    word_samples_le canonical period period_original point starts finishes curves curves_original whole comparisons
      partitions matrices restricted minimum matrices_original restricted_original minimum_original physical projected
      programs admitted path occurrences occurrences_original geometric geometric_original firstEntry lastEntry
      firstContains lastContains firstNonzero lastNonzero firstTime lastTime firstTime_original lastTime_original
      firstInterval lastInterval firstProgram lastProgram firstAdmitted lastAdmitted firstRaw lastRaw periodFold
      firstFold lastFold firstRaw_original lastRaw_original periodGeometric_original firstFold_original
      lastFold_original
      stage
  have nonnegative : 0 ≤ scale := by
    have initial := (Norm.Basic.normSq_nonneg (result.sample 0 - geometric.sample 0)).trans (paid 0)
    rewrite [quarterRadius_eq_mul_pow] at initial
    exact initial.trans_eq (by ring1)
  let source := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
    (fun occurrence : CellOccurrence partitions => (programs.get occurrence.1) occurrence.2)
    headOutputs heads_original occurrences sourceOutput geometric sourceOutput_original geometric_original
  let canonicalSource := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
    canonical.programs quarterOutputs quarters_original [0, 1, 2, 3] periodFold.1 periodFold.2
    periodOutput_original periodGeometric_original
  let initial := Endpoint.equivalent firstEntry firstTime firstRaw periodFold firstFold firstFold_original
    (Endpoint.folds_equivalent canonical firstEntry firstProgram quarterOutputs firstOutput quarters_original
      firstOutput_original firstRaw firstRaw_output firstRaw_original) canonicalSource
  let terminal := Endpoint.equivalent lastEntry lastTime lastRaw periodFold lastFold lastFold_original
    (Endpoint.folds_equivalent canonical lastEntry lastProgram quarterOutputs lastOutput quarters_original
      lastOutput_original lastRaw lastRaw_output lastRaw_original) canonicalSource
  let subtraction := coherentSub_equivalent_geometricSub lastFold.1 firstFold.1 lastFold.2 firstFold.2 terminal initial
  let multiplication := PeriodMatrix.ScaledInverseCertificate.coherentMul_equivalent_geometricMul
    (CoherentNamed.Coherence.exact factor) periodFold.1 exact periodFold.2
    (geometricExact_equivalent_exact factor).symm canonicalSource
  let operation := coherentAdd_equivalent_geometricAdd
    (Purelib.Approximation.Gaussian.Coherent.Additive.subtractName lastFold.1 firstFold.1)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact factor) periodFold.1)
    difference product subtraction multiplication
  let comparison := Program.Comparison.geometricNamed_equivalent_of_samples_close
    result geometric scale nonnegative paid
  exact source.trans (comparison.symm.trans operation.symm)

/-- Genuine normalized endpoint prefixes realize the same independently scanned original open source.

Both original raw nonzero endpoints remain in the nominal physical path.
Their genuine normalization readbacks derive closed-quadrant membership
and radial parameter identities for the supplied admitted prefixes. The
original operational source comparison consumes all retained heads, folds
and period caches; no endpoint-source, count or turn identity is supplied.
-/
def word_output_equivalent_of_prefixes (canonical : Source parameter)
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
    (headOutputs : CellOccurrence partitions → CoherentNamed)
    (heads_original : ∀ occurrence, headOutputs occurrence =
      ((programs.get occurrence.1) occurrence.2).output)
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
  have firstPoint : (⟨(point first).re, (point first).im⟩ : Point Rational) ≠ ⟨0, 0⟩ := by
    intro zero
    exact firstNonzero (Pair.ext (congrArg Point.x zero) (congrArg Point.y zero))
  have lastPoint : (⟨(point last).re, (point last).im⟩ : Point Rational) ≠ ⟨0, 0⟩ := by
    intro zero
    exact lastNonzero (Pair.ext (congrArg Point.x zero) (congrArg Point.y zero))
  exact word_output_equivalent canonical period period_original point starts finishes curves curves_original
    whole comparisons partitions matrices restricted minimum matrices_original restricted_original minimum_original
    physical projected programs admitted path occurrences occurrences_original geometric geometric_original
    initial.quadrant terminal.quadrant
    (initial.contains_pair _ firstNonzero first_original) (terminal.contains_pair _ lastNonzero last_original)
    firstPoint lastPoint initial.time terminal.time
    (initial.parameter_eq_pair _ firstNonzero first_original) (terminal.parameter_eq_pair _ lastNonzero last_original)
    initial.prepared terminal.prepared initial.program terminal.program initial.admitted terminal.admitted
    firstRaw lastRaw periodFold firstFold lastFold firstRaw_original lastRaw_original periodGeometric_original
    firstFold_original lastFold_original headOutputs heads_original quarterOutputs quarters_original
    firstOutput lastOutput firstOutput_original lastOutput_original sourceOutput sourceOutput_original
    firstRaw_output lastRaw_output periodOutput_original

section ReversedReadings

open Purelib.Approximation.Gaussian
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- Reverse a canonical endpoint-period reading using the same retained independent scanner and reversal cache.

The supplied reversal is the original comparison's actual retained
constructor result. Its geometric crossing law supplies the signed scalar;
no source identity, desired count, normalized reading or exponential
relation is assumed. Both endpoint folds and the original period remain
the same supplied observations, including their included-cut convention.
-/
def reversal_reading {edge : PolynomialEdge} (comparison : Winding.Comparison edge parameter)
    (reversal : Winding.Reversal edge.reverse parameter)
    (original : reversal = Winding.Reversal.ofComparison comparison) (first last period : CoherentNamed) :
    NamedEquivalent
      (CoherentNamed.neg (CoherentNamed.add (Coherent.Additive.subtractName last first)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (comparison.traversal.crossings : Canonical)) period))).name
      (CoherentNamed.add (Coherent.Additive.subtractName first last)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (reversal.crossings : Canonical)) period)).name := by
  have count := (congrArg Winding.Reversal.crossings original).trans
    (Winding.Reversal.ofComparison_crossings comparison)
  have signed : -(comparison.traversal.crossings : Canonical) = (reversal.crossings : Canonical) :=
    (Purelib.Algebra.Ring.IntCast.neg comparison.traversal.crossings).symm.trans
      (congrArg (fun value : Int => (value : Canonical)) count).symm
  let reversed := Endpoint.reverseAnchored first last period (comparison.traversal.crossings : Canonical)
  exact Eq.ndrec (motive := fun count : Canonical => NamedEquivalent
    (CoherentNamed.neg (CoherentNamed.add (Coherent.Additive.subtractName last first)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (comparison.traversal.crossings : Canonical)) period))).name
    (CoherentNamed.add (Coherent.Additive.subtractName first last)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact count) period)).name) reversed signed

end ReversedReadings

/-- Adopt the retained comparisons of an open physical word, its two endpoint folds and its period.

Genuine cell admissions and normalized endpoint prefixes derive the finite
sample payment. The supplied completed fold controllers are used directly;
the endpoint difference and independently scanned signed period count stay
explicit, including the original positive-cut branch correction.
-/
def word_output_equivalent_ofPrefixComparisons (canonical : Source parameter)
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
    (sourceOutput : CoherentNamed)
    (_sourceOutput_original : sourceOutput = RefinementProgram.outputSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (_firstRaw_output : firstRaw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences initial.quadrant).map (Endpoint.program canonical initial.program)))
    (_lastRaw_output : lastRaw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences terminal.quadrant).map (Endpoint.program canonical terminal.program)))
    (_periodOutput_original : periodFold.1 = RefinementProgram.outputSum canonical.word)
    (sourceCompared : NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed geometric).name)
    (firstCompared : NamedEquivalent firstFold.1.name (PeriodMatrix.geometricNamed firstFold.2).name)
    (lastCompared : NamedEquivalent lastFold.1.name (PeriodMatrix.geometricNamed lastFold.2).name)
    (periodCompared : NamedEquivalent periodFold.1.name (PeriodMatrix.geometricNamed periodFold.2).name) :
    NamedEquivalent sourceOutput.name
      (CoherentNamed.add
        (Purelib.Approximation.Gaussian.Coherent.Additive.subtractName lastFold.1 firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (wordCrossings comparisons word : Canonical))
          periodFold.1)).name := by
  have firstPoint : (⟨(point first).re, (point first).im⟩ : Point Rational) ≠ ⟨0, 0⟩ := by
    intro zero
    exact firstNonzero (Pair.ext (congrArg Point.x zero) (congrArg Point.y zero))
  have lastPoint : (⟨(point last).re, (point last).im⟩ : Point Rational) ≠ ⟨0, 0⟩ := by
    intro zero
    exact lastNonzero (Pair.ext (congrArg Point.x zero) (congrArg Point.y zero))
  let factor : Canonical := (wordCrossings comparisons word : Canonical)
  let exact := GeometricApproximation.exact factor
  let product := exact.mul periodFold.2
  let difference := lastFold.2.sub firstFold.2
  let result := difference.add product
  let scale := 2 * wordScale canonical point starts finishes partitions restricted minimum programs occurrences +
    4 * (4 * ((terminal.time - 0) ^ 2 * (canonical.programs terminal.quadrant).errorScale +
        terminal.program.errorScale) +
      4 * ((initial.time - 0) ^ 2 * (canonical.programs initial.quadrant).errorScale + initial.program.errorScale))
  have paid (stage : Nat) : Norm.Basic.normSq (result.sample stage - geometric.sample stage) ≤
      quarterRadius scale stage :=
    word_samples_le canonical period period_original point starts finishes curves curves_original whole comparisons
      partitions matrices restricted minimum matrices_original restricted_original minimum_original physical projected
      programs admitted path occurrences occurrences_original geometric geometric_original
      initial.quadrant terminal.quadrant
      (initial.contains_pair _ firstNonzero first_original) (terminal.contains_pair _ lastNonzero last_original)
      firstPoint lastPoint initial.time terminal.time
      (initial.parameter_eq_pair _ firstNonzero first_original)
      (terminal.parameter_eq_pair _ lastNonzero last_original)
      initial.prepared terminal.prepared initial.program terminal.program initial.admitted terminal.admitted
      firstRaw lastRaw periodFold
      firstFold lastFold firstRaw_original lastRaw_original periodGeometric_original firstFold_original
      lastFold_original
      stage
  have nonnegative : 0 ≤ scale := by
    have initial := (Norm.Basic.normSq_nonneg (result.sample 0 - geometric.sample 0)).trans (paid 0)
    rewrite [quarterRadius_eq_mul_pow] at initial
    exact initial.trans_eq (by ring1)
  let subtraction := coherentSub_equivalent_geometricSub
    lastFold.1 firstFold.1 lastFold.2 firstFold.2 lastCompared firstCompared
  let multiplication := PeriodMatrix.ScaledInverseCertificate.coherentMul_equivalent_geometricMul
    (CoherentNamed.Coherence.exact factor) periodFold.1 exact periodFold.2
    (geometricExact_equivalent_exact factor).symm periodCompared
  let operation := coherentAdd_equivalent_geometricAdd
    (Purelib.Approximation.Gaussian.Coherent.Additive.subtractName lastFold.1 firstFold.1)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact factor) periodFold.1)
    difference product subtraction multiplication
  let comparison := Program.Comparison.geometricNamed_equivalent_of_samples_close
    result geometric scale nonnegative paid
  exact sourceCompared.trans (comparison.symm.trans operation.symm)

section ObservedCellWords

open Purelib.Approximation.Gaussian.Coherent.Additive

/-- Retained original radial-cell observations pay their genuine open endpoint and signed period reading.

The original whole preparations and independent scans, bounded radial
cells and explicit programme column remain supplied. The same saved cell
fold and endpoint/period controllers are consumed directly; table
provenance derives every radial matrix, floor and coefficient admission.
Both endpoint terms remain and the signed count is computed from the
original scans. No source, fold, endpoint, period or observer factory runs.
-/
def word_output_equivalent_ofObservations (canonical : Source parameter)
    (periodProgram : CertifiedProgram.Program periodOperations)
    (periodProgramOriginal : periodProgram = canonical.periodProgram)
    (point : Vertex → Canonical) (starts finishes : Fin count → Vertex)
    (curves : VectorData RationalCurve count)
    (curvesOriginal : ∀ entry, curves entry = segment (point (starts entry)) (point (finishes entry)))
    (whole : DependentVector fun entry : Fin count => Prepared (curves entry) 0 1)
    (comparisons : DependentVector fun entry : Fin count => Path.Winding.Comparison (whole.get entry).edge parameter)
    (partitions : DependentVector fun entry : Fin count =>
      AxisPartition 0 1 (cuts (point (starts entry)) (point (finishes entry))))
    (banks : DependentVector fun entry : Fin count =>
      CellPrograms (curves entry) (point (starts entry)) (point (finishes entry)) parameter (partitions.get entry))
    (tables : CellPrograms.Tables banks)
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count)
    (programsOriginal : ∀ entry, programs.get entry = (CellPrograms.Tables.programs banks tables).get entry)
    {word : List (Fin count)} {first last : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word first last)
    (occurrences : List (CellOccurrence partitions)) (occurrencesOriginal : occurrences = wordCells partitions word)
    (observations : ∀ occurrence : CellOccurrence partitions,
      ((programs.get occurrence.1) occurrence.2).Observation)
    (fold : Sum.ObservedFold
      (fun occurrence => (observations occurrence).output) (fun occurrence => (observations occurrence).geometric)
      occurrences)
    (firstPhase lastPhase : Direction parameter)
    (firstNonzero : (⟨(point first).re, (point first).im⟩ : Pair Rational parameter) ≠ 0)
    (lastNonzero : (⟨(point last).re, (point last).im⟩ : Pair Rational parameter) ≠ 0)
    (firstOriginal : firstPhase.value = Direction.normalizedPair ⟨(point first).re, (point first).im⟩)
    (lastOriginal : lastPhase.value = Direction.normalizedPair ⟨(point last).re, (point last).im⟩)
    (periodView : CoherentNamed × GeometricApproximation)
    (periodOutputOriginal : periodView.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometricOriginal : periodView.2 = RefinementProgram.geometricSum canonical.word)
    (initial : Endpoint.Observation canonical periodView firstPhase)
    (terminal : Endpoint.Observation canonical periodView lastPhase)
    (initialCompared : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name)
    (terminalCompared : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name)
    (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name) :
    Endpoint.Reading fold.value initial.fold.1 terminal.fold.1 periodView.1 (wordCrossings comparisons word) :=
  word_output_equivalent_ofPrefixComparisons canonical periodProgram periodProgramOriginal
    point starts finishes curves curvesOriginal whole comparisons partitions
    (CellPrograms.Tables.matrices banks tables) (CellPrograms.Tables.restrictions banks tables)
    (CellPrograms.Tables.minima banks tables)
    (CellPrograms.Tables.matrices_parameter banks tables) (CellPrograms.Tables.restrictions_restrict banks tables)
    (CellPrograms.Tables.minima_floor banks tables)
    (CellPrograms.Tables.physicals banks tables) (CellPrograms.Tables.projections banks tables)
    programs (fun entry cell => by
      have programme := congrArg (fun values : VectorData RefinementProgram (partitions.get entry).count =>
        values cell) (programsOriginal entry)
      rewrite [programme]
      exact CellPrograms.Tables.programs_admitted banks tables entry cell)
    path occurrences occurrencesOriginal fold.geometric
    (RefinementProgram.observedFold_geometric (fun occurrence => (programs.get occurrence.1) occurrence.2)
      observations occurrences fold)
    firstPhase lastPhase initial.initial terminal.initial firstNonzero lastNonzero firstOriginal lastOriginal
    initial.raw terminal.raw periodView initial.fold terminal.fold
    initial.raw_geometric terminal.raw_geometric periodGeometricOriginal initial.fold_eq terminal.fold_eq
    fold.value
    (RefinementProgram.observedFold_output (fun occurrence => (programs.get occurrence.1) occurrence.2)
      observations occurrences fold)
    initial.raw_output terminal.raw_output periodOutputOriginal
    fold.relation initialCompared terminalCompared periodCompared

/-- The complete paid adopter delegates with exactly the supplied fold relation and endpoint controllers. -/
theorem word_output_equivalent_ofObservations_original (canonical : Source parameter)
    (periodProgram : CertifiedProgram.Program periodOperations)
    (periodProgramOriginal : periodProgram = canonical.periodProgram)
    (point : Vertex → Canonical) (starts finishes : Fin count → Vertex)
    (curves : VectorData RationalCurve count)
    (curvesOriginal : ∀ entry, curves entry = segment (point (starts entry)) (point (finishes entry)))
    (whole : DependentVector fun entry : Fin count => Prepared (curves entry) 0 1)
    (comparisons : DependentVector fun entry : Fin count => Path.Winding.Comparison (whole.get entry).edge parameter)
    (partitions : DependentVector fun entry : Fin count =>
      AxisPartition 0 1 (cuts (point (starts entry)) (point (finishes entry))))
    (banks : DependentVector fun entry : Fin count =>
      CellPrograms (curves entry) (point (starts entry)) (point (finishes entry)) parameter (partitions.get entry))
    (tables : CellPrograms.Tables banks)
    (programs : DependentVector fun entry : Fin count => VectorData RefinementProgram (partitions.get entry).count)
    (programsOriginal : ∀ entry, programs.get entry = (CellPrograms.Tables.programs banks tables).get entry)
    {word : List (Fin count)} {first last : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word first last)
    (occurrences : List (CellOccurrence partitions)) (occurrencesOriginal : occurrences = wordCells partitions word)
    (observations : ∀ occurrence : CellOccurrence partitions,
      ((programs.get occurrence.1) occurrence.2).Observation)
    (fold : Sum.ObservedFold
      (fun occurrence => (observations occurrence).output) (fun occurrence => (observations occurrence).geometric)
      occurrences)
    (firstPhase lastPhase : Direction parameter)
    (firstNonzero : (⟨(point first).re, (point first).im⟩ : Pair Rational parameter) ≠ 0)
    (lastNonzero : (⟨(point last).re, (point last).im⟩ : Pair Rational parameter) ≠ 0)
    (firstOriginal : firstPhase.value = Direction.normalizedPair ⟨(point first).re, (point first).im⟩)
    (lastOriginal : lastPhase.value = Direction.normalizedPair ⟨(point last).re, (point last).im⟩)
    (periodView : CoherentNamed × GeometricApproximation)
    (periodOutputOriginal : periodView.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometricOriginal : periodView.2 = RefinementProgram.geometricSum canonical.word)
    (initial : Endpoint.Observation canonical periodView firstPhase)
    (terminal : Endpoint.Observation canonical periodView lastPhase)
    (initialCompared : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name)
    (terminalCompared : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name)
    (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name) :
    word_output_equivalent_ofObservations canonical periodProgram periodProgramOriginal point starts finishes curves
      curvesOriginal whole comparisons partitions banks tables programs programsOriginal path occurrences
      occurrencesOriginal observations fold firstPhase lastPhase firstNonzero lastNonzero firstOriginal lastOriginal
      periodView periodOutputOriginal periodGeometricOriginal initial terminal initialCompared terminalCompared
      periodCompared =
  word_output_equivalent_ofPrefixComparisons canonical periodProgram periodProgramOriginal
    point starts finishes curves curvesOriginal whole comparisons partitions
    (CellPrograms.Tables.matrices banks tables) (CellPrograms.Tables.restrictions banks tables)
    (CellPrograms.Tables.minima banks tables)
    (CellPrograms.Tables.matrices_parameter banks tables) (CellPrograms.Tables.restrictions_restrict banks tables)
    (CellPrograms.Tables.minima_floor banks tables)
    (CellPrograms.Tables.physicals banks tables) (CellPrograms.Tables.projections banks tables)
    programs (fun entry cell => by
      have programme := congrArg (fun values : VectorData RefinementProgram (partitions.get entry).count =>
        values cell) (programsOriginal entry)
      rewrite [programme]
      exact CellPrograms.Tables.programs_admitted banks tables entry cell)
    path occurrences occurrencesOriginal fold.geometric
    (RefinementProgram.observedFold_geometric (fun occurrence => (programs.get occurrence.1) occurrence.2)
      observations occurrences fold)
    firstPhase lastPhase initial.initial terminal.initial firstNonzero lastNonzero firstOriginal lastOriginal
    initial.raw terminal.raw periodView initial.fold terminal.fold
    initial.raw_geometric terminal.raw_geometric periodGeometricOriginal initial.fold_eq terminal.fold_eq
    fold.value
    (RefinementProgram.observedFold_output (fun occurrence => (programs.get occurrence.1) occurrence.2)
      observations occurrences fold)
    initial.raw_output terminal.raw_output periodOutputOriginal
    fold.relation initialCompared terminalCompared periodCompared := by rfl

end ObservedCellWords

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive
