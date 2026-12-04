module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Metric.Source
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum

/-!
# Period comparisons for original positive-Gram source banks

Programme and preparation views retain the original whole sides and both
independently cut cell banks. Their genuine admissions supply the geometry
needed to compare observations in the same determinant parameter.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.MetricSources

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Radial

variable {form : Gram Rational} {map inverse : Matrix2.Invertible Rational}
  {curves : VectorData RationalCurve 4} {canonical : Diamond.Source form.determinant}
  (source : MetricSources form map inverse curves canonical)

/-- Read the four stored whole-image programmes in their original side order. -/
def wholePrograms : VectorData RefinementProgram 4 :=
  vectorOfFn fun side : Quadrant => (source.wholeSources.get side).program

/-- Each whole-image programme view is the same original stored programme. -/
theorem wholePrograms_original (side : Quadrant) :
    source.wholePrograms side = (source.wholeSources.get side).program := vectorOfFn_apply _ side

/-- Read the stored physical preparation pointers at their same bounded source cells. -/
def cellPreparations : Diamond.PreparationBank source.vertices source.sourcePartitions curves :=
  DependentVector.ofFn fun side => (source.cells.get side).physicals

/-- Read stored projected preparations through their same retained matrix equations.

Only each preparation's curve index is transported. Its original tangent,
clearing and derivative caches are retained without a projection factory.
-/
def projectedPreparations : Diamond.ProjectedPreparationBank source.vertices source.sourcePartitions
    curves source.parameters :=
  DependentVector.ofFn fun side => (source.cells.get side).projections (source.parameters.get side)
    (fun entry => source.parameters_retained ⟨side, entry⟩)

/-- Read every stored image-cell programme in its original bounded side and cell order. -/
def cellPrograms : Diamond.ProgramBank source.vertices source.sourcePartitions :=
  DependentVector.ofFn fun side => (source.cells.get side).programs

/-- Each image-cell programme view retains its original stored programme. -/
theorem cellPrograms_original (side : Quadrant) (entry : Fin (source.sourcePartitions.get side).count) :
    (source.cellPrograms.get side) entry = (source.cells.get side).program entry := by
  dsimp only [cellPrograms]
  rewrite [DependentVector.ofFn_get]
  exact (source.cells.get side).programs_get entry

/-- Read every independently cut canonical programme from its same retained interval source. -/
def canonicalCellPrograms : Diamond.ProgramBank source.preimages source.targetPartitions :=
  DependentVector.ofFn fun side => vectorOfFn fun entry => ((source.canonicalSources.get side).get entry).program

/-- Each canonical-cell programme view retains its original stored programme. -/
theorem canonicalCellPrograms_original (side : Quadrant)
    (entry : Fin (source.targetPartitions.get side).count) :
    (source.canonicalCellPrograms.get side) entry = ((source.canonicalSources.get side).get entry).program := by
  dsimp only [canonicalCellPrograms]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Each whole programme view genuinely admits the same original whole physical coefficient. -/
theorem wholePrograms_admitted (side : Quadrant) :
    (source.wholePrograms side).Admits ((source.whole.get side).turningCoefficient form.determinant) := by
  rewrite [wholePrograms_original]
  exact source.whole_admitted side

/-- Each image-cell programme view genuinely admits its same retained physical preparation. -/
theorem cellPrograms_admitted (entry : Diamond.Occurrence source.vertices source.sourcePartitions) :
    ((source.cellPrograms.get entry.1) entry.2).Admits
      (((source.cellPreparations.get entry.1).get entry.2).turningCoefficient form.determinant) := by
  dsimp only [cellPrograms, cellPreparations]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact (source.cells.get entry.1).programs_admitted entry.2

/-- Each independent canonical-cell programme genuinely admits its original stored preparation. -/
theorem canonicalCellPrograms_admitted (entry : Diamond.Occurrence source.preimages source.targetPartitions) :
    ((source.canonicalCellPrograms.get entry.1) entry.2).Admits
      (((source.canonicalPieces.get entry.1).get entry.2).turningCoefficient form.determinant) := by
  rewrite [canonicalCellPrograms_original]
  exact source.canonical_admitted entry.1 entry.2

section Observations

variable
  (wholeObservations : DependentVector (fun side : Quadrant => (source.wholePrograms side).Observation))
  (wholeCanonicalObservations : DependentVector (fun side : Quadrant => (canonical.programs side).Observation))
  (cellObservations : Diamond.ObservationBank source.vertices source.sourcePartitions source.cellPrograms)
  (canonicalObservations : Diamond.ObservationBank source.preimages source.targetPartitions
    source.canonicalCellPrograms)
  (sourceFolds pairedFolds canonicalFolds : VectorData CoherentNamed 4)
  (sourceFoldsOriginal : ∀ side, sourceFolds side = Sum.sumList
    (List.ofFn fun entry => ((cellObservations.get side).get entry).output))
  (pairedFoldsOriginal : ∀ side, pairedFolds side = Sum.sumList
    (List.ofFn fun entry : Fin (source.sourcePartitions.get side).count =>
      let target := source.pairing.forward ⟨side, entry⟩
      ((canonicalObservations.get target.1).get target.2).output))
  (canonicalFoldsOriginal : ∀ side, canonicalFolds side = Sum.sumList
    (List.ofFn fun entry => ((canonicalObservations.get side).get entry).output))
  (sourceGeometricFolds canonicalGeometricFolds : VectorData GeometricApproximation 4)
  (sourceGeometricFoldsOriginal : ∀ side, sourceGeometricFolds side = Sum.geometricList
    (List.ofFn fun entry => ((cellObservations.get side).get entry).geometric))
  (canonicalGeometricFoldsOriginal : ∀ side, canonicalGeometricFolds side = Sum.geometricList
    (List.ofFn fun entry => ((canonicalObservations.get side).get entry).geometric))
  (first last pairedOutput canonicalOutput : CoherentNamed)
  (firstOriginal : first = Sum.sumList (List.ofFn fun side => (wholeObservations.get side).output))
  (lastOriginal : last = Sum.sumList (List.ofFn fun side => (wholeCanonicalObservations.get side).output))
  (pairedOutputOriginal : pairedOutput = Sum.sumList
    (((Diamond.occurrences source.vertices source.sourcePartitions).map source.pairing.forward).map fun entry =>
      ((canonicalObservations.get entry.1).get entry.2).output))
  (canonicalOutputOriginal : canonicalOutput = Sum.sumList
    ((Diamond.occurrences source.preimages source.targetPartitions).map fun entry =>
      ((canonicalObservations.get entry.1).get entry.2).output))
  (pairedGeometric canonicalGeometric : GeometricApproximation)
  (pairedGeometricOriginal : pairedGeometric = Sum.geometricList
    (((Diamond.occurrences source.vertices source.sourcePartitions).map source.pairing.forward).map fun entry =>
      ((canonicalObservations.get entry.1).get entry.2).geometric))
  (canonicalGeometricOriginal : canonicalGeometric = Sum.geometricList
    ((Diamond.occurrences source.preimages source.targetPartitions).map fun entry =>
      ((canonicalObservations.get entry.1).get entry.2).geometric))

/-- Compare the original metric-image period with its canonical period using supplied observations and folds.

The source bank supplies actual geometry, both independent partitions,
their exhaustive pairing and genuine coefficient admissions. All output
heads, geometric views and comparison controllers are supplied caches.
Only their defining fold equations are required; no desired period or
integral equality is assumed, and no programme factory is repeated.
-/
def periodComparison : RefinementProgram.OutputSumComparison
    (List.ofFn fun side => source.wholePrograms side) (List.ofFn fun side => canonical.programs side) :=
  Diamond.full_period_compare_ofObservations map inverse source.inverse_original source.oriented
    source.vertices source.preimages source.vertices_original source.preimages_original
    source.sourcePartitions source.targetPartitions source.selected source.parameters source.backSelected
    source.backParameters source.selected_original source.parameters_original source.backSelected_original
    source.backParameters_original source.pairing source.pairing_original curves canonical.curves
    source.curves_original canonical.curves_eq source.whole canonical.preparations
    source.cellPreparations source.projectedPreparations source.canonicalPieces
    source.normalized source.minima source.normalized_original source.minima_original
    source.wholePrograms canonical.programs source.cellPrograms source.canonicalCellPrograms
    form.determinant canonical.positive source.wholePrograms_admitted canonical.admitted
    source.cellPrograms_admitted source.canonicalCellPrograms_admitted
    wholeObservations wholeCanonicalObservations cellObservations canonicalObservations
    sourceFolds pairedFolds canonicalFolds sourceFoldsOriginal pairedFoldsOriginal canonicalFoldsOriginal
    sourceGeometricFolds canonicalGeometricFolds sourceGeometricFoldsOriginal canonicalGeometricFoldsOriginal
    first last pairedOutput canonicalOutput firstOriginal lastOriginal pairedOutputOriginal canonicalOutputOriginal
    pairedGeometric canonicalGeometric pairedGeometricOriginal canonicalGeometricOriginal

/-- The period comparison retains both complete supplied whole-output operands exactly. -/
theorem periodComparison_original :
    (source.periodComparison wholeObservations wholeCanonicalObservations cellObservations canonicalObservations
      sourceFolds pairedFolds canonicalFolds sourceFoldsOriginal pairedFoldsOriginal canonicalFoldsOriginal
      sourceGeometricFolds canonicalGeometricFolds sourceGeometricFoldsOriginal canonicalGeometricFoldsOriginal
      first last pairedOutput canonicalOutput firstOriginal lastOriginal pairedOutputOriginal canonicalOutputOriginal
      pairedGeometric canonicalGeometric pairedGeometricOriginal canonicalGeometricOriginal).first = first ∧
    (source.periodComparison wholeObservations wholeCanonicalObservations cellObservations canonicalObservations
      sourceFolds pairedFolds canonicalFolds sourceFoldsOriginal pairedFoldsOriginal canonicalFoldsOriginal
      sourceGeometricFolds canonicalGeometricFolds sourceGeometricFoldsOriginal canonicalGeometricFoldsOriginal
      first last pairedOutput canonicalOutput firstOriginal lastOriginal pairedOutputOriginal canonicalOutputOriginal
      pairedGeometric canonicalGeometric pairedGeometricOriginal canonicalGeometricOriginal).last = last :=
  Diamond.full_period_compare_ofObservations_original map inverse source.inverse_original source.oriented
    source.vertices source.preimages source.vertices_original source.preimages_original
    source.sourcePartitions source.targetPartitions source.selected source.parameters source.backSelected
    source.backParameters source.selected_original source.parameters_original source.backSelected_original
    source.backParameters_original source.pairing source.pairing_original curves canonical.curves
    source.curves_original canonical.curves_eq source.whole canonical.preparations
    source.cellPreparations source.projectedPreparations source.canonicalPieces
    source.normalized source.minima source.normalized_original source.minima_original
    source.wholePrograms canonical.programs source.cellPrograms source.canonicalCellPrograms
    form.determinant canonical.positive source.wholePrograms_admitted canonical.admitted
    source.cellPrograms_admitted source.canonicalCellPrograms_admitted
    wholeObservations wholeCanonicalObservations cellObservations canonicalObservations
    sourceFolds pairedFolds canonicalFolds sourceFoldsOriginal pairedFoldsOriginal canonicalFoldsOriginal
    sourceGeometricFolds canonicalGeometricFolds sourceGeometricFoldsOriginal canonicalGeometricFoldsOriginal
    first last pairedOutput canonicalOutput firstOriginal lastOriginal pairedOutputOriginal canonicalOutputOriginal
    pairedGeometric canonicalGeometric pairedGeometricOriginal canonicalGeometricOriginal

end Observations

end Purelib.RationalFunctions.Curve.Canonical.Line.MetricSources
