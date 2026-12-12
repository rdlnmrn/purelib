module

public import Purelib.Topology.Surface.Sewing.SewnEnergyBoundary.PeriodMatrix
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic

/-! # One accuracy request for the original closed-cut period matrices -/

namespace Purelib.Topology.Surface.Sewing.SewnEnergyBoundary

open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_scale_mono)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Matrix.Operational.Named (sampledMatrix)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnEnergyCombination (EnergySurfaces)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)

variable {vertexCount faceCount dimension : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewnPatch faces} {localValues : Fin dimension → Fin faceCount → PrimitiveValues 3}

/-- Read the two radius scales for the saved handle and the actual coherent witnesses. -/
private def pivotComparisonScales
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    {index : Fin prepared.2.1.2.pivots.length} (coefficients : prepared.PeriodCoefficients index)
    (chords : Vec GeometricApproximation prepared.1.word.alphabet.count)
    (rates : Fin prepared.1.word.alphabet.count → Rational) : Rational × Rational :=
  let streams := prepared.periodStreams coefficients chords
  (2 * (coefficients.1.charge rates + max streams.1.errorScale 1),
    2 * (coefficients.2.charge rates + max streams.2.errorScale 1))

/-- The largest squared comparison radius scale across both original period matrices.

Each row uses its own original chord rate list. The two contributions at
each pivot retain the separate signed coefficients and canonical witness
scales. The empty matrix has scale zero.
-/
public def namedMatrixComparisonScale
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (coefficients : DependentVector prepared.PeriodCoefficients)
    (models : Vec (Vec RefinementProgram prepared.1.word.alphabet.count) dimension)
    (rates : Fin dimension → Fin prepared.1.word.alphabet.count → Rational) : Rational :=
  maximum fun basis =>
    let chords := prepared.periodChordViews (models basis)
    maximum fun pivot =>
      let bound := pivotComparisonScales prepared (coefficients.get pivot) chords (rates basis)
      max bound.1 bound.2

/-- Both cost scales at the original basis and pivot are paid by the common maximum. -/
private theorem pivotComparisonScales_le
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (coefficients : DependentVector prepared.PeriodCoefficients)
    (models : Vec (Vec RefinementProgram prepared.1.word.alphabet.count) dimension)
    (rates : Fin dimension → Fin prepared.1.word.alphabet.count → Rational)
    (basis : Fin dimension) (pivot : Fin prepared.2.1.2.pivots.length) :
    let cost := pivotComparisonScales prepared (coefficients.get pivot)
      (prepared.periodChordViews (models basis)) (rates basis)
    cost.1 ≤ namedMatrixComparisonScale prepared coefficients models rates ∧
      cost.2 ≤ namedMatrixComparisonScale prepared coefficients models rates := by
  intro cost
  let pivotCosts (row : Fin dimension) (index : Fin prepared.2.1.2.pivots.length) :=
    let bound := pivotComparisonScales prepared (coefficients.get index)
      (prepared.periodChordViews (models row)) (rates row)
    max bound.1 bound.2
  have common := (le_maximum (pivotCosts basis) pivot).trans
    (le_maximum (fun row => maximum (pivotCosts row)) basis)
  exact ⟨(Fraction.Order.Basic.le_max_left cost.1 cost.2).trans common,
    (Fraction.Order.Basic.le_max_right cost.1 cost.2).trans common⟩

/-- Select one sufficient model stage for both matrices before reading any basis combination.

The supplied floor already pays the original assembly requirements.
Selection checks the common finite scale against the desired positive
squared entrywise error.
-/
public def prepareNamedMatrixComparison
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (coefficients : DependentVector prepared.PeriodCoefficients)
    (models : Vec (Vec RefinementProgram prepared.1.word.alphabet.count) dimension)
    (rates : Fin dimension → Fin prepared.1.word.alphabet.count → Rational)
    (floor : Nat) (requested : Rational) (positive : 0 < requested) :
    Search.Selection (namedMatrixComparisonScale prepared coefficients models rates) floor requested :=
  Search.Selection.build _ (maximum_nonnegative _) floor requested positive

/-- Every entry of the actual finite and named matrices is close at a later paid stage. -/
public theorem sampleClosedCutMatrices_named_at_selection (surfaces : EnergySurfaces patch localValues)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (count : prepared.2.1.2.pivots.length = dimension)
    (coefficients : DependentVector prepared.PeriodCoefficients)
    (models : Vec (Vec RefinementProgram prepared.1.word.alphabet.count) dimension)
    (rates : Fin dimension → Fin prepared.1.word.alphabet.count → Rational) {floor stage : Nat}
    {requested : Rational}
    (selection : Search.Selection (namedMatrixComparisonScale prepared coefficients models rates) floor requested)
    (later : selection.stage ≤ stage) (basis cycle : Fin dimension)
    (paid : ∀ chord, let path := prepared.2.2.1.val.cycles chord
      let sewn := (surfaces.get basis).sewn
      normSq ((sewn.values path.finish - sewn.values path.start) -
        (((models basis) chord).model stage).integralSample) ≤ quarterRadius (rates basis chord) stage) :
    let finite := sampleClosedCutMatrices surfaces prepared count
    let names := prepared.namedMatrices count coefficients models
    normSq (finite.1 basis cycle - sampledMatrix names.1 stage basis cycle) < requested ∧
      normSq (finite.2 basis cycle - sampledMatrix names.2 stage basis cycle) < requested := by
  have error := sampleClosedCutMatrices_named_bound surfaces prepared count coefficients models basis cycle stage
    (rates basis) paid
  have scales := pivotComparisonScales_le prepared coefficients models rates basis (Fin.cast count.symm cycle)
  have accurate := selection.later_accurate later
  exact ⟨(error.1.trans (quarterRadius_scale_mono scales.1 stage)).trans_lt accurate,
    (error.2.trans (quarterRadius_scale_mono scales.2 stage)).trans_lt accurate⟩

end Purelib.Topology.Surface.Sewing.SewnEnergyBoundary
