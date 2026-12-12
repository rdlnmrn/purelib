module

public import Purelib.Topology.Surface.Cut.ClosedCycles
public import Purelib.Approximation.Matrix.Operational.Named
public import Purelib.Approximation.Budget.WeightedPeriods
import Purelib.Integration.Program.Gaussian.Approximation
public import Purelib.Integration.Program.Gaussian.Basic
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Matrix.Basic

/-! # Coherent periods of the literal signed rows of a retained closed cut -/

namespace Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.CyclePreparation

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.Approximation.Matrix.Operational.Named (NamedMatrix geometricNamed)
open Purelib.Approximation.Budget.WeightedPeriods (Coefficients)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)

variable {source target : Nat} {labels : Fin source → Fin target} {edges : List (OrientedEdge source)}
  {anchor : Fin source} (prepared : CyclePreparation labels edges anchor)

/-- The cached integer-weight conversions belong to the pivot's own two normalized rows. -/
public abbrev PeriodCoefficients (index : Fin prepared.2.1.2.pivots.length) :=
  let pivot := prepared.2.1.2.pivots[index.val]'index.isLt
  Coefficients (prepared.2.2.2.val pivot.2) × Coefficients (prepared.2.2.2.val pivot.1)

/-- Cache both coefficient banks once in the original pivot order.

Each pair keeps the original second and first rows, respectively.
The same coefficient bank can be used for every differential.
-/
public def preparePeriodCoefficients : DependentVector prepared.PeriodCoefficients :=
  DependentVector.ofFn (fun _ => (Coefficients.build _, Coefficients.build _))

/-- Read the original ordered chord model bank through its own geometric samples. -/
public def periodChordViews (models : Vec RefinementProgram prepared.1.word.alphabet.count) :
    Vec GeometricApproximation prepared.1.word.alphabet.count :=
  vectorOfFn (fun chord => (models chord).geometric)

/-- Both synchronized stream views use the same original chord bank and cached coefficients.

The A stream negates the second pivot row. The B stream keeps the first
pivot row, as in the two actual oriented handles of the retained cut.
-/
public def periodStreams {index : Fin prepared.2.1.2.pivots.length}
    (coefficients : prepared.PeriodCoefficients index)
    (chords : Vec GeometricApproximation prepared.1.word.alphabet.count) :
    GeometricApproximation × GeometricApproximation :=
  ((coefficients.1.approximation chords).neg, coefficients.2.approximation chords)

/-- Both signed geometric samples at one stage are literal weighted sums of the same original chord models. -/
public theorem periodStreams_samples {index : Fin prepared.2.1.2.pivots.length}
    (coefficients : prepared.PeriodCoefficients index)
    (models : Vec RefinementProgram prepared.1.word.alphabet.count) (stage : Nat) :
    let streams := prepared.periodStreams coefficients (prepared.periodChordViews models)
    let centers := fun chord : Fin prepared.1.word.alphabet.count => ((models chord).model stage).integralSample
    (streams.1.sample stage, streams.2.sample stage) =
      (-(coefficients.1.combine centers), coefficients.2.combine centers) := by
  have read (chord : Fin prepared.1.word.alphabet.count) :
      (prepared.periodChordViews models chord).sample stage = ((models chord).model stage).integralSample :=
    (congrArg (fun source : GeometricApproximation => source.sample stage)
      (vectorOfFn_apply (fun chord => (models chord).geometric) chord)).trans
      ((models chord).geometric_sample stage)
  dsimp only [periodStreams, Coefficients.approximation]
  apply Prod.ext
  · apply congrArg Neg.neg
    unfold Coefficients.combine
    exact Purelib.Algebra.FiniteSum.Fin.sumFin_congr (fun chord => congrArg (coefficients.1.values chord * ·)
      (read chord))
  · unfold Coefficients.combine
    exact Purelib.Algebra.FiniteSum.Fin.sumFin_congr (fun chord => congrArg (coefficients.2.values chord * ·)
      (read chord))

/-- Construct the two original period matrices from the coherent chord refinements.

The rows are the supplied basis order and the columns are the actual pivot
order. Both names at each occurrence use the same cached chord views.
The dimension equality transports only the bounded pivot index.
-/
public def namedMatrices {size : Nat} (dimension : prepared.2.1.2.pivots.length = size)
    (coefficients : DependentVector prepared.PeriodCoefficients)
    (models : Vec (Vec RefinementProgram prepared.1.word.alphabet.count) size) :
    NamedMatrix size × NamedMatrix size :=
  let rows := vectorOfFn (fun differential : Fin size =>
    let chords := prepared.periodChordViews (models differential)
    vectorOfFn (fun index : Fin prepared.2.1.2.pivots.length =>
      let pair := prepared.periodStreams (coefficients.get index) chords
      (geometricNamed pair.1, geometricNamed pair.2)))
  (SquareMatrix.matrixOfFn (fun row column => (rows row (Fin.cast dimension.symm column)).1),
    SquareMatrix.matrixOfFn (fun row column => (rows row (Fin.cast dimension.symm column)).2))

/-- Each A/B entry keeps the exact oriented coherent name of its original weighted chord streams. -/
public theorem namedMatrices_entry {size : Nat} (dimension : prepared.2.1.2.pivots.length = size)
    (coefficients : DependentVector prepared.PeriodCoefficients)
    (models : Vec (Vec RefinementProgram prepared.1.word.alphabet.count) size)
    (differential cycle : Fin size) :
    let matrices := prepared.namedMatrices dimension coefficients models
    let pair := prepared.periodStreams (coefficients.get (Fin.cast dimension.symm cycle))
      (prepared.periodChordViews (models differential))
    (matrices.1 differential cycle, matrices.2 differential cycle) =
      (geometricNamed pair.1, geometricNamed pair.2) := by
  unfold namedMatrices
  dsimp only
  rw [SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]

end Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.CyclePreparation
