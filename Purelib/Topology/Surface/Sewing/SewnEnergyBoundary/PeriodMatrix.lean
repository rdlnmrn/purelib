module

public import Purelib.Topology.Surface.Sewing.SewnEnergyBoundary.Periods
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ClosedWord.PeriodModels.Names
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Matrix.Basic

/-! # Finite and named periods of the same sewn basis samples -/

namespace Purelib.Topology.Surface.Sewing.SewnEnergyBoundary

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianMatrix GaussianVector unnormalizedEnergyForm)
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.Approximation.Matrix.Operational.Named (sampledMatrix)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnEnergyCombination (EnergySurfaces combinedValues)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)

variable {vertexCount faceCount dimension : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewnPatch faces} {localValues : Fin dimension → Fin faceCount → PrimitiveValues 3}

/-- Materialize both finite A/B matrices from the original sewn basis samples.

Each basis sample prepares its retained closed-cut period bank once. Both
matrices read the same banks in the order of the saved pivots.
-/
public def sampleClosedCutMatrices (surfaces : EnergySurfaces patch localValues)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (count : prepared.2.1.2.pivots.length = dimension) : GaussianMatrix dimension × GaussianMatrix dimension :=
  let banks : Vec (Vec (Canonical × Canonical) prepared.2.1.2.pivots.length) dimension :=
    vectorOfFn fun basis => ((surfaces.get basis).sampleClosedCutPeriods prepared).val
  (matrixOfFn fun basis cycle => (banks basis (Fin.cast count.symm cycle)).1,
    matrixOfFn fun basis cycle => (banks basis (Fin.cast count.symm cycle)).2)

/-- Both matrix entries read the same saved period bank at the original pivot position. -/
public theorem sampleClosedCutMatrices_entry (surfaces : EnergySurfaces patch localValues)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (count : prepared.2.1.2.pivots.length = dimension) (basis cycle : Fin dimension) :
    let matrices := sampleClosedCutMatrices surfaces prepared count
    (matrices.1 basis cycle, matrices.2 basis cycle) =
      ((surfaces.get basis).sampleClosedCutPeriods prepared).val (Fin.cast count.symm cycle) := by
  let bank (row : Fin dimension) := ((surfaces.get row).sampleClosedCutPeriods prepared).val
  let banks := vectorOfFn bank
  let pivot (column : Fin dimension) := Fin.cast count.symm column
  let first (row column : Fin dimension) := (banks row (pivot column)).1
  let last (row column : Fin dimension) := (banks row (pivot column)).2
  change (matrixOfFn first basis cycle, matrixOfFn last basis cycle) = bank basis (pivot cycle)
  have read := congrArg (fun values : Vec (Canonical × Canonical) prepared.2.1.2.pivots.length =>
    values (pivot cycle)) (vectorOfFn_apply bank basis)
  exact Prod.ext ((matrixOfFn_apply first basis cycle).trans (congrArg Prod.fst read))
    ((matrixOfFn_apply last basis cycle).trans (congrArg Prod.snd read))

/-- The finite matrix form reads the signed area of the homogeneous sample on the same cut. -/
public theorem sampleClosedCutMatrices_energy (surfaces : EnergySurfaces patch localValues)
    (coefficients : GaussianVector dimension)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (count : prepared.2.1.2.pivots.length = dimension)
    {reading : prepared.2.2.PrimitiveSample (combinedValues surfaces coefficients)}
    (rows : prepared.2.2.IncrementRows reading) :
    let matrices := sampleClosedCutMatrices surfaces prepared count
    unnormalizedEnergyForm coefficients matrices.1 matrices.2 = (rows.area prepared.2.1).im / 2 := by
  intro matrices
  have read (basis cycle : Fin dimension) :=
    (sampleClosedCutMatrices_entry surfaces prepared count basis cycle).trans
      (((surfaces.get basis).sampleClosedCutPeriods prepared).property (Fin.cast count.symm cycle))
  exact unnormalizedEnergyForm_eq_handleArea surfaces coefficients prepared count rows matrices.1 matrices.2
    (fun basis cycle => congrArg Prod.fst (read basis cycle))
    (fun basis cycle => congrArg Prod.snd (read basis cycle))

/-- Compare both finite matrix entries with their coherent names at the same stage.

The supplied payments compare each original chord model with exactly the
two sewn endpoints of its saved basis reading. Both handle errors retain
their own pivot weights and their own named-witness scale.
-/
public theorem sampleClosedCutMatrices_named_bound (surfaces : EnergySurfaces patch localValues)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (count : prepared.2.1.2.pivots.length = dimension)
    (coefficients : DependentVector prepared.PeriodCoefficients)
    (models : Vec (Vec RefinementProgram prepared.1.word.alphabet.count) dimension)
    (basis cycle : Fin dimension) (stage : Nat) (scales : Fin prepared.1.word.alphabet.count → Rational)
    (paid : ∀ chord, let path := prepared.2.2.1.val.cycles chord
      let sewn := (surfaces.get basis).sewn
      normSq ((sewn.values path.finish - sewn.values path.start) -
        (((models basis) chord).model stage).integralSample) ≤ quarterRadius (scales chord) stage) :
    let weights := coefficients.get (Fin.cast count.symm cycle)
    let streams := prepared.periodStreams weights (prepared.periodChordViews (models basis))
    let finite := sampleClosedCutMatrices surfaces prepared count
    let names := prepared.namedMatrices count coefficients models
    normSq (finite.1 basis cycle - sampledMatrix names.1 stage basis cycle) ≤
      quarterRadius (2 * (weights.1.charge scales + max streams.1.errorScale 1)) stage ∧
    normSq (finite.2 basis cycle - sampledMatrix names.2 stage basis cycle) ≤
      quarterRadius (2 * (weights.2.charge scales + max streams.2.errorScale 1)) stage := by
  intro weights streams finite names
  let sample := surfaces.get basis
  let reading := sample.closedCutSample prepared
  let rows := prepared.2.2.sampleIncrementRows reading
  let index := Fin.cast count.symm cycle
  have fromBank := (sample.sampleClosedCutPeriods prepared).property index
  have fromRows := (sample.closedCutPeriodsOfRows prepared rows).property index
  have matrixRead := (sampleClosedCutMatrices_entry surfaces prepared count basis cycle).trans
    (fromBank.trans fromRows.symm)
  have first : finite.1 basis cycle = ((sample.closedCutPeriodsOfRows prepared rows).val index).1 :=
    congrArg Prod.fst matrixRead
  have last : finite.2 basis cycle = ((sample.closedCutPeriodsOfRows prepared rows).val index).2 :=
    congrArg Prod.snd matrixRead
  rw [first, last]
  exact sample.closedCutNamedMatrices_bound prepared rows count coefficients models basis cycle stage scales paid

end Purelib.Topology.Surface.Sewing.SewnEnergyBoundary
