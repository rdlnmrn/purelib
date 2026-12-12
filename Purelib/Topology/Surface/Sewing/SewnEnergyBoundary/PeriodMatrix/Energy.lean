module

import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Approximation.Matrix.Operational.SampleBounds
public import Purelib.Integration.Readings.RawEnergyPerturbation
public import Purelib.Topology.Surface.Sewing.SewnEnergyBoundary.PeriodMatrix.Requests
import Purelib.Data.Gaussian.Norm.Basic

/-! # The signed cut energy of the original named period matrices -/

namespace Purelib.Topology.Surface.Sewing.SewnEnergyBoundary

open Purelib.Approximation.Matrix.Operational

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector unnormalizedEnergyForm)
open Purelib.Approximation.Matrix.Operational.Named (NamedMatrix sampledMatrix)
open Purelib.Approximation.Matrix.Operational.Named.NamedMatrix (SampleBounds)
open Purelib.Integration.Readings.RawEnergyPerturbation
  (rawEnergyMatrixTarget rawEnergyMatrixTarget_positive raw_energy_sub_selected_allowance_le)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnEnergyCombination (EnergySurfaces combinedValues)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)

variable {vertexCount faceCount dimension : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewnPatch faces} {localValues : Fin dimension → Fin faceCount → PrimitiveValues 3}

/-- Convert a signed-energy allowance into one selected entrywise period request.

The magnitude comes from the actual canonical sampling names. The same
entrywise request is used for every original basis and both signed handles.
-/
public def prepareNamedEnergyComparison
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (count : prepared.2.1.2.pivots.length = dimension)
    (weights : DependentVector prepared.PeriodCoefficients)
    (models : Vec (Vec RefinementProgram prepared.1.word.alphabet.count) dimension)
    (rates : Fin dimension → Fin prepared.1.word.alphabet.count → Rational)
    (bounds : SampleBounds (prepared.namedMatrices count weights models).1
      (prepared.namedMatrices count weights models).2)
    (floor : Nat) (allowance : Rational) (positive : 0 < allowance) :
    Search.Selection (namedMatrixComparisonScale prepared weights models rates) floor
      (rawEnergyMatrixTarget dimension bounds.magnitude allowance) :=
  prepareNamedMatrixComparison prepared weights models rates floor _
    (rawEnergyMatrixTarget_positive dimension bounds.magnitude_nonnegative positive)

/-- Transfer the actual signed area to the named matrix form at a common paid stage.

The signed area reads the homogeneous combination of the same sewn basis
used for the finite matrices. The surrounding geometric comparison is
charged in the original chord order. The resulting loss is homogeneous
in the original coefficient quadrance.
-/
public theorem namedMatrixEnergy_lower_at_selection (surfaces : EnergySurfaces patch localValues)
    (coefficients : GaussianVector dimension)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (count : prepared.2.1.2.pivots.length = dimension)
    {reading : prepared.2.2.PrimitiveSample (combinedValues surfaces coefficients)}
    (rows : prepared.2.2.IncrementRows reading)
    (weights : DependentVector prepared.PeriodCoefficients)
    (models : Vec (Vec RefinementProgram prepared.1.word.alphabet.count) dimension)
    (rates : Fin dimension → Fin prepared.1.word.alphabet.count → Rational)
    (bounds : SampleBounds (prepared.namedMatrices count weights models).1
      (prepared.namedMatrices count weights models).2)
    {floor stage : Nat} {allowance : Rational} (positive : 0 < allowance)
    (selection : Search.Selection (namedMatrixComparisonScale prepared weights models rates) floor
      (rawEnergyMatrixTarget dimension bounds.magnitude allowance))
    (later : selection.stage ≤ stage)
    (paid : ∀ basis chord, let path := prepared.2.2.1.val.cycles chord
      let sewn := (surfaces.get basis).sewn
      normSq ((sewn.values path.finish - sewn.values path.start) -
        (((models basis) chord).model stage).integralSample) ≤ quarterRadius (rates basis chord) stage) :
    let names := prepared.namedMatrices count weights models
    (rows.area prepared.2.1).im / 2 - allowance * sumFin (fun index => normSq (coefficients index)) ≤
      unnormalizedEnergyForm coefficients (sampledMatrix names.1 stage) (sampledMatrix names.2 stage) := by
  intro names
  let finite := sampleClosedCutMatrices surfaces prepared count
  have close (basis cycle : Fin dimension) :=
    sampleClosedCutMatrices_named_at_selection surfaces prepared count weights models rates selection later basis
      cycle (paid basis)
  have area := sampleClosedCutMatrices_energy surfaces coefficients prepared count rows
  let quadrance := sumFin (fun index => normSq (coefficients index))
  calc
    _ = unnormalizedEnergyForm coefficients finite.1 finite.2 - allowance * quadrance :=
      congrArg (· - allowance * quadrance) area.symm
    _ ≤ _ := raw_energy_sub_selected_allowance_le coefficients (sampledMatrix names.1 stage)
      (sampledMatrix names.2 stage) finite.1 finite.2 bounds.magnitude_nonnegative positive
      (bounds.a_bounded stage) (bounds.b_bounded stage)
      (fun basis cycle => (close basis cycle).1.le) (fun basis cycle => (close basis cycle).2.le)

end Purelib.Topology.Surface.Sewing.SewnEnergyBoundary
