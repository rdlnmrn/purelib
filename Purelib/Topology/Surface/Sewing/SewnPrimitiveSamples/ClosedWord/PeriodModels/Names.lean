module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ClosedWord.PeriodModels
public import Purelib.Topology.Surface.Cut.ClosedCycles.Periods
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Sequence.Sampling
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Topology.Surface.Sewing.CutCycleChains
import Purelib.Tactic.Ring

/-! # Quarter-radius comparison to named samples of the original signed handles -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_add_scales quarterRadius_mul quarterRadius_scale_mono)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_two)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (add_le_add_direct mul_le_mul_of_nonneg_left_direct)
open Purelib.Data.Vector (DependentVector)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Matrix.Operational.Named (geometricNamed sampledMatrix sampledMatrix_apply)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewnPatch faces} {localValues : Fin faceCount → PrimitiveValues 3}

/-- The canonical witness of a geometric name pays the same-index original stream error. -/
private theorem namedWitness_bound (stream : GeometricApproximation) (stage : Nat) :
    normSq ((Name.Sampling.approximation (geometricNamed stream).name).sample stage - stream.sample stage) ≤
      quarterRadius (max stream.errorScale 1) stage := by
  have close := stream.toApproximation.witness_sample_close stage
  change normSq ((Name.Sampling.approximation (geometricNamed stream).name).sample stage - stream.sample stage) ≤
    max (quarterRadius stream.errorScale stage) (quarterRadius 1 stage) at close
  exact close.trans (Fraction.Order.Basic.max_le
    (quarterRadius_scale_mono (Fraction.Order.Basic.le_max_left _ _) stage)
    (quarterRadius_scale_mono (Fraction.Order.Basic.le_max_right _ _) stage))

/-- An original model comparison and the canonical witness comparison pay one common squared error. -/
private theorem compareNamedWitness (reading : Canonical) (stream : GeometricApproximation) (stage : Nat)
    {scale : Rational} (paid : normSq (reading - stream.sample stage) ≤ quarterRadius scale stage) :
    normSq (reading - (Name.Sampling.approximation (geometricNamed stream).name).sample stage) ≤
      quarterRadius (2 * (scale + max stream.errorScale 1)) stage := by
  let value := (Name.Sampling.approximation (geometricNamed stream).name).sample stage
  have split : reading - value = (reading - stream.sample stage) - (value - stream.sample stage) := by ring1
  rw [split]
  exact ((normSq_sub_le_two _ _).trans (mul_le_mul_of_nonneg_left_direct
    (add_le_add_direct paid (namedWitness_bound stream stage)) (by decide))).trans_eq (by
    rw [quarterRadius_add_scales, mul_comm (2 : Rational), quarterRadius_mul]
    exact congrArg (fun value => quarterRadius value stage) (mul_comm _ _))

/-- Finite signed handle samples approximate both actual coherent matrix entries at the common paid stage.

Each input chord comparison is on the exact model of the same original
chord and the same cached sewn primitive endpoints. The retained
coefficients charge those errors in original pivot order. The displayed
bound also pays the canonical named witness chosen at the common index.
-/
public theorem closedCutNamedMatrices_bound (sample : CachedSample patch localValues)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    {reading : prepared.2.2.PrimitiveSample sample.energyValues}
    (rows : prepared.2.2.IncrementRows reading) {size : Nat}
    (dimension : prepared.2.1.2.pivots.length = size)
    (coefficients : DependentVector prepared.PeriodCoefficients)
    (models : Vec (Vec RefinementProgram prepared.1.word.alphabet.count) size)
    (differential cycle : Fin size) (stage : Nat) (scales : Fin prepared.1.word.alphabet.count → Rational)
    (paid : ∀ chord, let path := prepared.2.2.1.val.cycles chord
      normSq ((sample.sewn.values path.finish - sample.sewn.values path.start) -
        (((models differential) chord).model stage).integralSample) ≤ quarterRadius (scales chord) stage) :
    let index := Fin.cast dimension.symm cycle
    let weights := coefficients.get index
    let streams := prepared.periodStreams weights (prepared.periodChordViews (models differential))
    let matrices := prepared.namedMatrices dimension coefficients models
    let readings := (sample.closedCutPeriodsOfRows prepared rows).val index
    normSq (readings.1 - sampledMatrix matrices.1 stage differential cycle) ≤
      quarterRadius (2 * (weights.1.charge scales + max streams.1.errorScale 1)) stage ∧
    normSq (readings.2 - sampledMatrix matrices.2 stage differential cycle) ≤
      quarterRadius (2 * (weights.2.charge scales + max streams.2.errorScale 1)) stage := by
  intro index weights streams matrices readings
  let terms := models differential
  have modelBound := sample.closedCutPeriods_model_bound prepared rows index weights.1 weights.2 terms stage
    (fun chord => quarterRadius (scales chord) stage) paid
  let centers := fun chord : Fin prepared.1.word.alphabet.count => ((terms chord).model stage).integralSample
  have streamRead := prepared.periodStreams_samples weights terms stage
  have firstStream : streams.1.sample stage = -(weights.1.combine centers) := congrArg Prod.fst streamRead
  have lastStream : streams.2.sample stage = weights.2.combine centers := congrArg Prod.snd streamRead
  have names := prepared.namedMatrices_entry dimension coefficients models differential cycle
  have firstName : matrices.1 differential cycle = geometricNamed streams.1 := congrArg Prod.fst names
  have lastName : matrices.2 differential cycle = geometricNamed streams.2 := congrArg Prod.snd names
  constructor
  · rw [sampledMatrix_apply, firstName]
    apply compareNamedWitness readings.1 streams.1 stage (scale := weights.1.charge scales)
    rw [firstStream]
    exact modelBound.1.trans_eq (weights.1.charge_quarter scales stage)
  · rw [sampledMatrix_apply, lastName]
    apply compareNamedWitness readings.2 streams.2 stage (scale := weights.2.charge scales)
    rw [lastStream]
    exact modelBound.2.trans_eq (weights.2.charge_quarter scales stage)

end Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample
