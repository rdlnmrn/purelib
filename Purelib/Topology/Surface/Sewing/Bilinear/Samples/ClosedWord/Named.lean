module

public import Purelib.Topology.Surface.Sewing.NamedPairing
public import Purelib.Approximation.Matrix.Operational.SampleBounds
public import Purelib.Topology.Surface.Sewing.Bilinear.Samples.ClosedWord.Periods
public import Purelib.Topology.Surface.Sewing.SewnEnergyBoundary.PeriodMatrix.Requests
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Topology.Polygon.Stokes.PairingComparison
import Purelib.Tactic.Ring

/-! # Named first-bilinear residuals from the retained paired cut -/

namespace Purelib.Topology.Surface.Sewing.Bilinear.Samples

open Purelib.Approximation.Matrix.Operational

open Purelib.Approximation.Rational.Budget
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (DependentVector)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Matrix.Operational.Named (NamedMatrix sampledMatrix)
open Purelib.Approximation.Matrix.Operational.Named.NamedMatrix (
  SampleBounds
  synchronizedPairingResidual
  synchronizedPairingResidual_sample
)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle symplecticPairing symplecticPairing_difference_bound)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnEnergyBoundary
  (sampleClosedCutMatrices namedMatrixComparisonScale prepareNamedMatrixComparison
    sampleClosedCutMatrices_named_at_selection)
open Purelib.Topology.Surface.Sewing.SewnEnergyCombination (EnergySurfaces)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)

variable {vertexCount faceCount dimension : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewnPatch faces} {localValues : Fin dimension → Fin faceCount → PrimitiveValues 3}

/-- The finite weight of entry errors in the oriented handle pairing. -/
private def pairingWeight (size : Nat) (magnitude : Rational) : Rational :=
  (size : Rational) ^ 2 * (32 * (magnitude + 1))

/-- A nonnegative magnitude gives a nonnegative finite pairing weight. -/
private theorem pairingWeight_nonnegative (size : Nat) {magnitude : Rational} (nonnegative : 0 ≤ magnitude) :
    0 ≤ pairingWeight size magnitude :=
  mul_nonneg_direct (sq_nonneg_direct _)
    (mul_nonneg_direct (by decide) (add_nonneg nonnegative (by decide)))

/-- The common squared entry request pays the original desired pairing error. -/
public def pairingEntryTarget (size : Nat) (magnitude target : Rational) : Rational :=
  min 1 (Weighted.allowance target (pairingWeight size magnitude))

/-- The common entry request is positive for every positive pairing request. -/
public theorem pairingEntryTarget_positive (size : Nat) {magnitude target : Rational}
    (nonnegative : 0 ≤ magnitude) (positive : 0 < target) :
    0 < pairingEntryTarget size magnitude target :=
  Fraction.Order.Basic.lt_min (by decide)
    (Weighted.allowance_positive positive (pairingWeight_nonnegative size nonnegative))

/-- Choose the stage that pays the accuracy of both original named period matrices. -/
public def prepareNamedPairingComparison
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (count : prepared.2.1.2.pivots.length = dimension)
    (weights : DependentVector prepared.PeriodCoefficients)
    (models : Vec (Vec RefinementProgram prepared.1.word.alphabet.count) dimension)
    (rates : Fin dimension → Fin prepared.1.word.alphabet.count → Rational)
    (bounds : SampleBounds (prepared.namedMatrices count weights models).1
      (prepared.namedMatrices count weights models).2)
    (floor : Nat) (target : Rational) (positive : 0 < target) :
    Search.Selection (namedMatrixComparisonScale prepared weights models rates) floor
      (pairingEntryTarget dimension bounds.magnitude target) :=
  prepareNamedMatrixComparison prepared weights models rates floor _
    (pairingEntryTarget_positive dimension bounds.magnitude_nonnegative positive)

/-- The actual paired cut area approximates the original synchronized first-bilinear residual.

The finite pair reads the cached basis at the very same stage used by
the named samples. The error allowance pays every original entry and
keeps the original orientation of both handle coordinates.
-/
public theorem namedPairing_area_accuracy (surfaces : EnergySurfaces patch localValues)
    (first last : Fin dimension) (sample : Samples (surfaces.get first) (surfaces.get last))
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (count : prepared.2.1.2.pivots.length = dimension)
    {reading : prepared.2.2.PrimitiveSample sample.values} (rows : prepared.2.2.IncrementRows reading)
    (weights : DependentVector prepared.PeriodCoefficients)
    (models : Vec (Vec RefinementProgram prepared.1.word.alphabet.count) dimension)
    (rates : Fin dimension → Fin prepared.1.word.alphabet.count → Rational)
    (bounds : SampleBounds (prepared.namedMatrices count weights models).1
      (prepared.namedMatrices count weights models).2)
    {floor stage : Nat} {target : Rational} (positive : 0 < target)
    (selection : Search.Selection (namedMatrixComparisonScale prepared weights models rates) floor
      (pairingEntryTarget dimension bounds.magnitude target))
    (later : selection.stage ≤ stage)
    (paid : ∀ basis chord, let path := prepared.2.2.1.val.cycles chord
      let sewn := (surfaces.get basis).sewn
      normSq ((sewn.values path.finish - sewn.values path.start) -
        (((models basis) chord).model stage).integralSample) ≤ quarterRadius (rates basis chord) stage) :
    let names := prepared.namedMatrices count weights models
    normSq (rows.area prepared.2.1 -
      (synchronizedPairingResidual names.1 names.2 first last).sample stage) ≤ target := by
  intro names
  let finite := sampleClosedCutMatrices surfaces prepared count
  let requested := pairingEntryTarget dimension bounds.magnitude target
  have entries (basis cycle : Fin dimension) :=
    sampleClosedCutMatrices_named_at_selection surfaces prepared count weights models rates selection later basis
      cycle (paid basis)
  have errPositive : 0 < requested := pairingEntryTarget_positive dimension bounds.magnitude_nonnegative positive
  have small : requested ≤ 1 := Fraction.Order.Basic.min_le_left _ _
  have area : rows.area prepared.2.1 = symplecticPairing finite.1 finite.2 first last :=
    area_eq_sampleClosedCutMatrices surfaces first last sample prepared count rows
  have sampleRead := synchronizedPairingResidual_sample names.1 names.2 first last stage
  have diff := symplecticPairing_difference_bound (sampledMatrix names.1 stage) (sampledMatrix names.2 stage)
    finite.1 finite.2 bounds.magnitude_nonnegative errPositive.le small (bounds.a_bounded stage)
    (bounds.b_bounded stage) (fun basis cycle => (entries basis cycle).1.le)
    (fun basis cycle => (entries basis cycle).2.le) first last
  have payment : pairingWeight dimension bounds.magnitude * requested ≤ target :=
    (mul_le_mul_of_nonneg_left_direct (Fraction.Order.Basic.min_le_right _ _)
      (pairingWeight_nonnegative dimension bounds.magnitude_nonnegative)).trans
      (Weighted.mul_allowance_le positive.le (pairingWeight_nonnegative dimension bounds.magnitude_nonnegative))
  calc
    _ = normSq (symplecticPairing finite.1 finite.2 first last -
        symplecticPairing (sampledMatrix names.1 stage) (sampledMatrix names.2 stage) first last) :=
      congrArg₂ (fun first last => normSq (first - last)) area sampleRead
    _ ≤ _ := diff.trans ((by unfold pairingWeight; ring1 :
      (dimension : Rational) ^ 2 * (32 * (bounds.magnitude + 1) * requested) =
        pairingWeight dimension bounds.magnitude * requested).trans_le payment)

end Purelib.Topology.Surface.Sewing.Bilinear.Samples
