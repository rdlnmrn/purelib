module

import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodBank
public import Purelib.Riemann.Integration.ScalarTailLower.Action
import Purelib.Riemann.Periods.PeriodMatrix
public import Purelib.Riemann.Readings.CurveRawRequest
public import Purelib.Riemann.Integration.ScalarTailLower
public import Purelib.Riemann.Readings.TailSynchronizedEnergy
public import Purelib.Riemann.Readings.TailEnergyRadii
public import Purelib.Riemann.Periods.NormalizedCoefficients
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Integration.Energy.Prepared
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Hyperelliptic.Periods.Normalization.SynchronizedNormalization
import Purelib.LinearAlgebra.Gaussian.QuadraticForm
public import Purelib.Riemann.Readings.NamedMatrixActionBound
import Purelib.Riemann.Topology.PreparedObservationSurface
import Mathlib.Data.Nat.Basic
import Purelib.Curves.Hyperelliptic.Integration.Energy.Certificate
import Purelib.Curves.Hyperelliptic.Periods.Matrix.Positivity
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic
import Purelib.LinearAlgebra.Matrix.Rational.Budget
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse
import Purelib.Approximation.Matrix.PivotedScaledInverse
import Purelib.Riemann.Readings.NormalizedEnergyLower
import Purelib.Riemann.Readings.PreparedObservationCoercivity
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Vector.Basic
public import Purelib.Curves.Hyperelliptic.Integration.Observation.RawCoercivityCells
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Riemann.Readings.PreparedObservationBoxes
import Purelib.Riemann.Integration.RawActionLower
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Field
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Table.Basic
import Purelib.Approximation.Gaussian.Table.Request
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.Riemann.BilinearRelations.Certificate
import Purelib.Riemann.Integration.PreparedRefinementPrograms
public import Purelib.Riemann.Periods.CurveFirstBilinearRelation
import Purelib.Approximation.Gaussian.Enclosure.Ball.Basic
import Purelib.Approximation.Gaussian.Process.Basic

section

open Purelib

open Purelib.Data.Rat

open Purelib.LinearAlgebra.Gaussian

open Purelib.LinearAlgebra.Gaussian.Energy

open Purelib.Riemann.Integration

open Purelib.Riemann.Periods

open Purelib.Riemann.Readings

open Purelib.Riemann.Readings.NamedMatrixActionBound

public section

/-! Quantitative A-action separation on the actual corrected raw tail. -/
namespace Purelib.Curves.Hyperelliptic.Periods.Action.LowerBound

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Readings.NamedMatrixActionBound (UniformActionBound)
open Purelib.Riemann.Periods.PeriodMatrix (sampledMatrix)
open Purelib.Riemann.Readings.PreparedObservationCoercivity (coefficientNormSq)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodBank (PairedPeriodBank)
open Purelib.Riemann.Readings.CurveRawRequest.PairedPeriodBank (RawRequest)
open Purelib.LinearAlgebra.Gaussian.Energy (periodCombination)
open Purelib.Riemann.Integration.RawActionLower (a_action_lower)

variable {genus : Nat} {curve : Purelib.Curves.Hyperelliptic.Basic.HyperellipticCurve genus} {bank :
  Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodBank.PairedPeriodBank curve} {floor : Nat}
  (request : Purelib.Riemann.Readings.CurveRawRequest.PairedPeriodBank.RawRequest bank floor)

set_option genInjectivity false in
/-- Retain the B-sample bound and the resulting positive A-action constant on the same raw request. -/
structure ActionLower where
  /-- The retained uniform action bound on the same original raw B-period matrix. -/ bBound :
    NamedMatrixActionBound.UniformActionBound bank.periodData.bMatrix
  /-- The cached positive lower coefficient for the original raw A action. -/ lower : Fraction.Rational
  /-- The cached lower coefficient is the original coercivity bound squared divided by the retained B-action scale. -/
    lower_eq : lower = request.lower ^ 2 / bBound.scale
  /-- The cached A-action lower coefficient is strictly positive. -/ positive : 0 < lower

constructive_injectivity ActionLower

namespace ActionLower

/-- Retain the original B-action bound and derive the positive A-action coefficient on this exact raw request. -/
@[expose] def build : Curves.Hyperelliptic.Periods.Action.LowerBound.ActionLower request :=
  let bBound := UniformActionBound.build bank.periodData.bMatrix
  ⟨bBound, request.lower ^ 2 / bBound.scale, rfl,
    Fraction.Order.Field.div_pos_direct
      (by
          simpa only [pow_two]
            using Fraction.Order.Arithmetic.mul_pos_direct request.lower_positive request.lower_positive)
      bBound.scale_positive⟩

variable {request} (bound : Purelib.Curves.Hyperelliptic.Periods.Action.LowerBound.ActionLower request)

/-- Every original raw A sample above the retained stage floor bounds coefficient norm from below by the cached positive
action coefficient. -/
theorem accurate (stage : Nat) (later : request.index ≤ stage) (coefficients :
  LinearAlgebra.Gaussian.Energy.GaussianVector genus) :
    bound.lower * PreparedObservationCoercivity.coefficientNormSq coefficients ≤
      PreparedObservationCoercivity.coefficientNormSq (Energy.periodCombination coefficients (PeriodMatrix.sampledMatrix
        bank.periodData.aMatrix stage)) := by
  rw [bound.lower_eq]
  exact RawActionLower.a_action_lower coefficients _ _ request.lower bound.bBound.scale
    request.lower_positive bound.bBound.scale_positive (request.accurate stage later coefficients)
    (bound.bBound.action_bound stage coefficients)

end ActionLower
end Purelib.Curves.Hyperelliptic.Periods.Action.LowerBound

end

section

open Purelib.LinearAlgebra.Gaussian

open Purelib.Curves

open Purelib.Data.Rat

open Purelib

open Purelib.Riemann

public section

/-! Separated geometric cells with both a homogeneous positive lower bound
and the raw tail upper bound. All density scaling uses the retained family's
computed energy; the boxes and denominator certificates remain unchanged. -/
namespace Purelib.Curves.Hyperelliptic.Integration.Observation.CurveRawCells
open Purelib.Data.Rat.Fraction.Order.Arithmetic

open Purelib.Curves.Hyperelliptic.Integration.Observation
open Purelib.Data.Rat.Fraction.Compatibility

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {bank :
  Meshes.PuncturedGrid.Paired.PeriodBank.PairedPeriodBank curve} {floor : Nat}
  (request : Readings.CurveRawRequest.PairedPeriodBank.RawRequest bank floor) (geometry :
    Topology.PreparedObservationSurface.ObservationBoxEnergy curve.polynomial genus)

set_option genInjectivity false in
/-- The energy and cells are cached; both bounds refer to that retained value.
The geometry is supplied once and may be shared across coefficient requests. -/
structure SurfaceWitness (coefficients : Energy.GaussianVector genus) where
  /-- The actual retained original surface cells. -/ values : Data.Vector
    (Energy.Prepared.PreparedEnergy.SurfaceCell curve coefficients) genus
  /-- The cached energy of those exact cells. -/ energy : Fraction.Rational
  /-- The cached energy equals the original surface-energy expression. -/ energy_eq : energy =
    Energy.Prepared.surfaceEnergy (fun index => values index)
  /-- The cached original energy is positive. -/ positive : 0 < energy
  /-- The original coefficient norm satisfies the retained homogeneous lower bound. -/ norm_lower : min geometry.lower
    request.lower * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients ≤ energy
  /-- The energy is bounded by the original request's norm allowance. -/ raw_upper : energy ≤ request.lower *
    Readings.PreparedObservationCoercivity.coefficientNormSq coefficients
  /-- The cells retain exactly the original geometric boxes. -/ boxes_eq : ∀ index, (values index).box =
    geometry.boxes.box index

constructive_injectivity SurfaceWitness

/-- Build the original separated surface cells for nonzero coefficients and retain their positive energy with the
homogeneous lower and raw upper bounds. -/
@[expose] def surfaceWitness (coefficients : Energy.GaussianVector genus)
    (nonzero : Energy.NonzeroGaussianVector coefficients) : SurfaceWitness request
      geometry coefficients := by
  let original := Topology.PreparedObservationSurface.ObservationBoxes.surfaceCells
    geometry.boxes coefficients Energy.Prepared.canonicalSurfaceFace
  let energy := Energy.Prepared.surfaceEnergy (fun index => original index)
  let target := request.lower * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients
  have normPositive := Readings.PreparedObservationCoercivity.coefficientNormSq_positive nonzero
  have energyPositive : 0 < energy := geometry.surfaceEnergy_positive coefficients nonzero _
  have targetPositive : 0 < target := mul_pos_direct request.lower_positive normPositive
  let factor := RawCoercivityCells.capFactor energy target
  have factorPositive : 0 < factor := RawCoercivityCells.capFactor_positive energyPositive targetPositive
  have factorBound : factor ≤ 1 := RawCoercivityCells.capFactor_le_one _ _
  let values := RawCoercivityCells.scaleSurfaceCells original factor factorPositive.le factorBound
  have total : Energy.Prepared.surfaceEnergy (fun index => values index) = min energy target
    :=
    (RawCoercivityCells.scaleSurfaceCells_energy original factor factorPositive.le factorBound).trans
      (RawCoercivityCells.capFactor_energy energyPositive target)
  refine
    { values := values
      energy := min energy target
      energy_eq := total.symm
      positive := Fraction.Order.Basic.lt_min energyPositive targetPositive
      norm_lower := ?_
      raw_upper := Fraction.Order.Basic.min_le_right _ _
      boxes_eq := ?_ }
  · apply Fraction.Order.Basic.le_min
    · exact (mul_le_mul_of_nonneg_right_direct (Fraction.Order.Basic.min_le_left _ _)
        normPositive.le).trans
        (geometry.lower_mul_coefficientNorm_le_surfaceEnergy coefficients _)
    · exact mul_le_mul_of_nonneg_right_direct (Fraction.Order.Basic.min_le_right _ _)
        normPositive.le
  · intro index
    exact (RawCoercivityCells.scaleSurfaceCells_box original factor factorPositive.le factorBound index).trans
      (Topology.PreparedObservationSurface.ObservationBoxes.surfaceCells_box
        geometry.boxes coefficients Energy.Prepared.canonicalSurfaceFace index)

namespace SurfaceWitness

variable {request geometry} {coefficients : Energy.GaussianVector genus}
  (witness : SurfaceWitness request geometry coefficients)

/-- Read the actual retained original surface cells. -/
@[expose] def cells : Fin genus → Energy.Prepared.PreparedEnergy.SurfaceCell curve
  coefficients := fun index => witness.values index

/-- The retained original cell energy is positive. -/
theorem energy_positive : 0 < Energy.Prepared.surfaceEnergy witness.cells := by
  change 0 < Energy.Prepared.surfaceEnergy (fun index => witness.values index)
  rw [← witness.energy_eq]
  exact witness.positive

/-- The retained cells occupy the exact original pairwise separated boxes. -/
theorem separated {left right : Fin genus} (different : left ≠ right) :
    (witness.cells left).box.Separated (witness.cells right).box := by
  change (witness.values left).box.Separated (witness.values right).box
  rw [witness.boxes_eq, witness.boxes_eq]
  exact geometry.boxes.box_separated different

/-- The minimum of the original geometric and observation lower bounds is positive. -/
theorem lower_positive : 0 < min geometry.lower request.lower :=
  Fraction.Order.Basic.lt_min geometry.lower_positive request.lower_positive

/-- The retained energy dominates the original coefficient norm times the shared lower bound. -/
theorem homogeneous_lower : min geometry.lower request.lower * Readings.PreparedObservationCoercivity.coefficientNormSq
  coefficients ≤
    Energy.Prepared.surfaceEnergy witness.cells := by
  change _ ≤ Energy.Prepared.surfaceEnergy (fun index => witness.values index)
  rw [← witness.energy_eq]
  exact witness.norm_lower

/-- Every sufficiently late original period sample bounds the retained cell energy from above. -/
theorem energy_le_raw (stage : Nat) (later : request.index ≤ stage) :
    Energy.Prepared.surfaceEnergy witness.cells ≤
      Energy.unnormalizedEnergyForm coefficients
      (Periods.PeriodMatrix.sampledMatrix bank.periodData.aMatrix stage) (Periods.PeriodMatrix.sampledMatrix
        bank.periodData.bMatrix stage) := by
  change Energy.Prepared.surfaceEnergy (fun index => witness.values index) ≤ _
  rw [← witness.energy_eq]
  exact witness.raw_upper.trans (request.accurate stage later coefficients)

/-- Retain the actual cell energy and nonnegative raw-energy remainder with an empty edge-pair list. -/
@[expose] def rawReduction (stage : Nat) (later : request.index ≤ stage) :
    Energy.Prepared.RawBoundaryReduction bank.periodData coefficients stage witness.cells
      where
  edgePairCount := 0
  edgePairValues := Fin.elim0
  remainder := Energy.unnormalizedEnergyForm coefficients
    (Periods.PeriodMatrix.sampledMatrix bank.periodData.aMatrix stage) (Periods.PeriodMatrix.sampledMatrix
      bank.periodData.bMatrix stage) - witness.energy
  remainder_nonnegative := sub_nonneg_direct (witness.raw_upper.trans
    (request.accurate stage later coefficients))
  raw_eq_decomposition := by
    rw [Energy.Prepared.pairedBoundarySum_zero]
    change _ = Energy.Prepared.surfaceEnergy (fun index => witness.values index) + 0 + _
    rw [← witness.energy_eq]
    ring1

/-- Use the retained surface lower bound to construct the original controlled reduction for the scaled coefficient
vector. -/
@[expose] def controlledReduction {stage : Nat} {vector : QuadraticForm.RationalVector genus}
    (witness : SurfaceWitness request geometry (Energy.scaledNormalizedCoefficients
      bank.periodData stage vector))
    (later : request.index ≤ stage) : Energy.Prepared.ControlledBoundaryReduction
      bank.periodData vector stage witness.cells :=
  Energy.Prepared.ControlledBoundaryReduction.ofSurfaceLower (witness.energy_le_raw stage
    later)

end SurfaceWitness
end Purelib.Curves.Hyperelliptic.Integration.Observation.CurveRawCells

end

section

open Purelib

open Purelib.Curves

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodBank

open Purelib.Curves.Hyperelliptic.Periods.Action.LowerBound

open Purelib.Riemann.Integration

open Purelib.Riemann.Periods

open Purelib.Riemann.Readings.CurveRawRequest

@[expose] public section

/-! Automatic canonical inverse-tail separation on the original corrected period owner. -/
namespace Purelib.Curves.Hyperelliptic.Periods.Normalization.CurveInverseTail.ActionLower

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Riemann.Integration.ScalarTailLower (ScalarTailLowerCertificate)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodBank (PairedPeriodBank)
open Purelib.Riemann.Readings.CurveRawRequest.PairedPeriodBank (RawRequest)
open Purelib.Curves.Hyperelliptic.Periods.Action.LowerBound (ActionLower)

variable {genus : Nat} {curve : HyperellipticCurve genus} {bank :
  PairedPeriodBank curve} {floor : Nat}
  {request : RawRequest bank floor} (bound :
    ActionLower request)

/-- Derive a positive inverse-scalar lower bound on the exact original corrected A-period tail.

The retained action coefficient and raw request stage control the canonical scaled inverse at every later original
sample. -/
def scalarTailLower : ScalarTailLower.ScalarTailLowerCertificate bank.periodData.aMatrix :=
  ScalarTailLowerCertificate.ofAction bank.periodData.aMatrix request.index bound.lower bound.positive
    bound.accurate

end Purelib.Curves.Hyperelliptic.Periods.Normalization.CurveInverseTail.ActionLower

namespace Purelib.Curves.Hyperelliptic.Periods.Normalization.CurveInverseTail.ClearGrid

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodBank (PairedPeriodBank)

/-- A curve alone computes the positive inverse clearance; no caller scan, pivot or anchor is required. -/
def curveInverseTail {genus : Nat} (curve : Hyperelliptic.Basic.HyperellipticCurve genus) :
    PeriodMatrix.ScalarTailSeparationCertificate (PairedPeriodBank.ofCurve curve).periodData.aMatrix :=
  let bank := PairedPeriodBank.ofCurve curve
  let raw := PairedPeriodBank.rawRequest bank 0
  let action := ActionLower.build raw
  (Curves.Hyperelliptic.Periods.Normalization.CurveInverseTail.ActionLower.scalarTailLower
    action).toScalarTailSeparationCertificate

end Purelib.Curves.Hyperelliptic.Periods.Normalization.CurveInverseTail.ClearGrid

end

section

public section

open Purelib

open Purelib.Curves.Hyperelliptic.Integration.Energy

open Purelib.Curves.Hyperelliptic.Integration.Energy.Prepared

open Purelib.Curves.Hyperelliptic.Periods.Normalization

open Purelib.Curves.Hyperelliptic.Periods.Normalization.CurveInverseTail

open Purelib.Data.Rat

open Purelib.LinearAlgebra.Gaussian

open Purelib.LinearAlgebra.Matrix.Inverse

open Purelib.Riemann.Periods

open Purelib.Riemann.Readings

/- The raw surface witness retains a positive normalized energy floor at
every index beyond the computed inverse anchor. -/
namespace Purelib.Curves.Hyperelliptic.Periods.Normalization.CurveNormalizedEnergy

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Periods.PeriodMatrix (geometricMatrixOfNamed sample_geometricMatrixOfNamed canonicalScaledInverse)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (RationalVector NonzeroVector)
open Purelib.Riemann.Readings.NamedMatrixActionBound (UniformActionBound)
open Purelib.Riemann.Topology.PreparedObservationSurface (ObservationBoxEnergy)
open Purelib.Riemann.Readings.PreparedObservationCoercivity (coefficientNormSq)
open Purelib.Curves.Hyperelliptic.Integration.Energy.Prepared (surfaceEnergy ControlledBoundaryReduction)
open Purelib.LinearAlgebra.Gaussian.Energy (gaussianVectorOfRational scaledNormalizedCoefficients)
open Purelib.Curves.Hyperelliptic.Integration.Energy.Certificate (synchronizedScaledInverse
  synchronizedNormalizedEnergyLower)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodBank (PairedPeriodBank)
open Purelib.Riemann.Readings.CurveRawRequest.PairedPeriodBank (RawRequest)
open Purelib.Curves.Hyperelliptic.Periods.Action.LowerBound (ActionLower)
open Purelib.Curves.Hyperelliptic.Integration.Observation.CurveRawCells (SurfaceWitness)
open Purelib.Data.Rat.Fraction.Compatibility
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Basic (normSq_pos)

variable {genus : Nat} {curve : HyperellipticCurve genus} {bank :
  PairedPeriodBank curve} {floor : Nat}
  (request : RawRequest bank floor) (geometry :
    ObservationBoxEnergy curve.polynomial genus)
  (aBound : UniformActionBound bank.periodData.aMatrix)

/-- The vector-independent positive coercivity constant shared by all nonzero rational directions. -/
@[expose] def uniformCoercivityConstant : Fraction.Rational :=
  min geometry.lower request.lower / aBound.scale

/-- The vector-independent coercivity constant is strictly positive. -/
theorem uniformCoercivityConstant_positive :
    0 < uniformCoercivityConstant request geometry aBound :=
  Fraction.Order.Field.div_pos_direct
    (Fraction.Order.Basic.lt_min geometry.lower_positive request.lower_positive)
    aBound.scale_positive

/-- The retained raw surface lower coefficient times the original embedded vector norm, divided by the A-action scale.
-/
@[expose] def normalizedFloor (vector : QuadraticForm.RationalVector genus) : Fraction.Rational :=
  min geometry.lower request.lower * PreparedObservationCoercivity.coefficientNormSq (Energy.gaussianVectorOfRational
    vector) / aBound.scale

/-- The per-vector normalized energy floor factors as the uniform coercivity constant times the embedded vector norm. -/
theorem normalizedFloor_eq_uniformCoercivityConstant_mul (vector : QuadraticForm.RationalVector genus) :
    normalizedFloor request geometry aBound vector =
      uniformCoercivityConstant request geometry aBound *
        PreparedObservationCoercivity.coefficientNormSq (Energy.gaussianVectorOfRational vector) := by
  unfold normalizedFloor uniformCoercivityConstant
  change (min geometry.lower request.lower *
      PreparedObservationCoercivity.coefficientNormSq (Energy.gaussianVectorOfRational vector)) *
      aBound.scale⁻¹ =
    (min geometry.lower request.lower * aBound.scale⁻¹) *
      PreparedObservationCoercivity.coefficientNormSq (Energy.gaussianVectorOfRational vector)
  ring1

/-- The retained normalized energy floor is strictly positive for an original nonzero rational vector. -/
theorem normalizedFloor_positive (vector : QuadraticForm.RationalVector genus) (nonzero : QuadraticForm.NonzeroVector
  vector) :
    0 < normalizedFloor request geometry aBound vector
      :=
  Fraction.Order.Field.div_pos_direct (Fraction.Order.Arithmetic.mul_pos_direct (Fraction.Order.Basic.lt_min
    geometry.lower_positive request.lower_positive)
    (NamedMatrixActionBound.embedded_norm_positive vector nonzero)) aBound.scale_positive

namespace ActionLower

variable {request geometry aBound} (action : ActionLower request)

/-- The original raw request stage is paid at the retained inverse-tail anchor. -/
theorem rawIndex_le_anchor : request.index ≤ (ActionLower.scalarTailLower
  action).toScalarTailSeparationCertificate.anchor := by
  have h := (ActionLower.scalarTailLower action).threshold_le_tailAnchor
  have hThresh : (ActionLower.scalarTailLower action).threshold = request.index := by
    unfold ActionLower.scalarTailLower
    exact Riemann.Integration.ScalarTailLower.ScalarTailLowerCertificate.ofAction_threshold ..
  rw [hThresh] at h
  exact h

/-- Every original synchronized inverse scalar is nonzero at or beyond the retained inverse anchor. -/
theorem scalar_nonzero (index : Nat)
    (later : (ActionLower.scalarTailLower action).toScalarTailSeparationCertificate.anchor ≤ index) :
    (Certificate.synchronizedScaledInverse bank.periodData index).scalar ≠ 0 := by
  have read := Purelib.Approximation.Matrix.PivotedScaledInverse.completeApproximation_sample
    (PeriodMatrix.geometricMatrixOfNamed bank.periodData.aMatrix) index
  rw [PeriodMatrix.sample_geometricMatrixOfNamed] at read
  have scalarRead : (PeriodMatrix.canonicalScaledInverse bank.periodData.aMatrix).scalar.sample index =
      (Certificate.synchronizedScaledInverse bank.periodData index).scalar := read.1
  rw [← scalarRead]
  exact (ActionLower.scalarTailLower action).toScalarTailSeparationCertificate.sample_nonzero_of_anchor_le index later

end ActionLower

namespace SurfaceWitness

variable {request geometry aBound} {index : Nat} {vector : RationalVector
  genus}
  (witness : SurfaceWitness request geometry
    (Purelib.LinearAlgebra.Gaussian.Energy.scaledNormalizedCoefficients bank.periodData index vector))

/-- The retained controlled boundary error is strictly below the original surface energy. -/
theorem controlled_error_lt (later : request.index ≤ index) :
    (witness.controlledReduction later).boundaryError < Prepared.surfaceEnergy witness.cells :=
  witness.energy_positive

/-- The original surface witness retains the computed normalized energy floor once the synchronized inverse scalar is
positive. -/
theorem normalized_energy_lower (later : request.index ≤ index)
    (scalarPositive : 0 < Data.Gaussian.Norm.Basic.normSq (Certificate.synchronizedScaledInverse
      bank.periodData index).scalar) :
    Curves.Hyperelliptic.Periods.Normalization.CurveNormalizedEnergy.normalizedFloor request geometry aBound vector ≤
      Purelib.Curves.Hyperelliptic.Integration.Energy.Certificate.synchronizedNormalizedEnergyLower bank.periodData
        index
        ((witness.controlledReduction later).effectiveCells
          (controlled_error_lt witness
          later)) := by
  unfold Certificate.synchronizedNormalizedEnergyLower
  rw [ControlledBoundaryReduction.cellEnergy_effectiveCells]
  change Curves.Hyperelliptic.Periods.Normalization.CurveNormalizedEnergy.normalizedFloor request geometry aBound vector
    ≤ (Prepared.surfaceEnergy witness.cells - 0) / _
  have zeroSub : Prepared.surfaceEnergy witness.cells - 0 = Prepared.surfaceEnergy witness.cells := by
    ring0
  rewrite [zeroSub]
  exact NamedMatrixActionBound.normalized_lower aBound (Certificate.synchronizedScaledInverse bank.periodData index)
    vector scalarPositive
    (min geometry.lower request.lower) (Fraction.Order.Basic.lt_min geometry.lower_positive request.lower_positive).le
    (Prepared.surfaceEnergy witness.cells) witness.homogeneous_lower

/-- Uniform quadratic coercivity: the synchronized normalized energy lower bound dominates the fixed
vector-independent constant times the embedded rational vector norm. -/
theorem uniform_energy_lower (later : request.index ≤ index)
    (scalarPositive : 0 < Data.Gaussian.Norm.Basic.normSq (Certificate.synchronizedScaledInverse
      bank.periodData index).scalar) :
    uniformCoercivityConstant request geometry aBound *
        PreparedObservationCoercivity.coefficientNormSq (Energy.gaussianVectorOfRational vector) ≤
      Purelib.Curves.Hyperelliptic.Integration.Energy.Certificate.synchronizedNormalizedEnergyLower bank.periodData
        index
        ((witness.controlledReduction later).effectiveCells
          (controlled_error_lt witness later)) := by
  rw [← normalizedFloor_eq_uniformCoercivityConstant_mul request geometry aBound vector]
  exact normalized_energy_lower witness later scalarPositive

end SurfaceWitness
end Purelib.Curves.Hyperelliptic.Periods.Normalization.CurveNormalizedEnergy

end

public section

open Purelib.LinearAlgebra.Gaussian

open Purelib.Curves

open Purelib.Data.Rat

open Purelib

open Purelib.Riemann

/- Automatic controlled normalized requests on the same retained raw period
bank as the inverse-tail certificate. -/
namespace Purelib.Curves.Hyperelliptic.Periods.Normalization.TailSchedule

open Purelib.Curves.Hyperelliptic.Periods.Normalization
open Purelib.Riemann.Readings.TailEnergyRadii

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {bank :
  Meshes.PuncturedGrid.Paired.PeriodBank.PairedPeriodBank curve} {floor : Nat}
  (request : Readings.CurveRawRequest.PairedPeriodBank.RawRequest bank floor) (action :
    Action.LowerBound.ActionLower request)
  (geometry : Topology.PreparedObservationSurface.ObservationBoxEnergy curve.polynomial genus)
  (aBound : Readings.NamedMatrixActionBound.UniformActionBound bank.periodData.aMatrix)

/-- Equality to the original action-derived tail, used only in certificates.
The executable schedule consumes the supplied physical tail. -/
@[expose, reducible] def SuppliedTailIdentity
    (inverseTail : Periods.PeriodMatrix.ScalarTailSeparationCertificate bank.periodData.aMatrix) : Prop :=
  inverseTail = (CurveInverseTail.ActionLower.scalarTailLower action).toScalarTailSeparationCertificate

/-- Construct the comparison radius and sample index from the supplied physical inverse tail and retained normalized
energy floor. -/
@[expose] def comparisonUsingTail (inverseTail : Periods.PeriodMatrix.ScalarTailSeparationCertificate
  bank.periodData.aMatrix)
    (vector : QuadraticForm.RationalVector genus) (nonzero :
      QuadraticForm.NonzeroVector vector)
    (target : Fraction.Rational) (positive : 0 < target) :
    Readings.TailSynchronizedEnergy.TailComparisonSchedule bank.periodData inverseTail
      vector nonzero target positive :=
  let energy := CurveNormalizedEnergy.normalizedFloor request geometry aBound vector
  let energyPositive := CurveNormalizedEnergy.normalizedFloor_positive request geometry aBound vector nonzero
  let radius := comparison vector energy
  let radiusPositive := comparison_positive vector energyPositive
  { radius := radius
    positive := radiusPositive
    sampleIndex := inverseTail.anchor +
      SynchronizedNormalization.tailSynchronizedSampleIndex bank.periodData inverseTail radius radiusPositive
    sampleIndex_eq := rfl }

/-- Retain the controlled normalized energy request on the supplied physical tail, using its exact identity with the
action-derived certificate. -/
@[expose] def requestUsingTail (inverseTail : Periods.PeriodMatrix.ScalarTailSeparationCertificate
  bank.periodData.aMatrix)
    (tailEq : SuppliedTailIdentity (request := request) (action := action) inverseTail)
    (vector : QuadraticForm.RationalVector genus) (nonzero :
      QuadraticForm.NonzeroVector vector)
    (target : Fraction.Rational) (positive : 0 < target) :
    Integration.Energy.Prepared.TailControlledRequestCertificate bank.periodData inverseTail
      vector nonzero target positive := open Purelib.Data in by
  let comparison := comparisonUsingTail (request := request) (geometry := geometry) (aBound := aBound) inverseTail
    vector nonzero target positive
  have anchor_le : inverseTail.anchor ≤ comparison.sampleIndex := Nat.le_add_right _ _
  have canonicalAnchor :
      (CurveInverseTail.ActionLower.scalarTailLower action).toScalarTailSeparationCertificate.anchor ≤
        comparison.sampleIndex := by
    rw [← tailEq]
    exact anchor_le
  have raw_le : request.index ≤ comparison.sampleIndex :=
    (CurveNormalizedEnergy.ActionLower.rawIndex_le_anchor action).trans canonicalAnchor
  have scalarNonzero := CurveNormalizedEnergy.ActionLower.scalar_nonzero action comparison.sampleIndex canonicalAnchor
  let coefficients := Energy.scaledNormalizedCoefficients bank.periodData comparison.sampleIndex
    vector
  let coefficientsNonzero := Energy.scaledNormalizedCoefficients_nonzero_of_scalar
    bank.periodData
    comparison.sampleIndex vector nonzero scalarNonzero
  let witness := Integration.Observation.CurveRawCells.surfaceWitness request geometry coefficients
    coefficientsNonzero
  let energy := CurveNormalizedEnergy.normalizedFloor request geometry aBound vector
  have energyPositive : 0 < energy := CurveNormalizedEnergy.normalizedFloor_positive request geometry aBound vector
    nonzero
  let radius := refinement vector energy target
  have radiusPositive : 0 < radius := refinement_positive vector energyPositive positive
  refine Readings.TailSynchronizedEnergy.TailControlledRequestCertificate.ofSchedule comparison radius radiusPositive
    (refinement_target vector energyPositive positive)
    (refinement_comparison vector energyPositive positive)
    genus witness.cells (witness.controlledReduction raw_le) (CurveNormalizedEnergy.SurfaceWitness.controlled_error_lt
      witness raw_le) ?_
  exact (budgets_lt_energy
    (Periods.PeriodMatrix.NormalizedPeriodData.ofScaledInverse bank.periodData inverseTail.toScaledInverseCertificate)
    vector energyPositive positive).trans_le
      (CurveNormalizedEnergy.SurfaceWitness.normalized_energy_lower (aBound := aBound) witness raw_le
        (Gaussian.Norm.Basic.normSq_pos scalarNonzero))

/-- Build a schedule on the actual retained inverse tail. Per-request
comparison construction reads its anchor and finite presentation; it does not
repeat scalarTailLower or its tail-separation construction. -/
@[expose] def tailScheduleSupplied
    (inverseTail : Periods.PeriodMatrix.ScalarTailSeparationCertificate bank.periodData.aMatrix)
    (tailEq : SuppliedTailIdentity (request := request) (action := action) inverseTail) :
    Readings.TailSynchronizedEnergy.TailControlledSchedule bank.periodData inverseTail where
  schedule := requestUsingTail (request := request) (action := action) (geometry := geometry) (aBound := aBound)
    inverseTail tailEq

/-- Build a comparison schedule on the action-derived tail for the supplied nonzero vector and positive target. -/
@[expose] def tailComparison (vector : QuadraticForm.RationalVector genus) (nonzero :
  QuadraticForm.NonzeroVector vector)
    (target : Fraction.Rational) (positive : 0 < target) :
    Readings.TailSynchronizedEnergy.TailComparisonSchedule bank.periodData (CurveInverseTail.ActionLower.scalarTailLower
      action).toScalarTailSeparationCertificate
      vector nonzero target positive :=
  let inverseTail := (CurveInverseTail.ActionLower.scalarTailLower action).toScalarTailSeparationCertificate
  comparisonUsingTail (request := request) (geometry := geometry) (aBound := aBound) inverseTail vector nonzero target
    positive

/-- Build a controlled normalized request on the retained action-derived tail for the supplied nonzero vector and
positive target. -/
@[expose] def tailRequest (vector : QuadraticForm.RationalVector genus) (nonzero :
  QuadraticForm.NonzeroVector vector)
    (target : Fraction.Rational) (positive : 0 < target) :
    Integration.Energy.Prepared.TailControlledRequestCertificate bank.periodData
      (CurveInverseTail.ActionLower.scalarTailLower action).toScalarTailSeparationCertificate
      vector nonzero target positive :=
  let inverseTail := (CurveInverseTail.ActionLower.scalarTailLower action).toScalarTailSeparationCertificate
  requestUsingTail (request := request) (action := action) (geometry := geometry) (aBound := aBound) inverseTail rfl
    vector nonzero target positive

/-- Retain the controlled request schedule on the original action-derived scalar tail. -/
@[expose] def tailSchedule : Readings.TailSynchronizedEnergy.TailControlledSchedule bank.periodData
    (CurveInverseTail.ActionLower.scalarTailLower action).toScalarTailSeparationCertificate :=
  let inverseTail := (CurveInverseTail.ActionLower.scalarTailLower action).toScalarTailSeparationCertificate
  tailScheduleSupplied (request := request) (action := action) (geometry := geometry) (aBound := aBound) inverseTail rfl

end Purelib.Curves.Hyperelliptic.Periods.Normalization.TailSchedule

end

end

section

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired

open Purelib.Approximation

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix

open Purelib.Riemann

public section

/-! Retained finite period acquisition and normalization on the same cycle,
raw-program and inverse owners. A tail presentation retains its actual scalar
source and equivalence; it is not identified with the canonical presentation. -/
namespace Purelib.Curves.Hyperelliptic.Periods.PreparedNormalization

open Purelib.Riemann.Periods.PeriodMatrix

open Purelib.Riemann.Integration.PreparedRefinementPrograms (PeriodCycleBasis)
open Purelib.Riemann.Readings.CurveRawRequest.PairedPeriodBank (RawRequest rawRequest)

open Purelib.Riemann.Topology.PreparedObservationSurface (ObservationBoxEnergy)
open Purelib.Riemann.Readings.NamedMatrixActionBound (UniformActionBound)

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus}

/-- Exact equality of the retained raw period parent with the supplied original period data. -/
@[expose, reducible] def RawParentEq (data raw : PeriodData curve) : Prop := raw = data
/-- Exact equality of the retained inverse parent with the supplied original inverse certificate. -/
@[expose, reducible] def InverseParentEq {data : PeriodData curve}
    (inverse parent : ScaledInverseCertificate data.aMatrix) : Prop := parent = inverse
/-- Exact equality to normalization of the original period data by its supplied inverse. -/
@[expose, reducible] def NormalizedParentEq (data : PeriodData curve)
    (inverse : ScaledInverseCertificate data.aMatrix) (normalized : NormalizedPeriodData curve) : Prop :=
  normalized = NormalizedPeriodData.ofScaledInverse data inverse
/-- Exact equality of a retained matrix with its supplied original matrix. -/
@[expose, reducible] def MatrixParentEq (matrix parent : NamedMatrix genus) : Prop := parent = matrix
/-- Exact equality of a retained coherent name with its supplied original name. -/
@[expose, reducible] def NameParentEq (name parent : CoherentNamed) : Prop := parent = name
/-- Exact equality of the retained omega matrix with the original normalized period matrix. -/
@[expose, reducible] def OmegaParentEq (normalized : NormalizedPeriodData curve) (omega : NamedMatrix genus) : Prop :=
  omega = normalized.omega
/-- Exact equality of the retained channel table with the original normalized omega table. -/
@[expose, reducible] def TableParentEq (normalized : NormalizedPeriodData curve)
    (table : Gaussian.Table.Basic.ChannelTable) : Prop := table = normalized.omegaTable

set_option genInjectivity false in
/-- Retained original raw period data, supplied inverse certificate, period matrices, scalar, and adjugate for
`Normalization`. -/
structure NormalizationParents (data : PeriodData curve) where
  /-- The retained original raw period data. -/
  raw : PeriodData curve
  /-- The retained original supplied inverse certificate. -/
  inverseParent : ScaledInverseCertificate data.aMatrix
  /-- The retained original a-period matrix. -/
  a : NamedMatrix genus
  /-- The retained original b-period matrix. -/
  b : NamedMatrix genus
  /-- The retained original inverse scalar name. -/
  scalar : CoherentNamed
  /-- The retained original inverse adjugate matrix. -/
  adjugate : NamedMatrix genus

set_option genInjectivity false in
/-- Cached shared reciprocal, adjugate-times-b product, normalized period data, omega matrix, and channel table for
`Normalization`. -/
structure NormalizationOutputs (curve : Basic.HyperellipticCurve genus) where
  /-- The retained shared reciprocal of the original inverse scalar. -/
  reciprocal : CoherentNamed
  /-- The retained shared product of the retained adjugate and b-matrix. -/
  numerator : NamedMatrix genus
  /-- The retained normalized period data on the same original raw and inverse parents. -/
  normalized : NormalizedPeriodData curve
  /-- The retained cached normalized period matrix. -/
  omega : NamedMatrix genus
  /-- The retained cached channel table for the retained omega matrix. -/
  table : Gaussian.Table.Basic.ChannelTable

set_option genInjectivity false in
/-- Exact specification equalities linking `NormalizationParents` to the supplied original period data and inverse. -/
structure NormalizationParentLaws {data : PeriodData curve}
    (inverse : ScaledInverseCertificate data.aMatrix)
    (parents : NormalizationParents data) : Prop where
  /-- The cached raw period data has its exact original specification. -/
  raw_eq : RawParentEq data parents.raw
  /-- The cached supplied inverse certificate has its exact original specification. -/
  inverse_eq : InverseParentEq inverse parents.inverseParent
  /-- The cached a-period matrix has its exact original specification. -/
  a_eq : MatrixParentEq data.aMatrix parents.a
  /-- The cached b-period matrix has its exact original specification. -/
  b_eq : MatrixParentEq data.bMatrix parents.b
  /-- The cached inverse scalar name has its exact original specification. -/
  scalar_eq : NameParentEq inverse.scalar parents.scalar
  /-- The cached adjugate matrix has its exact original specification. -/
  adjugate_eq : MatrixParentEq inverse.adjugate parents.adjugate

set_option genInjectivity false in
/-- Exact specification equalities linking `NormalizationOutputs` to the retained parents and original inverse. -/
structure NormalizationOutputLaws {data : PeriodData curve}
    (inverse : ScaledInverseCertificate data.aMatrix)
    (parents : NormalizationParents data)
    (outputs : NormalizationOutputs curve) : Prop where
  /-- The cached reciprocal scalar has its exact original specification. -/
  reciprocal_eq : NameParentEq (inverseScalar inverse) outputs.reciprocal
  /-- The cached adjugate-times-b product has its exact original specification. -/
  numerator_eq : MatrixParentEq (matrixMul parents.adjugate parents.b) outputs.numerator
  /-- The cached normalized parent data has its exact original specification. -/
  normalized_eq : NormalizedParentEq data inverse outputs.normalized
  /-- The cached omega matrix has its exact original specification. -/
  omega_eq : OmegaParentEq outputs.normalized outputs.omega
  /-- The cached omega channel table has its exact original specification. -/
  table_eq : TableParentEq outputs.normalized outputs.table

set_option genInjectivity false in
/-- Physical original parents and the named finite calculations are cached
with exact specification equalities. No independent cycle or inverse is chosen. -/
structure Normalization (data : PeriodData curve)
    (inverse : ScaledInverseCertificate data.aMatrix) where
  /-- Retained original raw period data, inverse certificate, matrices, scalar, and adjugate. -/
  parents : NormalizationParents data
  /-- Cached shared reciprocal, numerator product, normalized data, omega matrix, and channel table. -/
  outputs : NormalizationOutputs curve
  /-- Exact parent specification equalities for this normalization. -/
  parentLaws : NormalizationParentLaws inverse parents
  /-- Exact output specification equalities for this normalization. -/
  outputLaws : NormalizationOutputLaws inverse parents outputs

constructive_injectivity Normalization

namespace Normalization

/-- The shared factors are evaluated once and used by every normalized entry. -/
@[expose] def realize (data : PeriodData curve) (inverse : ScaledInverseCertificate data.aMatrix) :
    Normalization data inverse :=
  let a := data.aMatrix
  let b := data.bMatrix
  let scalar := ScaledInverseCertificate.scalar (matrix := a) inverse
  let adjugate := ScaledInverseCertificate.adjugate (matrix := a) inverse
  let reciprocal := Gaussian.Name.Coherent.CoherentNamed.div
    (Gaussian.Name.Coherent.CoherentNamed.Coherence.exact 1) scalar (ScaledInverseCertificate.scalarApart (matrix := a)
      inverse)
  let numerator := matrixMul adjugate b
  let normalized : NormalizedPeriodData curve :=
    { toPeriodData := data, aInverse := inverse }
  let omega := SquareMatrix.matrixOfFn fun row column =>
    Gaussian.Name.Coherent.CoherentNamed.mul (numerator row column) reciprocal
  let table : Gaussian.Table.Basic.ChannelTable := ⟨PeriodData.matrixChannels omega⟩
  { parents :=
      { raw := data
        inverseParent := inverse
        a := a
        b := b
        scalar := scalar
        adjugate := adjugate }
    outputs :=
      { reciprocal := reciprocal
        numerator := numerator
        normalized := normalized
        omega := omega
        table := table }
    parentLaws :=
      { raw_eq := rfl
        inverse_eq := rfl
        a_eq := rfl
        b_eq := rfl
        scalar_eq := rfl
        adjugate_eq := rfl }
    outputLaws :=
      { reciprocal_eq := rfl
        numerator_eq := rfl
        normalized_eq := rfl
        omega_eq := rfl
        table_eq := rfl } }

variable {data : PeriodData curve} {inverse : ScaledInverseCertificate data.aMatrix}
    (owner : Normalization data inverse)

/-- The retained original raw period data. -/
abbrev raw : PeriodData curve := owner.parents.raw

/-- The cached raw period data has its exact original specification. -/
theorem raw_eq : RawParentEq data owner.raw := owner.parentLaws.raw_eq

/-- The retained original supplied inverse certificate. -/
abbrev inverseParent : ScaledInverseCertificate data.aMatrix := owner.parents.inverseParent

/-- The cached supplied inverse certificate has its exact original specification. -/
theorem inverse_eq : InverseParentEq inverse owner.inverseParent := owner.parentLaws.inverse_eq

/-- The retained original a-period matrix. -/
abbrev a : NamedMatrix genus := owner.parents.a

/-- The cached a-period matrix has its exact original specification. -/
theorem a_eq : MatrixParentEq data.aMatrix owner.a := owner.parentLaws.a_eq

/-- The retained original b-period matrix. -/
abbrev b : NamedMatrix genus := owner.parents.b

/-- The cached b-period matrix has its exact original specification. -/
theorem b_eq : MatrixParentEq data.bMatrix owner.b := owner.parentLaws.b_eq

/-- The retained original inverse scalar name. -/
abbrev scalar : CoherentNamed := owner.parents.scalar

/-- The cached inverse scalar name has its exact original specification. -/
theorem scalar_eq : NameParentEq inverse.scalar owner.scalar := owner.parentLaws.scalar_eq

/-- The retained original inverse adjugate matrix. -/
abbrev adjugate : NamedMatrix genus := owner.parents.adjugate

/-- The cached adjugate matrix has its exact original specification. -/
theorem adjugate_eq : MatrixParentEq inverse.adjugate owner.adjugate := owner.parentLaws.adjugate_eq

/-- The retained shared reciprocal of the original inverse scalar. -/
abbrev reciprocal : CoherentNamed := owner.outputs.reciprocal

/-- The cached reciprocal scalar has its exact original specification. -/
theorem reciprocal_eq : NameParentEq (inverseScalar inverse) owner.reciprocal :=
  owner.outputLaws.reciprocal_eq

/-- The retained shared product of the retained adjugate and b-matrix. -/
abbrev numerator : NamedMatrix genus := owner.outputs.numerator

/-- The cached adjugate-times-b product has its exact original specification. -/
theorem numerator_eq : MatrixParentEq (matrixMul owner.adjugate owner.b) owner.numerator :=
  owner.outputLaws.numerator_eq

/-- The retained normalized period data on the same original raw and inverse parents. -/
abbrev normalized : NormalizedPeriodData curve := owner.outputs.normalized

/-- The cached normalized parent data has its exact original specification. -/
theorem normalized_eq : NormalizedParentEq data inverse owner.normalized :=
  owner.outputLaws.normalized_eq

/-- The retained cached normalized period matrix. -/
abbrev omega : NamedMatrix genus := owner.outputs.omega

/-- The cached omega matrix has its exact original specification. -/
theorem omega_eq : OmegaParentEq owner.normalized owner.omega := owner.outputLaws.omega_eq

/-- The retained cached channel table for the retained omega matrix. -/
abbrev table : Gaussian.Table.Basic.ChannelTable := owner.outputs.table

/-- The cached omega channel table has its exact original specification. -/
theorem table_eq : TableParentEq owner.normalized owner.table := owner.outputLaws.table_eq

/-- The cached omega matrix is the matrix of normalization by the exact original inverse certificate. -/
theorem omega_spec : owner.omega = (NormalizedPeriodData.ofScaledInverse data inverse).omega :=
  owner.omega_eq.trans (congrArg NormalizedPeriodData.omega owner.normalized_eq)

/-- Each cached omega entry equals the corresponding entry of the original normalized period data. -/
theorem omega_readback (row column : Fin genus) :
    owner.omega row column = (NormalizedPeriodData.ofScaledInverse data inverse).omega row column :=
  congrArg (fun matrix : NamedMatrix genus => matrix row column) owner.omega_spec

/-- The retained normalized data project to exactly the original raw period data. -/
theorem raw_readback : owner.normalized.toPeriodData = data :=
  (congrArg NormalizedPeriodData.toPeriodData owner.normalized_eq).trans
    (NormalizedPeriodData.ofScaledInverse_periodData data inverse)

/-- The retained normalized inverse is heterogeneously equal to the exact original supplied inverse. -/
theorem inverse_readback : HEq owner.normalized.aInverse inverse := by
  rw [owner.normalized_eq]
  exact heq_of_eq (NormalizedPeriodData.ofScaledInverse_aInverse data inverse)

/-- The actual inverse source may be a certified finite tail; this returns
its original operational equivalence, without replacing its representation. -/
@[expose] def scalar_equivalent : NamedEquivalent (canonicalInverseScalar data.aMatrix).name owner.scalar.name := by
  rw [owner.scalar_eq]
  have equivalence := owner.inverseParent.canonicalScalarEquivalent
  rw [owner.inverse_eq] at equivalence
  exact equivalence

/-- The retained adjugate times a-matrix is operationally equivalent to the same retained scalar identity. -/
@[expose] def left_identity (row column : Fin genus) :
    NamedEquivalent (matrixMul owner.adjugate owner.a row column).name
      (scaleIdentity owner.scalar row column).name := by
  rw [owner.adjugate_eq, owner.a_eq, owner.scalar_eq]
  have identity := owner.inverseParent.left_identity row column
  rw [owner.inverse_eq] at identity
  exact identity

/-- The retained a-matrix times adjugate is operationally equivalent to the same retained scalar identity. -/
@[expose] def right_identity (row column : Fin genus) :
    NamedEquivalent (matrixMul owner.a owner.adjugate row column).name
      (scaleIdentity owner.scalar row column).name := by
  rw [owner.a_eq, owner.adjugate_eq, owner.scalar_eq]
  have identity := owner.inverseParent.right_identity row column
  rw [owner.inverse_eq] at identity
  exact identity

/-- Refine one retained omega entry using the shared cached channel table and supplied positive target. -/
@[expose] def refinedEntry (target : Fraction.Rational) (positive : 0 < target)
    (row column : Fin genus) : Gaussian.Name.Basic.Named :=
  Gaussian.Table.Request.sharedName owner.table.channels (owner.omega row column) target positive

/-- The refined entry is exactly the original normalized-data refinement at the same target. -/
theorem refinedEntry_readback (target : Fraction.Rational) (positive : 0 < target)
    (row column : Fin genus) : owner.refinedEntry target positive row column =
      owner.normalized.refinedOmegaEntry target positive row column := by
  rw [refinedEntry, owner.table_eq, owner.omega_eq]
  rfl

/-- Prepare one entry using the retained normalization's shared table and factors.

The actual refined name and its ball are each computed once. The original raw
and inverse parents remain on the normalization; the result retains their exact
channel and entry indices without reconstructing that owner. -/
@[expose] def prepareEntry (target : Fraction.Rational) (positive : 0 < target)
    (row column : Fin genus) : Gaussian.Table.Request.PreparedEntry
      owner.table.channels (owner.omega row column) target positive :=
  Gaussian.Table.Request.prepareEntry owner.table.channels (owner.omega row column) target positive

/-- The prepared name is the original retained normalization's refinement. -/
theorem prepareEntry_name (target : Fraction.Rational) (positive : 0 < target)
    (row column : Fin genus) : (owner.prepareEntry target positive row column).name =
      owner.refinedEntry target positive row column :=
  (owner.prepareEntry target positive row column).name_eq

/-- The prepared name reads back to the original normalized-data refinement. -/
theorem prepareEntry_name_readback (target : Fraction.Rational) (positive : 0 < target)
    (row column : Fin genus) : (owner.prepareEntry target positive row column).name =
      owner.normalized.refinedOmegaEntry target positive row column :=
  (owner.prepareEntry_name target positive row column).trans
    (owner.refinedEntry_readback target positive row column)

/-- The retained ball is exactly the original normalized-entry request's enclosure. -/
theorem prepareEntry_ball_readback (target : Fraction.Rational) (positive : 0 < target)
    (row column : Fin genus) : (owner.prepareEntry target positive row column).ball =
      (owner.normalized.refinedOmegaEntry target positive row column).process.ball
        (owner.normalized.refinedOmegaEntry target positive row column).state :=
  (owner.prepareEntry target positive row column).ball_eq.trans
    (congrArg (fun name : Gaussian.Name.Basic.Named => name.process.ball name.state)
      (owner.prepareEntry_name_readback target positive row column))

/-- The prepared center equals the original normalized omega center. -/
theorem prepareEntry_center_readback (target : Fraction.Rational) (positive : 0 < target)
    (row column : Fin genus) : (owner.prepareEntry target positive row column).center =
      owner.normalized.omegaCenter target positive row column :=
  congrArg Gaussian.Enclosure.Ball.center (owner.prepareEntry_ball_readback target positive row column)

/-- The prepared radius equals the original normalized omega squared radius. -/
theorem prepareEntry_radiusSq_readback (target : Fraction.Rational) (positive : 0 < target)
    (row column : Fin genus) : (owner.prepareEntry target positive row column).radiusSq =
      owner.normalized.omegaRadiusSq target positive row column :=
  congrArg Gaussian.Enclosure.Ball.radiusSq (owner.prepareEntry_ball_readback target positive row column)

end Normalization

/-- The original prepared-cycle bank's raw request at stage floor zero. -/
@[expose, reducible] def Raw (bank : PeriodBank.PairedPeriodBank curve) :=
  RawRequest bank 0
/-- The retained lower-bound action on the original raw period request. -/
@[expose, reducible] def Action {bank : PeriodBank.PairedPeriodBank curve}
  (raw : Raw bank) := Action.LowerBound.ActionLower raw
/-- The original polynomial observation geometry for the curve and its genus. -/
@[expose, reducible] def Geometry (curve : Basic.HyperellipticCurve genus) := ObservationBoxEnergy
  curve.polynomial genus
/-- A uniform action bound on the original period bank's a-matrix. -/
@[expose, reducible] def AAction (bank : PeriodBank.PairedPeriodBank curve) :=
  UniformActionBound bank.periodData.aMatrix
/-- A retained scalar-tail separation certificate for the original a-matrix. -/
@[expose, reducible] def InverseTail (bank : PeriodBank.PairedPeriodBank
  curve) := ScalarTailSeparationCertificate bank.periodData.aMatrix
/-- Exact identity of the supplied physical tail with the original action-derived tail certificate. -/
@[expose, reducible] def TailOwnerEq {bank : PeriodBank.PairedPeriodBank
  curve} {raw : Raw bank}
    (action : Action raw) (inverseTail : InverseTail bank) : Prop :=
  inverseTail = (Normalization.CurveInverseTail.ActionLower.scalarTailLower
    action).toScalarTailSeparationCertificate
/-- The first bilinear-relation certificate on the original raw period bank. -/
@[expose, reducible] def PreBilinear (bank : PeriodBank.PairedPeriodBank
  curve) :=
  BilinearRelations.Certificate.PreNormalizationCertificate bank.periodData
/-- The controlled normalized-energy certificate on the original period data and retained physical inverse tail. -/
@[expose, reducible] def ControlledEnergy (bank : PeriodBank.PairedPeriodBank
  curve) (inverseTail : InverseTail bank) :=
  Integration.Energy.Prepared.TailControlledCertificate bank.periodData inverseTail

set_option genInjectivity false in
/-- Original acquisition parents, raw action, comparison, inverse tail and
energy remain attached to one supplied prepared-cycle bank. -/
structure PreparedOwner (bank : PeriodBank.PairedPeriodBank curve) where
  /-- The raw request on the original prepared-cycle bank. -/ raw : Raw bank
  /-- The retained action lower bound on that exact raw request. -/ action : Action raw
  /-- The original curve observation geometry. -/ geometry : Geometry curve
  /-- The uniform action bound on the original a-period matrix. -/ aBound : AAction bank
  /-- The actual retained physical inverse tail. -/ inverseTail : InverseTail bank
  /-- The retained tail is exactly the original action-derived certificate. -/ inverseTail_eq : TailOwnerEq action
    inverseTail
  /-- The bilinear certificate on the same original raw period bank. -/ preBilinear : PreBilinear bank
  /-- The controlled normalized energy attached to the same retained inverse tail. -/ energy : ControlledEnergy bank
    inverseTail

constructive_injectivity PreparedOwner

namespace PreparedOwner

/-- Acquire the original raw request, action, inverse tail, bilinear certificate and controlled energy once on the
supplied prepared-cycle bank. -/
@[expose] def realize (bank : PeriodBank.PairedPeriodBank curve) :
  PreparedOwner bank :=
  let raw := rawRequest bank 0
  let action := Action.LowerBound.ActionLower.build raw
  let geometry := Topology.PreparedObservationSurface.curveObservationBoxEnergy curve
  let aBound := UniformActionBound.build bank.periodData.aMatrix
  let inverseTail := (Normalization.CurveInverseTail.ActionLower.scalarTailLower
    action).toScalarTailSeparationCertificate
  { raw := raw, action := action, geometry := geometry, aBound := aBound
    inverseTail := inverseTail, inverseTail_eq := rfl
    preBilinear := Periods.CurveFirstBilinearRelation.PairedPeriodBank.preNormalization bank
    energy := (Normalization.TailSchedule.tailScheduleSupplied
      raw action geometry aBound inverseTail rfl).toTailControlledCertificate }

end PreparedOwner

/-- The supplied period data belong to exactly the original prepared-cycle bank. -/
@[expose, reducible] def PeriodOwnerEq (data : PeriodData curve) (bank :
  PeriodBank.PairedPeriodBank curve) : Prop :=
  data = bank.periodData
/-- The supplied cycle basis is exactly the basis of the original ordered prepared-cycle bank. -/
@[expose, reducible] def CycleOwnerEq (basis : PeriodCycleBasis curve) (bank :
  PeriodBank.PairedPeriodBank curve) : Prop :=
  basis = PeriodCycleBasis.ofOrdered bank

set_option genInjectivity false in
/-- Supplied certificates retain their original owners; automatic acquisition
retains the actual prepared bank and finite comparison parents as executable data. -/
inductive Acquisition (data : PeriodData curve) (basis : PeriodCycleBasis curve) : Type _ where
  /-- The period and cycle certificates were supplied directly. -/ | supplied
  /-- The actual prepared-cycle bank and acquisition owner are retained with exact period and cycle-parent identities.
  -/
  | prepared (bank : PeriodBank.PairedPeriodBank curve) (owner :
    PreparedOwner bank)
      (periods_eq : PeriodOwnerEq data bank) (cycles_eq : CycleOwnerEq basis bank)

constructive_injectivity Acquisition

end Purelib.Curves.Hyperelliptic.Periods.PreparedNormalization

end
