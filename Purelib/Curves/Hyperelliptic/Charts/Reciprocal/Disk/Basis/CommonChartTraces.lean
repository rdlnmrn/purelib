module
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartTraces.Types
import Purelib.Algebra.NatCast
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartEnergy
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartReadings
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartSchedule
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCoordinateRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonEnergySamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore
import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Riemann.Readings.PreparedObservationCoercivity
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartPaths
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonEnergyPreparation
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonArcRequest
import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartPaths.BasisCommonChartRequests

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartReadings.BasisCommonChartRequests

open Purelib.Approximation

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Integration

open Purelib

open Purelib.Riemann

public section

/-! Lower bounds for corrected common chart areas, with the fan and arc allowances
paid at each interval and at the parent. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartTraces

open Purelib.Riemann.RootContinuation

/-- The coefficient squared-norm sum is nonnegative for every finite coefficient vector. -/
private theorem coefficientNormSq_nonneg {genus : Nat}
    (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) :
    0 ≤ Readings.PreparedObservationCoercivity.coefficientNormSq coefficients :=
  Algebra.FiniteSum.Fin.sumFin_zero.symm.trans_le
    (Algebra.FiniteSum.Rational.Order.Positivity.sumFin_mono
      (fun _ : Fin genus => (0 : Normalization.InverseRootPolynomial.Coordinate)) _
      (fun row => Gaussian.Basic.Canonical.normSq_nonneg (coefficients row)))

/-- The empty-list lower bound holds trivially for any loss and scale. -/
private theorem lower_nil (loss scale : Normalization.InverseRootPolynomial.Coordinate)
    (areas : List Normalization.InverseRootPolynomial.Gaussian) (hAreas : areas = []) :
    -(((0 : Nat) : Normalization.InverseRootPolynomial.Coordinate) * loss * scale) ≤
      (Gaussian.Norm.Sum.Basic.gaussianSum areas).im / 4 := by
  subst hAreas
  change -((0 * loss) * scale) ≤ 0 / 4
  rw [Fraction.Field.zero_mul_direct, Fraction.Field.zero_mul_direct]
  decide

/-- Add the corrected head bound to the bound on the remaining original intervals. -/
private theorem lower_step (count : Nat) (loss scale : Normalization.InverseRootPolynomial.Coordinate)
    (first : Normalization.InverseRootPolynomial.Gaussian)
    (rest areas : List Normalization.InverseRootPolynomial.Gaussian) (hAreas : areas = first :: rest)
    (headLower : -(loss * scale) ≤ first.im / 4)
    (tailLower : -(((count : Normalization.InverseRootPolynomial.Coordinate) * loss) * scale) ≤
      (Gaussian.Norm.Sum.Basic.gaussianSum rest).im / 4) :
    -((((count + 1 : Nat) : Normalization.InverseRootPolynomial.Coordinate) * loss) * scale) ≤
      (Gaussian.Norm.Sum.Basic.gaussianSum areas).im / 4 := by
  subst hAreas
  change -((((count + 1 : Nat) : Normalization.InverseRootPolynomial.Coordinate) * loss) * scale) ≤
    (first + Gaussian.Norm.Sum.Basic.gaussianSum rest).im / 4
  rw [Algebra.NatCast.add, Nat.cast_one, Gaussian.Basic.add_im]
  have losses : -((((count : Normalization.InverseRootPolynomial.Coordinate) + 1) * loss) * scale) =
      -(loss * scale) + -(((count : Normalization.InverseRootPolynomial.Coordinate) * loss) * scale) := by
    ring1
  have areasEq : first.im / 4 + (Gaussian.Norm.Sum.Basic.gaussianSum rest).im / 4 =
      (first.im + (Gaussian.Norm.Sum.Basic.gaussianSum rest).im) / 4 := by
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact losses.trans_le ((Arithmetic.add_le_add_direct headLower tailLower).trans_eq areasEq)

/-- Combine interval-weighted fan and arc payment bounds into the parent allowance bound. -/
private theorem parent_paid_step (count : Nat)
    (fanAllowance arcAllowance energyTarget parentAllowance : Normalization.InverseRootPolynomial.Coordinate)
    (fanPaid : (count : Normalization.InverseRootPolynomial.Coordinate) * fanAllowance ≤ energyTarget)
    (arcPaid : (count : Normalization.InverseRootPolynomial.Coordinate) * arcAllowance ≤ parentAllowance) :
    (count : Normalization.InverseRootPolynomial.Coordinate) * (fanAllowance + arcAllowance) ≤
      energyTarget + parentAllowance := by
  have distrib : (count : Normalization.InverseRootPolynomial.Coordinate) * (fanAllowance + arcAllowance) =
      (count : Normalization.InverseRootPolynomial.Coordinate) * fanAllowance +
      (count : Normalization.InverseRootPolynomial.Coordinate) * arcAllowance := by
    ring1
  exact distrib.trans_le (Arithmetic.add_le_add_direct fanPaid arcPaid)

variable {genus count : Nat} {curve : Basic.HyperellipticCurve genus} {differential :
  Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {cover : UniformReciprocalCover.Cover data} {covers :
    SourceLocations.BasisSourceCovers parent}
  {regular : RegularBounds.Data cap} {bounds :
    ReciprocalPaddedInverse.UniformBounds regular.padded}
  {depth floor sourceFloor : Nat} {target sourceTarget : Normalization.InverseRootPolynomial.Coordinate}
  {index minimum stage : Nat} {box : Rational.Box}
  {capSample : Cap.Primitives.Sample cap differential index box}
  {polynomials : Meshes.PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap index box}
  {anchorBank : UniformReciprocalPrimitives.PrimitiveCells data index cover.mesh.edges}
  {bank : SourceLocations.BasisSourceLocations.SampleBank covers index}
  {basis : ReciprocalPaddedBasisBounds.BasisBounds bounds}
  {joinTarget : Normalization.InverseRootPolynomial.Coordinate} {joinFloor : Nat}

open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Data.Gaussian.Basic.Canonical

variable {energyTarget : Normalization.InverseRootPolynomial.Coordinate} {energyFloor energyDepth : Nat}

variable {originals :
  CommonPrimitiveSamples.BasisSourceLocations.PrimitiveBank covers index}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

namespace Traces

variable {arcAllowance : Normalization.InverseRootPolynomial.Coordinate}

/-- The bounds on individual Gaussian areas sum over the same original interval count. -/
private theorem lowerOfBounds {Entry : Type u}
    (allowance weight : Normalization.InverseRootPolynomial.Coordinate) :
    {intervals : List Entry} → {areas : List Normalization.InverseRootPolynomial.Gaussian} →
    List.Forall₂ (fun _ area => -(allowance * weight) ≤ area.im / 4) intervals areas →
    -(((intervals.length : Normalization.InverseRootPolynomial.Coordinate) * allowance) * weight) ≤
      (Gaussian.Norm.Sum.Basic.gaussianSum areas).im / 4
  | [], [], .nil => lower_nil allowance weight [] rfl
  | _ :: intervals, first :: rest, .cons head tail =>
      lower_step intervals.length allowance weight first rest (first :: rest) rfl head
        (lowerOfBounds allowance weight tail)

/-- Each original interval and its retained corrected area satisfy the same coefficient-weighted bound. -/
private theorem correctedAreas_lowerBounds : {intervals : List (CommonCover.BasisCommonInterval cover
  covers)} →
    {requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target sourceTarget floor sourceFloor intervals} →
    {plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests} → {readings :
      Plans.Readings anchorBank
      bank stage requests plans} →
    {paths : Plans.Paths originals
      coefficients requests plans readings} →
    {energies : CommonChartEnergy.Energies energyTarget energyFloor
      energyDepth requests plans readings} →
    {samples : CommonEnergySamples.EnergySamples coefficients requests plans
      readings energies} →
    (traces : Traces arcAllowance requests plans readings
      paths energies samples) →
    List.Forall₂ (fun _ (area : Normalization.InverseRootPolynomial.Gaussian) =>
      -((energyTarget + arcAllowance) * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients) ≤
        area.im / 4) intervals traces.correctedAreas := by
  intro intervals requests
  induction requests with
  | nil =>
      intro plans readings paths energies samples traces
      exact .nil
  | cons first rest tailBound =>
      intro plans readings paths energies samples traces
      have head := (Arithmetic.neg_le_neg_direct
        (Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Arithmetic.add_le_add_direct energies.1.val.error_lt.le (le_refl arcAllowance))
          (coefficientNormSq_nonneg coefficients))).trans traces.1.lower
      exact .cons head (tailBound traces.2)

/-- The corrected chart area sum has the coefficient-weighted lower bound paid by the actual interval count and common
fan and arc allowances. -/
theorem lower : {intervals : List (CommonCover.BasisCommonInterval cover
  covers)} →
    {requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target sourceTarget floor sourceFloor intervals} →
    {plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests} → {readings :
      Plans.Readings anchorBank
      bank stage requests plans} →
    {paths : Plans.Paths originals
      coefficients requests plans readings} →
    {energies : CommonChartEnergy.Energies energyTarget energyFloor
      energyDepth requests plans readings} →
    {samples : CommonEnergySamples.EnergySamples coefficients requests plans
      readings energies} →
    (traces : Traces arcAllowance requests plans readings
      paths energies samples) →
    -(((intervals.length : Normalization.InverseRootPolynomial.Coordinate) * (energyTarget + arcAllowance)) *
      Readings.PreparedObservationCoercivity.coefficientNormSq coefficients) ≤
      (Gaussian.Norm.Sum.Basic.gaussianSum traces.correctedAreas).im / 4 := by
  intro intervals requests plans readings paths energies samples traces
  exact lowerOfBounds _ _ (correctedAreas_lowerBounds traces)

variable {coverFloor spatialFloor : Nat}
  {common : CommonCover.BasisCommonCover cover covers coverFloor}
  {coordinate : CommonCoordinateRequest.BasisCommonCoordinateRequest regular
    common.intervals spatialFloor}
  {parentAllowance : Normalization.InverseRootPolynomial.Coordinate}

/-- Parent fan and arc allowances account for every interval; no connector
or endpoint cancellation is included in this sum. -/
theorem parent_lower (arcRequest : CommonArcRequest.BasisCommonArcRequest
  common basis coordinate parentAllowance)
    {requests : CommonChartSchedule.BasisCommonChartRequests regular
      arcRequest.depth arcRequest.tolerance sourceTarget floor sourceFloor common.intervals}
    {plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests} {readings :
      Plans.Readings anchorBank
      bank stage requests plans}
    {paths : Plans.Paths originals
      coefficients requests plans readings}
    (preparation : CommonEnergyPreparation.EnergyPreparation requests plans
      readings energyTarget energyFloor)
    {energies : CommonChartEnergy.Energies preparation.allowance energyFloor
      energyDepth requests plans readings}
    {samples : CommonEnergySamples.EnergySamples coefficients requests plans
      readings energies}
    (traces : Traces arcRequest.allowance requests plans
      readings paths energies samples) :
    -((energyTarget + parentAllowance) * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients) ≤
      (Gaussian.Norm.Sum.Basic.gaussianSum traces.correctedAreas).im / 4 :=
  (Arithmetic.neg_le_neg_direct
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (parent_paid_step common.intervals.length preparation.allowance arcRequest.allowance
        energyTarget parentAllowance preparation.paid arcRequest.sum_paid)
      (coefficientNormSq_nonneg coefficients))).trans traces.lower

end Traces
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartTraces
