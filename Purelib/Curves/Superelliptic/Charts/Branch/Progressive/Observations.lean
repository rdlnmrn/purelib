module

public import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
public import Purelib.Curves.Superelliptic.Charts.Branch.Samples
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order
import Purelib.Tactic.Ring

/-!
# Original coordinates at paid branch stream observations

Selection reads the existing cached coordinate and transports it through
the same stored power sample law. It keeps the original branch family
and the displayed actual scalar parameter at the given observation.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.Progressive

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Track.Inverse.Neighborhood (Sample sample_inverse_bound)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {index : Fin curve.polynomial.natDegree}
  {input : GeometricApproximation} {inside : ∀ stage, (neighborhoods.box index).Contains (input.sample stage)}

/-- Read the original coordinate at the same displayed branch input sample.

The higher-degree case reuses the original sample's stored inverse cache.
Only its target index changes along the existing exact power readback.
-/
public def coordinateAt (samples : Progressive neighborhoods index input inside) (stage : Nat) :
    Coordinate neighborhoods index (input.sample stage) (inside stage) := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
    cases roots with
    | terminal _ _ => exact ⟨.unit⟩
    | higher _ _ =>
      let inverse := realization.get index
      let targetInside := inverse.fibre.power_inside ⟨sheets, positive⟩ _ (inside stage)
      let retained := samples.2.1 stage
      exact ⟨(Sample.transport (neighborhood := inverse) (otherInside := targetInside)
        retained (samples.power_sample stage)).1⟩

/-- A paid coordinate reading stays within the original inverse output's two residual allowances.

Both readings use the same root cache at the displayed parameter sample.
The coordinate inverse and the progressive output retain their independently
paid stages. The output's stored geometric scale pays their displacement.
-/
public theorem coordinateAt_paid_near_geometric (samples : Progressive neighborhoods index input inside)
    (inputStage inverseStage : Nat) :
    normSq ((samples.coordinateAt inputStage).paidReading inverseStage - samples.geometric.sample inputStage) ≤
      samples.geometric.errorScale * (quarterRadius 1 inverseStage + quarterRadius 1 inputStage) := by
  have nonnegative (stage : Nat) : 0 ≤ quarterRadius 1 stage :=
    quarterRadius_nonneg (by decide) stage
  let allowance := quarterRadius 1 inverseStage + quarterRadius 1 inputStage
  have allowanceNonnegative : 0 ≤ allowance :=
    add_nonnegative (nonnegative inverseStage) (nonnegative inputStage)
  cases neighborhoods with
  | mk positive roots preparation realization =>
    cases roots with
    | terminal terminal _ =>
      let retained : Terminal realization.down terminal.point sheets input := samples
      have read : samples.geometric.sample inputStage =
          realization.down.inverseAt terminal.point (input.sample inputStage ^ sheets) :=
        (retained.geometric_sample inputStage).trans
          (congrArg (realization.down.inverseAt terminal.point) (retained.power_sample inputStage))
      change normSq (realization.down.inverseAt terminal.point (input.sample inputStage ^ sheets) -
        samples.geometric.sample inputStage) ≤ _
      rw [read, Gaussian.Basic.sub_self, normSq_zero]
      exact Arithmetic.mul_nonneg_direct samples.geometric.errorScale_nonneg allowanceNonnegative
    | higher _ _ =>
      let inverse := realization.get index
      let target : Canonical := input.sample inputStage ^ sheets
      let targetInside := inverse.fibre.power_inside ⟨sheets, positive⟩ (input.sample inputStage) (inside inputStage)
      let stored := samples.2.1 inputStage
      let native := stored.transport (otherInside := targetInside) (samples.power_sample inputStage)
      let paid := Sample.ofCoordinate (neighborhood := inverse) native.1 inverseStage
      have sameNative : native.reading = samples.geometric.sample inputStage :=
        (stored.transport_reading (otherInside := targetInside) (samples.power_sample inputStage)).trans
          (congrArg (fun stream : GeometricApproximation => stream.sample inputStage) samples.2.2.property).symm
      have movement := sample_inverse_bound paid.1 native.1
        (paid.1.derivativeIndex paid.2.val) native.2.val
      change normSq (paid.reading - native.reading) ≤
        16 * (normSq (target - target) + _ + _) / preparation.2.val.margin at movement
      rw [Gaussian.Basic.sub_self, normSq_zero, Fraction.Field.zero_add] at movement
      have residuals := Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct paid.2.property native.2.property)
          (show (0 : Fraction.Rational) ≤ 16 by decide))
        (Field.inv_pos_direct preparation.2.val.margin_pos).le
      have close : normSq (paid.reading - native.reading) ≤
          16 * allowance / preparation.2.val.margin :=
        movement.trans residuals
      let scale := samples.power.errorScale
      have powerScale : (1 : Fraction.Rational) ≤ scale + 2 :=
        (show (1 : Fraction.Rational) ≤ 2 by decide).trans
          ((Fraction.Field.zero_add (2 : Fraction.Rational)).symm.trans_le
            (Arithmetic.add_le_add_direct samples.power.errorScale_nonneg (Basic.le_refl _)))
      have scaleBound : 16 / preparation.2.val.margin ≤ samples.geometric.errorScale := by
        have nativeScale : samples.geometric.errorScale =
            16 * (scale + 2) / preparation.2.val.margin :=
          congrArg GeometricApproximation.errorScale samples.2.2.property
        have raised := Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct powerScale (show (0 : Fraction.Rational) ≤ 16 by decide))
          (Field.inv_pos_direct preparation.2.val.margin_pos).le
        have one : 16 * 1 / preparation.2.val.margin = 16 / preparation.2.val.margin :=
          congrArg (fun factor => factor / preparation.2.val.margin) (Fraction.Field.mul_one_direct 16)
        exact one.symm.trans_le (raised.trans_eq nativeScale.symm)
      have regroup : 16 * allowance / preparation.2.val.margin =
          (16 / preparation.2.val.margin) * allowance := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        ring1
      change normSq (paid.reading - samples.geometric.sample inputStage) ≤ _
      exact (congrArg (fun value => normSq (paid.reading - value)) sameNative.symm).trans_le
        ((close.trans_eq regroup).trans
          (Arithmetic.mul_le_mul_of_nonneg_right_direct scaleBound allowanceNonnegative))

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.Progressive
