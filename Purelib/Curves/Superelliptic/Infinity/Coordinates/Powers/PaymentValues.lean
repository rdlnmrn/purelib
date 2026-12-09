module


import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Riemann.Readings.PreparedObservationNeighborhoods
import Purelib.Geometry.Rational.Box.Interior
import Purelib.Tactic.Ring

public import Purelib.Curves.Superelliptic.Infinity.Coordinates

/-!
# Scalar payments for leading-power source boxes

The same strict box gap, inverse multiplier and variation radius retain
their original positive values and the quantitative three-channel bound.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates

open Purelib
open Purelib.Data
open Purelib.Data.Fin
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Bounds
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Track.Neighborhood (Coordinates)
open Purelib.RootIsolation.Progressive.Power.Frame
open Purelib.RootIsolation.Residual.Global.Assignment.Preparation (RootSelection)
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}

section

open Purelib.Data.Rat
open Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods

/-- Actual scalar strict-gap, inverse-slope, residual and spatial payments for one original powered component.

The positive target is the squared half-gap between the original boxes.
The inverse multiplier determines one allowance and the original spatial
variation radius; their equations retain every numerical dependency.
-/
@[expose] def PowerPaymentValues (inner outer : Box) (slope powerSlope margin : Fraction.Rational) :=
  (target : {value : Fraction.Rational // value = (Box.Interior.strictBoxGap inner outer / 2) ^ 2 ∧ 0 < value}) ×
    (constant : {value : Fraction.Rational // value = 16 * powerSlope / margin + 1 ∧ 0 < value}) ×
      (allowance : {value : Fraction.Rational // value = target.val / (4 * constant.val) ∧ 0 < value}) ×
        {width : Fraction.Rational // width = variationRadius (4 * allowance.val) slope ∧ 0 < width}

/-- Compute positive spatial and independent residual payments from an actual retained strict box gap.

The positive margin and nonnegative slopes determine a positive multiplier.
One quarter of its target quotient pays each residual and the spatial
variation through the original radius operation.
-/
def preparePowerPaymentValues (inner outer : Box) (strict : inner.StrictInterior outer)
    (slope powerSlope margin : Fraction.Rational) (slopeNonnegative : 0 ≤ slope)
    (powerSlopeNonnegative : 0 ≤ powerSlope) (marginPositive : 0 < margin) :
    PowerPaymentValues inner outer slope powerSlope margin := by
  let target : Fraction.Rational := (Box.Interior.strictBoxGap inner outer / 2) ^ 2
  have targetPositive : 0 < target := Arithmetic.pow_pos_direct
    (Field.div_pos_direct (Box.Interior.strictBoxGap_pos strict) (by decide)) 2
  let constant := 16 * powerSlope / margin + 1
  have scaledNonnegative : 0 ≤ 16 * powerSlope / margin := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide)).le powerSlopeNonnegative) marginPositive.le
  have constantPositive : 0 < constant := Arithmetic.add_pos_of_nonneg_of_pos_direct scaledNonnegative (by decide)
  let allowance := target / (4 * constant)
  have allowancePositive : 0 < allowance := Field.div_pos_direct targetPositive
    (Arithmetic.mul_pos_direct (by decide) constantPositive)
  let width := variationRadius (4 * allowance) slope
  have widthPositive : 0 < width := variationRadius_positive
    (Arithmetic.mul_pos_direct (by decide) allowancePositive) slopeNonnegative
  exact ⟨⟨target, rfl, targetPositive⟩, ⟨constant, rfl, constantPositive⟩,
    ⟨allowance, rfl, allowancePositive⟩, ⟨width, rfl, widthPositive⟩⟩

namespace PowerPaymentValues

variable {inner outer : Box} {slope powerSlope margin : Fraction.Rational}

/-- Read the same squared strict-gap target. -/
@[expose] def target (values : PowerPaymentValues inner outer slope powerSlope margin) := values.1

/-- Read the positive inverse-bound multiplier with its original unit slack. -/
@[expose] def constant (values : PowerPaymentValues inner outer slope powerSlope margin) := values.2.1

/-- Read the same positive request used independently for both residual clocks. -/
@[expose] def allowance (values : PowerPaymentValues inner outer slope powerSlope margin) := values.2.2.1

/-- Read the original variationRadius result for this actual strict-gap request. -/
@[expose] def width (values : PowerPaymentValues inner outer slope powerSlope margin) := values.2.2.2

/-- The same retained spatial width is positive. -/
theorem width_positive (values : PowerPaymentValues inner outer slope powerSlope margin) :
    0 < values.width.val := values.width.property.2

/-- Three separately paid scalar terms fit the same target after the retained inverse multiplier.

Each term is bounded by the supplied nonnegative allowance. The retained
constant exceeds the coefficient by one, and four times its allowance
is exactly the target, leaving the required slack for all three terms.
-/
private theorem scalar_payment (coefficient constant allowance target movement first second : Fraction.Rational)
    (coefficientNonnegative : 0 ≤ coefficient) (constantNonnegative : 0 ≤ constant)
    (allowanceNonnegative : 0 ≤ allowance) (constantRead : constant = coefficient + 1)
    (balance : 4 * constant * allowance = target) (movementPaid : movement ≤ allowance)
    (firstPaid : first ≤ allowance) (secondPaid : second ≤ allowance) :
    coefficient * (movement + first + second) ≤ target := by
  have total : movement + first + second ≤ 3 * allowance :=
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct movementPaid firstPaid) secondPaid).trans_eq
      (show allowance + allowance + allowance = 3 * allowance by ring1)
  have coefficientLe : coefficient ≤ constant :=
    ((show coefficient = coefficient + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl coefficient) (by decide))).trans_eq constantRead.symm
  calc
    coefficient * (movement + first + second) ≤ coefficient * (3 * allowance) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct total coefficientNonnegative
    _ ≤ constant * (3 * allowance) := Arithmetic.mul_le_mul_of_nonneg_right_direct coefficientLe
      (Arithmetic.mul_nonneg_direct (by decide) allowanceNonnegative)
    _ = 3 * (constant * allowance) := by ring1
    _ ≤ 4 * (constant * allowance) := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (by decide) (Arithmetic.mul_nonneg_direct constantNonnegative allowanceNonnegative)
    _ = target := (show 4 * (constant * allowance) = 4 * constant * allowance by ring1).trans balance

/-- The actual independent residual and spatial payments fit this same retained strict-box target.

Only plain rational identities are normalized. The original margin, power
slope and all three payments remain scalar values; no certificate constructor
is unfolded to compare their dependent fields.
-/
theorem bound (values : PowerPaymentValues inner outer slope powerSlope margin)
    (powerSlopeNonnegative : 0 ≤ powerSlope) (marginPositive : 0 < margin)
    (distance first second : Fraction.Rational)
    (movementPaid : slope * distance ≤ values.allowance.val)
    (firstPaid : first ≤ values.allowance.val) (secondPaid : second ≤ values.allowance.val) :
    powerSlope * (16 * (slope * distance + first + second) / margin) ≤ values.target.val := by
  have coefficientNonnegative : 0 ≤ 16 * powerSlope / margin := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide)).le powerSlopeNonnegative) marginPositive.le
  have denominatorPositive : 0 < 4 * values.constant.val :=
    Arithmetic.mul_pos_direct (by decide) values.constant.property.2
  have balance : 4 * values.constant.val * values.allowance.val = values.target.val :=
    (congrArg (fun value : Fraction.Rational => 4 * values.constant.val * value) values.allowance.property.1).trans
      ((Fraction.Field.mul_comm _ _).trans
        (Fraction.Field.div_mul_cancel_of_ne values.target.val _ denominatorPositive.ne'))
  have paid := scalar_payment (16 * powerSlope / margin) values.constant.val values.allowance.val
    values.target.val (slope * distance) first second coefficientNonnegative values.constant.property.2.le
    values.allowance.property.2.le values.constant.property.1 balance movementPaid firstPaid secondPaid
  have rearrange (powerSlope margin total : Fraction.Rational) :
      powerSlope * (16 * total / margin) = (16 * powerSlope / margin) * total := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact (rearrange powerSlope margin (slope * distance + first + second)).trans_le paid

end PowerPaymentValues

end

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates
