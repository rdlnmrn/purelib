module

public import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Ceiling
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Pay the original parameter radius from a positive installed energy reserve -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data.Rat
open Fraction.Order
open Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat}

/-- The retained radius pays a strict reserve for the fixed model ceiling and original movement allowance. -/
private theorem energy_of_inner_le (scale reserve inner width : Rational)
    (scaleNonnegative : 0 ≤ scale) (positive : 0 < width)
    (bounded : inner ≤ width) (widthRead : width = reserve / (2 * (scale + 1))) :
    scale * (2 * inner) < reserve := by
  have larger : scale < scale + 1 :=
    (show scale = scale + 0 by ring1).trans_lt
      (Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) scale)
  have denominator : 0 < 2 * (scale + 1) :=
    Arithmetic.mul_pos_direct (by decide) (scaleNonnegative.trans_lt larger)
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded (by decide : (0 : Rational) ≤ 2))
    scaleNonnegative
  have strict := Arithmetic.mul_lt_mul_of_pos_right_direct larger
    (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) positive)
  have read : (scale + 1) * (2 * width) = reserve :=
    (show (scale + 1) * (2 * width) = width * (2 * (scale + 1)) by ring1).trans
      ((congrArg (· * (2 * (scale + 1))) widthRead).trans
        (Fraction.Field.div_mul_cancel_of_ne reserve (2 * (scale + 1)) denominator.ne'))
  exact paid.trans_lt (strict.trans_eq read)

/-- Use the fixed reciprocal model stage and original sheet count to prepare the energy width.

The requested allowance is (1024) units per complete original sheet
plus one unit for native and joining observation tails. The ordinary
radius producer retains all its original component widths and pays this
additional positive request before any boundary grid is constructed.
-/
public def prepareDiskEnergyReserveRadius (curve : Curve sheets) (products : RootProducts curve)
    (charts : ComponentCoordinates products) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (start : Nat) (retained : ReciprocalPreparation charts rows start)
    (requested modelStage : Nat) (reserve : Rational) (positive : 0 < reserve) :
    let scale := stagePrimitiveCeiling retained modelStage * ((sheets : Rational) * 1024 + 1)
    let width := reserve / (2 * (scale + 1))
    {radius : ParameterRadius retained requested //
      radius.additional = some [width] ∧ scale * (2 * radius.payment.inner.val) < reserve} := by
  intro scale width
  have countNonnegative : 0 ≤ (sheets : Rational) := Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
  have factorNonnegative : 0 ≤ (1024 : Rational) := by decide +kernel
  have movementNonnegative : 0 ≤ (sheets : Rational) * 1024 + 1 :=
    (Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.mul_nonneg_direct countNonnegative factorNonnegative) (by decide)).le
  have scaleNonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct
    (stagePrimitiveCeiling_nonnegative retained modelStage) movementNonnegative
  have denominator : 0 < 2 * (scale + 1) :=
    Arithmetic.mul_pos_direct (by decide)
      (Arithmetic.add_pos_of_nonneg_of_pos_direct scaleNonnegative (by decide))
  have widthPositive : 0 < width := Field.div_pos_direct positive denominator
  let additional : Option (List Rational) := some [width]
  have requestedPositive : ∀ item ∈ [width], 0 < item := by
    intro item member
    cases member with
    | head => exact widthPositive
    | tail _ impossible => nomatch impossible
  let radius := prepareParameterRadiusWithWidths curve products charts rows start retained requested
    additional requestedPositive
  have exactWidth : radius.additional = some [width] :=
    prepareParameterRadiusWithWidths_additional curve products charts rows start retained requested
      additional requestedPositive
  have bounded := radius.inner_le_additional exactWidth (List.Mem.head [])
  exact ⟨radius, exactWidth, energy_of_inner_le scale reserve radius.payment.inner.val width
    scaleNonnegative widthPositive bounded rfl⟩

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
