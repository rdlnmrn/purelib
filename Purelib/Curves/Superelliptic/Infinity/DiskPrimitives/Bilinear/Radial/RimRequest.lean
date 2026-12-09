module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Ceiling
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Quadrance.Reserve
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # One original rim chord request for both installed primitive banks -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_le_direct)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared}
  {firstCoefficients lastCoefficients : GaussianVector curve.differentialDimension}
  {firstRows : curve.RowPolynomials firstCoefficients} {lastRows : curve.RowPolynomials lastCoefficients}
  {firstStart lastStart : Nat}

set_option cleanup.letToHave false in
/-- Choose one positive native chord maximum for both original primitive models.

The two original model-stage ceilings fix the common scalar payment
before angular selection. The length cap is the original installed rim
length bound and contains no factor depending on the number of chords.
-/
public def preparePairedDiskChordMaximum
    (firstRetained : ReciprocalPreparation charts firstRows firstStart)
    (lastRetained : ReciprocalPreparation charts lastRows lastStart)
    (firstStage lastStage : Nat) (target : Rational) (targetPositive : 0 < target) :
    {maximum : Rational // 0 < maximum ∧
      2 * max (firstRetained.stagePrimitiveCeiling firstStage) (lastRetained.stagePrimitiveCeiling lastStage) *
        maximum * ((sheets : Rational) * 1024 + 1) < min 1 (target / 4)} := by
  let reserve := min 1 (target / 4)
  have reservePositive : 0 < reserve :=
    Basic.lt_min (by decide) (Field.div_pos_direct targetPositive (by decide))
  let first := prepareDiskEnergyChordMaximum firstRetained firstStage reserve reservePositive
  let last := prepareDiskEnergyChordMaximum lastRetained lastStage reserve reservePositive
  let maximum := min first.val last.val
  let firstCeiling := firstRetained.stagePrimitiveCeiling firstStage
  let lastCeiling := lastRetained.stagePrimitiveCeiling lastStage
  let lengthCap := (sheets : Rational) * 1024 + 1
  have lengthNonnegative : 0 ≤ lengthCap :=
    Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (natCast_le_direct (Nat.zero_le sheets))
        (by decide +kernel : (0 : Rational) ≤ 1024)) (by decide : (0 : Rational) ≤ 1)
  have scale (ceiling permitted : Rational) (nonnegative : 0 ≤ ceiling) (le : maximum ≤ permitted) :
      2 * ceiling * maximum * lengthCap ≤ 2 * ceiling * permitted * lengthCap :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct le
        (Arithmetic.mul_nonneg_direct (by decide) nonnegative)) lengthNonnegative
  have firstSmall : 2 * firstCeiling * maximum * lengthCap < reserve :=
    (scale firstCeiling first.val (firstRetained.stagePrimitiveCeiling_nonnegative firstStage)
      (Basic.min_le_left _ _)).trans_lt first.property.2
  have lastSmall : 2 * lastCeiling * maximum * lengthCap < reserve :=
    (scale lastCeiling last.val (lastRetained.stagePrimitiveCeiling_nonnegative lastStage)
      (Basic.min_le_right _ _)).trans_lt last.property.2
  refine ⟨maximum, Basic.lt_min first.property.1 last.property.1, ?_⟩
  change 2 * max firstCeiling lastCeiling * maximum * lengthCap < reserve
  rcases Basic.le_total firstCeiling lastCeiling with le | le
  · rw [Basic.max_eq_right le]
    exact lastSmall
  · rw [Basic.max_eq_left le]
    exact firstSmall

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
