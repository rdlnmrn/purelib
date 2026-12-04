module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Transversal.Calibration
-- The denominator readback reduces the original quadrance normalization in Calibration.
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Rational variation of the ambient normal quarter on the original tags -/

namespace Purelib.Geometry.Surfaces.Implicit.Transversal

open Purelib.Data.List.Rat.Linear (sum_congr sum_mul_right)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative abs_sub_comm_direct)
open Fraction (Rational)
open Fraction.Order
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- The cleared original normal-quarter tag denominator. -/
private def normalDenominator (q time : Rational) : Rational :=
  min q (q ^ 2) * (1 - time) ^ 2 + max q (q ^ 2) * time ^ 2

/-- The two cleared weights are the smaller and larger of the quadrance and its square. -/
private theorem normalWeights (q : Rational) (positive : 0 < q) :
    q * min 1 q = min q (q ^ 2) ∧ q ^ 2 / min 1 q = max q (q ^ 2) := by
  rcases Basic.le_total q 1 with small | large
  · have ordered : q ^ 2 ≤ q := by
      calc
        _ = q * q := pow_two q
        _ ≤ 1 * q := Arithmetic.mul_le_mul_of_nonneg_right_direct small positive.le
        _ = _ := Fraction.Field.one_mul _
    rw [Basic.min_eq_right small, Basic.min_eq_right ordered, Basic.max_eq_left ordered, pow_two]
    refine ⟨rfl, ?_⟩
    calc
      q * q / q = q / q * q := by
        rw [Fraction.Field.div_eq_mul_inv_direct q, Fraction.Field.div_eq_mul_inv_direct (q * q)]
        ring1
      _ = q := Fraction.Field.div_mul_cancel_of_ne q q positive.ne'
  · have ordered : q ≤ q ^ 2 := by
      calc
        q = 1 * q := (Fraction.Field.one_mul q).symm
        _ ≤ q * q := Arithmetic.mul_le_mul_of_nonneg_right_direct large positive.le
        _ = _ := (pow_two q).symm
    rw [Basic.min_eq_left large, Basic.min_eq_left ordered, Basic.max_eq_right ordered]
    refine ⟨Fraction.Field.mul_one_direct _, ?_⟩
    rw [Fraction.Field.div_eq_mul_inv_direct, show (1 : Rational)⁻¹ = 1 by decide +kernel,
      Fraction.Field.mul_one_direct]

/-- A single retained normal-quadrature tag reads the exact signed cofactor over its cleared denominator. -/
private theorem normalTag_eq (gradient : Vector3 Rational) (ambient : Matrix3 Rational)
    (positive : 0 < gradient.quadrance) (time : Rational) :
    gaussian gradient ambient * normalScale gradient *
      QuarterPeriod.densityKernel (normalParameter gradient) time =
    Graph.pairing ambient.adjugate gradient gradient / normalDenominator gradient.quadrance time := by
  let q := gradient.quadrance
  let m := normalScale gradient
  let p := normalParameter gradient
  let c := Graph.pairing ambient.adjugate gradient gradient
  have mPositive : 0 < m := Basic.lt_min (by decide +kernel) positive
  have inverseUnit := Fraction.Field.mul_inv_cancel m mPositive.ne'
  have qUnit := Fraction.Field.mul_inv_cancel q positive.ne'
  have pRead : p = q * (m⁻¹ * m⁻¹) := by
    unfold p normalParameter
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_pow_direct, pow_two]
  have second : q * m * p = q ^ 2 / m := by
    rw [pRead, Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = q ^ 2 * (m * m⁻¹) * m⁻¹ := by ring1
      _ = _ := by rw [inverseUnit, Fraction.Field.mul_one_direct]
  have weights := normalWeights q positive
  have denominator : normalDenominator q time = (q * m) * QuarterPeriod.norm p time := by
    unfold normalDenominator QuarterPeriod.norm
    rw [← weights.1, ← weights.2]
    change q * m * (1 - time) ^ 2 + q ^ 2 / m * time ^ 2 = _
    rw [← second]
    ring1
  have numerator : c / q ^ 2 * m * p = c * (q * m)⁻¹ := by
    rw [pRead, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_pow_direct, Fraction.Field.inv_mul_direct,
      pow_two]
    calc
      _ = c * (q * q⁻¹) * (m * m⁻¹) * (q⁻¹ * m⁻¹) := by ring1
      _ = _ := by rw [inverseUnit, qUnit, Fraction.Field.mul_one_direct, Fraction.Field.mul_one_direct]
  rw [gaussian_eq_adjugate]
  change c / q ^ 2 * m * (p * (QuarterPeriod.norm p time)⁻¹) = _
  rw [denominator, Fraction.Field.div_eq_mul_inv_direct c ((q * m) * QuarterPeriod.norm p time),
    Fraction.Field.inv_mul_direct, ← Fraction.Field.mul_assoc, numerator]
  exact Fraction.Field.mul_assoc _ _ _

/-- The exact ambient normal reference is the same tagged fold of the cleared signed quotient. -/
private theorem normalQuarter_eq_tagged (grid : QuarterPeriod.Quadrature) (gradient : Vector3 Rational)
    (ambient : Matrix3 Rational) (positive : 0 < gradient.quadrance) :
    normalQuarter grid gradient ambient = Cell.taggedReading grid.cells (fun time =>
      Graph.pairing ambient.adjugate gradient gradient / normalDenominator gradient.quadrance time) := by
  let factor := gaussian gradient ambient * normalScale gradient
  let kernel := QuarterPeriod.densityKernel (normalParameter gradient)
  unfold normalQuarter
  rw [grid.density_eq_tagged]
  change factor * Cell.taggedReading grid.cells kernel = _
  rw [Fraction.Field.mul_comm factor, Cell.taggedReading, ← sum_mul_right]
  unfold Cell.taggedReading
  apply sum_congr
  intro cell _
  change cell.signedLength * kernel cell.start * factor = cell.signedLength *
    (Graph.pairing ambient.adjugate gradient gradient / normalDenominator gradient.quadrance cell.start)
  rw [← normalTag_eq gradient ambient positive]
  change cell.signedLength * kernel cell.start * factor = cell.signedLength * (factor * kernel cell.start)
  ring1

/-- A common positive quadrance floor below one bounds every cleared tag denominator. -/
private theorem normalDenominator_floor {floor q : Rational} (positive : 0 < floor) (unit : floor ≤ 1)
    (below : floor ≤ q) (time : Rational) : floor ^ 2 / 2 ≤ normalDenominator q time := by
  have square := Arithmetic.pow_le_pow_direct positive.le below 2
  have floorSquare : floor ^ 2 ≤ floor := by
    calc
      _ = floor * floor := pow_two _
      _ ≤ 1 * floor := Arithmetic.mul_le_mul_of_nonneg_right_direct unit positive.le
      _ = _ := Fraction.Field.one_mul _
  have left := Basic.le_min (floorSquare.trans below) square
  have right := square.trans (Basic.le_max_right q (q ^ 2))
  have timeFloor := QuarterPeriod.floor_le_norm (lower := 1) (parameter := 1)
    (by decide +kernel) (Basic.le_refl _) (Basic.le_refl _) time
  rw [QuarterPeriod.norm, Fraction.Field.one_mul] at timeFloor
  calc
    floor ^ 2 / 2 = floor ^ 2 * (1 / 2) := by
      rw [Fraction.Field.div_eq_mul_inv_direct (floor ^ 2), Fraction.Field.div_eq_mul_inv_direct 1,
        Fraction.Field.one_mul]
    _ ≤ floor ^ 2 * ((1 - time) ^ 2 + time ^ 2) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct timeFloor (Arithmetic.sq_nonneg_direct _)
    _ = floor ^ 2 * (1 - time) ^ 2 + floor ^ 2 * time ^ 2 := by ring1
    _ ≤ normalDenominator q time := Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct left (Arithmetic.sq_nonneg_direct _))
      (Arithmetic.mul_le_mul_of_nonneg_right_direct right (Arithmetic.sq_nonneg_direct _))

/-- A common change bound for each argument bounds either extremum in one direction. -/
private theorem extrema_sub_le {a b c d gap : Rational} (first : a - c ≤ gap) (second : b - d ≤ gap) :
    min a b - min c d ≤ gap ∧ max a b - max c d ≤ gap := by
  constructor
  · rcases Basic.le_total c d with ordered | ordered
    · rw [Basic.min_eq_left ordered]
      exact (Arithmetic.sub_le_sub_right_direct (Basic.min_le_left a b) c).trans first
    · rw [Basic.min_eq_right ordered]
      exact (Arithmetic.sub_le_sub_right_direct (Basic.min_le_right a b) d).trans second
  · apply (Arithmetic.sub_le_iff_le_add_direct).mpr
    apply Basic.max_le
    · exact (Arithmetic.sub_le_iff_le_add_direct.mp first).trans
        (Arithmetic.add_le_add_direct (Basic.le_refl gap) (Basic.le_max_left c d))
    · exact (Arithmetic.sub_le_iff_le_add_direct.mp second).trans
        (Arithmetic.add_le_add_direct (Basic.le_refl gap) (Basic.le_max_right c d))

/-- The absolute change of either extremum is bounded by the two argument changes. -/
private theorem abs_extrema_sub_le {a b c d gap : Rational}
    (first : Fraction.abs (a - c) ≤ gap) (second : Fraction.abs (b - d) ≤ gap) :
    Fraction.abs (min a b - min c d) ≤ gap ∧ Fraction.abs (max a b - max c d) ≤ gap := by
  have forward := extrema_sub_le ((Basic.le_max_left _ _).trans first) ((Basic.le_max_left _ _).trans second)
  rw [abs_sub_comm_direct a c] at first
  rw [abs_sub_comm_direct b d] at second
  have backward := extrema_sub_le ((Basic.le_max_left _ _).trans first) ((Basic.le_max_left _ _).trans second)
  constructor
  · change max (min a b - min c d) (-(min a b - min c d)) ≤ gap
    rw [show -(min a b - min c d) = min c d - min a b by ring1]
    exact Basic.max_le forward.1 backward.1
  · change max (max a b - max c d) (-(max a b - max c d)) ≤ gap
    rw [show -(max a b - max c d) = max c d - max a b by ring1]
    exact Basic.max_le forward.2 backward.2

/-- The original denominator varies linearly with quadrance over the original unit quarter tags. -/
private theorem abs_normalDenominator_sub_le {left right upper gap time : Rational}
    (leftNonnegative : 0 ≤ left) (rightNonnegative : 0 ≤ right)
    (leftUpper : left ≤ upper) (rightUpper : right ≤ upper) (inside : QuarterPeriod.span.Contains time)
    (distance : Fraction.abs (right - left) ≤ gap) :
    Fraction.abs (normalDenominator right time - normalDenominator left time) ≤ max 1 (2 * upper) * gap := by
  let rate := max 1 (2 * upper)
  have gapNonnegative := (Arithmetic.abs_nonneg_direct _).trans distance
  have rateNonnegative : 0 ≤ rate :=
    (show (0 : Rational) ≤ 1 by decide +kernel).trans (Basic.le_max_left _ _)
  have linear : gap ≤ rate * gap := by
    have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_left 1 (2 * upper)) gapNonnegative
    rwa [Fraction.Field.one_mul] at scaled
  have square : Fraction.abs (right ^ 2 - left ^ 2) ≤ rate * gap := by
    have sumNonnegative : 0 ≤ right + left :=
      (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
        (Arithmetic.add_le_add_direct rightNonnegative leftNonnegative)
    rw [show right ^ 2 - left ^ 2 = (right + left) * (right - left) by ring1, abs_mul_direct,
      abs_of_nonnegative sumNonnegative]
    have sum : right + left ≤ rate :=
      (Arithmetic.add_le_add_direct rightUpper leftUpper).trans_eq (by ring1) |>.trans (Basic.le_max_right _ _)
    exact Arithmetic.mul_le_mul_direct sum distance (Arithmetic.abs_nonneg_direct _) rateNonnegative
  have weights := abs_extrema_sub_le (distance.trans linear) square
  let u := (1 - time) ^ 2
  let v := time ^ 2
  have uNonnegative : 0 ≤ u := Arithmetic.sq_nonneg_direct _
  have vNonnegative : 0 ≤ v := Arithmetic.sq_nonneg_direct _
  have sum : u + v ≤ 1 := by
    change 0 ≤ time ∧ time ≤ 1 at inside
    apply Arithmetic.le_of_sub_nonneg_direct
    rw [show 1 - (u + v) = (2 * time) * (1 - time) by unfold u v; ring1]
    exact Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel) inside.1) (Arithmetic.sub_nonneg_direct inside.2)
  have split : normalDenominator right time - normalDenominator left time =
      (min right (right ^ 2) - min left (left ^ 2)) * u + (max right (right ^ 2) - max left (left ^ 2)) * v := by
    unfold normalDenominator u v
    ring1
  rw [split]
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative uNonnegative, abs_of_nonnegative vNonnegative]
  calc
    _ ≤ rate * gap * u + rate * gap * v := Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct weights.1 uNonnegative)
      (Arithmetic.mul_le_mul_of_nonneg_right_direct weights.2 vNonnegative)
    _ = rate * gap * (u + v) := by ring1
    _ ≤ rate * gap * 1 := Arithmetic.mul_le_mul_of_nonneg_left_direct sum
      (Arithmetic.mul_nonneg_direct rateNonnegative gapNonnegative)
    _ = _ := Fraction.Field.mul_one_direct _

/-- The ambient quarter's absolute change allowance using a common quadrance and cofactor enclosure.

The two input gaps bound the absolute changes in the original quadrance
and signed cofactor. The remaining inputs are a positive lower
quadrance, an upper quadrance, and a bound on the first cofactor magnitude.
-/
public def normalQuarterVariation (floor upper cofactorMagnitude quadranceGap cofactorGap : Rational) :
    Rational :=
  let ceiling := (floor ^ 2 / 2)⁻¹
  cofactorGap * ceiling + cofactorMagnitude * (max 1 (2 * upper) * quadranceGap * (ceiling * ceiling))

/-- A positive common denominator floor pays the difference of the original signed quotients. -/
private theorem abs_quotient_sub_le {left right leftD rightD floor cGap dGap magnitude : Rational}
    (positive : 0 < floor) (leftFloor : floor ≤ leftD) (rightFloor : floor ≤ rightD)
    (cBound : Fraction.abs (right - left) ≤ cGap) (dBound : Fraction.abs (rightD - leftD) ≤ dGap)
    (magnitudeBound : Fraction.abs left ≤ magnitude) :
    Fraction.abs (right / rightD - left / leftD) ≤ cGap * floor⁻¹ + magnitude * (dGap * (floor⁻¹ * floor⁻¹)) := by
  let l := leftD⁻¹
  let r := rightD⁻¹
  let c := floor⁻¹
  have leftPositive := positive.trans_le leftFloor
  have rightPositive := positive.trans_le rightFloor
  have lNonnegative := (Field.inv_pos_direct leftPositive).le
  have rNonnegative := (Field.inv_pos_direct rightPositive).le
  have cNonnegative := (Field.inv_pos_direct positive).le
  have leftLe := Field.inv_le_inv_of_pos_direct positive leftFloor
  have rightLe := Field.inv_le_inv_of_pos_direct positive rightFloor
  have inverseGap : r - l = (leftD - rightD) * (l * r) := by
    calc
      _ = r * (leftD * l) - l * (rightD * r) := by
        dsimp only [l, r]
        rw [Fraction.Field.mul_inv_cancel _ leftPositive.ne', Fraction.Field.mul_inv_cancel _ rightPositive.ne',
          Fraction.Field.mul_one_direct, Fraction.Field.mul_one_direct]
      _ = _ := by ring1
  have split : right / rightD - left / leftD = (right - left) * r + left * (r - l) := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    unfold r l
    ring1
  rw [split]
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative rNonnegative, inverseGap, abs_mul_direct,
    abs_sub_comm_direct leftD rightD, abs_of_nonnegative (Arithmetic.mul_nonneg_direct lNonnegative rNonnegative)]
  exact Arithmetic.add_le_add_direct (Arithmetic.mul_le_mul_direct cBound rightLe rNonnegative
    ((Arithmetic.abs_nonneg_direct _).trans cBound))
    (Arithmetic.mul_le_mul_direct magnitudeBound (Arithmetic.mul_le_mul_direct dBound
      (Arithmetic.mul_le_mul_direct leftLe rightLe rNonnegative cNonnegative)
      (Arithmetic.mul_nonneg_direct lNonnegative rNonnegative) ((Arithmetic.abs_nonneg_direct _).trans dBound))
      (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _)
        (Arithmetic.mul_nonneg_direct lNonnegative rNonnegative))
      ((Arithmetic.abs_nonneg_direct _).trans magnitudeBound))

/-- The original ambient normal reference obeys a rational variation bound on its original tags.

A common positive quadrance floor and upper bound apply to both
actual gradients. The original signed cofactor may have either sign,
and the supplied gap bounds concern the actual two input jets.
-/
public theorem abs_normalQuarter_sub_le (grid : QuarterPeriod.Quadrature)
    (left right : Vector3 Rational) (first last : Matrix3 Rational)
    {floor upper magnitude quadranceGap cofactorGap : Rational}
    (positive : 0 < floor) (unit : floor ≤ 1) (leftFloor : floor ≤ left.quadrance)
    (rightFloor : floor ≤ right.quadrance) (leftUpper : left.quadrance ≤ upper) (rightUpper : right.quadrance ≤ upper)
    (cofactorBound : Fraction.abs (Graph.pairing first.adjugate left left) ≤ magnitude)
    (quadranceBound : Fraction.abs (right.quadrance - left.quadrance) ≤ quadranceGap)
    (cofactorGapBound : Fraction.abs (Graph.pairing last.adjugate right right -
      Graph.pairing first.adjugate left left) ≤ cofactorGap) :
    Fraction.abs (normalQuarter grid right last - normalQuarter grid left first) ≤
      normalQuarterVariation floor upper magnitude quadranceGap cofactorGap := by
  let leftValue (time : Rational) := Graph.pairing first.adjugate left left / normalDenominator left.quadrance time
  let rightValue (time : Rational) := Graph.pairing last.adjugate right right / normalDenominator right.quadrance time
  have paid := grid.chain.weightedReading_sub_le grid.ordered
    (fun cell => rightValue cell.start) (fun cell => leftValue cell.start) (fun cell member =>
      abs_quotient_sub_le (Field.div_pos_direct (Arithmetic.pow_pos_direct positive 2) (by decide +kernel))
        (normalDenominator_floor positive unit leftFloor cell.start)
        (normalDenominator_floor positive unit rightFloor cell.start) cofactorGapBound
        (abs_normalDenominator_sub_le (positive.le.trans leftFloor) (positive.le.trans rightFloor)
          leftUpper rightUpper (grid.contained member).1 quadranceBound)
        cofactorBound)
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at paid
  rw [normalQuarter_eq_tagged grid left first (positive.trans_le leftFloor),
    normalQuarter_eq_tagged grid right last (positive.trans_le rightFloor)]
  exact paid

end Purelib.Geometry.Surfaces.Implicit.Transversal
