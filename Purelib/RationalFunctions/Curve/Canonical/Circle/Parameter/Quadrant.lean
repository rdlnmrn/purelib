module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Diamond.Homography
public import Purelib.Geometry.Plane.Quadrant
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.RationalFunctions.Curve.Canonical.Circle.Differential
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Original rational circle parameters on their four quadrant charts

Negation and reciprocal parameters keep every finite original circle point
in one unit-quarter chart. The corresponding original matrices and signed
diamond coordinates retain genuine quotient tangents and denominator floors.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Quadrant Point)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Projective

/-- The original fractional-linear matrix sends its actual circle quadrant to the unit-quarter parameter. -/
@[expose] def quadrantMatrix (entry : Quadrant) : Matrix2 Rational :=
  if entry.val = 0 then ⟨1, 0, 0, 1⟩
  else if entry.val = 1 then ⟨0, 1, 1, 0⟩
  else if entry.val = 2 then ⟨0, 1, -1, 0⟩
  else ⟨-1, 0, 0, 1⟩

/-- The finite scalar parameter domain of the original closed circle quadrant.

The two bounded domains retain their actual axis endpoints. The two
unbounded scalar domains concern only finite rational parameters and use
reciprocal matrices with a genuine denominator floor one.
-/
@[expose] def quadrantDomain (entry : Quadrant) (time : Rational) : Prop :=
  if entry.val = 0 then 0 ≤ time ∧ time ≤ 1
  else if entry.val = 1 then 1 ≤ time
  else if entry.val = 2 then time ≤ -1
  else -1 ≤ time ∧ time ≤ 0

/-- Decide the same original finite scalar quadrant domain by its retained rational endpoint comparisons. -/
instance quadrantDomainDecidable (entry : Quadrant) (time : Rational) : Decidable (quadrantDomain entry time) := by
  unfold quadrantDomain
  split
  · infer_instance
  · split
    · infer_instance
    · split <;> infer_instance

/-- The first original quadrant matrix reads the unchanged original circle parameter. -/
theorem quadrantMatrix_zero_value (time : Rational) :
    Homography.Parameter.value (quadrantMatrix 0) time = time := by
  change (1 * time + 0) / (0 * time + 1) = time
  rewrite [show 1 * time + 0 = time by ring1, show 0 * time + 1 = (1 : Rational) by ring1,
    Fraction.Field.div_eq_mul_inv_direct, show (1 : Rational)⁻¹ = 1 by decide]
  ring1

/-- The second original quadrant matrix reads the reciprocal of its positive original circle parameter. -/
theorem quadrantMatrix_one_value (time : Rational) :
    Homography.Parameter.value (quadrantMatrix 1) time = 1 / time := by
  change (0 * time + 1) / (1 * time + 0) = 1 / time
  apply congrArg₂ (fun numerator denominator : Rational => numerator / denominator) <;> ring1

/-- The third original quadrant matrix reads the reciprocal of the negated original circle parameter. -/
theorem quadrantMatrix_two_value (time : Rational) :
    Homography.Parameter.value (quadrantMatrix 2) time = 1 / (-time) := by
  change (0 * time + 1) / ((-1) * time + 0) = 1 / (-time)
  apply congrArg₂ (fun numerator denominator : Rational => numerator / denominator) <;> ring1

/-- The fourth original quadrant matrix reads the negated original circle parameter. -/
theorem quadrantMatrix_three_value (time : Rational) :
    Homography.Parameter.value (quadrantMatrix 3) time = -time := by
  change ((-1) * time + 0) / (0 * time + 1) = -time
  rewrite [show (-1) * time + 0 = -time by ring1, show 0 * time + 1 = (1 : Rational) by ring1,
    Fraction.Field.div_eq_mul_inv_direct, show (1 : Rational)⁻¹ = 1 by decide]
  ring1

/-- Each bounded original quadrant is one of the four retained coordinate positions. -/
private theorem indices : ∀ entry : Quadrant, entry = 0 ∨ entry = 1 ∨ entry = 2 ∨ entry = 3 := by decide

/-- The same original quadrant domain gives a true denominator floor one for its actual matrix. -/
theorem quadrant_denominator_lower (entry : Quadrant) (time : Rational) (inside : quadrantDomain entry time) :
    1 ≤ Homography.Parameter.denominator (quadrantMatrix entry) time := by
  rcases indices entry with rfl | rfl | rfl | rfl
  · change 1 ≤ 0 * time + 1
    rewrite [show 0 * time + 1 = (1 : Rational) by ring1]
    exact Basic.le_refl _
  · change 1 ≤ 1 * time + 0
    change 1 ≤ time at inside
    exact inside.trans_eq (by ring1)
  · change 1 ≤ (-1) * time + 0
    change time ≤ -1 at inside
    exact (Arithmetic.neg_le_neg_direct inside).trans_eq (by ring1)
  · change 1 ≤ 0 * time + 1
    rewrite [show 0 * time + 1 = (1 : Rational) by ring1]
    exact Basic.le_refl _

/-- The same original quadrant domain puts its actual matrix quotient throughout the unit-quarter interval. -/
theorem quadrant_inside (entry : Quadrant) (time : Rational) (inside : quadrantDomain entry time) :
    0 ≤ Homography.Parameter.value (quadrantMatrix entry) time ∧
      Homography.Parameter.value (quadrantMatrix entry) time ≤ 1 := by
  rcases indices entry with rfl | rfl | rfl | rfl
  · rewrite [quadrantMatrix_zero_value]
    exact inside
  · rewrite [quadrantMatrix_one_value]
    change 1 ≤ time at inside
    have positive := (by decide : (0 : Rational) < 1).trans_le inside
    refine ⟨Field.div_nonneg_direct (by decide) positive.le, ?_⟩
    exact (Field.div_le_iff_pos positive).mpr (inside.trans_eq (by ring1))
  · rewrite [quadrantMatrix_two_value]
    change time ≤ -1 at inside
    have floor : 1 ≤ -time := (Arithmetic.neg_le_neg_direct inside).trans_eq (by ring1)
    have positive := (by decide : (0 : Rational) < 1).trans_le floor
    refine ⟨Field.div_nonneg_direct (by decide) positive.le, ?_⟩
    exact (Field.div_le_iff_pos positive).mpr (floor.trans_eq (by ring1))
  · rewrite [quadrantMatrix_three_value]
    change -1 ≤ time ∧ time ≤ 0 at inside
    exact ⟨(Arithmetic.neg_le_neg_direct inside.2).trans_eq (by ring1),
      (Arithmetic.neg_le_neg_direct inside.1).trans_eq (by ring1)⟩

/-- The oriented radial coordinate on the original quadrant's diamond side.

Odd quarters complement the actual original unit-quarter coordinate. This
keeps the canonical counterclockwise side orientation, including descending
physical source intervals and their original axis endpoints.
-/
@[expose] def quadrantValue (entry : Quadrant) (time : Rational) : Rational :=
  let value := Diamond.value (Homography.Parameter.value (quadrantMatrix entry) time)
  if entry.val = 1 ∨ entry.val = 3 then 1 - value else value

/-- The genuine signed tangent of the same original matrix and diamond-coordinate composition. -/
@[expose] def quadrantTangent (entry : Quadrant) (time : Rational) : Rational :=
  let value := Diamond.tangent (Homography.Parameter.value (quadrantMatrix entry) time) *
    Homography.Parameter.derivative (quadrantMatrix entry) time
  if entry.val = 1 ∨ entry.val = 3 then -value else value

/-- Actual finite quadrant parameters have their genuine original radial coordinate in the unit interval. -/
theorem quadrantValue_inside (entry : Quadrant) (time : Rational) (inside : quadrantDomain entry time) :
    0 ≤ quadrantValue entry time ∧ quadrantValue entry time ≤ 1 := by
  have mapped := quadrant_inside entry time inside
  have actual := Diamond.inside mapped.1 mapped.2
  by_cases complement : entry.val = 1 ∨ entry.val = 3
  · rewrite [quadrantValue, ite_eq_left complement]
    exact ⟨Arithmetic.sub_nonneg_direct actual.2,
      (Arithmetic.sub_le_sub_left_direct actual.1 1).trans_eq (by ring1)⟩
  · rewrite [quadrantValue, ite_eq_right complement]
    exact actual

/-- The actual reciprocal circle parameter preserves its genuine angular kernel with its squared Jacobian. -/
private theorem reciprocal_kernel (time : Rational) (nonzero : time ≠ 0) :
    (2 / (1 + (1 / time) ^ 2)) * (1 / time ^ 2) = 2 / (1 + time ^ 2) := by
  have cancel := Fraction.Field.div_mul_cancel_of_ne 1 time nonzero
  have denominator : (1 + (1 / time) ^ 2) * time ^ 2 = 1 + time ^ 2 := by
    calc
      _ = (1 / time * time) ^ 2 + time ^ 2 := by ring1
      _ = _ := by rewrite [cancel]; ring1
  rewrite [Fraction.Field.div_mul_div_direct, denominator]
  exact congrArg (fun value : Rational => value / (1 + time ^ 2)) (by ring1)

/-- The original unchanged matrix has its actual unit tangent. -/
private theorem quadrantMatrix_zero_derivative (time : Rational) :
    Homography.Parameter.derivative (quadrantMatrix 0) time = 1 := by
  change (1 * 1 - 0 * 0) / (0 * time + 1) ^ 2 = (1 : Rational)
  rewrite [show 0 * time + 1 = (1 : Rational) by ring1]
  decide

/-- The original positive reciprocal matrix has its actual negative reciprocal-square tangent. -/
private theorem quadrantMatrix_one_derivative (time : Rational) :
    Homography.Parameter.derivative (quadrantMatrix 1) time = -(1 / time ^ 2) := by
  change (0 * 0 - 1 * 1) / (1 * time + 0) ^ 2 = -(1 / time ^ 2)
  rewrite [show 1 * time + 0 = time by ring1, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The original negative reciprocal matrix has its actual positive reciprocal-square tangent. -/
private theorem quadrantMatrix_two_derivative (time : Rational) :
    Homography.Parameter.derivative (quadrantMatrix 2) time = 1 / (-time) ^ 2 := by
  change (0 * 0 - 1 * (-1)) / ((-1) * time + 0) ^ 2 = 1 / (-time) ^ 2
  apply congrArg₂ (fun numerator denominator : Rational => numerator / denominator)
  · ring1
  · apply congrArg (fun value : Rational => value ^ 2)
    ring1

/-- The original negation matrix has its actual negative unit tangent. -/
private theorem quadrantMatrix_three_derivative (time : Rational) :
    Homography.Parameter.derivative (quadrantMatrix 3) time = -1 := by
  change ((-1) * 1 - 0 * 0) / (0 * time + 1) ^ 2 = (-1 : Rational)
  rewrite [show 0 * time + 1 = (1 : Rational) by ring1]
  decide

/-- The actual signed quadrant coordinate pulls its original diamond-side kernel back to the same circle kernel.

The true matrix and diamond quotient tangents supply the signed Jacobian.
Reciprocal quarters use their original nonzero parameter domain; bounded
quarters include both original axes and the stationary parameter zero.
-/
theorem quadrant_kernel (entry : Quadrant) (time : Rational) (inside : quadrantDomain entry time) :
    (1 / ((1 - quadrantValue entry time) ^ 2 + quadrantValue entry time ^ 2)) *
      quadrantTangent entry time = 2 / (1 + time ^ 2) := by
  have mapped := quadrant_inside entry time inside
  have defined := ((by decide : (0 : Rational) < 1).trans_le
    (Diamond.denominator_bounds mapped.1 mapped.2).1).ne'
  have original := Diamond.kernel (Homography.Parameter.value (quadrantMatrix entry) time) defined
  rcases indices entry with rfl | rfl | rfl | rfl
  · change (1 / ((1 - Diamond.value (Homography.Parameter.value (quadrantMatrix 0) time)) ^ 2 +
        Diamond.value (Homography.Parameter.value (quadrantMatrix 0) time) ^ 2)) *
      (Diamond.tangent (Homography.Parameter.value (quadrantMatrix 0) time) *
        Homography.Parameter.derivative (quadrantMatrix 0) time) = _
    rewrite [quadrantMatrix_zero_value, quadrantMatrix_zero_derivative]
    rewrite [quadrantMatrix_zero_value] at original
    exact (show _ = (1 / ((1 - Diamond.value time) ^ 2 + Diamond.value time ^ 2)) *
      Diamond.tangent time by ring1).trans original
  · change (1 / ((1 - (1 - Diamond.value (Homography.Parameter.value (quadrantMatrix 1) time))) ^ 2 +
        (1 - Diamond.value (Homography.Parameter.value (quadrantMatrix 1) time)) ^ 2)) *
      (-(Diamond.tangent (Homography.Parameter.value (quadrantMatrix 1) time) *
        Homography.Parameter.derivative (quadrantMatrix 1) time)) = _
    rewrite [quadrantMatrix_one_value, quadrantMatrix_one_derivative]
    rewrite [quadrantMatrix_one_value] at original
    have positive := (by decide : (0 : Rational) < 1).trans_le inside
    have radius : (1 - (1 - Diamond.value (1 / time))) ^ 2 + (1 - Diamond.value (1 / time)) ^ 2 =
        (1 - Diamond.value (1 / time)) ^ 2 + Diamond.value (1 / time) ^ 2 := by ring1
    rewrite [radius]
    calc
      _ = ((1 / ((1 - Diamond.value (1 / time)) ^ 2 + Diamond.value (1 / time) ^ 2)) *
        Diamond.tangent (1 / time)) * (1 / time ^ 2) := by ring1
      _ = _ := (congrArg (fun value : Rational => value * (1 / time ^ 2)) original).trans
        (reciprocal_kernel time positive.ne')
  · change (1 / ((1 - Diamond.value (Homography.Parameter.value (quadrantMatrix 2) time)) ^ 2 +
        Diamond.value (Homography.Parameter.value (quadrantMatrix 2) time) ^ 2)) *
      (Diamond.tangent (Homography.Parameter.value (quadrantMatrix 2) time) *
        Homography.Parameter.derivative (quadrantMatrix 2) time) = _
    rewrite [quadrantMatrix_two_value, quadrantMatrix_two_derivative]
    rewrite [quadrantMatrix_two_value] at original
    have positive : 0 < -time := (by decide : (0 : Rational) < 1).trans_le
      ((Arithmetic.neg_le_neg_direct inside).trans_eq (by ring1))
    calc
      _ = ((1 / ((1 - Diamond.value (1 / (-time))) ^ 2 + Diamond.value (1 / (-time)) ^ 2)) *
        Diamond.tangent (1 / (-time))) * (1 / (-time) ^ 2) := by ring1
      _ = 2 / (1 + (-time) ^ 2) :=
        (congrArg (fun value : Rational => value * (1 / (-time) ^ 2)) original).trans
          (reciprocal_kernel (-time) positive.ne')
      _ = _ := congrArg (fun value : Rational => 2 / value) (by ring1)
  · change (1 / ((1 - (1 - Diamond.value (Homography.Parameter.value (quadrantMatrix 3) time))) ^ 2 +
        (1 - Diamond.value (Homography.Parameter.value (quadrantMatrix 3) time)) ^ 2)) *
      (-(Diamond.tangent (Homography.Parameter.value (quadrantMatrix 3) time) *
        Homography.Parameter.derivative (quadrantMatrix 3) time)) = _
    rewrite [quadrantMatrix_three_value, quadrantMatrix_three_derivative]
    rewrite [quadrantMatrix_three_value] at original
    have radius : (1 - (1 - Diamond.value (-time))) ^ 2 + (1 - Diamond.value (-time)) ^ 2 =
        (1 - Diamond.value (-time)) ^ 2 + Diamond.value (-time) ^ 2 := by ring1
    rewrite [radius]
    exact (show _ = (1 / ((1 - Diamond.value (-time)) ^ 2 + Diamond.value (-time) ^ 2)) *
      Diamond.tangent (-time) by ring1).trans
        (original.trans (congrArg (fun value : Rational => 2 / value) (by ring1)))

/-- Two original parameters in the same closed quadrant retain that domain along their actual signed affine interval. -/
theorem quadrantDomain_between (entry : Quadrant) (first last time : Rational)
    (initial : quadrantDomain entry first) (terminal : quadrantDomain entry last)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    quadrantDomain entry (first + (last - first) * time) := by
  rcases indices entry with rfl | rfl | rfl | rfl
  · have original := Purelib.Geometry.Rational.Box.coordinate_between initial terminal ⟨lower, upper⟩
    exact (show first + time * (last - first) = first + (last - first) * time by ring1) ▸ original
  · change 1 ≤ first at initial
    change 1 ≤ last at terminal
    change 1 ≤ first + (last - first) * time
    apply Arithmetic.le_of_sub_nonneg_direct
    exact (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct initial) (Arithmetic.sub_nonneg_direct upper))
      (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct terminal) lower)).trans_eq (by ring1)
  · change first ≤ -1 at initial
    change last ≤ -1 at terminal
    change first + (last - first) * time ≤ -1
    apply Arithmetic.le_of_sub_nonneg_direct
    exact (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct initial) (Arithmetic.sub_nonneg_direct upper))
      (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct terminal) lower)).trans_eq (by ring1)
  · change -1 ≤ first ∧ first ≤ 0 at initial
    change -1 ≤ last ∧ last ≤ 0 at terminal
    have original := Purelib.Geometry.Rational.Box.coordinate_between initial terminal ⟨lower, upper⟩
    exact (show first + time * (last - first) = first + (last - first) * time by ring1) ▸ original

/-- A supplied original restricted matrix reads the same actual quadrant quotient throughout its physical interval. -/
theorem quadrant_restrict_value (entry : Quadrant) (first last : Rational) (matrix : Matrix2 Rational)
    (original : matrix = Homography.Parameter.restrict (quadrantMatrix entry) first last) (time : Rational) :
    Homography.Parameter.value matrix time =
      Homography.Parameter.value (quadrantMatrix entry) (first + (last - first) * time) := by
  rewrite [original]
  exact Homography.Parameter.restrict_value _ _ _ _

/-- The same supplied original restricted matrix retains the actual signed physical-interval tangent. -/
theorem quadrant_restrict_derivative (entry : Quadrant) (first last : Rational) (matrix : Matrix2 Rational)
    (original : matrix = Homography.Parameter.restrict (quadrantMatrix entry) first last) (time : Rational) :
    Homography.Parameter.derivative matrix time =
      (last - first) *
        Homography.Parameter.derivative (quadrantMatrix entry) (first + (last - first) * time) := by
  rewrite [original]
  exact Homography.Parameter.restrict_derivative _ _ _ _

/-- The same supplied original quadrant restriction keeps its actual denominator floor one over the entire unit cell. -/
theorem quadrant_restrict_floor (entry : Quadrant) (first last : Rational) (matrix : Matrix2 Rational)
    (original : matrix = Homography.Parameter.restrict (quadrantMatrix entry) first last)
    (initial : quadrantDomain entry first) (terminal : quadrantDomain entry last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    1 ≤ Homography.Parameter.denominator matrix time := by
  rewrite [original]
  exact Homography.Parameter.restrict_floor_le _ _ _ _ time
    (quadrant_denominator_lower entry first initial) (quadrant_denominator_lower entry last terminal) ⟨lower, upper⟩

/-- The supplied original quadrant restriction keeps its actual quotient throughout the unit quarter. -/
theorem quadrant_restrict_inside (entry : Quadrant) (first last : Rational) (matrix : Matrix2 Rational)
    (original : matrix = Homography.Parameter.restrict (quadrantMatrix entry) first last)
    (initial : quadrantDomain entry first) (terminal : quadrantDomain entry last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ Homography.Parameter.value matrix time ∧
      Homography.Parameter.value matrix time ≤ 1 := by
  rewrite [quadrant_restrict_value entry first last matrix original time]
  exact quadrant_inside entry _ (quadrantDomain_between entry first last time initial terminal lower upper)

/-- The actual physical quadrant tangent has a finite squared budget read from its same retained restricted matrix. -/
theorem quadrant_interval_tangent_bound (entry : Quadrant) (first last : Rational) (matrix : Matrix2 Rational)
    (original : matrix = Homography.Parameter.restrict (quadrantMatrix entry) first last)
    (initial : quadrantDomain entry first) (terminal : quadrantDomain entry last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((last - first) * quadrantTangent entry (first + (last - first) * time)) ^ 2 ≤
      16 * (matrix.determinant ^ 2 / (1 : Rational) ^ 4) := by
  have actual := Diamond.homography_tangent_bound matrix 1 time (by decide)
    (quadrant_restrict_floor entry first last matrix original initial terminal time lower upper)
    (quadrant_restrict_inside entry first last matrix original initial terminal time lower upper)
  have reading : ((last - first) * quadrantTangent entry (first + (last - first) * time)) ^ 2 =
      (Diamond.tangent (Homography.Parameter.value matrix time) * Homography.Parameter.derivative matrix time) ^ 2 := by
    rewrite [quadrant_restrict_value entry first last matrix original time,
      quadrant_restrict_derivative entry first last matrix original time]
    dsimp only [quadrantTangent]
    by_cases complement : entry.val = 1 ∨ entry.val = 3
    · simp only [-eq_self, -iff_self, ite_eq_left complement]
      ring1
    · simp only [-eq_self, -iff_self, ite_eq_right complement]
      ring1
  exact reading.trans_le actual

/-- Two actual times have the finite squared quadrant-coordinate displacement paid by the same original matrix. -/
theorem quadrant_interval_displacement_bound (entry : Quadrant) (first last : Rational) (matrix : Matrix2 Rational)
    (original : matrix = Homography.Parameter.restrict (quadrantMatrix entry) first last)
    (initial : quadrantDomain entry first) (terminal : quadrantDomain entry last)
    (x y : Rational) (xLower : 0 ≤ x) (xUpper : x ≤ 1) (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (quadrantValue entry (first + (last - first) * x) -
      quadrantValue entry (first + (last - first) * y)) ^ 2 ≤
      (16 * (matrix.determinant ^ 2 / (1 : Rational) ^ 4)) * (x - y) ^ 2 := by
  have actual := Diamond.homography_displacement_bound matrix 1 x y (by decide)
    (quadrant_restrict_floor entry first last matrix original initial terminal x xLower xUpper)
    (quadrant_restrict_floor entry first last matrix original initial terminal y yLower yUpper)
    (quadrant_restrict_inside entry first last matrix original initial terminal x xLower xUpper)
    (quadrant_restrict_inside entry first last matrix original initial terminal y yLower yUpper)
  have reading : (quadrantValue entry (first + (last - first) * x) -
      quadrantValue entry (first + (last - first) * y)) ^ 2 =
      (Diamond.value (Homography.Parameter.value matrix x) -
        Diamond.value (Homography.Parameter.value matrix y)) ^ 2 := by
    rewrite [quadrant_restrict_value entry first last matrix original x,
      quadrant_restrict_value entry first last matrix original y]
    dsimp only [quadrantValue]
    by_cases complement : entry.val = 1 ∨ entry.val = 3
    · simp only [-eq_self, -iff_self, ite_eq_left complement]
      ring1
    · simp only [-eq_self, -iff_self, ite_eq_right complement]
      rfl
  exact reading.trans_le actual

/-- The actual signed quadrant-coordinate remainder has a finite fourth-power budget from its retained matrix. -/
theorem quadrant_interval_remainder_bound (entry : Quadrant) (first last : Rational) (matrix : Matrix2 Rational)
    (original : matrix = Homography.Parameter.restrict (quadrantMatrix entry) first last)
    (initial : quadrantDomain entry first) (terminal : quadrantDomain entry last)
    (x y : Rational) (xLower : 0 ≤ x) (xUpper : x ≤ 1) (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (quadrantValue entry (first + (last - first) * x) - quadrantValue entry (first + (last - first) * y) -
      ((last - first) * quadrantTangent entry (first + (last - first) * y)) * (x - y)) ^ 2 ≤
      (32 * ((matrix.determinant ^ 2 / (1 : Rational) ^ 4) ^ 2 +
        (matrix.determinant * matrix.c) ^ 2 / (1 : Rational) ^ 6)) * (x - y) ^ 4 := by
  have actual := Diamond.homography_remainder_bound matrix 1 x y (by decide)
    (quadrant_restrict_floor entry first last matrix original initial terminal x xLower xUpper)
    (quadrant_restrict_floor entry first last matrix original initial terminal y yLower yUpper)
    (quadrant_restrict_inside entry first last matrix original initial terminal x xLower xUpper)
    (quadrant_restrict_inside entry first last matrix original initial terminal y yLower yUpper)
  have reading : (quadrantValue entry (first + (last - first) * x) -
      quadrantValue entry (first + (last - first) * y) -
      ((last - first) * quadrantTangent entry (first + (last - first) * y)) * (x - y)) ^ 2 =
      (Diamond.value (Homography.Parameter.value matrix x) - Diamond.value (Homography.Parameter.value matrix y) -
        (Diamond.tangent (Homography.Parameter.value matrix y) * Homography.Parameter.derivative matrix y) *
          (x - y)) ^ 2 := by
    rewrite [quadrant_restrict_value entry first last matrix original x,
      quadrant_restrict_value entry first last matrix original y,
      quadrant_restrict_derivative entry first last matrix original y]
    dsimp only [quadrantValue, quadrantTangent]
    by_cases complement : entry.val = 1 ∨ entry.val = 3
    · simp only [-eq_self, -iff_self, ite_eq_left complement]
      ring1
    · simp only [-eq_self, -iff_self, ite_eq_right complement]
      ring1
  exact reading.trans_le actual

/-- The actual circle coordinate denominator is strictly positive at every original rational parameter. -/
private theorem point_denominator_positive (time : Rational) : 0 < time ^ 2 + 1 :=
  (Arithmetic.sq_nonneg_direct time).trans_lt
    ((show time ^ 2 = time ^ 2 + 0 by ring1).trans_lt
      (Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) (time ^ 2)))

/-- The same original unit-circle point clears to its genuine rational coordinate numerator. -/
private theorem point_scale (time : Rational) :
    Point.Vector.scale (time ^ 2 + 1)
      (⟨((circle 1).point time).re, ((circle 1).point time).im⟩ : Point Rational) =
        ⟨1 - time ^ 2, 2 * time⟩ := by
  have actual := point_coordinates time
  apply Point.ext
  · exact (Fraction.mul_comm _ _).trans actual.1
  · exact (Fraction.mul_comm _ _).trans actual.2

/-- The cleared original circle numerator lies in its same genuine parameter quadrant. -/
private theorem raw_contains (entry : Quadrant) (time : Rational) (inside : quadrantDomain entry time) :
    Quadrant.Contains entry (⟨1 - time ^ 2, 2 * time⟩ : Point Rational) := by
  rcases indices entry with rfl | rfl | rfl | rfl
  · change 0 ≤ 1 - time ^ 2 ∧ 0 ≤ 2 * time
    have bounded := Arithmetic.pow_le_pow_direct inside.1 inside.2 2
    rewrite [one_pow] at bounded
    exact ⟨Arithmetic.sub_nonneg_direct bounded, Arithmetic.mul_nonneg_direct (by decide) inside.1⟩
  · change 0 ≤ 2 * time ∧ 0 ≤ -(1 - time ^ 2)
    have positive : 0 ≤ time := (by decide : (0 : Rational) ≤ 1).trans inside
    have bounded := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) inside 2
    rewrite [one_pow] at bounded
    exact ⟨Arithmetic.mul_nonneg_direct (by decide) positive,
      (Arithmetic.sub_nonneg_direct bounded).trans_eq (by ring1)⟩
  · change 0 ≤ -(1 - time ^ 2) ∧ 0 ≤ -(2 * time)
    have floor : 1 ≤ -time := (Arithmetic.neg_le_neg_direct inside).trans_eq (by ring1)
    have bounded := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) floor 2
    rewrite [one_pow, show (-time) ^ 2 = time ^ 2 by ring1] at bounded
    exact ⟨(Arithmetic.sub_nonneg_direct bounded).trans_eq (by ring1),
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
        ((by decide : (0 : Rational) ≤ 1).trans floor)).trans_eq (by ring1)⟩
  · change 0 ≤ -(2 * time) ∧ 0 ≤ 1 - time ^ 2
    have lower : 0 ≤ -time := (Arithmetic.neg_le_neg_direct inside.2).trans_eq (by ring1)
    have upper : -time ≤ 1 := (Arithmetic.neg_le_neg_direct inside.1).trans_eq (by ring1)
    have bounded := Arithmetic.pow_le_pow_direct lower upper 2
    rewrite [one_pow, show (-time) ^ 2 = time ^ 2 by ring1] at bounded
    exact ⟨(Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) lower).trans_eq (by ring1),
      Arithmetic.sub_nonneg_direct bounded⟩

/-- The same original finite circle point belongs to its actual retained closed quadrant.

The actual positive circle denominator clears the original coordinates.
Their genuine scalar parameter signs derive closed membership, including
all finite axes and the stationary original parameter zero.
-/
theorem quadrant_point_contains (entry : Quadrant) (time : Rational) (inside : quadrantDomain entry time) :
    Quadrant.Contains entry (⟨((circle 1).point time).re, ((circle 1).point time).im⟩ : Point Rational) := by
  have rotated := congrArg (Quadrant.unrotate entry) (point_scale time)
  rewrite [Quadrant.unrotate_scale] at rotated
  have first := congrArg Point.x rotated
  have second := congrArg Point.y rotated
  dsimp only [Point.Vector.scale] at first second
  have raw := raw_contains entry time inside
  have positive := point_denominator_positive time
  constructor
  · apply Arithmetic.le_of_mul_le_mul_right_direct (c := time ^ 2 + 1) _ positive
    exact (Fraction.Field.zero_mul_direct _).trans_le
      (raw.1.trans_eq (first.symm.trans (Fraction.mul_comm _ _)))
  · apply Arithmetic.le_of_mul_le_mul_right_direct (c := time ^ 2 + 1) _ positive
    exact (Fraction.Field.zero_mul_direct _).trans_le
      (raw.2.trans_eq (second.symm.trans (Fraction.mul_comm _ _)))

/-- The actual coordinate view of every original unit-circle point excludes the coordinate origin. -/
theorem quadrant_point_nonzero (time : Rational) :
    (⟨((circle 1).point time).re, ((circle 1).point time).im⟩ : Point Rational) ≠ ⟨0, 0⟩ := by
  intro zero
  have gaussianZero := congrArg (fun point : Point Rational =>
    (⟨point.x, point.y⟩ : Purelib.Data.Gaussian.Basic.Canonical)) zero
  exact unit_point_nonzero time gaussianZero

/-- A reciprocal unit-quarter coordinate clears to the same original unrotated circle numerator. -/
private theorem reciprocal_value_cleared (time : Rational) (nonzero : time ≠ 0)
    (lower : 0 ≤ 1 / time) (upper : 1 / time ≤ 1) :
    Diamond.value (1 / time) * (time ^ 2 + 2 * time - 1) = 2 * time := by
  have original : Diamond.value (1 / time) * Diamond.denominator (1 / time) = 2 * (1 / time) :=
    Fraction.Field.div_mul_cancel_of_ne _ _
      (((by decide : (0 : Rational) < 1).trans_le (Diamond.denominator_bounds lower upper).1).ne')
  have inverse := Fraction.Field.div_mul_cancel_of_ne 1 time nonzero
  have denominator : Diamond.denominator (1 / time) * time ^ 2 = time ^ 2 + 2 * time - 1 := by
    calc
      _ = time ^ 2 + 2 * time * (1 / time * time) - (1 / time * time) ^ 2 := by
        dsimp only [Diamond.denominator]
        ring1
      _ = _ := by rewrite [inverse]; ring1
  calc
    _ = (Diamond.value (1 / time) * Diamond.denominator (1 / time)) * time ^ 2 := by
      rewrite [← denominator]
      ring1
    _ = 2 * (1 / time) * time ^ 2 := congrArg (fun value : Rational => value * time ^ 2) original
    _ = 2 * time * (1 / time * time) := by ring1
    _ = _ := by rewrite [inverse]; ring1

/-- Each actual original quadrant coordinate clears the genuine same-point rotated radial numerator. -/
private theorem quadrantValue_cleared (entry : Quadrant) (time : Rational) (inside : quadrantDomain entry time) :
    quadrantValue entry time *
      ((Quadrant.unrotate entry (⟨1 - time ^ 2, 2 * time⟩ : Point Rational)).x +
        (Quadrant.unrotate entry (⟨1 - time ^ 2, 2 * time⟩ : Point Rational)).y) =
      (Quadrant.unrotate entry (⟨1 - time ^ 2, 2 * time⟩ : Point Rational)).y := by
  have mapped := quadrant_inside entry time inside
  rcases indices entry with rfl | rfl | rfl | rfl
  · change Diamond.value (Homography.Parameter.value (quadrantMatrix 0) time) *
      (1 - time ^ 2 + 2 * time) = 2 * time
    rewrite [quadrantMatrix_zero_value]
    exact (congrArg (fun value : Rational => Diamond.value time * value)
      (show 1 - time ^ 2 + 2 * time = Diamond.denominator time by dsimp only [Diamond.denominator]; ring1)).trans
        (Fraction.Field.div_mul_cancel_of_ne _ _
          (((by decide : (0 : Rational) < 1).trans_le (Diamond.denominator_bounds inside.1 inside.2).1).ne'))
  · rewrite [quadrantMatrix_one_value] at mapped
    have positive := (by decide : (0 : Rational) < 1).trans_le inside
    have original := reciprocal_value_cleared time positive.ne' mapped.1 mapped.2
    change (1 - Diamond.value (Homography.Parameter.value (quadrantMatrix 1) time)) *
      (2 * time + -(1 - time ^ 2)) = -(1 - time ^ 2)
    rewrite [quadrantMatrix_one_value]
    calc
      _ = (time ^ 2 + 2 * time - 1) -
        Diamond.value (1 / time) * (time ^ 2 + 2 * time - 1) := by ring1
      _ = _ := by rewrite [original]; ring1
  · rewrite [quadrantMatrix_two_value] at mapped
    have floor : 1 ≤ -time := (Arithmetic.neg_le_neg_direct inside).trans_eq (by ring1)
    have positive := (by decide : (0 : Rational) < 1).trans_le floor
    have original := reciprocal_value_cleared (-time) positive.ne' mapped.1 mapped.2
    change Diamond.value (Homography.Parameter.value (quadrantMatrix 2) time) *
      (-(1 - time ^ 2) + -(2 * time)) = -(2 * time)
    rewrite [quadrantMatrix_two_value]
    exact (congrArg (fun value : Rational => Diamond.value (1 / (-time)) * value)
      (show -(1 - time ^ 2) + -(2 * time) = (-time) ^ 2 + 2 * (-time) - 1 by ring1)).trans
        (original.trans (by ring1))
  · rewrite [quadrantMatrix_three_value] at mapped
    have original : Diamond.value (-time) * Diamond.denominator (-time) = 2 * (-time) :=
      Fraction.Field.div_mul_cancel_of_ne _ _
        (((by decide : (0 : Rational) < 1).trans_le (Diamond.denominator_bounds mapped.1 mapped.2).1).ne')
    change (1 - Diamond.value (Homography.Parameter.value (quadrantMatrix 3) time)) *
      (-(2 * time) + (1 - time ^ 2)) = 1 - time ^ 2
    rewrite [quadrantMatrix_three_value]
    calc
      _ = Diamond.denominator (-time) - Diamond.value (-time) * Diamond.denominator (-time) := by
        dsimp only [Diamond.denominator]
        ring1
      _ = _ := by rewrite [original]; dsimp only [Diamond.denominator]; ring1

/-- The actual signed circle quadrant coordinate is the same original point's genuine radial coordinate.

The original circle point, quadrant and denominator witnesses remain exact.
Its positive rotated coordinate sum derives the quotient readback, so the
canonical endpoint potential can consume the actual physical point rather
than an unrelated parameter reading.
-/
theorem quadrantValue_radial (entry : Quadrant) (time : Rational) (inside : quadrantDomain entry time) :
    quadrantValue entry time =
      (Quadrant.unrotate entry (⟨((circle 1).point time).re, ((circle 1).point time).im⟩ : Point Rational)).y /
        ((Quadrant.unrotate entry (⟨((circle 1).point time).re, ((circle 1).point time).im⟩ : Point Rational)).x +
          (Quadrant.unrotate entry (⟨((circle 1).point time).re, ((circle 1).point time).im⟩ : Point Rational)).y) := by
  let point : Point Rational := ⟨((circle 1).point time).re, ((circle 1).point time).im⟩
  have positive := Quadrant.radius_positive entry point (quadrant_point_contains entry time inside)
    (quadrant_point_nonzero time)
  have rotated := congrArg (Quadrant.unrotate entry) (point_scale time)
  rewrite [Quadrant.unrotate_scale] at rotated
  have first := congrArg Point.x rotated
  have second := congrArg Point.y rotated
  dsimp only [Point.Vector.scale] at first second
  have cleared := quadrantValue_cleared entry time inside
  apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
  apply Fraction.Field.mul_right_cancel_of_ne (point_denominator_positive time).ne'
  calc
    _ = quadrantValue entry time *
      ((time ^ 2 + 1) * (Quadrant.unrotate entry point).x +
        (time ^ 2 + 1) * (Quadrant.unrotate entry point).y) := by ring1
    _ = _ := by rewrite [first, second]; exact cleared
    _ = _ := second.symm.trans (Fraction.mul_comm _ _)

/-- The fourth-quadrant radial coordinate reaches the included positive cut exactly at original parameter zero. -/
theorem quadrantValue_three_eq_one (time : Rational) (inside : quadrantDomain 3 time) :
    quadrantValue 3 time = 1 ↔ time = 0 := by
  constructor
  · intro atCut
    have cleared := quadrantValue_cleared 3 time inside
    change quadrantValue 3 time * (-(2 * time) + (1 - time ^ 2)) = 1 - time ^ 2 at cleared
    rewrite [atCut] at cleared
    apply Fraction.mul_left_cancel_of_nonzero (show (2 : Rational) ≠ 0 by decide)
    calc
      2 * time = (1 - time ^ 2) - 1 * (-(2 * time) + (1 - time ^ 2)) := by ring1
      _ = (1 - time ^ 2) - (1 - time ^ 2) :=
        congrArg (fun value : Rational => (1 - time ^ 2) - value) cleared
      _ = 2 * 0 := by ring1
  · intro zero
    cases zero
    decide

end Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter
