module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Tangent
public import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Variation of the normalized original endpoint derivatives

The signed weight direction is fixed. Its original masked mass and
affine numerator give the same components at both face parameters.
The two original mass floors control the exact cross-multiplied
difference without a square-root operation.
-/

namespace Purelib.Geometry.Space.Tetrahedron.Barycentric

open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative)
open Fraction (Rational)
open Fraction.Order

/-- A positive denominator can be left unchanged when taking the absolute value of a rational quotient. -/
private theorem abs_div_positive (numerator denominator : Rational) (positive : 0 < denominator) :
    Fraction.abs (numerator / denominator) = Fraction.abs numerator / denominator := by
  rw [Fraction.Field.div_eq_mul_inv_direct numerator, Fraction.Field.div_eq_mul_inv_direct (Fraction.abs numerator),
    abs_mul_direct, abs_of_nonnegative (Field.inv_pos_direct positive).le]

/-- A complementary face mass is at most the original full convex mass. -/
public theorem mass_le_one (point : Barycentric) (labels : Fin 4 → Bool) (side : Bool) :
    point.mass labels side ≤ 1 := by
  have total := point.mass_add labels
  cases side
  · have bound := Arithmetic.add_le_add_direct (Basic.le_refl (point.mass labels false))
      (point.mass_nonnegative labels true)
    rw [add_zero, total] at bound
    exact bound
  · have bound := Arithmetic.add_le_add_direct (point.mass_nonnegative labels false)
      (Basic.le_refl (point.mass labels true))
    rw [zero_add, total] at bound
    exact bound

/-- The same original numerator magnitude pays every normalized reading with the supplied vertex ceiling. -/
public def faceSlopeNumeratorBound (labels : Fin 4 → Bool) (side : Bool)
    (change values : Fin 4 → Rational) (ceiling : Rational) : Rational :=
  Fraction.abs (faceNumerator change labels side values) +
    ceiling * Fraction.abs (faceMassSlope change labels side)

/-- Nonnegative vertex ceilings give nonnegative original derivative-numerator bounds. -/
public theorem faceSlopeNumeratorBound_nonneg (labels : Fin 4 → Bool) (side : Bool)
    (change values : Fin 4 → Rational) (ceiling : Rational) (nonnegative : 0 ≤ ceiling) :
    0 ≤ faceSlopeNumeratorBound labels side change values ceiling := by
  unfold faceSlopeNumeratorBound
  exact (zero_add (0 : Rational)).symm.trans_le (Arithmetic.add_le_add_direct
    (Arithmetic.abs_nonneg_direct _) (Arithmetic.mul_nonneg_direct nonnegative (Arithmetic.abs_nonneg_direct _)))

/-- Bound the exact signed derivative numerator by its fixed numerator and the normalized affine reading. -/
private theorem faceSlopeNumerator_abs_le (point : Barycentric) (labels : Fin 4 → Bool)
    (mixed : point.Mixed labels) (side : Bool) (change values : Fin 4 → Rational)
    (ceiling : Rational) (valuesBounded : ∀ vertex, Fraction.abs (values vertex) ≤ ceiling) :
    Fraction.abs (faceNumerator change labels side values -
      ((point.fiber labels mixed).endpoint side).affine values * faceMassSlope change labels side) ≤
        faceSlopeNumeratorBound labels side change values ceiling := by
  let endpoint := (point.fiber labels mixed).endpoint side
  let slope := faceMassSlope change labels side
  let value := endpoint.affine values
  have valueBounded := endpoint.affine_abs_le values ceiling valuesBounded
  have difference := abs_add_le_direct (faceNumerator change labels side values) (-(value * slope))
  rw [Bounds.Abs.abs_neg_direct, abs_mul_direct] at difference
  change Fraction.abs (faceNumerator change labels side values + -(value * slope)) ≤ _
  exact difference.trans (Arithmetic.add_le_add_direct (Basic.le_refl _)
    (Arithmetic.mul_le_mul_of_nonneg_right_direct valueBounded (Arithmetic.abs_nonneg_direct _)))

/-- A common positive face-mass floor bounds the actual normalized endpoint slope magnitude. -/
public theorem faceSlope_abs_le (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (side : Bool) (change values : Fin 4 → Rational) (ceiling floor : Rational)
    (valuesBounded : ∀ vertex, Fraction.abs (values vertex) ≤ ceiling)
    (floorPositive : 0 < floor) (floor_le : floor ≤ point.mass labels side) :
    Fraction.abs (point.faceSlope labels mixed side change values) ≤
      faceSlopeNumeratorBound labels side change values ceiling / floor := by
  rw [faceSlope_eq, abs_div_positive _ _ (floorPositive.trans_le floor_le)]
  have top := faceSlopeNumerator_abs_le point labels mixed side change values ceiling valuesBounded
  exact (Field.divide_mono top (floorPositive.trans_le floor_le)).trans
    (Field.div_le_div_of_nonneg_left_direct ((Arithmetic.abs_nonneg_direct _).trans top) floorPositive floor_le)

/-- The normalized endpoint slopes vary by their true endpoint and face-mass changes.

The two slopes use exactly the same original signed direction and vertex
readings. The paid endpoint difference appears once in the cross product;
the original weight distance pays the difference of normalization masses.
-/
public theorem faceSlope_gap_le (first last : Barycentric) (labels : Fin 4 → Bool)
    (firstMixed : first.Mixed labels) (lastMixed : last.Mixed labels) (side : Bool)
    (change values : Fin 4 → Rational) (ceiling floor endpointBudget : Rational)
    (valuesBounded : ∀ vertex, Fraction.abs (values vertex) ≤ ceiling)
    (floorPositive : 0 < floor) (firstFloor : floor ≤ first.mass labels side)
    (lastFloor : floor ≤ last.mass labels side)
    (endpointPaid : Fraction.abs (((first.fiber labels firstMixed).endpoint side).affine values -
      ((last.fiber labels lastMixed).endpoint side).affine values) ≤ endpointBudget) :
    Fraction.abs (first.faceSlope labels firstMixed side change values -
        last.faceSlope labels lastMixed side change values) ≤
      (endpointBudget * Fraction.abs (faceMassSlope change labels side) +
        faceSlopeNumeratorBound labels side change values ceiling * first.weightDistance last) / floor ^ 2 := by
  let numerator := faceNumerator change labels side values
  let slope := faceMassSlope change labels side
  let firstValue := ((first.fiber labels firstMixed).endpoint side).affine values
  let lastValue := ((last.fiber labels lastMixed).endpoint side).affine values
  let firstMass := first.mass labels side
  let lastMass := last.mass labels side
  let bound := faceSlopeNumeratorBound labels side change values ceiling
  let distance := first.weightDistance last
  let allowance := endpointBudget * Fraction.abs slope + bound * distance
  have firstPositive := floorPositive.trans_le firstFloor
  have lastPositive := floorPositive.trans_le lastFloor
  have massPositive := Arithmetic.mul_pos_direct firstPositive lastPositive
  have lastNumerator := faceSlopeNumerator_abs_le last labels lastMixed side change values ceiling valuesBounded
  have boundNonnegative : 0 ≤ bound := (Arithmetic.abs_nonneg_direct _).trans lastNumerator
  have allowanceNonneg : 0 ≤ allowance := by
    have nonnegEndpoint := (Arithmetic.abs_nonneg_direct _).trans endpointPaid
    exact (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct nonnegEndpoint (Arithmetic.abs_nonneg_direct _))
      (Arithmetic.mul_nonneg_direct boundNonnegative (first.weightDistance_nonnegative last))).trans_eq' (zero_add _)
  have lastUnit : lastMass ≤ 1 := mass_le_one last labels side
  have denominatorFloor : floor ^ 2 ≤ firstMass * lastMass := by
    rw [pow_two]
    exact Arithmetic.mul_le_mul_direct firstFloor lastFloor floorPositive.le firstPositive.le
  rw [faceSlope_eq, faceSlope_eq]
  change Fraction.abs ((numerator - firstValue * slope) / firstMass -
    (numerator - lastValue * slope) / lastMass) ≤ allowance / floor ^ 2
  rw [Fraction.Field.div_sub_div_direct _ _ _ _ firstPositive.ne' lastPositive.ne',
    abs_div_positive _ _ massPositive]
  apply (Field.divide_mono ?_ massPositive).trans
    (Field.div_le_div_of_nonneg_left_direct allowanceNonneg
      (Arithmetic.exact_rational_sq_pos floorPositive.ne') denominatorFloor)
  have split :
      (numerator - firstValue * slope) * lastMass - (numerator - lastValue * slope) * firstMass =
        (lastValue - firstValue) * slope * lastMass + (numerator - lastValue * slope) * (lastMass - firstMass) := by
    ring1
  rw [split]
  refine (abs_add_le_direct _ _).trans ?_
  rw [abs_mul_direct, abs_mul_direct, abs_mul_direct, abs_of_nonnegative lastPositive.le,
    Bounds.Abs.abs_sub_comm_direct lastValue firstValue, Bounds.Abs.abs_sub_comm_direct lastMass firstMass]
  have weighted := Arithmetic.mul_le_mul_of_nonneg_right_direct endpointPaid (Arithmetic.abs_nonneg_direct slope)
  have firstTerm := Arithmetic.mul_le_mul_direct weighted lastUnit lastPositive.le
    (Arithmetic.mul_nonneg_direct ((Arithmetic.abs_nonneg_direct _).trans endpointPaid)
      (Arithmetic.abs_nonneg_direct slope))
  rw [mul_one] at firstTerm
  exact Arithmetic.add_le_add_direct firstTerm
    (Arithmetic.mul_le_mul_direct lastNumerator (first.mass_distance last labels side)
      (Arithmetic.abs_nonneg_direct _) boundNonnegative)

/-- The two endpoint slope bounds pay the magnitude of the actual fixed-clock slope. -/
public theorem fiberSlope_abs_le (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (change values : Fin 4 → Rational) (ceiling floor time : Rational)
    (valuesBounded : ∀ vertex, Fraction.abs (values vertex) ≤ ceiling)
    (floorPositive : 0 < floor) (floor_le : ∀ side, floor ≤ point.mass labels side)
    (clockInside : 0 ≤ time ∧ time ≤ 1) :
    Fraction.abs (point.fiberSlope labels mixed time change values) ≤
      faceSlopeNumeratorBound labels false change values ceiling / floor +
        faceSlopeNumeratorBound labels true change values ceiling / floor := by
  have scale (side : Bool) (factor : Rational) (nonnegative : 0 ≤ factor) (unit : factor ≤ 1) :
      Fraction.abs (factor * point.faceSlope labels mixed side change values) ≤
        faceSlopeNumeratorBound labels side change values ceiling / floor := by
    rw [abs_mul_direct, abs_of_nonnegative nonnegative]
    exact ((Arithmetic.mul_le_mul_of_nonneg_right_direct unit (Arithmetic.abs_nonneg_direct _)).trans_eq
      (one_mul _)).trans (faceSlope_abs_le point labels mixed side change values ceiling floor
        valuesBounded floorPositive (floor_le side))
  have reverseUnit : 1 - time ≤ 1 := (Arithmetic.sub_le_sub_left_direct clockInside.1 1).trans_eq (by ring1)
  rw [fiberSlope_eq]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    (scale false (1 - time) (Arithmetic.sub_nonneg_direct clockInside.2) reverseUnit)
    (scale true time clockInside.1 clockInside.2))

/-- The two actual normalized slopes and the actual clock change pay the full fixed-clock slope variation. -/
public theorem fiberSlope_gap_le (first last : Barycentric) (labels : Fin 4 → Bool)
    (firstMixed : first.Mixed labels) (lastMixed : last.Mixed labels) (change values : Fin 4 → Rational)
    (ceiling floor endpointBudget firstTime lastTime : Rational)
    (valuesBounded : ∀ vertex, Fraction.abs (values vertex) ≤ ceiling)
    (floorPositive : 0 < floor) (firstFloor : ∀ side, floor ≤ first.mass labels side)
    (lastFloor : ∀ side, floor ≤ last.mass labels side)
    (clockInside : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (endpointPaid : ∀ side, Fraction.abs (((first.fiber labels firstMixed).endpoint side).affine values -
      ((last.fiber labels lastMixed).endpoint side).affine values) ≤ endpointBudget) :
    let magnitude := fun side => faceSlopeNumeratorBound labels side change values ceiling
    let allowance := fun side => (endpointBudget * Fraction.abs (faceMassSlope change labels side) +
      magnitude side * first.weightDistance last) / floor ^ 2
    Fraction.abs (first.fiberSlope labels firstMixed firstTime change values -
      last.fiberSlope labels lastMixed lastTime change values) ≤
      allowance false + allowance true + Fraction.abs (firstTime - lastTime) *
        (magnitude false / floor + magnitude true / floor) := by
  let magnitude := fun side => faceSlopeNumeratorBound labels side change values ceiling
  let allowance := fun side => (endpointBudget * Fraction.abs (faceMassSlope change labels side) +
    magnitude side * first.weightDistance last) / floor ^ 2
  let left := fun side => first.faceSlope labels firstMixed side change values
  let right := fun side => last.faceSlope labels lastMixed side change values
  have residual (side : Bool) : Fraction.abs (left side - right side) ≤ allowance side :=
    faceSlope_gap_le first last labels firstMixed lastMixed side change values ceiling floor endpointBudget
      valuesBounded floorPositive (firstFloor side) (lastFloor side) (endpointPaid side)
  have value (side : Bool) : Fraction.abs (right side) ≤ magnitude side / floor :=
    faceSlope_abs_le last labels lastMixed side change values ceiling floor valuesBounded floorPositive (lastFloor side)
  have reverseNonnegative := Arithmetic.sub_nonneg_direct clockInside.2
  have reverseUnit : 1 - firstTime ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct clockInside.1 1).trans_eq (by ring1)
  have coefficient (side : Bool) (scale : Rational) (nonneg : 0 ≤ scale) (unit : scale ≤ 1) :
      Fraction.abs (scale * (left side - right side)) ≤ allowance side := by
    rw [abs_mul_direct, abs_of_nonnegative nonneg]
    exact ((Arithmetic.mul_le_mul_of_nonneg_right_direct unit (Arithmetic.abs_nonneg_direct _)).trans_eq
      (one_mul _)).trans (residual side)
  have clockValue : Fraction.abs (right true - right false) ≤ magnitude false / floor + magnitude true / floor := by
    rw [Fraction.Arithmetic.sub_eq_add_neg_direct]
    have upper := abs_add_le_direct (right true) (-right false)
    rw [Bounds.Abs.abs_neg_direct] at upper
    exact (upper.trans (Arithmetic.add_le_add_direct (value true) (value false))).trans_eq (by ring1)
  have clockTerm : Fraction.abs ((firstTime - lastTime) * (right true - right false)) ≤
      Fraction.abs (firstTime - lastTime) * (magnitude false / floor + magnitude true / floor) := by
    rw [abs_mul_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct clockValue (Arithmetic.abs_nonneg_direct _)
  rw [fiberSlope_eq, fiberSlope_eq]
  change Fraction.abs (((1 - firstTime) * left false + firstTime * left true) -
    ((1 - lastTime) * right false + lastTime * right true)) ≤ _
  have split : ((1 - firstTime) * left false + firstTime * left true) -
      ((1 - lastTime) * right false + lastTime * right true) =
    ((1 - firstTime) * (left false - right false) + firstTime * (left true - right true)) +
      (firstTime - lastTime) * (right true - right false) := by ring1
  rw [split]
  apply (abs_add_le_direct _ _).trans
  exact Arithmetic.add_le_add_direct ((abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct (coefficient false (1 - firstTime) reverseNonnegative reverseUnit)
      (coefficient true firstTime clockInside.1 clockInside.2))) clockTerm

end Purelib.Geometry.Space.Tetrahedron.Barycentric
