module

public import Purelib.Curves.Superelliptic.Branches.Grid
public import Purelib.Curves.Superelliptic.Ramification
public import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Base coordinates inside radial segments toward infinity on the actual ordinary frame -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- Each positive power of a strict unit clock is still a strict unit clock. -/
private theorem radialPower_lt_one {clock : Rational} (positive : 0 < clock) (inside : clock < 1)
    (exponent : Nat) (nonzero : 0 < exponent) : clock ^ exponent < 1 := by
  have bounded (power : Nat) : clock ^ power ≤ 1 := by
    induction power with
    | zero => exact Order.Basic.le_refl _
    | succ _ previous =>
      rewrite [pow_succ]
      exact (((mul_le_mul_of_nonneg_right_direct previous positive.le).trans_eq
        (Field.one_mul _)).trans inside.le)
  cases exponent with
  | zero => exact (Nat.not_lt_zero _ nonzero).elim
  | succ exponent =>
    rewrite [pow_succ]
    exact (((mul_le_mul_of_nonneg_right_direct (bounded exponent) positive.le).trans_eq
      (Field.one_mul _)).trans_lt inside)

/-- Exact real scaling commutes with the original positive parameter power. -/
private theorem scale_power (clock : Rational) (parameter : Canonical) (exponent : Nat) :
    (Scale.scale clock parameter) ^ exponent = Scale.scale (clock ^ exponent) (parameter ^ exponent) :=
  (congrArg (fun value : Canonical => value ^ exponent) (Scale.scalar_mul_eq_scale clock parameter).symm).trans
    ((Power.mul_pow ⟨clock, 0⟩ parameter exponent).trans
      ((congrArg (fun scalar : Canonical => scalar * parameter ^ exponent) (Power.realAxis_pow clock exponent)).trans
        (Scale.scalar_mul_eq_scale (clock ^ exponent) (parameter ^ exponent))))

/-- Strict radial contraction sends both closed symmetric coordinate bounds to strict bounds. -/
private theorem contractCoordinate {radius clock coordinate : Rational}
    (radiusPositive : 0 < radius) (clockPositive : 0 < clock) (inside : clock < 1)
    (coordinate_inside : -radius ≤ coordinate ∧ coordinate ≤ radius) :
    -radius < clock * coordinate ∧ clock * coordinate < radius := by
  have upper : clock * radius < radius :=
    (mul_lt_mul_of_pos_right_direct inside radiusPositive).trans_eq (Field.one_mul _)
  have lower : -radius < clock * -radius :=
    (neg_lt_neg_direct upper).trans_eq (by ring1)
  exact ⟨lower.trans_le (mul_le_mul_of_nonneg_left_direct coordinate_inside.1 clockPositive.le),
    (mul_le_mul_of_nonneg_left_direct coordinate_inside.2 clockPositive.le).trans_lt upper⟩

/-- The affine base of an exact radial parameter is a scaled copy of the same original affine base. -/
public theorem radialInversePower {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (parameter : Canonical) (nonzero : parameter ≠ 0)
    (clock : Rational) (positive : 0 < clock) :
    ((Scale.scale clock parameter) ^ curve.infinityBasePower)⁻¹ =
      Scale.scale (clock ^ curve.infinityBasePower)⁻¹ ((parameter ^ curve.infinityBasePower)⁻¹) :=
  let degree := curve.infinityBasePower
  (congrArg Inv.inv (scale_power clock parameter degree)).trans
    (Scale.inv_scale (clock ^ degree) (parameter ^ degree) (pow_pos_direct positive degree).ne'
      (Power.pow_ne_zero_direct parameter nonzero degree))

/-- Expanding an original frame point by the inverse of a strict unit scalar leaves its ordinary box. -/
public theorem scaledBase_outside {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} (bank : BranchGrid neighborhoods higher)
    (boundaryPoint : Canonical) (onFrame : Box.Boundary.OnBoxBoundary bank.ambient boundaryPoint)
    (factor : Rational) (positive : 0 < factor) (small : factor < 1) :
    ¬ bank.ambient.Contains (Scale.scale factor⁻¹ boundaryPoint) := by
  let radialPoint := Scale.scale factor⁻¹ boundaryPoint
  have restored : Scale.scale factor radialPoint = boundaryPoint :=
    (Scale.scale_scale factor factor⁻¹ boundaryPoint).trans
      ((congrArg (fun value => Scale.scale value boundaryPoint)
        (Purelib.Data.Rat.Fraction.Field.mul_inv_cancel factor positive.ne')).trans
        ((Scale.scalar_mul_eq_scale 1 boundaryPoint).symm.trans (Basic.one_mul boundaryPoint)))
  intro radialInside
  let radius := bank.radius
  let square := Box.symmetric radius bank.radius_positive.le
  have squareInside : square.Contains radialPoint :=
    Eq.mp (congrArg (fun box => box.Contains radialPoint) bank.ambient_eq) radialInside
  have horizontal := contractCoordinate bank.radius_positive positive small
    ⟨squareInside.1, squareInside.2.1⟩
  have vertical := contractCoordinate bank.radius_positive positive small
    ⟨squareInside.2.2.1, squareInside.2.2.2⟩
  have strict : square.StrictContains boundaryPoint :=
    Eq.mp (congrArg square.StrictContains restored) ⟨horizontal.1, horizontal.2, vertical.1, vertical.2⟩
  have same : Box.Boundary.OnBoxBoundary square boundaryPoint :=
    Eq.mp (congrArg (fun box => Box.Boundary.OnBoxBoundary box boundaryPoint) bank.ambient_eq) onFrame
  rcases same.2 with left | right | bottom | top
  · exact strict.1.ne left.symm
  · exact strict.2.1.ne right
  · exact strict.2.2.1.ne bottom.symm
  · exact strict.2.2.2.ne top

/-- The scalar factor of the actual reciprocal power at a strict unit radial clock lies between zero and one. -/
public theorem radialPower_inside {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve]
    (clock : Rational) (inside : 0 < clock ∧ clock < 1) :
    0 < clock ^ curve.infinityBasePower ∧ clock ^ curve.infinityBasePower < 1 :=
  ⟨pow_pos_direct inside.1 _, radialPower_lt_one inside.1 inside.2 _ curve.infinityBasePower_pos⟩

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
