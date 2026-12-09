module

public import Purelib.Geometry.Projective.Chordal.Basic
public import Purelib.Geometry.Projective.Line.Gaussian
import Purelib.Geometry.Projective.Chordal.Affine
import Purelib.Geometry.Projective.Chordal.Triangle
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! Rational separation of an affine reading from zero in a projective disk. -/

public section
namespace Purelib.Geometry.Projective.Chordal

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Projective.Line
open Purelib.Data.Gaussian.Norm

/-- A projective disk separated from zero gives a squared-chordal lower bound from the origin for
every affine point in it. -/
theorem chordalSq_zero_lower_of_chordalSq {center : GaussianLine} {z : Data.Gaussian.Basic.Canonical}
    {radiusSq lower : Fraction.Rational} (valid : Gaussian.Proj.HasNonzeroCoordinate center)
    (near : Basic.chordalSq center (Proj.affine z) ≤ radiusSq)
    (gap : 2 * (radiusSq + lower) ≤ Basic.chordalSq center (Proj.affine 0)) :
    lower ≤ Basic.chordalSq (Proj.affine z) (Proj.affine 0) := by
  have triangle := Triangle.chordalSq_triangle_two valid (Gaussian.Proj.affine_hasNonzeroCoordinate z)
    (Gaussian.Proj.affine_hasNonzeroCoordinate 0)
  have scaled := (gap.trans triangle).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_right_direct near _) (by decide))
  rw [mul_comm 2, mul_comm 2] at scaled
  have sum := Arithmetic.le_of_mul_le_mul_right_direct scaled (by decide)
  exact Arithmetic.le_of_add_le_add_right_direct (by simpa only [add_comm radiusSq] using sum)

/-- A projective disk separated from zero gives a squared-norm floor for every affine point in it.

The centre may be at infinity. Both the radius and the separation budget are squared chordal quantities. -/
theorem normSq_lower_of_chordalSq_zero {center : GaussianLine} {z : Data.Gaussian.Basic.Canonical}
    {radiusSq lower : Fraction.Rational} (valid : Gaussian.Proj.HasNonzeroCoordinate center)
    (near : Basic.chordalSq center (Proj.affine z) ≤ radiusSq)
    (gap : 2 * (radiusSq + lower) ≤ Basic.chordalSq center (Proj.affine 0)) : lower ≤ Basic.normSq z := by
  have origin := Affine.chordalSq_affine_le_normSq z 0
  rw [Data.Gaussian.Basic.sub_zero] at origin
  exact (chordalSq_zero_lower_of_chordalSq valid near gap).trans origin

/-- The available affine norm floor after paying for the disk's squared radius. -/
@[expose] def zeroFloor (center : GaussianLine) (radiusSq : Fraction.Rational) : Fraction.Rational :=
  Basic.chordalSq center (Proj.affine 0) / 2 - radiusSq

/-- The computed floor spends exactly the centre's squared chordal distance to the origin. -/
theorem zeroFloor_budget (center : GaussianLine) (radiusSq : Fraction.Rational) :
    2 * (radiusSq + zeroFloor center radiusSq) = Basic.chordalSq center (Proj.affine 0) := by
  let distance := Basic.chordalSq center (Proj.affine 0)
  change 2 * (radiusSq + (distance / 2 - radiusSq)) = distance
  calc
    _ = (distance / 2) * 2 := by ring1
    _ = distance := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)

end Purelib.Geometry.Projective.Chordal
