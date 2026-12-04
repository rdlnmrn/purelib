module

public import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
public import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.RationalFunctions.Multivariate.Bounds
-- The exact coefficient value reduces these two existing private fold bodies.
import Purelib.Polynomial.Multivariate.Rational.Bounds
import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
public import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Original stereographic density bounds

The retained stereographic density has a global finite magnitude bound,
derived from its original positive denominator.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original stereographic denominator is at least one at every rational point. -/
theorem denominator_one_le (point : Point Rational) :
    1 ≤ denominator.eval (Point.environment point) := by
  rewrite [denominator_eval]
  have x := Arithmetic.sq_nonneg_direct point.x
  have y := Arithmetic.sq_nonneg_direct point.y
  rewrite [pow_two] at x y
  exact (show (1 : Rational) = 1 + 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (Basic.le_refl 1) x) y)

/-- The original positive density is at most four everywhere on the rational plane. -/
theorem density_le_four (point : Point Rational) :
    density.eval (Point.environment point) ≤ 4 := by
  let d := denominator.eval (Point.environment point)
  have lower : 1 ≤ d := denominator_one_le point
  have positive : 0 < d := denominator_positive point
  have squareLower : 1 ≤ d * d :=
    (show (1 : Rational) = 1 * 1 by decide).trans_le
      (Arithmetic.mul_le_mul_direct lower lower (by decide) positive.le)
  have squarePositive := Arithmetic.mul_pos_direct positive positive
  rewrite [density_eval, ← denominator_eval]
  change 4 / (d * d) ≤ 4
  apply (Fraction.Order.Field.div_le_iff_pos squarePositive).mpr
  exact (show (4 : Rational) = 4 * 1 by decide).trans_le
    (Arithmetic.mul_le_mul_of_nonneg_left_direct squareLower (by decide))

/-- The actual original density lies between zero and four. -/
theorem density_magnitude (point : Point Rational) :
    0 ≤ density.eval (Point.environment point) ∧ density.eval (Point.environment point) ≤ 4 :=
  ⟨(density_positive point).le, density_le_four point⟩

/-- The original density's stored denominator reads the square of its chart denominator. -/
theorem density_denominator_eval (point : Point Rational) :
    density.denominator.eval (Point.environment point) =
      denominator.eval (Point.environment point) * denominator.eval (Point.environment point) := by
  rewrite [denominator_eval]
  dsimp only [density, denominator, radiusSquared, RationalFunction.div, RationalFunction.mul,
    RationalFunction.inv, RationalFunction.add, RationalFunction.constant, RationalFunction.coordinate,
    RationalFunction.ofPolynomial]
  simp only [-eq_self, -iff_self, Sparse.eval_mul, Sparse.eval_add, Sparse.eval_constant,
    Sparse.eval_atom, Point.environment_zero, Point.environment_one]
  ring1

/-- The actual squared stored denominator has a unit floor throughout the rational plane. -/
theorem density_denominator_sq_floor (point : Point Rational) :
    1 ≤ density.denominator.eval (Point.environment point) ^ 2 := by
  have lower := denominator_one_le point
  have nonnegative : 0 ≤ denominator.eval (Point.environment point) := (by decide : (0 : Rational) ≤ 1).trans lower
  have square : 1 ≤ denominator.eval (Point.environment point) * denominator.eval (Point.environment point) :=
    (show (1 : Rational) = 1 * 1 by decide).trans_le
      (Arithmetic.mul_le_mul_direct lower lower (by decide) nonnegative)
  have positive : 0 ≤ density.denominator.eval (Point.environment point) := by
    rewrite [density_denominator_eval]
    exact Arithmetic.mul_nonneg_direct nonnegative nonnegative
  have floor : 1 ≤ density.denominator.eval (Point.environment point) := by
    rewrite [density_denominator_eval]
    exact square
  exact (show (1 : Rational) = 1 * 1 by decide).trans_le
    ((Arithmetic.mul_le_mul_direct floor floor (by decide) positive).trans_eq (by ring1))

/-- The finite coefficient-derived squared secant payment on the unit coordinate square. -/
def densitySlope : Rational :=
  Quotient.differenceBound (Sparse.Bounds.bounds density.numerator 1)
    (Sparse.Bounds.bounds density.denominator 1) 1

/-- The original density's computed secant payment is nonnegative. -/
theorem densitySlope_nonnegative : 0 ≤ densitySlope := by
  have numerator := Sparse.Bounds.nonnegative density.numerator 1 (by decide)
  have denominator := Sparse.Bounds.nonnegative density.denominator 1 (by decide)
  exact Quotient.differenceBound_nonnegative _ _ 1 (by decide) numerator.1 numerator.2 denominator.1 denominator.2

/-- The original density's actual readings satisfy their finite squared secant payment.

Each coordinate square is bounded by one at both endpoints. The bound uses
the original density's retained numerator and denominator coefficient tables
and its actual positive denominator, at the same original chart points.
-/
theorem density_difference_sq_le (first last : Point Rational)
    (firstX : first.x ^ 2 ≤ 1) (firstY : first.y ^ 2 ≤ 1)
    (lastX : last.x ^ 2 ≤ 1) (lastY : last.y ^ 2 ≤ 1) :
    (density.eval (Point.environment first) - density.eval (Point.environment last)) ^ 2 ≤
      densitySlope * ((first.x - last.x) ^ 2 + (first.y - last.y) ^ 2) := by
  let distance := (first.x - last.x) ^ 2 + (first.y - last.y) ^ 2
  have xNonnegative := Arithmetic.sq_nonneg_direct (first.x - last.x)
  have yNonnegative := Arithmetic.sq_nonneg_direct (first.y - last.y)
  have distanceNonnegative : 0 ≤ distance := Arithmetic.add_le_add_direct xNonnegative yNonnegative
  have firstBounds : ∀ i : Fin 2, (Point.environment first i) ^ 2 ≤ 1 := by
    intro i
    have cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases cases i with rfl | rfl
    · rewrite [Point.environment_zero]; exact firstX
    · rewrite [Point.environment_one]; exact firstY
  have lastBounds : ∀ i : Fin 2, (Point.environment last i) ^ 2 ≤ 1 := by
    intro i
    have cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases cases i with rfl | rfl
    · rewrite [Point.environment_zero]; exact lastX
    · rewrite [Point.environment_one]; exact lastY
  have movement : ∀ i : Fin 2, (Point.environment first i - Point.environment last i) ^ 2 ≤ distance := by
    intro i
    have cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases cases i with rfl | rfl
    · rewrite [Point.environment_zero, Point.environment_zero]
      exact (show (first.x - last.x) ^ 2 = (first.x - last.x) ^ 2 + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) yNonnegative)
    · rewrite [Point.environment_one, Point.environment_one]
      exact (show (first.y - last.y) ^ 2 = 0 + (first.y - last.y) ^ 2 by ring1).trans_le
        (Arithmetic.add_le_add_direct xNonnegative (Basic.le_refl _))
  exact RationalFunction.difference_sq_le density 1 distance (by decide) distanceNonnegative _ _ rfl rfl
    1 (by decide) _ _ (density_denominator_sq_floor first) (density_denominator_sq_floor last)
    firstBounds lastBounds movement

/-- The exact computed secant payment for the original retained density tables. -/
theorem densitySlope_value : densitySlope = 1351680 := by
  rewrite [show (1351680 : Rational) = Fraction.Cast.fromInt 1351680 from
    Fraction.Cast.natCast_eq_fromInt 1351680]
  unfold densitySlope
  decide

/-- Every rational in the closed signed unit interval has square at most one. -/
private theorem square_unit {value : Rational} (lower : -1 ≤ value) (upper : value ≤ 1) :
    value ^ 2 ≤ 1 := by
  have bound := Box.sq_le_endpoint_max lower upper
  have endpoints : max ((-1 : Rational) ^ 2) ((1 : Rational) ^ 2) = 1 := by decide
  rewrite [endpoints] at bound
  exact bound

/-- The original density has its exact finite oscillation payment on the closed signed square. -/
theorem density_difference_signed_square (first last : Point Rational)
    (firstXLower : -1 ≤ first.x) (firstXUpper : first.x ≤ 1)
    (firstYLower : -1 ≤ first.y) (firstYUpper : first.y ≤ 1)
    (lastXLower : -1 ≤ last.x) (lastXUpper : last.x ≤ 1)
    (lastYLower : -1 ≤ last.y) (lastYUpper : last.y ≤ 1) :
    (density.eval (Point.environment first) - density.eval (Point.environment last)) ^ 2 ≤
      1351680 * ((first.x - last.x) ^ 2 + (first.y - last.y) ^ 2) := by
  have result := density_difference_sq_le first last (square_unit firstXLower firstXUpper)
    (square_unit firstYLower firstYUpper) (square_unit lastXLower lastXUpper)
    (square_unit lastYLower lastYUpper)
  rewrite [densitySlope_value] at result
  exact result

/-- Negating the actual density preserves its same finite squared oscillation payment. -/
theorem negative_density_difference_signed_square (first last : Point Rational)
    (firstXLower : -1 ≤ first.x) (firstXUpper : first.x ≤ 1)
    (firstYLower : -1 ≤ first.y) (firstYUpper : first.y ≤ 1)
    (lastXLower : -1 ≤ last.x) (lastXUpper : last.x ≤ 1)
    (lastYLower : -1 ≤ last.y) (lastYUpper : last.y ≤ 1) :
    (-density.eval (Point.environment first) - -density.eval (Point.environment last)) ^ 2 ≤
      1351680 * ((first.x - last.x) ^ 2 + (first.y - last.y) ^ 2) := by
  have same : (-density.eval (Point.environment first) - -density.eval (Point.environment last)) ^ 2 =
      (density.eval (Point.environment first) - density.eval (Point.environment last)) ^ 2 := by ring1
  rewrite [same]
  exact density_difference_signed_square first last firstXLower firstXUpper firstYLower firstYUpper
    lastXLower lastXUpper lastYLower lastYUpper

/-- Two points of any closed square inside the signed unit square have the stated density payment.

The original box owns the endpoint and side-length witnesses. Both endpoints
may lie on its boundary, and no sample-point restriction is imposed.
-/
theorem density_grid_square (box : Box) (side : Rational)
    (xLower : -1 ≤ box.xLower) (xUpper : box.xUpper ≤ 1)
    (yLower : -1 ≤ box.yLower) (yUpper : box.yUpper ≤ 1)
    (widthX : box.widthX = side) (widthY : box.widthY = side)
    (first last : Canonical) (firstInside : box.Contains first) (lastInside : box.Contains last) :
    (density.eval (Point.environment (⟨first.re, first.im⟩ : Point Rational)) -
      density.eval (Point.environment (⟨last.re, last.im⟩ : Point Rational))) ^ 2 ≤
      1351680 * (2 * side ^ 2) := by
  have variation := density_difference_signed_square (⟨first.re, first.im⟩ : Point Rational)
    (⟨last.re, last.im⟩ : Point Rational) (xLower.trans firstInside.1) (firstInside.2.1.trans xUpper)
    (yLower.trans firstInside.2.2.1) (firstInside.2.2.2.trans yUpper)
    (xLower.trans lastInside.1) (lastInside.2.1.trans xUpper)
    (yLower.trans lastInside.2.2.1) (lastInside.2.2.2.trans yUpper)
  have distance := Box.normSq_sub_le_diagonalSq firstInside lastInside
  change (first.re - last.re) ^ 2 + (first.im - last.im) ^ 2 ≤ box.diagonalSq at distance
  rewrite [Box.diagonalSq_eq_original] at distance
  change (first.re - last.re) ^ 2 + (first.im - last.im) ^ 2 ≤ box.widthX ^ 2 + box.widthY ^ 2 at distance
  rewrite [widthX, widthY] at distance
  have slopeNonnegative : (0 : Rational) ≤ 1351680 := by
    rewrite [← densitySlope_value]
    exact densitySlope_nonnegative
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct distance slopeNonnegative
  exact variation.trans (paid.trans_eq (by ring1))

/-- The original density is unchanged by each of the four actual quadrant rotations. -/
theorem density_rotate (index : Quadrant) (point : Point Rational) :
    density.eval (Point.environment (Quadrant.rotate index point)) =
      density.eval (Point.environment point) := by
  rewrite [density_eval, density_eval]
  have radius := Quadrant.rotate_radius index point
  have denominators : 1 + (Quadrant.rotate index point).x * (Quadrant.rotate index point).x +
      (Quadrant.rotate index point).y * (Quadrant.rotate index point).y =
      1 + point.x * point.x + point.y * point.y := by
    calc
      _ = 1 + ((Quadrant.rotate index point).x * (Quadrant.rotate index point).x +
          (Quadrant.rotate index point).y * (Quadrant.rotate index point).y) := by ring1
      _ = 1 + (point.x * point.x + point.y * point.y) := by rewrite [radius]; rfl
      _ = _ := by ring1
  rewrite [denominators]
  rfl

/-- The same density payment applies to the actual image of every quadrant grid square. -/
theorem density_quadrant_grid (index : Quadrant) (box : Box) (n : Nat)
    (xLower : -1 ≤ box.xLower) (xUpper : box.xUpper ≤ 1)
    (yLower : -1 ≤ box.yLower) (yUpper : box.yUpper ≤ 1)
    (widthX : box.widthX = 1 / (n : Rational)) (widthY : box.widthY = 1 / (n : Rational))
    (first last : Canonical) (firstInside : box.Contains first) (lastInside : box.Contains last) :
    (density.eval (Point.environment (Quadrant.rotate index (⟨first.re, first.im⟩ : Point Rational))) -
      density.eval (Point.environment (Quadrant.rotate index (⟨last.re, last.im⟩ : Point Rational)))) ^ 2 ≤
      1351680 * (2 * (1 / (n : Rational)) ^ 2) := by
  rewrite [density_rotate, density_rotate]
  exact density_grid_square box _ xLower xUpper yLower yUpper widthX widthY first last firstInside lastInside

/-- The negative original curvature-density coefficient obeys the same all-pairs estimate.

The two actual curvature values are reconstructed from the same supplied
original connection expression bank and the original point admissions. The
scaled curvature readback identifies both values with the retained density.
-/
theorem curvature_density_difference_signed_square
    {partials : Field.Expressions metric} {expressions : Connection.Expressions metric partials}
    {curvatureExpressions : Curvature.Expressions expressions}
    (scaled : Connection.Scaled curvatureExpressions densityFactor.factorization)
    (first last : Point Rational)
    (firstXLower : -1 ≤ first.x) (firstXUpper : first.x ≤ 1)
    (firstYLower : -1 ≤ first.y) (firstYUpper : first.y ≤ 1)
    (lastXLower : -1 ≤ last.x) (lastXUpper : last.x ≤ 1)
    (lastYLower : -1 ≤ last.y) (lastYUpper : last.y ≤ 1) :
    (-scaled.curvatureCoefficient.eval (Point.environment first) -
      -scaled.curvatureCoefficient.eval (Point.environment last)) ^ 2 ≤
      1351680 * ((first.x - last.x) ^ 2 + (first.y - last.y) ^ 2) := by
  rewrite [scaled_curvature_density scaled
      (Curvature.Values.ofExpressions expressions first (metric_admitted first)).curvature,
    scaled_curvature_density scaled
      (Curvature.Values.ofExpressions expressions last (metric_admitted last)).curvature]
  exact negative_density_difference_signed_square first last firstXLower firstXUpper firstYLower firstYUpper
    lastXLower lastXUpper lastYLower lastYUpper

/-- The actual negative curvature coefficient has the grid payment in every quadrant. -/
theorem curvature_density_quadrant_grid
    {partials : Field.Expressions metric} {expressions : Connection.Expressions metric partials}
    {curvatureExpressions : Curvature.Expressions expressions}
    (scaled : Connection.Scaled curvatureExpressions densityFactor.factorization)
    (index : Quadrant) (box : Box) (n : Nat)
    (xLower : -1 ≤ box.xLower) (xUpper : box.xUpper ≤ 1)
    (yLower : -1 ≤ box.yLower) (yUpper : box.yUpper ≤ 1)
    (widthX : box.widthX = 1 / (n : Rational)) (widthY : box.widthY = 1 / (n : Rational))
    (first last : Canonical) (firstInside : box.Contains first) (lastInside : box.Contains last) :
    let p := Quadrant.rotate index (⟨first.re, first.im⟩ : Point Rational)
    let q := Quadrant.rotate index (⟨last.re, last.im⟩ : Point Rational)
    (-scaled.curvatureCoefficient.eval (Point.environment p) -
      -scaled.curvatureCoefficient.eval (Point.environment q)) ^ 2 ≤
      1351680 * (2 * (1 / (n : Rational)) ^ 2) := by
  let p := Quadrant.rotate index (⟨first.re, first.im⟩ : Point Rational)
  let q := Quadrant.rotate index (⟨last.re, last.im⟩ : Point Rational)
  change (-scaled.curvatureCoefficient.eval (Point.environment p) -
    -scaled.curvatureCoefficient.eval (Point.environment q)) ^ 2 ≤ _
  rewrite [scaled_curvature_density scaled
      (Curvature.Values.ofExpressions expressions p (metric_admitted p)).curvature,
    scaled_curvature_density scaled
      (Curvature.Values.ofExpressions expressions q (metric_admitted q)).curvature]
  have same : (-density.eval (Point.environment p) - -density.eval (Point.environment q)) ^ 2 =
      (density.eval (Point.environment p) - density.eval (Point.environment q)) ^ 2 := by ring1
  rewrite [same]
  exact density_quadrant_grid index box n xLower xUpper yLower yUpper widthX widthY first last
    firstInside lastInside

/-- The negative original density lies between minus four and zero at every point. -/
theorem negative_density_magnitude (point : Point Rational) :
    -4 ≤ -density.eval (Point.environment point) ∧ -density.eval (Point.environment point) ≤ 0 := by
  have lower := Arithmetic.neg_le_neg_direct (density_le_four point)
  have upper := Arithmetic.neg_le_neg_direct (density_positive point).le
  rewrite [show -(0 : Rational) = 0 by decide] at upper
  exact ⟨lower, upper⟩

/-- The actual negative scaled curvature coefficient has the original density's magnitude range. -/
theorem curvature_density_magnitude
    {partials : Field.Expressions metric} {expressions : Connection.Expressions metric partials}
    {curvatureExpressions : Curvature.Expressions expressions}
    (scaled : Connection.Scaled curvatureExpressions densityFactor.factorization) (point : Point Rational) :
    -4 ≤ -scaled.curvatureCoefficient.eval (Point.environment point) ∧
      -scaled.curvatureCoefficient.eval (Point.environment point) ≤ 0 := by
  rewrite [scaled_curvature_density scaled
    (Curvature.Values.ofExpressions expressions point (metric_admitted point)).curvature]
  exact negative_density_magnitude point

end Purelib.Geometry.Space.Sphere.Stereographic.Sector
