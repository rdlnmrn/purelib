module

import Purelib.Geometry.Surfaces.Atlas

import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Rat.Fraction.Order.Field

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
public import Purelib.Geometry.Plane.Point.Affine
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

import Purelib.Geometry.Plane.Point.Vector.Matrix

import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Polynomial.Multivariate.Sparse.Ring

/-!
# Actual axis triangles inside the original chart sectors

The original center and two original unit axes form an affine triangle.
Its barycentric coordinates are exactly the original inverse-rotated plane
coordinates, so every original rational point in this triangle has an
explicit rational preimage. The original sector remains a retained domain.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point

/-- Restrict the same original sector to its actual center-and-unit-axes triangle. -/
@[expose] def Contains (index : Quadrant) (point : Point Rational) : Prop :=
  Sector.Contains index point ∧ (Quadrant.unrotate index point).x + (Quadrant.unrotate index point).y ≤ 1

/-- Original rational comparisons decide membership in this same retained triangle. -/
instance containsDecidable (index : Quadrant) (point : Point Rational) : Decidable (Contains index point) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Read the actual affine combination of the original center and original two sector axes. -/
@[expose] def parameterize (index : Quadrant) (first second : Rational) : Point Rational :=
  Affine.affineCombinationThree (1 - first - second) ⟨0, 0⟩ first (Quadrant.axis index)
    second (Quadrant.axis (Quadrant.next index))

/-- The same affine triangle reads the original quadrant rotation of its two barycentric coordinates. -/
theorem parameterize_readback (index : Quadrant) (first second : Rational) :
    parameterize index first second = Quadrant.rotate index ⟨first, second⟩ := by
  rewrite [parameterize, Quadrant.next_axis]
  have indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices index with rfl | rfl | rfl | rfl <;>
    dsimp only [Affine.affineCombinationThree, Quadrant.axis, Quadrant.rotate_zero, Quadrant.rotate_one,
      Quadrant.rotate_two, Quadrant.rotate_three] <;> apply Point.ext <;> ring1

/-- Actual nonnegative barycentric coordinates with total at most one lie in the same original chart triangle. -/
theorem parameterize_contains (index : Quadrant) (first second : Rational)
    (firstLower : 0 ≤ first) (secondLower : 0 ≤ second) (total : first + second ≤ 1) :
    Contains index (parameterize index first second) := by
  have firstUpper : first ≤ 1 := by
    have bound := Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl first) secondLower
    have zero : first + 0 = first := by ring1
    rewrite [zero] at bound
    exact bound.trans total
  have secondUpper : second ≤ 1 := by
    have bound := Arithmetic.add_le_add_right_direct firstLower second
    have zero : (0 : Rational) + second = second := by ring1
    rewrite [zero] at bound
    exact bound.trans total
  have firstSquare := Arithmetic.mul_le_mul_of_nonneg_right_direct firstUpper firstLower
  have secondSquare := Arithmetic.mul_le_mul_of_nonneg_right_direct secondUpper secondLower
  have squares := Arithmetic.add_le_add_direct firstSquare secondSquare
  rewrite [Fraction.Field.one_mul, Fraction.Field.one_mul] at squares
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change radiusSquared.eval (Point.environment (parameterize index first second)) ≤ 1
    rewrite [radiusSquared_eval, parameterize_readback, Quadrant.rotate_radius]
    exact squares.trans total
  · rewrite [parameterize_readback]
    exact (Quadrant.contains_rotate index _).mpr ⟨firstLower, secondLower⟩
  · rewrite [parameterize_readback, Quadrant.unrotate_rotate]
    exact total

/-- Every original triangle point has explicit rational barycentric coordinates in the same original affine map. -/
theorem covers (index : Quadrant) (original : Point Rational) (inside : Contains index original) :
    0 ≤ (Quadrant.unrotate index original).x ∧ 0 ≤ (Quadrant.unrotate index original).y ∧
      (Quadrant.unrotate index original).x + (Quadrant.unrotate index original).y ≤ 1 ∧
      parameterize index (Quadrant.unrotate index original).x (Quadrant.unrotate index original).y = original := by
  refine ⟨inside.1.2.1, inside.1.2.2, inside.2, ?_⟩
  rewrite [parameterize_readback]
  exact Quadrant.rotate_unrotate index original

/-- The original outward stored radial boundary is the actual first affine triangle edge. -/
theorem radial_out (boundaries : Boundaries) (index : Quadrant) (time : Rational) :
    parameterize index time 0 = boundaries.point index 0 time := by
  rewrite [boundaries.radial_out_point, parameterize_readback]
  have indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices index with rfl | rfl | rfl | rfl <;>
    dsimp only [Point.Vector.scale, Quadrant.axis, Quadrant.rotate_zero, Quadrant.rotate_one,
      Quadrant.rotate_two, Quadrant.rotate_three] <;> apply Point.ext <;> ring1

/-- The original returning stored radial boundary is the actual terminal affine triangle edge. -/
theorem radial_in (boundaries : Boundaries) (index : Quadrant) (time : Rational) :
    parameterize index 0 (1 - time) = boundaries.point index 2 time := by
  rewrite [boundaries.radial_in_point, Quadrant.next_axis, parameterize_readback]
  have indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices index with rfl | rfl | rfl | rfl <;>
    dsimp only [Point.Vector.scale, Quadrant.rotate_zero, Quadrant.rotate_one,
      Quadrant.rotate_two, Quadrant.rotate_three] <;> apply Point.ext <;> ring1

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- Map the original rotated affine triangle to its whole original curved quarter-disk sector.

The inverse-rotated source coordinates share the single retained table
one plus the square of the second coordinate. Both output coordinates
are then rotated back to the same original quadrant. This map is a new
correspondence; it does not change an original chart or boundary bank.
-/
def toSector (index : Quadrant) : RationalMap :=
  let axis := Quadrant.axis index
  let first := Sparse.atom 0
  let second := Sparse.atom 1
  let u := Sparse.add (Sparse.mul (Sparse.constant axis.x) first)
    (Sparse.mul (Sparse.constant axis.y) second)
  let v := Sparse.add (Sparse.mul (Sparse.constant (-axis.y)) first)
    (Sparse.mul (Sparse.constant axis.x) second)
  let denominator := Sparse.add (Sparse.constant 1) (Sparse.mul v v)
  let horizontal := Sparse.mul u (Sparse.add (Sparse.constant 1) v)
  let vertical := Sparse.mul v (Sparse.add denominator horizontal)
  let x := Sparse.sub (Sparse.mul (Sparse.constant axis.x) horizontal)
    (Sparse.mul (Sparse.constant axis.y) vertical)
  let y := Sparse.add (Sparse.mul (Sparse.constant axis.y) horizontal)
    (Sparse.mul (Sparse.constant axis.x) vertical)
  ⟨⟨x, denominator⟩, ⟨y, denominator⟩⟩

/-- The complete directional map factory retains its literal original coefficient and common-denominator expressions. -/
theorem toSector_factory (index : Quadrant) :
    toSector index =
    let axis := Quadrant.axis index
    let first := Sparse.atom 0
    let second := Sparse.atom 1
    let u := Sparse.add (Sparse.mul (Sparse.constant axis.x) first)
      (Sparse.mul (Sparse.constant axis.y) second)
    let v := Sparse.add (Sparse.mul (Sparse.constant (-axis.y)) first)
      (Sparse.mul (Sparse.constant axis.x) second)
    let denominator := Sparse.add (Sparse.constant 1) (Sparse.mul v v)
    let horizontal := Sparse.mul u (Sparse.add (Sparse.constant 1) v)
    let vertical := Sparse.mul v (Sparse.add denominator horizontal)
    let x := Sparse.sub (Sparse.mul (Sparse.constant axis.x) horizontal)
      (Sparse.mul (Sparse.constant axis.y) vertical)
    let y := Sparse.add (Sparse.mul (Sparse.constant axis.y) horizontal)
      (Sparse.mul (Sparse.constant axis.x) vertical)
    ⟨⟨x, denominator⟩, ⟨y, denominator⟩⟩
    := by rfl

/-- Invert the same original triangle-to-sector correspondence using one common rational denominator.

After the original inverse quarter rotation, the coordinates are
v=y/(1+x) and u=x(1+v²)/(1+v). The stored common denominator is
(1+x)(1+x+y), positive on the original closed nonnegative quadrant.
-/
def fromSector (index : Quadrant) : RationalMap :=
  let axis := Quadrant.axis index
  let first := Sparse.atom 0
  let second := Sparse.atom 1
  let x := Sparse.add (Sparse.mul (Sparse.constant axis.x) first)
    (Sparse.mul (Sparse.constant axis.y) second)
  let y := Sparse.add (Sparse.mul (Sparse.constant (-axis.y)) first)
    (Sparse.mul (Sparse.constant axis.x) second)
  let initial := Sparse.add (Sparse.constant 1) x
  let total := Sparse.add initial y
  let denominator := Sparse.mul initial total
  let horizontal := Sparse.mul x (Sparse.add (Sparse.mul initial initial) (Sparse.mul y y))
  let vertical := Sparse.mul y total
  let u := Sparse.sub (Sparse.mul (Sparse.constant axis.x) horizontal)
    (Sparse.mul (Sparse.constant axis.y) vertical)
  let v := Sparse.add (Sparse.mul (Sparse.constant axis.y) horizontal)
    (Sparse.mul (Sparse.constant axis.x) vertical)
  ⟨⟨u, denominator⟩, ⟨v, denominator⟩⟩

/-- The complete directional map factory retains its literal original coefficient and common-denominator expressions. -/
theorem fromSector_factory (index : Quadrant) :
    fromSector index =
    let axis := Quadrant.axis index
    let first := Sparse.atom 0
    let second := Sparse.atom 1
    let x := Sparse.add (Sparse.mul (Sparse.constant axis.x) first)
      (Sparse.mul (Sparse.constant axis.y) second)
    let y := Sparse.add (Sparse.mul (Sparse.constant (-axis.y)) first)
      (Sparse.mul (Sparse.constant axis.x) second)
    let initial := Sparse.add (Sparse.constant 1) x
    let total := Sparse.add initial y
    let denominator := Sparse.mul initial total
    let horizontal := Sparse.mul x (Sparse.add (Sparse.mul initial initial) (Sparse.mul y y))
    let vertical := Sparse.mul y total
    let u := Sparse.sub (Sparse.mul (Sparse.constant axis.x) horizontal)
      (Sparse.mul (Sparse.constant axis.y) vertical)
    let v := Sparse.add (Sparse.mul (Sparse.constant axis.y) horizontal)
      (Sparse.mul (Sparse.constant axis.x) vertical)
    ⟨⟨u, denominator⟩, ⟨v, denominator⟩⟩
    := by rfl

/-- Both forward coordinates use the very same original denominator table. -/
theorem toSector_denominators (index : Quadrant) :
    (toSector index).x.denominator = (toSector index).y.denominator := by rfl

/-- Both inverse coordinates use the same retained product denominator. -/
theorem fromSector_denominators (index : Quadrant) :
    (fromSector index).x.denominator = (fromSector index).y.denominator := by rfl

/-- A square plus one is positive at every original rational coordinate. -/
private theorem square_denominator_positive (value : Rational) : 0 < 1 + value * value := by
  have square : 0 ≤ value * value := (Arithmetic.sq_nonneg_direct value).trans_eq (by ring1)
  exact Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) square

/-- A positive right factor reflects the genuine nonnegativity of the same scalar product. -/
private theorem nonnegative_of_product {value factor : Rational}
    (positive : 0 < factor) (product : 0 ≤ value * factor) : 0 ≤ value := by
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := factor) _ positive
  exact (show (0 : Rational) * factor = 0 by ring1).trans_le product

/-- The forward cross-table equations give the exact disk-to-triangle boundary factor.

The equations concern the actual retained rational coordinate values;
no derivative is inferred from this pointwise algebraic identity.
-/
private theorem disk_factor (u v x y : Rational)
    (horizontal : x * (1 + v * v) = u * (1 + v)) (vertical : y = v * (1 + x)) :
    1 - x * x - y * y = (1 + x) * (1 + v) * (1 - u - v) := by
  rewrite [vertical]
  calc
    _ = (1 + x) * ((1 + v) * (1 - u - v) +
        (u * (1 + v) - x * (1 + v * v))) := by ring1
    _ = _ := by rewrite [horizontal]; ring1

/-- Genuine nonnegative source coordinates give nonnegative target coordinates through the same cross tables. -/
private theorem forward_nonnegative (u v x y : Rational) (uNonnegative : 0 ≤ u) (vNonnegative : 0 ≤ v)
    (horizontal : x * (1 + v * v) = u * (1 + v)) (vertical : y = v * (1 + x)) :
    0 ≤ x ∧ 0 ≤ y := by
  have firstPositive : 0 < 1 + v := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) vNonnegative
  have xNonnegative : 0 ≤ x := nonnegative_of_product (square_denominator_positive v)
    ((Arithmetic.mul_nonneg_direct uNonnegative firstPositive.le).trans_eq horizontal.symm)
  have lastPositive : 0 < 1 + x := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) xNonnegative
  exact ⟨xNonnegative, (Arithmetic.mul_nonneg_direct vNonnegative lastPositive.le).trans_eq vertical.symm⟩

/-- Genuine nonnegative target coordinates give nonnegative inverse coordinates through the original inverse tables. -/
private theorem inverse_nonnegative (x y u v : Rational) (xNonnegative : 0 ≤ x) (yNonnegative : 0 ≤ y)
    (vertical : v * (1 + x) = y) (horizontal : u * (1 + v) = x * (1 + v * v)) :
    0 ≤ u ∧ 0 ≤ v := by
  have firstPositive : 0 < 1 + x := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) xNonnegative
  have vNonnegative : 0 ≤ v := nonnegative_of_product firstPositive (yNonnegative.trans_eq vertical.symm)
  have lastPositive : 0 < 1 + v := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) vNonnegative
  have uNonnegative : 0 ≤ u := nonnegative_of_product lastPositive
    ((Arithmetic.mul_nonneg_direct xNonnegative (square_denominator_positive v).le).trans_eq horizontal.symm)
  exact ⟨uNonnegative, vNonnegative⟩

/-- The exact disk boundary factor transports the same closed triangle inequality. -/
private theorem disk_iff_total (u v x y : Rational) (uNonnegative : 0 ≤ u) (vNonnegative : 0 ≤ v)
    (horizontal : x * (1 + v * v) = u * (1 + v)) (vertical : y = v * (1 + x)) :
    x * x + y * y ≤ 1 ↔ u + v ≤ 1 := by
  have target := forward_nonnegative u v x y uNonnegative vNonnegative horizontal vertical
  have firstPositive : 0 < 1 + x := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) target.1
  have lastPositive : 0 < 1 + v := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) vNonnegative
  have factorPositive := Arithmetic.mul_pos_direct firstPositive lastPositive
  have factor := disk_factor u v x y horizontal vertical
  constructor
  · intro disk
    have original : 0 ≤ 1 - x * x - y * y :=
      (Arithmetic.sub_nonneg_direct disk).trans_eq (by ring1)
    have product : 0 ≤ (1 - u - v) * ((1 + x) * (1 + v)) :=
      (original.trans_eq factor).trans_eq (by ring1)
    exact Arithmetic.le_of_sub_nonneg_direct
      ((nonnegative_of_product factorPositive product).trans_eq (by ring1))
  · intro triangle
    have original : 0 ≤ 1 - u - v := (Arithmetic.sub_nonneg_direct triangle).trans_eq (by ring1)
    have product := Arithmetic.mul_nonneg_direct factorPositive.le original
    exact Arithmetic.le_of_sub_nonneg_direct
      ((product.trans_eq factor.symm).trans_eq (by ring1))

/-- The shared forward denominator gives both original coordinate cross equations. -/
private theorem forward_quotient_cross (u v : Rational) :
    let denominator := 1 + v * v
    let x := u * (1 + v) / denominator
    let y := v * (denominator + u * (1 + v)) / denominator
    x * denominator = u * (1 + v) ∧ y = v * (1 + x) := by
  dsimp only
  have nonzero := (square_denominator_positive v).ne'
  have first := Fraction.Field.div_mul_cancel_of_ne (u * (1 + v)) (1 + v * v) nonzero
  refine ⟨first, ?_⟩
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  calc
    _ = v * ((1 + v * v) + u * (1 + v)) :=
      Fraction.Field.div_mul_cancel_of_ne _ _ nonzero
    _ = v * ((1 + v * v) + (u * (1 + v) / (1 + v * v)) * (1 + v * v)) := by
      rewrite [first]
      rfl
    _ = _ := by ring1

/-- The common inverse denominator gives both original inverse coordinate cross equations. -/
private theorem inverse_quotient_cross (x y : Rational)
    (initialNonzero : 1 + x ≠ 0) (totalNonzero : 1 + x + y ≠ 0) :
    let initial := 1 + x
    let total := initial + y
    let denominator := initial * total
    let u := x * (initial * initial + y * y) / denominator
    let v := y * total / denominator
    v * initial = y ∧ u * (1 + v) = x * (1 + v * v) := by
  let initial := 1 + x
  let total := initial + y
  let denominator := initial * total
  let u := x * (initial * initial + y * y) / denominator
  let v := y * total / denominator
  have denominatorNonzero : denominator ≠ 0 :=
    Fraction.Field.mul_ne_zero_direct initialNonzero totalNonzero
  have uReading : u * denominator = x * (initial * initial + y * y) :=
    Fraction.Field.div_mul_cancel_of_ne _ _ denominatorNonzero
  have vReading : v * denominator = y * total :=
    Fraction.Field.div_mul_cancel_of_ne _ _ denominatorNonzero
  have first : v * initial = y := by
    apply Fraction.Field.mul_right_cancel_of_ne totalNonzero
    exact (show (v * initial) * total = v * denominator by dsimp only [denominator]; ring1).trans vReading
  refine ⟨first, ?_⟩
  have shift : (1 + v) * initial = total := by
    calc
      _ = initial + v * initial := by ring1
      _ = total := by rewrite [first]; rfl
  have squareNonzero := Fraction.Field.mul_ne_zero_direct initialNonzero initialNonzero
  apply Fraction.Field.mul_right_cancel_of_ne squareNonzero
  calc
    _ = u * ((1 + v) * initial) * initial := by ring1
    _ = u * denominator := by rewrite [shift]; dsimp only [denominator]; ring1
    _ = x * (initial * initial + y * y) := uReading
    _ = x * (initial * initial + (v * initial) * (v * initial)) := by rewrite [first]; rfl
    _ = _ := by ring1

/-- The original quotient rule for the first retained numerator gives the stated scalar first jet. -/
private theorem horizontal_quotient_jet (u v du dv : Rational) :
    let denominator := 1 + v * v
    let factor := (1 + v) / denominator
    let variation := (1 - 2 * v - v * v) / (denominator * denominator)
    (((du * (1 + v) + u * dv) * denominator - u * (1 + v) * (2 * v * dv)) /
      (denominator * denominator)) = factor * du + u * variation * dv := by
  dsimp only
  have denominatorNonzero := (square_denominator_positive v).ne'
  have squareNonzero := Fraction.Field.mul_ne_zero_direct denominatorNonzero denominatorNonzero
  have first := Fraction.Field.div_mul_cancel_of_ne (1 + v) (1 + v * v) denominatorNonzero
  have last := Fraction.Field.div_mul_cancel_of_ne (1 - 2 * v - v * v)
    ((1 + v * v) * (1 + v * v)) squareNonzero
  apply Fraction.Field.mul_right_cancel_of_ne squareNonzero
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ squareNonzero]
  calc
    _ = (1 + v) * du * (1 + v * v) + u * (1 - 2 * v - v * v) * dv := by ring1
    _ = (((1 + v) / (1 + v * v)) * (1 + v * v)) * du * (1 + v * v) +
        u * (((1 - 2 * v - v * v) / ((1 + v * v) * (1 + v * v))) *
          ((1 + v * v) * (1 + v * v))) * dv := by rewrite [first, last]; rfl
    _ = _ := by ring1

/-- The second retained numerator's genuine quotient rule keeps both ordered scalar derivative terms. -/
private theorem vertical_quotient_jet (u v du dv : Rational) :
    let denominator := 1 + v * v
    let factor := (1 + v) / denominator
    let variation := (1 - 2 * v - v * v) / (denominator * denominator)
    (((dv * (denominator + u * (1 + v)) +
        v * (2 * v * dv + du * (1 + v) + u * dv)) * denominator -
        v * (denominator + u * (1 + v)) * (2 * v * dv)) / (denominator * denominator)) =
      v * factor * du + (1 + u * factor + v * u * variation) * dv := by
  dsimp only
  have denominatorNonzero := (square_denominator_positive v).ne'
  have squareNonzero := Fraction.Field.mul_ne_zero_direct denominatorNonzero denominatorNonzero
  have first := Fraction.Field.div_mul_cancel_of_ne (1 + v) (1 + v * v) denominatorNonzero
  have last := Fraction.Field.div_mul_cancel_of_ne (1 - 2 * v - v * v)
    ((1 + v * v) * (1 + v * v)) squareNonzero
  apply Fraction.Field.mul_right_cancel_of_ne squareNonzero
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ squareNonzero]
  calc
    _ = v * (1 + v) * du * (1 + v * v) +
        ((1 + v * v) * (1 + v * v) + u * (1 + v) * (1 + v * v) +
          v * u * (1 - 2 * v - v * v)) * dv := by ring1
    _ = v * (((1 + v) / (1 + v * v)) * (1 + v * v)) * du * (1 + v * v) +
        ((1 + v * v) * (1 + v * v) +
          u * (((1 + v) / (1 + v * v)) * (1 + v * v)) * (1 + v * v) +
          v * u * (((1 - 2 * v - v * v) / ((1 + v * v) * (1 + v * v))) *
            ((1 + v * v) * (1 + v * v)))) * dv := by rewrite [first, last]; rfl
    _ = _ := by ring1

/-- The genuine unrotated first-jet matrix has its exact positive-factor determinant. -/
private theorem jacobian_factor (u v factor derivative : Rational) :
    (⟨factor, u * derivative, v * factor, 1 + u * factor + v * u * derivative⟩ :
      Matrix2 Rational).determinant = factor * (1 + u * factor) := by
  dsimp only [Matrix2.determinant]
  ring1

/-- The original inverse quarter rotation reads its same two literal linear coordinate forms. -/
private theorem native_coordinates (index : Quadrant) (point : Point Rational) :
    Quadrant.unrotate index point =
      ⟨(Quadrant.axis index).x * point.x + (Quadrant.axis index).y * point.y,
        -(Quadrant.axis index).y * point.x + (Quadrant.axis index).x * point.y⟩ := by
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    (by decide : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  rcases choices with rfl | rfl | rfl | rfl <;>
    simp only [-eq_self, -iff_self, Quadrant.axis, Quadrant.unrotate_zero, Quadrant.unrotate_one,
      Quadrant.unrotate_two, Quadrant.unrotate_three, Quadrant.rotate_zero, Quadrant.rotate_one,
      Quadrant.rotate_two, Quadrant.rotate_three] <;> apply Point.ext <;> ring1

/-- Dividing the same two rotated numerators by one common denominator commutes with inverse rotation. -/
private theorem unrotate_quotients (index : Quadrant) (first second denominator : Rational) :
    Quadrant.unrotate index
      ⟨((Quadrant.axis index).x * first - (Quadrant.axis index).y * second) / denominator,
        ((Quadrant.axis index).y * first + (Quadrant.axis index).x * second) / denominator⟩ =
      ⟨first / denominator, second / denominator⟩ := by
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    (by decide : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  rcases choices with rfl | rfl | rfl | rfl <;>
    simp only [-eq_self, -iff_self, Quadrant.axis, Quadrant.unrotate_zero, Quadrant.unrotate_one,
      Quadrant.unrotate_two, Quadrant.unrotate_three, Quadrant.rotate_zero, Quadrant.rotate_one,
      Quadrant.rotate_two, Quadrant.rotate_three] <;> apply Point.ext <;>
      simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- Read the exact original common forward denominator at the same retained source point. -/
theorem toSector_denominator_eval (index : Quadrant) (point : Point Rational) :
    (toSector index).x.denominator.eval (Point.environment point) =
      1 + (Quadrant.unrotate index point).y * (Quadrant.unrotate index point).y := by
  rewrite [native_coordinates index point]
  dsimp only [toSector]
  simp only [-eq_self, -iff_self, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom,
    Point.environment_zero, Point.environment_one]
  rfl

/-- The original shared forward denominator excludes zero on the whole source plane. -/
theorem toSector_defined (index : Quadrant) (point : Point Rational) : (toSector index).Defined point := by
  have positive : 0 < (toSector index).x.denominator.eval (Point.environment point) :=
    (square_denominator_positive (Quadrant.unrotate index point).y).trans_eq
      (toSector_denominator_eval index point).symm
  exact ⟨positive.ne', fun zero => positive.ne' ((congrArg
    (fun polynomial : Sparse Rational 2 => polynomial.eval (Point.environment point))
      (toSector_denominators index)).trans zero)⟩

/-- Read the exact same retained product denominator of both inverse coordinates. -/
theorem fromSector_denominator_eval (index : Quadrant) (point : Point Rational) :
    (fromSector index).x.denominator.eval (Point.environment point) =
      (1 + (Quadrant.unrotate index point).x) *
        (1 + (Quadrant.unrotate index point).x + (Quadrant.unrotate index point).y) := by
  rewrite [native_coordinates index point]
  dsimp only [fromSector]
  simp only [-eq_self, -iff_self, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom,
    Point.environment_zero, Point.environment_one]
  rfl

/-- The inverse denominator is positive on the same original closed native sector. -/
theorem fromSector_denominator_positive (index : Quadrant) (point : Point Rational)
    (inside : Sector.Contains index point) :
    0 < (fromSector index).x.denominator.eval (Point.environment point) := by
  have initial : 0 < 1 + (Quadrant.unrotate index point).x :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) inside.2.1
  have total : 0 < 1 + (Quadrant.unrotate index point).x + (Quadrant.unrotate index point).y :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct initial inside.2.2
  exact (Arithmetic.mul_pos_direct initial total).trans_eq (fromSector_denominator_eval index point).symm

/-- Actual original sector membership admits both same inverse coordinate owners, including all vertices. -/
theorem fromSector_defined (index : Quadrant) (point : Point Rational) (inside : Sector.Contains index point) :
    (fromSector index).Defined point := by
  have positive := fromSector_denominator_positive index point inside
  exact ⟨positive.ne', fun zero => positive.ne' ((congrArg
    (fun polynomial : Sparse Rational 2 => polynomial.eval (Point.environment point))
      (fromSector_denominators index)).trans zero)⟩

/-- The actual forward map reads its original two unrotated quotient coordinates. -/
theorem toSector_coordinates (index : Quadrant) (point : Point Rational) :
    Quadrant.unrotate index ((toSector index).eval point) =
      let original := Quadrant.unrotate index point
      let denominator := 1 + original.y * original.y
      ⟨original.x * (1 + original.y) / denominator,
        original.y * (denominator + original.x * (1 + original.y)) / denominator⟩ := by
  rewrite [native_coordinates index point]
  dsimp only [toSector, RationalMap.eval, RationalFunction.eval]
  simp only [-eq_self, -iff_self, Sparse.eval_add, Sparse.eval_sub, Sparse.eval_mul,
    Sparse.eval_constant, Sparse.eval_atom, Point.environment_zero, Point.environment_one]
  exact unrotate_quotients index _ _ _

/-- The original inverse map reads its two retained common-denominator coordinates without cancellation branches. -/
theorem fromSector_coordinates (index : Quadrant) (point : Point Rational) :
    Quadrant.unrotate index ((fromSector index).eval point) =
      let original := Quadrant.unrotate index point
      let initial := 1 + original.x
      let total := initial + original.y
      let denominator := initial * total
      ⟨original.x * (initial * initial + original.y * original.y) / denominator,
        original.y * total / denominator⟩ := by
  rewrite [native_coordinates index point]
  dsimp only [fromSector, RationalMap.eval, RationalFunction.eval]
  simp only [-eq_self, -iff_self, Sparse.eval_add, Sparse.eval_sub, Sparse.eval_mul,
    Sparse.eval_constant, Sparse.eval_atom, Point.environment_zero, Point.environment_one]
  exact unrotate_quotients index _ _ _

/-- Both actual forward coordinates satisfy their original scalar cross-table equations. -/
theorem toSector_cross (index : Quadrant) (point : Point Rational) :
    let original := Quadrant.unrotate index point
    let image := Quadrant.unrotate index ((toSector index).eval point)
    image.x * (1 + original.y * original.y) = original.x * (1 + original.y) ∧
      image.y = original.y * (1 + image.x) := by
  have actual := toSector_coordinates index point
  exact Eq.mpr (congrArg (fun value : Point Rational =>
    value.x * (1 + (Quadrant.unrotate index point).y * (Quadrant.unrotate index point).y) =
        (Quadrant.unrotate index point).x * (1 + (Quadrant.unrotate index point).y) ∧
      value.y = (Quadrant.unrotate index point).y * (1 + value.x)) actual)
    (forward_quotient_cross (Quadrant.unrotate index point).x (Quadrant.unrotate index point).y)

/-- Both inverse coordinates retain the same actual native-point cross-table equations on the original sector. -/
theorem fromSector_cross (index : Quadrant) (point : Point Rational) (inside : Sector.Contains index point) :
    let original := Quadrant.unrotate index point
    let reference := Quadrant.unrotate index ((fromSector index).eval point)
    reference.y * (1 + original.x) = original.y ∧
      reference.x * (1 + reference.y) = original.x * (1 + reference.y * reference.y) := by
  have initial : 0 < 1 + (Quadrant.unrotate index point).x :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) inside.2.1
  have total : 0 < 1 + (Quadrant.unrotate index point).x + (Quadrant.unrotate index point).y :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct initial inside.2.2
  have actual := fromSector_coordinates index point
  exact Eq.mpr (congrArg (fun value : Point Rational =>
    value.y * (1 + (Quadrant.unrotate index point).x) = (Quadrant.unrotate index point).y ∧
      value.x * (1 + value.y) = (Quadrant.unrotate index point).x * (1 + value.y * value.y)) actual)
    (inverse_quotient_cross (Quadrant.unrotate index point).x (Quadrant.unrotate index point).y initial.ne' total.ne')

/-- The actual directional map sends the same original closed reference triangle into its whole native sector. -/
theorem toSector_contains (index : Quadrant) (point : Point Rational) (inside : Contains index point) :
    Sector.Contains index ((toSector index).eval point) := by
  let source := Quadrant.unrotate index point
  let target := (toSector index).eval point
  let image := Quadrant.unrotate index target
  have actual : image.x * (1 + source.y * source.y) = source.x * (1 + source.y) ∧
      image.y = source.y * (1 + image.x) := toSector_cross index point
  have nonnegative := forward_nonnegative source.x source.y image.x image.y
    inside.1.2.1 inside.1.2.2 actual.1 actual.2
  have disk := (disk_iff_total source.x source.y image.x image.y
    inside.1.2.1 inside.1.2.2 actual.1 actual.2).mpr inside.2
  refine ⟨?_, nonnegative⟩
  change radiusSquared.eval (Point.environment target) ≤ 1
  rewrite [radiusSquared_eval]
  exact (Quadrant.unrotate_radius index target).symm.trans_le disk

/-- The retained rational inverse sends every original closed sector point into the same affine reference triangle. -/
theorem fromSector_contains (index : Quadrant) (point : Point Rational) (inside : Sector.Contains index point) :
    Contains index ((fromSector index).eval point) := by
  let native := Quadrant.unrotate index point
  let reference := (fromSector index).eval point
  let source := Quadrant.unrotate index reference
  have actual : source.y * (1 + native.x) = native.y ∧
      source.x * (1 + source.y) = native.x * (1 + source.y * source.y) := fromSector_cross index point inside
  have nonnegative := inverse_nonnegative native.x native.y source.x source.y
    inside.2.1 inside.2.2 actual.1 actual.2
  have disk : native.x * native.x + native.y * native.y ≤ 1 := by
    have original := inside.1
    change radiusSquared.eval (Point.environment point) ≤ 1 at original
    rewrite [radiusSquared_eval] at original
    exact (Quadrant.unrotate_radius index point).trans_le original
  have total := (disk_iff_total source.x source.y native.x native.y nonnegative.1 nonnegative.2
    actual.2.symm actual.1.symm).mp disk
  have admitted := parameterize_contains index source.x source.y nonnegative.1 nonnegative.2 total
  have same : parameterize index source.x source.y = reference :=
    (parameterize_readback index source.x source.y).trans (Quadrant.rotate_unrotate index reference)
  exact Eq.mp (congrArg (Contains index) same) admitted

/-- The actual retained inverse and forward map recover every original native sector point, including all seams. -/
theorem toSector_fromSector (index : Quadrant) (point : Point Rational) (inside : Sector.Contains index point) :
    (toSector index).eval ((fromSector index).eval point) = point := by
  let native := Quadrant.unrotate index point
  let referencePoint := (fromSector index).eval point
  let reference := Quadrant.unrotate index referencePoint
  let imagePoint := (toSector index).eval referencePoint
  let image := Quadrant.unrotate index imagePoint
  have inverse : reference.y * (1 + native.x) = native.y ∧
      reference.x * (1 + reference.y) = native.x * (1 + reference.y * reference.y) :=
    fromSector_cross index point inside
  have forward : image.x * (1 + reference.y * reference.y) = reference.x * (1 + reference.y) ∧
      image.y = reference.y * (1 + image.x) := toSector_cross index referencePoint
  have first : image.x = native.x := by
    apply Fraction.Field.mul_right_cancel_of_ne (square_denominator_positive reference.y).ne'
    exact forward.1.trans inverse.2
  have last : image.y = native.y := by
    rewrite [first] at forward
    exact forward.2.trans inverse.1
  have coordinates : Quadrant.unrotate index imagePoint = Quadrant.unrotate index point := Point.ext first last
  exact (Quadrant.rotate_unrotate index imagePoint).symm.trans
    ((congrArg (Quadrant.rotate index) coordinates).trans (Quadrant.rotate_unrotate index point))

/-- The same original reference point is recovered by the retained forward map followed by its rational inverse. -/
theorem fromSector_toSector (index : Quadrant) (point : Point Rational) (inside : Contains index point) :
    (fromSector index).eval ((toSector index).eval point) = point := by
  let source := Quadrant.unrotate index point
  let imagePoint := (toSector index).eval point
  let image := Quadrant.unrotate index imagePoint
  let referencePoint := (fromSector index).eval imagePoint
  let reference := Quadrant.unrotate index referencePoint
  have admitted := toSector_contains index point inside
  have forward : image.x * (1 + source.y * source.y) = source.x * (1 + source.y) ∧
      image.y = source.y * (1 + image.x) := toSector_cross index point
  have inverse : reference.y * (1 + image.x) = image.y ∧
      reference.x * (1 + reference.y) = image.x * (1 + reference.y * reference.y) :=
    fromSector_cross index imagePoint admitted
  have imageNonnegative := forward_nonnegative source.x source.y image.x image.y
    inside.1.2.1 inside.1.2.2 forward.1 forward.2
  have initialPositive : 0 < 1 + image.x :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) imageNonnegative.1
  have last : reference.y = source.y :=
    Fraction.Field.mul_right_cancel_of_ne initialPositive.ne' (inverse.1.trans forward.2)
  have terminalPositive : 0 < 1 + source.y :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) inside.1.2.2
  have first : reference.x = source.x := by
    rewrite [last] at inverse
    exact Fraction.Field.mul_right_cancel_of_ne terminalPositive.ne' (inverse.2.trans forward.1)
  have coordinates : Quadrant.unrotate index referencePoint = Quadrant.unrotate index point := Point.ext first last
  exact (Quadrant.rotate_unrotate index referencePoint).symm.trans
    ((congrArg (Quadrant.rotate index) coordinates).trans (Quadrant.rotate_unrotate index point))

/-- The directional map fixes the original first-axis affine edge at its same rational parameter. -/
theorem toSector_radial_out (boundaries : Boundaries) (index : Quadrant) (time : Rational) :
    (toSector index).eval (parameterize index time 0) = boundaries.point index 0 time := by
  let source := parameterize index time 0
  let target := (toSector index).eval source
  let native := Quadrant.unrotate index target
  have actual := toSector_cross index source
  have input : Quadrant.unrotate index source = ⟨time, 0⟩ := by
    dsimp only [source]
    rewrite [parameterize_readback, Quadrant.unrotate_rotate]
    rfl
  rewrite [input] at actual
  have first : native.x = time := by
    calc
      _ = native.x * (1 + (0 : Rational) * 0) := by ring1
      _ = time * (1 + 0) := actual.1
      _ = time := by ring1
  have last : native.y = 0 := actual.2.trans (by ring1)
  have same : Quadrant.unrotate index target = Quadrant.unrotate index source :=
    (Point.ext first last).trans input.symm
  exact ((Quadrant.rotate_unrotate index target).symm.trans
    ((congrArg (Quadrant.rotate index) same).trans (Quadrant.rotate_unrotate index source))).trans
      (radial_out boundaries index time)

/-- The directional map fixes the original returning axis edge with its actual descending parameter. -/
theorem toSector_radial_in (boundaries : Boundaries) (index : Quadrant) (time : Rational) :
    (toSector index).eval (parameterize index 0 (1 - time)) = boundaries.point index 2 time := by
  let source := parameterize index 0 (1 - time)
  let target := (toSector index).eval source
  let native := Quadrant.unrotate index target
  have actual := toSector_cross index source
  have input : Quadrant.unrotate index source = ⟨0, 1 - time⟩ := by
    dsimp only [source]
    rewrite [parameterize_readback, Quadrant.unrotate_rotate]
    rfl
  rewrite [input] at actual
  have nonzero := (square_denominator_positive (1 - time)).ne'
  have first : native.x = 0 := by
    apply Fraction.Field.mul_right_cancel_of_ne nonzero
    exact actual.1.trans (by ring1)
  have last : native.y = 1 - time := by
    have original := actual.2
    rewrite [first] at original
    exact original.trans (by ring1)
  have same : Quadrant.unrotate index target = Quadrant.unrotate index source :=
    (Point.ext first last).trans input.symm
  exact ((Quadrant.rotate_unrotate index target).symm.trans
    ((congrArg (Quadrant.rotate index) same).trans (Quadrant.rotate_unrotate index source))).trans
      (radial_in boundaries index time)

/-- The original affine diagonal maps to the same saved canonical circle occurrence at exactly its old parameter.

The source diagonal and target circle remain distinct curve owners. The
readback holds at every rational parameter, so its restriction preserves
both original closed endpoints and the actual unequal endpoint speeds.
Formal first-jet transport must still consume their genuine derivative
banks; it is not inferred by differentiating this point equation.
-/
theorem toSector_arc (boundaries : Boundaries) (index : Quadrant) (time : Rational) :
    (toSector index).eval (parameterize index (1 - time) time) = boundaries.point index 1 time := by
  let source := parameterize index (1 - time) time
  let target := (toSector index).eval source
  let native := Quadrant.unrotate index target
  let denominator := 1 + time * time
  have actual := toSector_cross index source
  have input : Quadrant.unrotate index source = ⟨1 - time, time⟩ := by
    dsimp only [source]
    rewrite [parameterize_readback, Quadrant.unrotate_rotate]
    rfl
  rewrite [input] at actual
  have nonzero : denominator ≠ 0 := (square_denominator_positive time).ne'
  have first : native.x = (1 - time * time) / denominator := by
    apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = (1 - time) * (1 + time) := actual.1
      _ = 1 - time * time := by ring1
      _ = _ := (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).symm
  have last : native.y = (2 * time) / denominator := by
    apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = time * (denominator + native.x * denominator) := by
        have original := congrArg (fun value : Rational => value * denominator) actual.2
        exact original.trans (by ring1)
      _ = time * (denominator + (1 - time) * (1 + time)) := by rewrite [actual.1]; rfl
      _ = 2 * time := by dsimp only [denominator]; ring1
      _ = _ := (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).symm
  have same : Quadrant.unrotate index target = Quadrant.unrotate index (boundaries.point index 1 time) := by
    rewrite [boundaries.arc_coordinates, Quadrant.unrotate_rotate]
    apply Point.ext
    · rewrite [show time ^ 2 = time * time by ring1]
      exact first.trans (congrArg (fun value : Rational => (1 - time * time) / value)
        (show denominator = time * time + 1 by dsimp only [denominator]; ring1))
    · rewrite [show time ^ 2 = time * time by ring1]
      exact last.trans (congrArg (fun value : Rational => (2 * time) / value)
        (show denominator = time * time + 1 by dsimp only [denominator]; ring1))
  exact (Quadrant.rotate_unrotate index target).symm.trans
    ((congrArg (Quadrant.rotate index) same).trans (Quadrant.rotate_unrotate index (boundaries.point index 1 time)))

/-- The original coordinate atom has its genuine finite sparse partial. -/
private theorem coordinate_partial (environment : Fin 2 → Rational) (coordinate direction : Fin 2) :
    (Sparse.derivative direction (Sparse.atom coordinate)).eval environment =
      if coordinate = direction then 1 else 0 :=
  (RationalFunction.derivative_eval_ofPolynomial direction environment (Sparse.atom coordinate)).symm.trans
    (RationalFunction.derivative_eval_coordinate environment coordinate direction)

/-- The same rotated quotient-rule numerators recover the two unrotated formal partial readings. -/
private theorem unrotate_quotient_jet (index : Quadrant)
    (first last firstPartial lastPartial denominator denominatorPartial : Rational) :
    Quadrant.unrotate index
      ⟨((((Quadrant.axis index).x * firstPartial - (Quadrant.axis index).y * lastPartial) * denominator -
          ((Quadrant.axis index).x * first - (Quadrant.axis index).y * last) * denominatorPartial) /
            (denominator * denominator)),
        ((((Quadrant.axis index).y * firstPartial + (Quadrant.axis index).x * lastPartial) * denominator -
          ((Quadrant.axis index).y * first + (Quadrant.axis index).x * last) * denominatorPartial) /
            (denominator * denominator))⟩ =
      ⟨(firstPartial * denominator - first * denominatorPartial) / (denominator * denominator),
        (lastPartial * denominator - last * denominatorPartial) / (denominator * denominator)⟩ := by
  have firstNumerator :
      ((Quadrant.axis index).x * firstPartial - (Quadrant.axis index).y * lastPartial) * denominator -
          ((Quadrant.axis index).x * first - (Quadrant.axis index).y * last) * denominatorPartial =
        (Quadrant.axis index).x * (firstPartial * denominator - first * denominatorPartial) -
          (Quadrant.axis index).y * (lastPartial * denominator - last * denominatorPartial) := by ring1
  have lastNumerator :
      ((Quadrant.axis index).y * firstPartial + (Quadrant.axis index).x * lastPartial) * denominator -
          ((Quadrant.axis index).y * first + (Quadrant.axis index).x * last) * denominatorPartial =
        (Quadrant.axis index).y * (firstPartial * denominator - first * denominatorPartial) +
          (Quadrant.axis index).x * (lastPartial * denominator - last * denominatorPartial) := by ring1
  rewrite [firstNumerator, lastNumerator]
  exact unrotate_quotients index _ _ _

/-- The original sparse tables and quotient rule give the ordered unrotated partials of the actual map.

This proof reads formal Sparse derivatives of the retained numerator and
denominator tables. The coordinate cross equations and pointwise inverse
readbacks are not differentiated.
-/
private theorem toSector_partial_quotients (index : Quadrant) (point : Point Rational) (direction : Fin 2) :
    let source := Quadrant.unrotate index point
    let variation := Quadrant.unrotate index
      (⟨if (0 : Fin 2) = direction then 1 else 0, if (1 : Fin 2) = direction then 1 else 0⟩ : Point Rational)
    let denominator := 1 + source.y * source.y
    Quadrant.unrotate index
      ⟨((toSector index).x.derivative direction).eval (Point.environment point),
        ((toSector index).y.derivative direction).eval (Point.environment point)⟩ =
      ⟨((variation.x * (1 + source.y) + source.x * variation.y) * denominator -
          source.x * (1 + source.y) * (2 * source.y * variation.y)) / (denominator * denominator),
        ((variation.y * (denominator + source.x * (1 + source.y)) +
            source.y * (2 * source.y * variation.y + variation.x * (1 + source.y) +
              source.x * variation.y)) * denominator -
          source.y * (denominator + source.x * (1 + source.y)) * (2 * source.y * variation.y)) /
            (denominator * denominator)⟩ := by
  rewrite [native_coordinates index point]
  rewrite [native_coordinates index
    (⟨if (0 : Fin 2) = direction then 1 else 0, if (1 : Fin 2) = direction then 1 else 0⟩ : Point Rational)]
  dsimp only [toSector]
  rewrite [RationalFunction.eval_derivative, RationalFunction.eval_derivative]
  simp only [-eq_self, -iff_self, Sparse.eval_partial_add, Sparse.eval_partial_sub, Sparse.eval_partial_mul,
    Sparse.eval_partial_constant, coordinate_partial, Sparse.eval_add, Sparse.eval_sub, Sparse.eval_mul,
    Sparse.eval_constant, Sparse.eval_atom, Point.environment_zero, Point.environment_one,
    Fraction.Field.zero_mul_direct, Fraction.Field.zero_add]
  refine (unrotate_quotient_jet index _ _ _ _ _ _).trans ?_
  let vertical := -(Quadrant.axis index).y * point.x + (Quadrant.axis index).x * point.y
  apply Point.ext
  · apply congrArg (fun numerator : Rational => numerator /
      ((1 + vertical * vertical) * (1 + vertical * vertical)))
    ring1
  · apply congrArg (fun numerator : Rational => numerator /
      ((1 + vertical * vertical) * (1 + vertical * vertical)))
    ring1

/-- Every supplied original first bank reads the same true directional map Jacobian.

Only the original first-bank equations are consumed. The two actual map
components and shared denominator remain their parents; no alternative
curve, preparation or derivative table is constructed.
-/
theorem toSector_first (index : Quadrant) (partials : RationalMap.FirstDerivatives)
    (equations : RationalMap.FirstDerivatives.Equations (toSector index) partials)
    (point : Point Rational) (direction : Fin 2) :
    let source := Quadrant.unrotate index point
    let variation := Quadrant.unrotate index
      (⟨if (0 : Fin 2) = direction then 1 else 0, if (1 : Fin 2) = direction then 1 else 0⟩ : Point Rational)
    let denominator := 1 + source.y * source.y
    let factor := (1 + source.y) / denominator
    let derivative := (1 - 2 * source.y - source.y * source.y) / (denominator * denominator)
    (⟨((partials.get direction).get 0).eval (Point.environment point),
      ((partials.get direction).get 1).eval (Point.environment point)⟩ : Point Rational) =
      Quadrant.rotate index
        ⟨factor * variation.x + source.x * derivative * variation.y,
          source.y * factor * variation.x +
            (1 + source.x * factor + source.y * source.x * derivative) * variation.y⟩ := by
  let source := Quadrant.unrotate index point
  let variation := Quadrant.unrotate index
    (⟨if (0 : Fin 2) = direction then 1 else 0, if (1 : Fin 2) = direction then 1 else 0⟩ : Point Rational)
  rewrite [equations direction 0, equations direction 1]
  have original := toSector_partial_quotients index point direction
  apply (Quadrant.rotate_unrotate index _).symm.trans
  apply congrArg (Quadrant.rotate index)
  apply original.trans
  apply Point.ext
  · exact horizontal_quotient_jet source.x source.y variation.x variation.y
  · exact vertical_quotient_jet source.x source.y variation.x variation.y

/-- The actual retained expression bank has the same conjugated two-coordinate Jacobian. -/
theorem toSector_jacobian (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index))
    (point : Point Rational) :
    let source := Quadrant.unrotate index point
    let denominator := 1 + source.y * source.y
    let factor := (1 + source.y) / denominator
    let derivative := (1 - 2 * source.y - source.y * source.y) / (denominator * denominator)
    let original : Matrix2 Rational :=
      ⟨factor, source.x * derivative, source.y * factor, 1 + source.x * factor + source.y * source.x * derivative⟩
    Matrix2.RationalFunctions.eval (Point.environment point) expressions.jacobian =
      if index.val = 0 ∨ index.val = 2 then original else ⟨original.d, -original.c, -original.b, original.a⟩ := by
  have first := toSector_first index expressions.first expressions.first_eq point 0
  have last := toSector_first index expressions.first expressions.first_eq point 1
  rewrite [expressions.jacobian_eq]
  dsimp only at first last ⊢
  have zeroZero : (if (0 : Fin 2) = 0 then (1 : Rational) else 0) = 1 := by decide
  have zeroOne : (if (0 : Fin 2) = 1 then (1 : Rational) else 0) = 0 := by decide
  have oneZero : (if (1 : Fin 2) = 0 then (1 : Rational) else 0) = 0 := by decide
  have oneOne : (if (1 : Fin 2) = 1 then (1 : Rational) else 0) = 1 := by decide
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    (by decide : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  rcases choices with rfl | rfl | rfl | rfl
  all_goals first
    | rewrite [ite_eq_left (show (0 : Quadrant).val = 0 ∨ (0 : Quadrant).val = 2 from Or.inl rfl)]
    | rewrite [ite_eq_right (by decide : ¬ ((1 : Quadrant).val = 0 ∨ (1 : Quadrant).val = 2))]
    | rewrite [ite_eq_left (show (2 : Quadrant).val = 0 ∨ (2 : Quadrant).val = 2 from Or.inr rfl)]
    | rewrite [ite_eq_right (by decide : ¬ ((3 : Quadrant).val = 0 ∨ (3 : Quadrant).val = 2))]
  all_goals
    simp only [-eq_self, -iff_self, Quadrant.rotate_zero, Quadrant.rotate_one, Quadrant.rotate_two,
      Quadrant.rotate_three, Quadrant.unrotate_zero, Quadrant.unrotate_one, Quadrant.unrotate_two,
      Quadrant.unrotate_three, zeroZero, zeroOne, oneZero, oneOne] at first last ⊢
    apply Matrix2.ext
  all_goals first
    | exact (congrArg Point.x first).trans (by ring1)
    | exact (congrArg Point.y first).trans (by ring1)
    | exact (congrArg Point.x last).trans (by ring1)
    | exact (congrArg Point.y last).trans (by ring1)

/-- The actual map determinant reads its same two positive regional factors. -/
theorem toSector_determinant_eval (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index))
    (point : Point Rational) :
    let source := Quadrant.unrotate index point
    let factor := (1 + source.y) / (1 + source.y * source.y)
    expressions.determinant.eval (Point.environment point) = factor * (1 + source.x * factor) := by
  rewrite [expressions.determinant_eval point (toSector_defined index point), toSector_jacobian]
  split
  · exact jacobian_factor _ _ _ _
  · dsimp only [Matrix2.determinant]
    ring1

/-- The supplied expression bank has positive determinant on the original reference triangle, including vertices. -/
theorem toSector_determinant_positive (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index))
    (point : Point Rational) (inside : Contains index point) :
    0 < expressions.determinant.eval (Point.environment point) := by
  have numeratorPositive : 0 < 1 + (Quadrant.unrotate index point).y :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) inside.1.2.2
  have factorPositive := Field.div_pos_direct numeratorPositive
    (square_denominator_positive (Quadrant.unrotate index point).y)
  have horizontalNonnegative := Arithmetic.mul_nonneg_direct inside.1.2.1 factorPositive.le
  have lastPositive : 0 < 1 + (Quadrant.unrotate index point).x *
      ((1 + (Quadrant.unrotate index point).y) /
        (1 + (Quadrant.unrotate index point).y * (Quadrant.unrotate index point).y)) :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) horizontalNonnegative
  exact (Arithmetic.mul_pos_direct factorPositive lastPositive).trans_eq
    (toSector_determinant_eval index expressions point).symm

/-- The true domain and positive determinant admit the retained expression bank on the same reference face. -/
theorem toSector_admitted (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index))
    (point : Point Rational) (inside : Contains index point) : expressions.Admitted point :=
  ⟨toSector_defined index point, (toSector_determinant_positive index expressions point inside).ne'⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

end

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Surfaces.Atlas (Chart)

/-- The retained rational correspondence identifies the original closed triangle and its whole native sector.

Both maps are the original coefficient-table owners. Their actual domain
inclusions and inverse equations are precisely the four chart fields; this
closed-region certificate adds no area or observation comparison.
-/
theorem chart (index : Quadrant) :
    Chart (toSector index).eval (fromSector index).eval (Contains index) (Sector.Contains index) :=
  ⟨toSector_contains index, fromSector_contains index, fromSector_toSector index, toSector_fromSector index⟩

/-- The original rational correspondence fixes the same center and both original quadrant-axis vertices.

The actual forward-coordinate readback gives each equality directly. No
boundary curve bank, point bank, coverage query or dissection is rebuilt.
-/
theorem toSector_vertices (index : Quadrant) :
    (toSector index).eval (⟨0, 0⟩ : Point Rational) = ⟨0, 0⟩ ∧
      (toSector index).eval (Quadrant.axis index) = Quadrant.axis index ∧
      (toSector index).eval (Quadrant.axis (Quadrant.next index)) = Quadrant.axis (Quadrant.next index) := by
  have recover (point native : Point Rational) (same : Quadrant.unrotate index point = native)
      (fixed : (⟨native.x * (1 + native.y) / (1 + native.y * native.y),
        native.y * ((1 + native.y * native.y) + native.x * (1 + native.y)) /
          (1 + native.y * native.y)⟩ : Point Rational) = native) :
      (toSector index).eval point = point := by
    have actual := toSector_coordinates index point
    rewrite [same] at actual
    have equal : Quadrant.unrotate index ((toSector index).eval point) = Quadrant.unrotate index point :=
      actual.trans (fixed.trans same.symm)
    exact (Quadrant.rotate_unrotate index ((toSector index).eval point)).symm.trans
      ((congrArg (Quadrant.rotate index) equal).trans (Quadrant.rotate_unrotate index point))
  have zero : Quadrant.unrotate index (⟨0, 0⟩ : Point Rational) = ⟨0, 0⟩ :=
    (Quadrant.unrotate_eq_origin index _).mpr rfl
  have initial : Quadrant.unrotate index (Quadrant.axis index) = ⟨1, 0⟩ :=
    Quadrant.unrotate_rotate index ⟨1, 0⟩
  have terminal : Quadrant.unrotate index (Quadrant.axis (Quadrant.next index)) = ⟨0, 1⟩ :=
    (congrArg (Quadrant.unrotate index) (Quadrant.next_axis index)).trans
      (Quadrant.unrotate_rotate index ⟨0, 1⟩)
  refine ⟨recover _ _ zero ?_, recover _ _ initial ?_, recover _ _ terminal ?_⟩
  all_goals apply Point.ext <;> decide

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

end

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The vertical diagonal of the original unrotated map is at least one on its reference triangle. -/
private theorem vertical_diagonal_lower (horizontal vertical : Rational)
    (horizontalNonnegative : 0 ≤ horizontal) (verticalNonnegative : 0 ≤ vertical)
    (verticalUpper : vertical ≤ 1) :
    1 ≤ 1 + horizontal * ((1 + vertical) / (1 + vertical * vertical)) +
      vertical * horizontal * ((1 - 2 * vertical - vertical * vertical) /
        ((1 + vertical * vertical) * (1 + vertical * vertical))) := by
  let denominator := 1 + vertical * vertical
  let factor := (1 + vertical) / denominator
  let derivative := (1 - 2 * vertical - vertical * vertical) / (denominator * denominator)
  have denominatorPositive : 0 < denominator := square_denominator_positive vertical
  have squarePositive := Arithmetic.mul_pos_direct denominatorPositive denominatorPositive
  have squareUpper := Arithmetic.mul_le_mul_of_nonneg_right_direct verticalUpper verticalNonnegative
  rewrite [Fraction.Field.one_mul] at squareUpper
  have gapNonnegative : 0 ≤ vertical - vertical * vertical := Arithmetic.sub_nonneg_direct squareUpper
  have firstPositive : 0 < 1 + vertical :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) verticalNonnegative
  have numeratorPositive : 0 < 1 + 2 * vertical - vertical * vertical :=
    (Arithmetic.add_pos_of_pos_of_nonneg_direct firstPositive gapNonnegative).trans_eq (by ring1)
  have combined : factor + vertical * derivative =
      (1 + 2 * vertical - vertical * vertical) / (denominator * denominator) := by
    apply Fraction.Field.mul_right_cancel_of_ne squarePositive.ne'
    calc
      (factor + vertical * derivative) * (denominator * denominator) =
          (factor * denominator) * denominator + vertical * (derivative * (denominator * denominator)) := by
            ring1
      _ = (1 + vertical) * denominator + vertical * (1 - 2 * vertical - vertical * vertical) := by
        rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne',
          Fraction.Field.div_mul_cancel_of_ne _ _ squarePositive.ne']
        rfl
      _ = 1 + 2 * vertical - vertical * vertical := by dsimp only [denominator]; ring1
      _ = ((1 + 2 * vertical - vertical * vertical) / (denominator * denominator)) *
          (denominator * denominator) :=
        (Fraction.Field.div_mul_cancel_of_ne _ _ squarePositive.ne').symm
  have quotientPositive := Field.div_pos_direct numeratorPositive squarePositive
  have productNonnegative := Arithmetic.mul_nonneg_direct horizontalNonnegative quotientPositive.le
  have lower : 1 ≤ 1 + horizontal *
      ((1 + 2 * vertical - vertical * vertical) / (denominator * denominator)) :=
    (show (1 : Rational) = 1 + 0 by ring1).le.trans
      (Arithmetic.add_le_add_direct (Basic.le_refl _) productNonnegative)
  rewrite [← combined] at lower
  exact lower.trans_eq (by dsimp only [factor, derivative, denominator]; ring1)

/-- The original first Jacobian diagonal is at least one throughout its reference triangle.

The bound reads the supplied derivative bank and applies to every quarter rotation.
-/
theorem toSector_firstColumn_one_le (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index))
    (point : Point Rational) (inside : Contains index point) :
    1 ≤ (Matrix2.RationalFunctions.eval (Point.environment point) expressions.jacobian).a := by
  let source := Quadrant.unrotate index point
  have verticalUpper : source.y ≤ 1 := by
    have lower := Arithmetic.add_le_add_right_direct inside.1.2.1 source.y
    have zero : (0 : Rational) + source.y = source.y := by ring1
    rewrite [zero] at lower
    exact lower.trans inside.2
  have squareUpper := Arithmetic.mul_le_mul_of_nonneg_right_direct verticalUpper inside.1.2.2
  rewrite [Fraction.Field.one_mul] at squareUpper
  have factorLower : 1 ≤ (1 + source.y) / (1 + source.y * source.y) := by
    apply (Field.le_div_iff_pos (square_denominator_positive source.y)).mpr
    have added := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) squareUpper
    exact (show (1 : Rational) * (1 + source.y * source.y) = 1 + source.y * source.y by ring1).le.trans added
  have verticalLower := vertical_diagonal_lower source.x source.y
    inside.1.2.1 inside.1.2.2 verticalUpper
  rewrite [toSector_jacobian index expressions point]
  split
  · exact factorLower
  · exact verticalLower

/-- The formal Jacobian first column lies in the strict right half-plane throughout its original reference triangle.

The original expression bank supplies its actual first derivatives and
Jacobian cache. Even quarter rotations read the positive horizontal
diagonal; odd quarter rotations read the independently positive vertical
diagonal. No winding, scan, filling or boundary charge is supplied.
-/
theorem toSector_firstColumn_positive (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index))
    (point : Point Rational) (inside : Contains index point) :
    0 < (Matrix2.RationalFunctions.eval (Point.environment point) expressions.jacobian).a := by
  exact (by decide : (0 : Rational) < 1).trans_le
    (toSector_firstColumn_one_le index expressions point inside)

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

end

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Plane.Point.Vector (transform scale)

/-- The actual first-bank Jacobian has its three original reference-vertex values.

Quarter rotation conjugates each original unrotated Jacobian. The map's
retained expression bank remains its parent; no differential or matrix
cache is constructed by these readbacks.
-/
theorem toSector_vertex_jacobians (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index)) :
    Matrix2.RationalFunctions.eval (Point.environment (⟨0, 0⟩ : Point Rational)) expressions.jacobian =
        Matrix2.identity ∧
      Matrix2.RationalFunctions.eval (Point.environment (Quadrant.axis index)) expressions.jacobian =
        (if index.val = 0 ∨ index.val = 2 then (⟨1, 1, 0, 2⟩ : Matrix2 Rational) else ⟨2, 0, -1, 1⟩) ∧
      Matrix2.RationalFunctions.eval (Point.environment (Quadrant.axis (Quadrant.next index)))
          expressions.jacobian =
        (if index.val = 0 ∨ index.val = 2 then (⟨1, 0, 1, 1⟩ : Matrix2 Rational) else ⟨1, -1, 0, 1⟩) := by
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    (by decide : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  refine ⟨?_, ?_, ?_⟩
  · apply (toSector_jacobian index expressions (⟨0, 0⟩ : Point Rational)).trans
    rcases choices with rfl | rfl | rfl | rfl <;> decide
  · apply (toSector_jacobian index expressions (Quadrant.axis index)).trans
    rcases choices with rfl | rfl | rfl | rfl <;> decide
  · apply (toSector_jacobian index expressions (Quadrant.axis (Quadrant.next index))).trans
    rcases choices with rfl | rfl | rfl | rfl <;> decide

/-- The true Jacobian maps the original affine outgoing and negative incoming vertex germs to the old sector germs.

The original order is origin, first axis, next axis. At the middle vertex
the circle's actual outgoing speed two is retained. The terminal vertex
retains the opposite returning-axis direction and the negative incoming
circle direction; no chronological exterior word is identified with these
interior corner rays.
-/
theorem toSector_vertex_germs (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index)) :
    let initial := Matrix2.RationalFunctions.eval
      (Point.environment (⟨0, 0⟩ : Point Rational)) expressions.jacobian
    let middle := Matrix2.RationalFunctions.eval (Point.environment (Quadrant.axis index)) expressions.jacobian
    let terminal := Matrix2.RationalFunctions.eval
      (Point.environment (Quadrant.axis (Quadrant.next index))) expressions.jacobian
    transform initial (Quadrant.axis index) = Quadrant.axis index ∧
      transform initial (Quadrant.axis (Quadrant.next index)) = Quadrant.axis (Quadrant.next index) ∧
      transform middle (Quadrant.rotate index (⟨-1, 1⟩ : Point Rational)) =
        scale 2 (Quadrant.axis (Quadrant.next index)) ∧
      transform middle (Quadrant.rotate index (⟨-1, 0⟩ : Point Rational)) =
        Quadrant.rotate index (⟨-1, 0⟩ : Point Rational) ∧
      transform terminal (Quadrant.rotate index (⟨0, -1⟩ : Point Rational)) =
        Quadrant.rotate index (⟨0, -1⟩ : Point Rational) ∧
      transform terminal (Quadrant.rotate index (⟨1, -1⟩ : Point Rational)) = Quadrant.axis index := by
  dsimp only
  have original := toSector_vertex_jacobians index expressions
  rewrite [original.1, original.2.1, original.2.2]
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    (by decide : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  rcases choices with rfl | rfl | rfl | rfl <;> decide

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

end
public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The inverse horizontal numerator satisfies its exact quadratic clearing identity. -/
private theorem inverse_horizontal (x y : Sparse Rational 2) :
    let initial := 1 + x
    let total := initial + y
    let denominator := initial * total
    let first := x * (initial * initial + y * y)
    let second := y * total
    first * (denominator + second) = x * (denominator * denominator + second * second) := by
  dsimp only
  ring1

/-- The inverse vertical numerator satisfies the same genuine retained polynomial clearing. -/
private theorem inverse_vertical (x y : Sparse Rational 2) :
    let initial := 1 + x
    let total := initial + y
    let denominator := initial * total
    let first := x * (initial * initial + y * y)
    let second := y * total
    second * (denominator * denominator + second * second + first * (denominator + second)) =
      y * denominator * (denominator * denominator + second * second) := by
  have horizontal := inverse_horizontal x y
  dsimp only at horizontal ⊢
  rewrite [horizontal]
  ring1

/-- The original degree-two homogeneous coordinate clearing keeps its common source factors unexpanded. -/
private theorem homogeneous_horizontal (x first second denominator : Sparse Rational 2)
    (actual : first * (denominator + second) = x * (denominator * denominator + second * second)) :
    (first * denominator) * (denominator * denominator) + (first * denominator) * (second * denominator) =
      x * ((denominator * denominator) * (denominator * denominator) +
        (second * denominator) * (second * denominator)) := by
  calc
    _ = (denominator * denominator) * (first * (denominator + second)) := by ring1
    _ = (denominator * denominator) * (x * (denominator * denominator + second * second)) :=
      congrArg (fun value => (denominator * denominator) * value) actual
    _ = _ := by ring1

/-- The same horizontal clearing uses the original squared-power notation without expanding any source polynomial. -/
private theorem homogeneous_horizontal_power (x first second denominator : Sparse Rational 2)
    (actual : first * (denominator + second) = x * (denominator * denominator + second * second)) :
    (first * denominator) * (denominator * denominator) + (first * denominator) * (second * denominator) =
      x * ((denominator * denominator) ^ 2 + (second * denominator) ^ 2) :=
  (homogeneous_horizontal x first second denominator actual).trans (by ring1)

/-- The original degree-three homogeneous coordinate clearing keeps the same common source factors. -/
private theorem homogeneous_vertical (y first second denominator : Sparse Rational 2)
    (actual : second * (denominator * denominator + second * second + first * (denominator + second)) =
      y * denominator * (denominator * denominator + second * second)) :
    (second * denominator) * (denominator * denominator) ^ 2 + (second * denominator) ^ 3 +
      (first * denominator) * (second * denominator) * (denominator * denominator) +
        (first * denominator) * (second * denominator) ^ 2 =
      y * ((denominator * denominator) ^ 3 + (second * denominator) ^ 2 * (denominator * denominator)) := by
  calc
    _ = (denominator * denominator * denominator) *
        (second * (denominator * denominator + second * second + first * (denominator + second))) := by ring1
    _ = (denominator * denominator * denominator) *
        (y * denominator * (denominator * denominator + second * second)) :=
      congrArg (fun value => (denominator * denominator * denominator) * value) actual
    _ = _ := by ring1

/-- A coordinate numerator identity retains the literal extra source-domain guard. -/
private theorem guarded_coordinate (guard numerator denominator coordinate : Sparse Rational 2)
    (actual : numerator = coordinate * denominator) :
    (guard * numerator) * 1 = coordinate * (guard * denominator) := by
  rewrite [actual]
  ring1

/-- The same symbolic homogeneous clearings retain quarter rotation 1 and both signed coordinate readings. -/
private theorem homogeneous_quarter_1 (x y first second denominator : Sparse Rational 2)
    (horizontal : first * (denominator + second) = x * (denominator * denominator + second * second))
    (vertical : second * (denominator * denominator + second * second + first * (denominator + second)) =
      y * denominator * (denominator * denominator + second * second)) :
    ((-second * denominator) * (denominator * denominator) ^ 2 + (-second * denominator) * (first * denominator) *
      (denominator * denominator) - (-second * denominator) ^ 2 * (first * denominator) + (-second * denominator) ^
      3) = (-y) * ((denominator * denominator) ^ 3 + (-second * denominator) ^ 2 * (denominator * denominator)) ∧
      ((first * denominator) * (denominator * denominator) - (-second * denominator) * (first * denominator)) = (x)
        * ((denominator * denominator) ^ 2 + (-second * denominator) ^ 2) := by
  have h := homogeneous_horizontal x first second denominator horizontal
  have v := homogeneous_vertical y first second denominator vertical
  refine ⟨?_, ?_⟩
  · calc
      _ = -((second * denominator) * (denominator * denominator) ^ 2 + (second * denominator) ^ 3 + (first *
        denominator) * (second * denominator) * (denominator * denominator) + (first * denominator) * (second *
        denominator) ^ 2) := by ring1
      _ = -(y * ((denominator * denominator) ^ 3 + (second * denominator) ^ 2 * (denominator * denominator))) :=
        congrArg (fun value : Sparse Rational 2 => -value) v
      _ = _ := by ring1
  · calc
      _ = ((first * denominator) * (denominator * denominator) + (first * denominator) * (second * denominator)) :=
        by ring1
      _ = (x * ((denominator * denominator) * (denominator * denominator) + (second * denominator) * (second *
        denominator))) := h
      _ = _ := by ring1

/-- The same symbolic homogeneous clearings retain quarter rotation 2 and both signed coordinate readings. -/
private theorem homogeneous_quarter_2 (x y first second denominator : Sparse Rational 2)
    (horizontal : first * (denominator + second) = x * (denominator * denominator + second * second))
    (vertical : second * (denominator * denominator + second * second + first * (denominator + second)) =
      y * denominator * (denominator * denominator + second * second)) :
    ((-first * denominator) * (denominator * denominator) - (-first * denominator) * (-second * denominator)) = (-x)
      * ((denominator * denominator) ^ 2 + (-second * denominator) ^ 2) ∧
      ((-second * denominator) * (denominator * denominator) ^ 2 + (-second * denominator) ^ 3 - (-first *
        denominator) * (-second * denominator) * (denominator * denominator) + (-first * denominator) * (-second *
        denominator) ^ 2) = (-y) * ((denominator * denominator) ^ 3 + (-second * denominator) ^ 2 * (denominator *
        denominator)) := by
  have h := homogeneous_horizontal x first second denominator horizontal
  have v := homogeneous_vertical y first second denominator vertical
  refine ⟨?_, ?_⟩
  · calc
      _ = -((first * denominator) * (denominator * denominator) + (first * denominator) * (second * denominator)) :=
        by ring1
      _ = -(x * ((denominator * denominator) * (denominator * denominator) + (second * denominator) * (second *
        denominator))) := congrArg (fun value : Sparse Rational 2 => -value) h
      _ = _ := by ring1
  · calc
      _ = -((second * denominator) * (denominator * denominator) ^ 2 + (second * denominator) ^ 3 + (first *
        denominator) * (second * denominator) * (denominator * denominator) + (first * denominator) * (second *
        denominator) ^ 2) := by ring1
      _ = -(y * ((denominator * denominator) ^ 3 + (second * denominator) ^ 2 * (denominator * denominator))) :=
        congrArg (fun value : Sparse Rational 2 => -value) v
      _ = _ := by ring1

/-- The same symbolic homogeneous clearings retain quarter rotation 3 and both signed coordinate readings. -/
private theorem homogeneous_quarter_3 (x y first second denominator : Sparse Rational 2)
    (horizontal : first * (denominator + second) = x * (denominator * denominator + second * second))
    (vertical : second * (denominator * denominator + second * second + first * (denominator + second)) =
      y * denominator * (denominator * denominator + second * second)) :
    ((second * denominator) * (denominator * denominator) ^ 2 - (second * denominator) * (-first * denominator) *
      (denominator * denominator) - (second * denominator) ^ 2 * (-first * denominator) + (second * denominator) ^
      3) = (y) * ((denominator * denominator) ^ 3 + (second * denominator) ^ 2 * (denominator * denominator)) ∧
      ((-first * denominator) * (denominator * denominator) + (second * denominator) * (-first * denominator)) =
        (-x) * ((denominator * denominator) ^ 2 + (second * denominator) ^ 2) := by
  have h := homogeneous_horizontal x first second denominator horizontal
  have v := homogeneous_vertical y first second denominator vertical
  refine ⟨?_, ?_⟩
  · calc
      _ = ((second * denominator) * (denominator * denominator) ^ 2 + (second * denominator) ^ 3 + (first *
        denominator) * (second * denominator) * (denominator * denominator) + (first * denominator) * (second *
        denominator) ^ 2) := by ring1
      _ = (y * ((denominator * denominator) ^ 3 + (second * denominator) ^ 2 * (denominator * denominator))) := v
      _ = _ := by ring1
  · calc
      _ = -((first * denominator) * (denominator * denominator) + (first * denominator) * (second * denominator)) :=
        by ring1
      _ = -(x * ((denominator * denominator) * (denominator * denominator) + (second * denominator) * (second *
        denominator))) := congrArg (fun value : Sparse Rational 2 => -value) h
      _ = _ := by ring1

/-- The original inverse polynomial coefficients retain both coordinate clearings in quarter 0. -/
private theorem inverse_homogeneous_0 (x y : Sparse Rational 2) :
    let u := x
    let v := y
    let initial := 1 + u
    let total := initial + v
    let denominator := initial * total
    let first := u * (initial * initial + v * v)
    let second := v * total
    ((first * denominator) * (denominator * denominator) + (first * denominator) * (second * denominator)) = x *
      ((denominator * denominator) ^ 2 + (second * denominator) ^ 2) ∧
      ((second * denominator) * (denominator * denominator) ^ 2 + (second * denominator) ^ 3 + (first * denominator)
        * (second * denominator) * (denominator * denominator) + (first * denominator) * (second * denominator) ^ 2)
        = y * ((denominator * denominator) ^ 3 + (second * denominator) ^ 2 * (denominator * denominator)) := by
  let u := x
  let v := y
  let initial := 1 + u
  let total := initial + v
  let denominator := initial * total
  let first := u * (initial * initial + v * v)
  let second := v * total
  exact ⟨homogeneous_horizontal_power u first second denominator (inverse_horizontal u v),
    homogeneous_vertical v first second denominator (inverse_vertical u v)⟩

/-- The original inverse polynomial coefficients retain both coordinate clearings in quarter 1. -/
private theorem inverse_homogeneous_1 (x y : Sparse Rational 2) :
    let u := y
    let v := -x
    let initial := 1 + u
    let total := initial + v
    let denominator := initial * total
    let first := u * (initial * initial + v * v)
    let second := v * total
    ((-second * denominator) * (denominator * denominator) ^ 2 + (-second * denominator) * (first * denominator) *
      (denominator * denominator) - (-second * denominator) ^ 2 * (first * denominator) + (-second * denominator) ^
      3) = x * ((denominator * denominator) ^ 3 + (-second * denominator) ^ 2 * (denominator * denominator)) ∧
      ((first * denominator) * (denominator * denominator) - (-second * denominator) * (first * denominator)) = y *
        ((denominator * denominator) ^ 2 + (-second * denominator) ^ 2) := by
  let u := y
  let v := -x
  let initial := 1 + u
  let total := initial + v
  let denominator := initial * total
  let first := u * (initial * initial + v * v)
  let second := v * total
  have actual := homogeneous_quarter_1 u v first second denominator
    (inverse_horizontal u v) (inverse_vertical u v)
  refine ⟨?_, ?_⟩
  · have coordinate := actual.1
    rewrite [neg_neg] at coordinate
    exact coordinate
  · have coordinate := actual.2
    exact coordinate

/-- The original inverse polynomial coefficients retain both coordinate clearings in quarter 2. -/
private theorem inverse_homogeneous_2 (x y : Sparse Rational 2) :
    let u := -x
    let v := -y
    let initial := 1 + u
    let total := initial + v
    let denominator := initial * total
    let first := u * (initial * initial + v * v)
    let second := v * total
    ((-first * denominator) * (denominator * denominator) - (-first * denominator) * (-second * denominator)) = x *
      ((denominator * denominator) ^ 2 + (-second * denominator) ^ 2) ∧
      ((-second * denominator) * (denominator * denominator) ^ 2 + (-second * denominator) ^ 3 - (-first *
        denominator) * (-second * denominator) * (denominator * denominator) + (-first * denominator) * (-second *
        denominator) ^ 2) = y * ((denominator * denominator) ^ 3 + (-second * denominator) ^ 2 * (denominator *
        denominator)) := by
  let u := -x
  let v := -y
  let initial := 1 + u
  let total := initial + v
  let denominator := initial * total
  let first := u * (initial * initial + v * v)
  let second := v * total
  have actual := homogeneous_quarter_2 u v first second denominator
    (inverse_horizontal u v) (inverse_vertical u v)
  refine ⟨?_, ?_⟩
  · have coordinate := actual.1
    rewrite [neg_neg] at coordinate
    exact coordinate
  · have coordinate := actual.2
    rewrite [neg_neg] at coordinate
    exact coordinate

/-- The original inverse polynomial coefficients retain both coordinate clearings in quarter 3. -/
private theorem inverse_homogeneous_3 (x y : Sparse Rational 2) :
    let u := -y
    let v := x
    let initial := 1 + u
    let total := initial + v
    let denominator := initial * total
    let first := u * (initial * initial + v * v)
    let second := v * total
    ((second * denominator) * (denominator * denominator) ^ 2 - (second * denominator) * (-first * denominator) *
      (denominator * denominator) - (second * denominator) ^ 2 * (-first * denominator) + (second * denominator) ^
      3) = x * ((denominator * denominator) ^ 3 + (second * denominator) ^ 2 * (denominator * denominator)) ∧
      ((-first * denominator) * (denominator * denominator) + (second * denominator) * (-first * denominator)) = y *
        ((denominator * denominator) ^ 2 + (second * denominator) ^ 2) := by
  let u := -y
  let v := x
  let initial := 1 + u
  let total := initial + v
  let denominator := initial * total
  let first := u * (initial * initial + v * v)
  let second := v * total
  have actual := homogeneous_quarter_3 u v first second denominator
    (inverse_horizontal u v) (inverse_vertical u v)
  refine ⟨?_, ?_⟩
  · have coordinate := actual.1
    exact coordinate
  · have coordinate := actual.2
    rewrite [neg_neg] at coordinate
    exact coordinate

/-- The original forward and inverse coordinate owners have the finite identity of each original coordinate.

The identity compares their actual ordered coefficient tables. It does not
remove either original denominator domain or replace either retained map.
-/
theorem toSector_fromSector_identity (index : Quadrant) (component : Fin 2) :
    ((Point.environment (toSector index) component).compose
      (Point.environment (fromSector index))).Identity (RationalFunction.coordinate component) := by
  let coordinates := Point.environment (fromSector index)
  let source := RationalFunction.Composition.Source.ofCoordinates coordinates
  let input := Point.environment (toSector index) component
  let bank := RationalFunction.Composition.Guarded.ofInput input source
  have quadrants : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  have components : ∀ value : Fin 2, value = 0 ∨ value = 1 := by decide
  have coefficient : bank.numerator = (Sparse.atom component) * bank.denominator := by
    rewrite [bank.numerator_eq, bank.denominator_eq,
      source.first_eq, source.second_eq, source.denominator_eq]
    have minusOne : Sparse.constant (-1 : Rational) = (-1 : Sparse Rational 2) := by
      have sum : Sparse.constant (-1 : Rational) + (1 : Sparse Rational 2) = 0 :=
        (Sparse.constant_add (-1 : Rational) 1).symm.trans
          ((congrArg (fun value : Rational => (Sparse.constant value : Sparse Rational 2))
            (by decide : (-1 : Rational) + 1 = 0)).trans Sparse.constant_zero)
      calc
        _ = (Sparse.constant (-1 : Rational) + 1) - 1 := by ring1
        _ = _ := by rewrite [sum]; ring1
    rcases quadrants index with rfl | rfl | rfl | rfl <;>
      rcases components component with rfl | rfl
    · have degree : bank.degree = 2 := bank.degree_eq.trans (by decide)
      rewrite [degree]
      have numerator (first second denominator : Sparse Rational 2) :
          input.numerator.homogeneousSubstitute first second denominator 2 =
            first * denominator + first * second := by
        change ((1 : Sparse Rational 2) * first ^ 1 * second ^ 0 * denominator ^ 1 + ((1 : Sparse Rational 2) *
          first ^ 1 * second ^ 1 * denominator ^ 0 + 0)) = _
        ring1
      have denominator (first second denominator : Sparse Rational 2) :
          input.denominator.homogeneousSubstitute first second denominator 2 = denominator ^ 2 + second ^ 2 := by
        change ((1 : Sparse Rational 2) * first ^ 0 * second ^ 0 * denominator ^ 2 + ((1 : Sparse Rational 2) *
          first ^ 0 * second ^ 2 * denominator ^ 0 + 0)) = _
        ring1
      rewrite [numerator, denominator]
      dsimp only [coordinates, fromSector]
      simp only [-eq_self, -iff_self, Point.environment_zero, Point.environment_one, Quadrant.axis,
        Quadrant.rotate_zero, show -(0 : Rational) = 0 by decide ]
      have multiply (left right : Sparse Rational 2) : Sparse.mul left right = left * right := rfl
      have add (left right : Sparse Rational 2) : Sparse.add left right = left + right := rfl
      have negative (value : Sparse Rational 2) : Sparse.neg value = -value := rfl
      simp only [Sparse.sub, multiply, add, negative, Sparse.constant_one, Sparse.constant_zero, zero_mul, one_mul,
        zero_add, add_zero]
      exact (inverse_homogeneous_0 (Sparse.atom 0) (Sparse.atom 1)).1
    · have degree : bank.degree = 3 := bank.degree_eq.trans (by decide)
      rewrite [degree]
      have numerator (first second denominator : Sparse Rational 2) :
          input.numerator.homogeneousSubstitute first second denominator 3 =
            second * denominator ^ 2 + second ^ 3 + first * second * denominator + first * second ^ 2 := by
        change ((1 : Sparse Rational 2) * first ^ 0 * second ^ 1 * denominator ^ 2 + ((1 : Sparse Rational 2) *
          first ^ 0 * second ^ 3 * denominator ^ 0 + ((1 : Sparse Rational 2) * first ^ 1 * second ^ 1 * denominator
          ^ 1 + ((1 : Sparse Rational 2) * first ^ 1 * second ^ 2 * denominator ^ 0 + 0)))) = _
        ring1
      have denominator (first second denominator : Sparse Rational 2) :
          input.denominator.homogeneousSubstitute first second denominator 3 = denominator ^ 3 + second ^ 2 *
            denominator := by
        change ((1 : Sparse Rational 2) * first ^ 0 * second ^ 0 * denominator ^ 3 + ((1 : Sparse Rational 2) *
          first ^ 0 * second ^ 2 * denominator ^ 1 + 0)) = _
        ring1
      rewrite [numerator, denominator]
      dsimp only [coordinates, fromSector]
      simp only [-eq_self, -iff_self, Point.environment_zero, Point.environment_one, Quadrant.axis,
        Quadrant.rotate_zero, show -(0 : Rational) = 0 by decide ]
      have multiply (left right : Sparse Rational 2) : Sparse.mul left right = left * right := rfl
      have add (left right : Sparse Rational 2) : Sparse.add left right = left + right := rfl
      have negative (value : Sparse Rational 2) : Sparse.neg value = -value := rfl
      simp only [Sparse.sub, multiply, add, negative, Sparse.constant_one, Sparse.constant_zero, zero_mul, one_mul,
        zero_add, add_zero]
      exact (inverse_homogeneous_0 (Sparse.atom 0) (Sparse.atom 1)).2
    · have degree : bank.degree = 3 := bank.degree_eq.trans (by decide)
      rewrite [degree]
      have numerator (first second denominator : Sparse Rational 2) :
          input.numerator.homogeneousSubstitute first second denominator 3 =
            first * denominator ^ 2 + first * second * denominator - first ^ 2 * second + first ^ 3 := by
        change ((1 : Sparse Rational 2) * first ^ 1 * second ^ 0 * denominator ^ 2 + ((1 : Sparse Rational 2) *
          first ^ 1 * second ^ 1 * denominator ^ 1 + (Sparse.constant (-1 : Rational) * first ^ 2 * second ^ 1 *
          denominator ^ 0 + ((1 : Sparse Rational 2) * first ^ 3 * second ^ 0 * denominator ^ 0 + 0)))) = _
        simp only [minusOne]
        ring1
      have denominator (first second denominator : Sparse Rational 2) :
          input.denominator.homogeneousSubstitute first second denominator 3 = denominator ^ 3 + first ^ 2 *
            denominator := by
        change ((1 : Sparse Rational 2) * first ^ 0 * second ^ 0 * denominator ^ 3 + ((1 : Sparse Rational 2) *
          first ^ 2 * second ^ 0 * denominator ^ 1 + 0)) = _
        ring1
      rewrite [numerator, denominator]
      dsimp only [coordinates, fromSector]
      simp only [-eq_self, -iff_self, Point.environment_zero, Point.environment_one, Quadrant.axis,
        Quadrant.rotate_one ]
      have multiply (left right : Sparse Rational 2) : Sparse.mul left right = left * right := rfl
      have add (left right : Sparse Rational 2) : Sparse.add left right = left + right := rfl
      have negative (value : Sparse Rational 2) : Sparse.neg value = -value := rfl
      simp only [Sparse.sub, multiply, add, negative, Sparse.constant_one, minusOne, one_mul]
      exact (inverse_homogeneous_1 (Sparse.atom 0) (Sparse.atom 1)).1
    · have degree : bank.degree = 2 := bank.degree_eq.trans (by decide)
      rewrite [degree]
      have numerator (first second denominator : Sparse Rational 2) :
          input.numerator.homogeneousSubstitute first second denominator 2 =
            second * denominator - first * second := by
        change ((1 : Sparse Rational 2) * first ^ 0 * second ^ 1 * denominator ^ 1 + (Sparse.constant (-1 :
          Rational) * first ^ 1 * second ^ 1 * denominator ^ 0 + 0)) = _
        simp only [minusOne]
        ring1
      have denominator (first second denominator : Sparse Rational 2) :
          input.denominator.homogeneousSubstitute first second denominator 2 = denominator ^ 2 + first ^ 2 := by
        change ((1 : Sparse Rational 2) * first ^ 0 * second ^ 0 * denominator ^ 2 + ((1 : Sparse Rational 2) *
          first ^ 2 * second ^ 0 * denominator ^ 0 + 0)) = _
        ring1
      rewrite [numerator, denominator]
      dsimp only [coordinates, fromSector]
      simp only [-eq_self, -iff_self, Point.environment_zero, Point.environment_one, Quadrant.axis,
        Quadrant.rotate_one ]
      have multiply (left right : Sparse Rational 2) : Sparse.mul left right = left * right := rfl
      have add (left right : Sparse Rational 2) : Sparse.add left right = left + right := rfl
      have negative (value : Sparse Rational 2) : Sparse.neg value = -value := rfl
      simp only [Sparse.sub, multiply, add, negative, Sparse.constant_one, minusOne, one_mul]
      exact (inverse_homogeneous_1 (Sparse.atom 0) (Sparse.atom 1)).2
    · have degree : bank.degree = 2 := bank.degree_eq.trans (by decide)
      rewrite [degree]
      have numerator (first second denominator : Sparse Rational 2) :
          input.numerator.homogeneousSubstitute first second denominator 2 =
            first * denominator - first * second := by
        change ((1 : Sparse Rational 2) * first ^ 1 * second ^ 0 * denominator ^ 1 + (Sparse.constant (-1 :
          Rational) * first ^ 1 * second ^ 1 * denominator ^ 0 + 0)) = _
        simp only [minusOne]
        ring1
      have denominator (first second denominator : Sparse Rational 2) :
          input.denominator.homogeneousSubstitute first second denominator 2 = denominator ^ 2 + second ^ 2 := by
        change ((1 : Sparse Rational 2) * first ^ 0 * second ^ 0 * denominator ^ 2 + ((1 : Sparse Rational 2) *
          first ^ 0 * second ^ 2 * denominator ^ 0 + 0)) = _
        ring1
      rewrite [numerator, denominator]
      dsimp only [coordinates, fromSector]
      simp only [-eq_self, -iff_self, Point.environment_zero, Point.environment_one, Quadrant.axis,
        Quadrant.rotate_two, show -(0 : Rational) = 0 by decide ]
      have multiply (left right : Sparse Rational 2) : Sparse.mul left right = left * right := rfl
      have add (left right : Sparse Rational 2) : Sparse.add left right = left + right := rfl
      have negative (value : Sparse Rational 2) : Sparse.neg value = -value := rfl
      simp only [Sparse.sub, multiply, add, negative, Sparse.constant_one, Sparse.constant_zero, minusOne, zero_mul,
        zero_add, add_zero]
      exact (inverse_homogeneous_2 (Sparse.atom 0) (Sparse.atom 1)).1
    · have degree : bank.degree = 3 := bank.degree_eq.trans (by decide)
      rewrite [degree]
      have numerator (first second denominator : Sparse Rational 2) :
          input.numerator.homogeneousSubstitute first second denominator 3 =
            second * denominator ^ 2 + second ^ 3 - first * second * denominator + first * second ^ 2 := by
        change ((1 : Sparse Rational 2) * first ^ 0 * second ^ 1 * denominator ^ 2 + ((1 : Sparse Rational 2) *
          first ^ 0 * second ^ 3 * denominator ^ 0 + (Sparse.constant (-1 : Rational) * first ^ 1 * second ^ 1 *
          denominator ^ 1 + ((1 : Sparse Rational 2) * first ^ 1 * second ^ 2 * denominator ^ 0 + 0)))) = _
        simp only [minusOne]
        ring1
      have denominator (first second denominator : Sparse Rational 2) :
          input.denominator.homogeneousSubstitute first second denominator 3 = denominator ^ 3 + second ^ 2 *
            denominator := by
        change ((1 : Sparse Rational 2) * first ^ 0 * second ^ 0 * denominator ^ 3 + ((1 : Sparse Rational 2) *
          first ^ 0 * second ^ 2 * denominator ^ 1 + 0)) = _
        ring1
      rewrite [numerator, denominator]
      dsimp only [coordinates, fromSector]
      simp only [-eq_self, -iff_self, Point.environment_zero, Point.environment_one, Quadrant.axis,
        Quadrant.rotate_two, show -(0 : Rational) = 0 by decide ]
      have multiply (left right : Sparse Rational 2) : Sparse.mul left right = left * right := rfl
      have add (left right : Sparse Rational 2) : Sparse.add left right = left + right := rfl
      have negative (value : Sparse Rational 2) : Sparse.neg value = -value := rfl
      simp only [Sparse.sub, multiply, add, negative, Sparse.constant_one, Sparse.constant_zero, minusOne, zero_mul,
        zero_add, add_zero]
      exact (inverse_homogeneous_2 (Sparse.atom 0) (Sparse.atom 1)).2
    · have degree : bank.degree = 3 := bank.degree_eq.trans (by decide)
      rewrite [degree]
      have numerator (first second denominator : Sparse Rational 2) :
          input.numerator.homogeneousSubstitute first second denominator 3 =
            first * denominator ^ 2 - first * second * denominator - first ^ 2 * second + first ^ 3 := by
        change ((1 : Sparse Rational 2) * first ^ 1 * second ^ 0 * denominator ^ 2 + (Sparse.constant (-1 :
          Rational) * first ^ 1 * second ^ 1 * denominator ^ 1 + (Sparse.constant (-1 : Rational) * first ^ 2 *
          second ^ 1 * denominator ^ 0 + ((1 : Sparse Rational 2) * first ^ 3 * second ^ 0 * denominator ^ 0 + 0))))
          = _
        simp only [minusOne]
        ring1
      have denominator (first second denominator : Sparse Rational 2) :
          input.denominator.homogeneousSubstitute first second denominator 3 = denominator ^ 3 + first ^ 2 *
            denominator := by
        change ((1 : Sparse Rational 2) * first ^ 0 * second ^ 0 * denominator ^ 3 + ((1 : Sparse Rational 2) *
          first ^ 2 * second ^ 0 * denominator ^ 1 + 0)) = _
        ring1
      rewrite [numerator, denominator]
      dsimp only [coordinates, fromSector]
      simp only [-eq_self, -iff_self, Point.environment_zero, Point.environment_one, Quadrant.axis,
        Quadrant.rotate_three, show -(-1 : Rational) = 1 by decide ]
      have multiply (left right : Sparse Rational 2) : Sparse.mul left right = left * right := rfl
      have add (left right : Sparse Rational 2) : Sparse.add left right = left + right := rfl
      have negative (value : Sparse Rational 2) : Sparse.neg value = -value := rfl
      simp only [Sparse.sub, multiply, add, negative, Sparse.constant_one, Sparse.constant_zero, minusOne, zero_mul,
        one_mul, zero_add, add_zero]
      exact (inverse_homogeneous_3 (Sparse.atom 0) (Sparse.atom 1)).1
    · have degree : bank.degree = 2 := bank.degree_eq.trans (by decide)
      rewrite [degree]
      have numerator (first second denominator : Sparse Rational 2) :
          input.numerator.homogeneousSubstitute first second denominator 2 =
            second * denominator + first * second := by
        change ((1 : Sparse Rational 2) * first ^ 0 * second ^ 1 * denominator ^ 1 + ((1 : Sparse Rational 2) *
          first ^ 1 * second ^ 1 * denominator ^ 0 + 0)) = _
        ring1
      have denominator (first second denominator : Sparse Rational 2) :
          input.denominator.homogeneousSubstitute first second denominator 2 = denominator ^ 2 + first ^ 2 := by
        change ((1 : Sparse Rational 2) * first ^ 0 * second ^ 0 * denominator ^ 2 + ((1 : Sparse Rational 2) *
          first ^ 2 * second ^ 0 * denominator ^ 0 + 0)) = _
        ring1
      rewrite [numerator, denominator]
      dsimp only [coordinates, fromSector]
      simp only [-eq_self, -iff_self, Point.environment_zero, Point.environment_one, Quadrant.axis,
        Quadrant.rotate_three, show -(-1 : Rational) = 1 by decide ]
      have multiply (left right : Sparse Rational 2) : Sparse.mul left right = left * right := rfl
      have add (left right : Sparse Rational 2) : Sparse.add left right = left + right := rfl
      have negative (value : Sparse Rational 2) : Sparse.neg value = -value := rfl
      simp only [Sparse.sub, multiply, add, negative, Sparse.constant_one, Sparse.constant_zero, minusOne, zero_mul,
        one_mul, zero_add, add_zero]
      exact (inverse_homogeneous_3 (Sparse.atom 0) (Sparse.atom 1)).2
  have cleared : bank.result.Identity (RationalFunction.coordinate component) := by
    rewrite [bank.result_eq]
    apply congrArg Sparse.terms
    dsimp only [RationalFunction.coordinate, RationalFunction.ofPolynomial]
    exact guarded_coordinate source.denominator bank.numerator bank.denominator (Sparse.atom component) coefficient
  let origin : Point Rational := ⟨0, 0⟩
  have inverseDefined := fromSector_defined index origin (Sector.contains_origin index)
  have forwardDefined := toSector_defined index ((fromSector index).eval origin)
  have inputDefined := RationalFunction.defined_congr _ _ _ ((fromSector index).coordinate_eval origin)
    ((toSector index).coordinate_defined ((fromSector index).eval origin) forwardDefined component)
  have guardedDefined := (bank.defined_iff (Point.environment origin)).mpr
    ⟨⟨inverseDefined.1, inverseDefined.2⟩, inputDefined⟩
  exact RationalFunction.Identity.trans_of_defined (Eq.symm bank.identity)
    cleared (Point.environment origin) guardedDefined

/-- The actual supplied forward and inverse Jacobian caches compose to the identity on the original sector domain.

The finite coordinate identities supply genuine quotient partials on both
original denominator domains. Neither Jacobian cache is reconstructed,
and no derivative is inferred merely from a pointwise evaluator equality.
-/
theorem toSector_fromSector_jacobian (index : Quadrant)
    (forward : RationalMap.Expressions (toSector index))
    (inverse : RationalMap.Expressions (fromSector index))
    (point : Point Rational) (inside : Sector.Contains index point) :
    Matrix2.mul
      (Matrix2.RationalFunctions.eval (Point.environment ((fromSector index).eval point)) forward.jacobian)
      (Matrix2.RationalFunctions.eval (Point.environment point) inverse.jacobian) = Matrix2.identity := by
  have inverseDefined := fromSector_defined index point inside
  have forwardDefined := toSector_defined index ((fromSector index).eval point)
  have component (direction coordinate : Fin 2) :
      ((forward.first.get 0).get coordinate).eval
          (Point.environment ((fromSector index).eval point)) *
        ((inverse.first.get direction).get 0).eval (Point.environment point) +
      ((forward.first.get 1).get coordinate).eval
          (Point.environment ((fromSector index).eval point)) *
        ((inverse.first.get direction).get 1).eval (Point.environment point) =
      if coordinate = direction then 1 else 0 := by
    have outerDefined := RationalFunction.defined_congr _ _ _
      ((fromSector index).coordinate_eval point)
      ((toSector index).coordinate_defined ((fromSector index).eval point) forwardDefined coordinate)
    have composedDefined := RationalFunction.defined_compose _ _ _
      ((fromSector index).coordinate_defined point inverseDefined) outerDefined
    have coordinateDefined : (RationalFunction.coordinate coordinate).Defined (Point.environment point) := by
      change (Sparse.constant (arity := 2) (1 : Rational)).eval (Point.environment point) ≠ 0
      rewrite [Sparse.eval_constant]
      decide
    have differentiated := (toSector_fromSector_identity index coordinate).derivative_eval direction
      (Point.environment point) composedDefined coordinateDefined
    rewrite [RationalFunction.derivative_eval_compose _ _ _
      ((fromSector index).coordinate_defined point inverseDefined) outerDefined direction,
      RationalFunction.derivative_eval_coordinate] at differentiated
    rewrite [forward.first_eq 0 coordinate, forward.first_eq 1 coordinate,
      inverse.first_eq direction 0, inverse.first_eq direction 1]
    have first := RationalFunction.eval_congr ((Point.environment (toSector index) coordinate).derivative 0)
      _ _ (fun axis => ((fromSector index).coordinate_eval point axis).symm)
    have second := RationalFunction.eval_congr ((Point.environment (toSector index) coordinate).derivative 1)
      _ _ (fun axis => ((fromSector index).coordinate_eval point axis).symm)
    exact (congrArg₂ (fun left right : Rational =>
      left * ((Point.environment (fromSector index) 0).derivative direction).eval (Point.environment point) +
        right * ((Point.environment (fromSector index) 1).derivative direction).eval (Point.environment point))
      first second).symm.trans differentiated
  rewrite [forward.jacobian_eq, inverse.jacobian_eq]
  apply Matrix2.ext
  · exact component 0 0
  · exact component 1 0
  · exact component 0 1
  · exact component 1 1

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

end

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The two original scalar Jacobian entries give the genuine circle velocity on the affine slant side. -/
private theorem boundary_velocity_scalar (time : Rational) :
    let denominator := 1 + time * time
    let factor := (1 + time) / denominator
    let derivative := (1 - 2 * time - time * time) / (denominator * denominator)
    (-factor + (1 - time) * derivative = -(4 * time) / (denominator * denominator) ∧
      -time * factor + 1 + (1 - time) * factor + time * (1 - time) * derivative =
        2 * (1 - time * time) / (denominator * denominator)) := by
  intro denominator factor derivative
  have square : 0 ≤ time * time := (Arithmetic.sq_nonneg_direct time).trans_eq (by ring1)
  have positive : 0 < denominator := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) square
  have nonzero := Fraction.Field.mul_ne_zero_direct positive.ne' positive.ne'
  have first := Fraction.Field.div_mul_cancel_of_ne (1 + time) denominator positive.ne'
  have last := Fraction.Field.div_mul_cancel_of_ne (1 - 2 * time - time * time)
    (denominator * denominator) nonzero
  constructor
  · apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = -(factor * denominator) * denominator + (1 - time) *
          (derivative * (denominator * denominator)) := by ring1
      _ = -(4 * time) := by rewrite [first, last]; dsimp only [denominator]; ring1
      _ = _ := (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).symm
  · apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = (-time * (factor * denominator) + (1 - time) * (factor * denominator)) * denominator +
          denominator * denominator + time * (1 - time) *
            (derivative * (denominator * denominator)) := by ring1
      _ = 2 * (1 - time * time) := by rewrite [first, last]; dsimp only [denominator]; ring1
      _ = _ := (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).symm

/-- The retained directional Jacobian acts in the original rotated source coordinates. -/
private theorem boundary_directional (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index)) (u v : Rational) (vector : Point Rational) :
    transform (Matrix2.RationalFunctions.eval (Point.environment (parameterize index u v))
      expressions.jacobian) (Quadrant.rotate index vector) =
      let denominator := 1 + v * v
      let factor := (1 + v) / denominator
      let derivative := (1 - 2 * v - v * v) / (denominator * denominator)
      Quadrant.rotate index ⟨factor * vector.x + u * derivative * vector.y,
        v * factor * vector.x + (1 + u * factor + v * u * derivative) * vector.y⟩ := by
  rewrite [parameterize_readback, toSector_jacobian, Quadrant.unrotate_rotate]
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    (by decide : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  rcases choices with rfl | rfl | rfl | rfl
  all_goals first
    | rewrite [ite_eq_left (show (0 : Quadrant).val = 0 ∨ (0 : Quadrant).val = 2 from Or.inl rfl)]
    | rewrite [ite_eq_right (by decide : ¬ ((1 : Quadrant).val = 0 ∨ (1 : Quadrant).val = 2))]
    | rewrite [ite_eq_left (show (2 : Quadrant).val = 0 ∨ (2 : Quadrant).val = 2 from Or.inr rfl)]
    | rewrite [ite_eq_right (by decide : ¬ ((3 : Quadrant).val = 0 ∨ (3 : Quadrant).val = 2))]
  all_goals apply Point.ext <;>
    dsimp only [transform, Quadrant.rotate_zero, Quadrant.rotate_one, Quadrant.rotate_two,
      Quadrant.rotate_three] <;> ring1

/-- The same Jacobian sends all three original affine boundary velocities to their actual curved velocities.

Each reading uses the retained expression bank at the original affine
parameter value. The slant side keeps the circle's varying speed at every
rational time, including both endpoints; the two radial speeds are unchanged.
-/
theorem toSector_boundary_velocities (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index)) (time : Rational) :
    let reading := fun u v => Matrix2.RationalFunctions.eval
      (Point.environment (parameterize index u v)) expressions.jacobian
    transform (reading time 0) (Quadrant.rotate index ⟨1, 0⟩) =
        Quadrant.rotate index ⟨1, 0⟩ ∧
      transform (reading (1 - time) time) (Quadrant.rotate index ⟨-1, 1⟩) =
        Quadrant.rotate index ⟨-(4 * time) / ((1 + time * time) * (1 + time * time)),
          2 * (1 - time * time) / ((1 + time * time) * (1 + time * time))⟩ ∧
      transform (reading 0 (1 - time)) (Quadrant.rotate index ⟨0, -1⟩) =
        Quadrant.rotate index ⟨0, -1⟩ := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply (boundary_directional index expressions time 0 ⟨1, 0⟩).trans
    apply congrArg (Quadrant.rotate index)
    apply Point.ext
    · rewrite [show ((1 + 0) / (1 + 0 * 0) : Rational) = 1 by decide]
      ring1
    · ring1
  · apply (boundary_directional index expressions (1 - time) time ⟨-1, 1⟩).trans
    apply congrArg (Quadrant.rotate index)
    have scalar := boundary_velocity_scalar time
    apply Point.ext
    · exact (by ring1 : _ = _).trans scalar.1
    · exact (by ring1 : _ = _).trans scalar.2
  · apply (boundary_directional index expressions 0 (1 - time) ⟨0, -1⟩).trans
    apply congrArg (Quadrant.rotate index)
    apply Point.ext <;> ring1

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

end

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The original linear coordinate has zero ordered second sparse partial reading. -/
private theorem boundary_atom_second (environment : Fin 2 → Rational) (coordinate outer inner : Fin 2) :
    ((Sparse.derivative inner (Sparse.atom coordinate)).derivative outer).eval environment = 0 :=
  (RationalFunction.derivative_eval_second_ofPolynomial outer inner environment _).symm.trans
    (RationalFunction.derivative_eval_second_coordinate environment coordinate outer inner)

/-- The retained ordered Hessian reads the actual quadratic variation along each native direction. -/
private theorem boundary_second_bilinear (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index)) (u v : Rational)
    (firstVector lastVector : Point Rational) :
    let point := parameterize index u v
    let vector := Quadrant.rotate index firstVector
    let last := Quadrant.rotate index lastVector
    let variation := Matrix2.add
      (Matrix2.scalarScale vector.x
        (Matrix2.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get 0)))
      (Matrix2.scalarScale vector.y
        (Matrix2.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get 1)))
    let denominator := 1 + v * v
    let first := 1 - 2 * v - v * v
    let second := 2 * v * v * v + 6 * v * v - 6 * v - 2
    Point.Vector.transform variation last = Quadrant.rotate index
      ⟨((first * denominator * (firstVector.x * lastVector.y + firstVector.y * lastVector.x) +
          u * second * firstVector.y * lastVector.y) * denominator) /
          ((denominator * denominator) * (denominator * denominator)),
        ((((1 + v) * denominator * denominator + v * first * denominator) *
          (firstVector.x * lastVector.y + firstVector.y * lastVector.x) +
          u * (2 * first * denominator + v * second) * firstVector.y * lastVector.y) * denominator) /
          ((denominator * denominator) * (denominator * denominator))⟩ := by
  dsimp only
  rewrite [parameterize_readback, expressions.jacobianDerivatives_eq 0, expressions.jacobianDerivatives_eq 1]
  dsimp only [Matrix2.RationalFunctions.eval, Matrix2.map, Matrix2.add, Matrix2.scalarScale, Point.Vector.transform]
  repeat rewrite [expressions.second_original]
  simp only [Point.environment_zero, Point.environment_one]
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    (by decide : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  have addZero (value : Rational) : value + 0 = value := by ring1
  have negNeg (value : Rational) : -(-value) = value := by ring1
  have negativeOne (value : Rational) : (-1) * value = -value := by ring1
  rcases choices with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [toSector, Quadrant.axis]
    simp only [Quadrant.rotate_zero, Quadrant.rotate_one, Quadrant.rotate_two, Quadrant.rotate_three]
    repeat rewrite [RationalFunction.eval_derivative]
    dsimp only [RationalFunction.derivative]
    simp only [-eq_self, -iff_self, Sparse.eval_partial_second_sub, Sparse.eval_partial_second_add,
      Sparse.eval_partial_second_mul, Sparse.eval_partial_second_constant, boundary_atom_second,
      Sparse.eval_partial_sub, Sparse.eval_partial_add, Sparse.eval_partial_mul, Sparse.eval_partial_constant,
      coordinate_partial, Sparse.eval_add, Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom,
      Point.environment_zero, Point.environment_one]
    repeat first
      | rewrite [ite_eq_left (show (0 : Fin 2) = 0 from rfl)]
      | rewrite [ite_eq_left (show (1 : Fin 2) = 1 from rfl)]
      | rewrite [ite_eq_right (by decide : ¬ (1 : Fin 2) = 0)]
      | rewrite [ite_eq_right (by decide : ¬ (0 : Fin 2) = 1)]
    simp only [-eq_self, -iff_self, Fraction.Field.zero_mul_direct, Fraction.Field.mul_zero_direct,
      Fraction.Field.one_mul, Fraction.Field.mul_one_direct, Fraction.Field.zero_add, addZero, negativeOne, negNeg,
      show -(0 : Rational) = 0 by decide]
    apply Point.ext
    all_goals
      repeat rewrite [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- Both ordered variations of the same phi map read its actual bilinear Hessian.

The original first and second expression banks remain the owners. Native
coordinates and both independently supplied vectors are rotated through
the same quadrant. The displayed factors are the true A, A′ and A″
quotients, with no pointwise-equality differentiation.
-/
theorem toSector_second (index : Quadrant) (expressions : RationalMap.Expressions (toSector index))
    (u v : Rational) (firstVector lastVector : Point Rational) :
    let point := parameterize index u v
    let first := Quadrant.rotate index firstVector
    let last := Quadrant.rotate index lastVector
    let variation := Matrix2.add
      (Matrix2.scalarScale first.x
        (Matrix2.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get 0)))
      (Matrix2.scalarScale first.y
        (Matrix2.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get 1)))
    let denominator := 1 + v * v
    let a := (1 + v) / denominator
    let b := (1 - 2 * v - v * v) / (denominator * denominator)
    let c := (2 * v * v * v + 6 * v * v - 6 * v - 2) / (denominator * denominator * denominator)
    let cross := firstVector.x * lastVector.y + firstVector.y * lastVector.x
    Point.Vector.transform variation last = Quadrant.rotate index
      ⟨b * cross + u * c * firstVector.y * lastVector.y,
        (a + v * b) * cross + u * (2 * b + v * c) * firstVector.y * lastVector.y⟩ := by
  dsimp only
  apply (boundary_second_bilinear index expressions u v firstVector lastVector).trans
  apply congrArg (Quadrant.rotate index)
  let denominator := 1 + v * v
  have nonzero := (square_denominator_positive v).ne'
  have square := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  have cube := Fraction.Field.mul_ne_zero_direct square nonzero
  have fourth := Fraction.Field.mul_ne_zero_direct square square
  have a := Fraction.Field.div_mul_cancel_of_ne (1 + v) denominator nonzero
  have b := Fraction.Field.div_mul_cancel_of_ne (1 - 2 * v - v * v) (denominator * denominator) square
  have c := Fraction.Field.div_mul_cancel_of_ne (2 * v * v * v + 6 * v * v - 6 * v - 2)
    (denominator * denominator * denominator) cube
  apply Point.ext
  · apply Fraction.Field.mul_right_cancel_of_ne fourth
    rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ fourth]
    calc
      _ = ((((1 - 2 * v - v * v) / (denominator * denominator)) * (denominator * denominator)) *
          denominator * (firstVector.x * lastVector.y + firstVector.y * lastVector.x) +
          u * (((2 * v * v * v + 6 * v * v - 6 * v - 2) /
            (denominator * denominator * denominator)) * (denominator * denominator * denominator)) *
            firstVector.y * lastVector.y) * denominator := by
        rewrite [b, c]
        rfl
      _ = _ := by dsimp only [denominator]; ring1
  · apply Fraction.Field.mul_right_cancel_of_ne fourth
    rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ fourth]
    calc
      _ = ((((1 + v) / denominator) * denominator) * denominator * denominator +
          v * (((1 - 2 * v - v * v) / (denominator * denominator)) * (denominator * denominator)) *
            denominator) * (firstVector.x * lastVector.y + firstVector.y * lastVector.x) * denominator +
          u * (2 * (((1 - 2 * v - v * v) / (denominator * denominator)) * (denominator * denominator)) *
            denominator + v * (((2 * v * v * v + 6 * v * v - 6 * v - 2) /
              (denominator * denominator * denominator)) * (denominator * denominator * denominator))) *
            firstVector.y * lastVector.y * denominator := by
        rewrite [a, b, c]
        dsimp only [denominator]
        ring1
      _ = _ := by dsimp only [denominator]; ring1

/-- The positive quadratic denominator cancels the common fourth-power second-jet clearing. -/
private theorem boundary_second_cubic (time numerator : Rational) :
    (numerator * (1 + time * time)) /
        (((1 + time * time) * (1 + time * time)) * ((1 + time * time) * (1 + time * time))) =
      numerator / (1 + time ^ 2) ^ 3 := by
  let denominator := 1 + time * time
  have nonzero := (square_denominator_positive time).ne'
  have square := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  have cube := Fraction.Field.mul_ne_zero_direct square nonzero
  have fourth := Fraction.Field.mul_ne_zero_direct square square
  have original : (1 + time ^ 2) ^ 3 = denominator * denominator * denominator := by
    dsimp only [denominator]
    ring1
  rewrite [original]
  apply Fraction.Field.mul_right_cancel_of_ne fourth
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ fourth]
  calc
    _ = ((numerator / (denominator * denominator * denominator)) *
        (denominator * denominator * denominator)) * denominator := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ cube]
      rfl
    _ = _ := by ring1

/-- The true native slant Hessian contraction gives the same canonical circular acceleration. -/
private theorem boundary_second_slant (time : Rational) :
    let denominator := 1 + time * time
    let first := 1 - 2 * time - time * time
    let second := 2 * time * time * time + 6 * time * time - 6 * time - 2
    (⟨((first * denominator * ((-1) * 1 + 1 * (-1)) + (1 - time) * second * 1 * 1) * denominator) /
        ((denominator * denominator) * (denominator * denominator)),
      ((((1 + time) * denominator * denominator + time * first * denominator) * ((-1) * 1 + 1 * (-1)) +
        (1 - time) * (2 * first * denominator + time * second) * 1 * 1) * denominator) /
        ((denominator * denominator) * (denominator * denominator))⟩ : Point Rational) =
      ⟨(-4 + 12 * time ^ 2) / (1 + time ^ 2) ^ 3,
        (-12 * time + 4 * time ^ 3) / (1 + time ^ 2) ^ 3⟩ := by
  dsimp only
  apply Point.ext
  · calc
      _ = (((-4 + 12 * time ^ 2)) * (1 + time * time)) /
          (((1 + time * time) * (1 + time * time)) * ((1 + time * time) * (1 + time * time))) :=
        congrArg (fun numerator : Rational => (numerator * (1 + time * time)) /
          (((1 + time * time) * (1 + time * time)) * ((1 + time * time) * (1 + time * time)))) (by ring1)
      _ = _ := boundary_second_cubic time _
  · calc
      _ = (((-12 * time + 4 * time ^ 3)) * (1 + time * time)) /
          (((1 + time * time) * (1 + time * time)) * ((1 + time * time) * (1 + time * time))) :=
        congrArg (fun numerator : Rational => (numerator * (1 + time * time)) /
          (((1 + time * time) * (1 + time * time)) * ((1 + time * time) * (1 + time * time)))) (by ring1)
      _ = _ := boundary_second_cubic time _

/-- Rotation preserves the actual zero acceleration vector. -/
private theorem boundary_second_zero (index : Quadrant) :
    Quadrant.rotate index (⟨0, 0⟩ : Point Rational) = ⟨0, 0⟩ := by
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    (by decide : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  rcases choices with rfl | rfl | rfl | rfl
  all_goals rfl

/-- The same retained phi second tables give all-time accelerations on the original three affine sides.

The two radials have zero acceleration. The slant has the true canonical
circle acceleration at the same original parameter. These Hessian
contractions use the actual ordered second bank; no pointwise equality is
differentiated and no curve or derivative cache is constructed.
-/
theorem toSector_boundary_accelerations (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index)) (time : Rational) :
    let acceleration (point velocity : Point Rational) :=
      let variation := Matrix2.add
        (Matrix2.scalarScale velocity.x
          (Matrix2.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get 0)))
        (Matrix2.scalarScale velocity.y
          (Matrix2.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get 1)))
      Point.Vector.transform variation velocity
    acceleration (parameterize index time 0) (Quadrant.rotate index ⟨1, 0⟩) = ⟨0, 0⟩ ∧
      acceleration (parameterize index (1 - time) time) (Quadrant.rotate index ⟨-1, 1⟩) =
        Quadrant.rotate index
          ⟨(-4 + 12 * time ^ 2) / (1 + time ^ 2) ^ 3,
            (-12 * time + 4 * time ^ 3) / (1 + time ^ 2) ^ 3⟩ ∧
      acceleration (parameterize index 0 (1 - time)) (Quadrant.rotate index ⟨0, -1⟩) = ⟨0, 0⟩ := by
  intro acceleration
  have first := boundary_second_bilinear index expressions time 0 (⟨1, 0⟩ : Point Rational) ⟨1, 0⟩
  have middle := boundary_second_bilinear index expressions (1 - time) time (⟨-1, 1⟩ : Point Rational) ⟨-1, 1⟩
  have last := boundary_second_bilinear index expressions 0 (1 - time) (⟨0, -1⟩ : Point Rational) ⟨0, -1⟩
  refine ⟨first.trans ?_, middle.trans (congrArg (Quadrant.rotate index) (boundary_second_slant time)), last.trans ?_⟩
  · apply (congrArg (Quadrant.rotate index) ?_).trans (boundary_second_zero index)
    apply Point.ext <;> dsimp only <;> rewrite [Fraction.Field.div_eq_mul_inv_direct] <;> ring1
  · apply (congrArg (Quadrant.rotate index) ?_).trans (boundary_second_zero index)
    apply Point.ext <;> dsimp only <;> rewrite [Fraction.Field.div_eq_mul_inv_direct] <;> ring1

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

end

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The original inverse-region factory derives its true domain, source triangle, image and full Jacobian join. -/
theorem preimage_geometry (index : Quadrant)
    (forward : RationalMap.Expressions (Triangle.toSector index))
    (inverse : RationalMap.Expressions (Triangle.fromSector index))
    {targetRegion sourceRegion : RationalMap}
    (targetExpressions : RationalMap.Expressions targetRegion)
    (sourceExpressions : RationalMap.Expressions sourceRegion)
    (sourceOriginal : sourceRegion = (Triangle.fromSector index).compose targetRegion)
    (parameter : Point Rational) (targetDefined : targetRegion.Defined parameter)
    (targetInside : Sector.Contains index (targetRegion.eval parameter))
    {chartAdmitted : forward.Admitted (sourceRegion.eval parameter)}
    (chartData : RationalMap.Differential forward (sourceRegion.eval parameter) chartAdmitted) :
    sourceRegion.Defined parameter ∧
      Triangle.Contains index (sourceRegion.eval parameter) ∧
      targetRegion.eval parameter = chartData.image ∧
      Matrix2.RationalFunctions.eval (Point.environment parameter) targetExpressions.jacobian =
        Matrix2.mul chartData.jacobian
          (Matrix2.RationalFunctions.eval (Point.environment parameter) sourceExpressions.jacobian) := by
  have inverseDefined := Triangle.fromSector_defined index (targetRegion.eval parameter) targetInside
  have sourceValue : sourceRegion.eval parameter =
      (Triangle.fromSector index).eval (targetRegion.eval parameter) := by
    cases sourceOriginal
    exact RationalMap.compose_eval _ _ _ targetDefined inverseDefined
  have sourceDefined : sourceRegion.Defined parameter := by
    cases sourceOriginal
    exact RationalMap.compose_defined _ _ _ targetDefined inverseDefined
  have sourceInside := Eq.mpr (congrArg (Triangle.Contains index) sourceValue)
    (Triangle.fromSector_contains index (targetRegion.eval parameter) targetInside)
  have image : (Triangle.toSector index).eval (sourceRegion.eval parameter) = targetRegion.eval parameter :=
    (congrArg (fun point => (Triangle.toSector index).eval point) sourceValue).trans
      (Triangle.toSector_fromSector index (targetRegion.eval parameter) targetInside)
  have regionJacobian :
      Matrix2.RationalFunctions.eval (Point.environment parameter) sourceExpressions.jacobian =
        Matrix2.mul
          (Matrix2.RationalFunctions.eval (Point.environment (targetRegion.eval parameter)) inverse.jacobian)
          (Matrix2.RationalFunctions.eval (Point.environment parameter) targetExpressions.jacobian) := by
    cases sourceOriginal
    exact RationalMap.Expressions.jacobian_compose inverse targetExpressions sourceExpressions
      parameter targetDefined inverseDefined
  have chartJacobian : chartData.jacobian = Matrix2.RationalFunctions.eval
      (Point.environment ((Triangle.fromSector index).eval (targetRegion.eval parameter))) forward.jacobian :=
    chartData.jacobian_eq.trans
      (congrArg (fun point => Matrix2.RationalFunctions.eval (Point.environment point) forward.jacobian) sourceValue)
  have inverseProduct : Matrix2.mul chartData.jacobian
      (Matrix2.RationalFunctions.eval (Point.environment (targetRegion.eval parameter)) inverse.jacobian) =
      Matrix2.identity :=
    (congrArg (fun matrix => Matrix2.mul matrix
      (Matrix2.RationalFunctions.eval (Point.environment (targetRegion.eval parameter)) inverse.jacobian))
        chartJacobian).trans
      (Triangle.toSector_fromSector_jacobian index forward inverse (targetRegion.eval parameter) targetInside)
  refine ⟨sourceDefined, sourceInside, image.symm.trans chartData.image_eq.symm, ?_⟩
  exact (Matrix2.identity_mul _).symm.trans
    ((congrArg (fun matrix => Matrix2.mul matrix
      (Matrix2.RationalFunctions.eval (Point.environment parameter) targetExpressions.jacobian))
      inverseProduct.symm).trans
        ((Matrix2.mul_assoc _ _ _).trans (congrArg (Matrix2.mul chartData.jacobian) regionJacobian.symm)))

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Both original inverse-chart second-jet chains cancel on the genuine sector domain.

The ordered first and second tables remain the supplied forward and inverse
expression banks. The exact coordinate identity is differentiated through
finite quotient rules on both actual denominator domains.
-/
private theorem toSector_fromSector_second (index : Quadrant)
    (forward : RationalMap.Expressions (Triangle.toSector index))
    (inverse : RationalMap.Expressions (Triangle.fromSector index))
    (point : Point Rational) (inside : Sector.Contains index point)
    (direction previous component : Fin 2) :
      (((forward.second.get 0).get 0).get component).eval (Point.environment ((Triangle.fromSector index).eval point)) *
        ((inverse.first.get direction).get 0).eval (Point.environment point) *
        ((inverse.first.get previous).get 0).eval (Point.environment point) +
      (((forward.second.get 1).get 0).get component).eval (Point.environment ((Triangle.fromSector index).eval point)) *
        ((inverse.first.get direction).get 1).eval (Point.environment point) *
        ((inverse.first.get previous).get 0).eval (Point.environment point) +
      ((((forward.second.get 0).get 1).get component).eval (Point.environment ((Triangle.fromSector
        index).eval point)) *
        ((inverse.first.get direction).get 0).eval (Point.environment point) *
        ((inverse.first.get previous).get 1).eval (Point.environment point) +
        (((forward.second.get 1).get 1).get component).eval (Point.environment ((Triangle.fromSector
        index).eval point)) *
          ((inverse.first.get direction).get 1).eval (Point.environment point) *
          ((inverse.first.get previous).get 1).eval (Point.environment point)) +
      (((forward.first.get 0).get component).eval (Point.environment ((Triangle.fromSector index).eval point)) *
        (((inverse.second.get direction).get previous).get 0).eval (Point.environment point) +
        ((forward.first.get 1).get component).eval (Point.environment ((Triangle.fromSector index).eval point)) *
          (((inverse.second.get direction).get previous).get 1).eval (Point.environment point)) = 0 := by
  have inverseDefined := Triangle.fromSector_defined index point inside
  have forwardDefined := Triangle.toSector_defined index ((Triangle.fromSector index).eval point)
  have outerDefined := RationalFunction.defined_congr _ _ _
    ((Triangle.fromSector index).coordinate_eval point)
    ((Triangle.toSector index).coordinate_defined _ forwardDefined component)
  have composedDefined := RationalFunction.defined_compose _ _ _
    ((Triangle.fromSector index).coordinate_defined point inverseDefined) outerDefined
  have coordinateDefined : (RationalFunction.coordinate component).Defined (Point.environment point) := by
    change (Purelib.Polynomial.Multivariate.Sparse.constant (arity := 2) (1 : Rational)).eval
        (Point.environment point) ≠ 0
    rewrite [Purelib.Polynomial.Multivariate.Sparse.eval_constant]
    decide
  have zero := (Triangle.toSector_fromSector_identity index component).second_derivative_eval direction previous
    (Point.environment point) composedDefined coordinateDefined
  let generated := RationalMap.Expressions.ofMap ((Triangle.toSector index).compose (Triangle.fromSector index))
  have entryZero : (((generated.second.get direction).get previous).get component).eval
      (Point.environment point) = 0 := by
    rewrite [generated.second_original, RationalMap.coordinate_compose]
    exact zero.trans (RationalFunction.derivative_eval_second_coordinate _ component direction previous)
  exact (RationalMap.Expressions.second_compose forward inverse generated point inverseDefined forwardDefined
    direction previous component).symm.trans entryZero

/-- A scalar Hessian contraction keeps its original ordered coefficients. -/
private def bilinear (h00 h10 h01 h11 x0 x1 y0 y1 : Rational) : Rational :=
  h00 * x0 * y0 + h10 * x1 * y0 + (h01 * x0 * y1 + h11 * x1 * y1)

/-- Original inverse first and second chains cancel the full second jet after any retained inner map. -/
private theorem second_cancel (f0 f1 e f g h a00 a10 a01 a11 b00 b10 b01 b11 c00 c10 c01 c11 : Rational)
    (left right x0 x1 y0 y1 z0 z1 : Rational)
    (first0 : f0 * e + f1 * g = left) (first1 : f0 * f + f1 * h = right)
    (zero00 : bilinear a00 a10 a01 a11 e g e g + (f0 * b00 + f1 * c00) = 0)
    (zero10 : bilinear a00 a10 a01 a11 f h e g + (f0 * b10 + f1 * c10) = 0)
    (zero01 : bilinear a00 a10 a01 a11 e g f h + (f0 * b01 + f1 * c01) = 0)
    (zero11 : bilinear a00 a10 a01 a11 f h f h + (f0 * b11 + f1 * c11) = 0) :
    bilinear a00 a10 a01 a11 (e * x0 + f * x1) (g * x0 + h * x1)
        (e * y0 + f * y1) (g * y0 + h * y1) +
      (f0 * (bilinear b00 b10 b01 b11 x0 x1 y0 y1 + (e * z0 + f * z1)) +
        f1 * (bilinear c00 c10 c01 c11 x0 x1 y0 y1 + (g * z0 + h * z1))) =
      left * z0 + right * z1 := by
  have expansion :
      bilinear a00 a10 a01 a11 (e * x0 + f * x1) (g * x0 + h * x1)
          (e * y0 + f * y1) (g * y0 + h * y1) +
        (f0 * (bilinear b00 b10 b01 b11 x0 x1 y0 y1 + (e * z0 + f * z1)) +
          f1 * (bilinear c00 c10 c01 c11 x0 x1 y0 y1 + (g * z0 + h * z1))) =
      (bilinear a00 a10 a01 a11 e g e g + (f0 * b00 + f1 * c00)) * x0 * y0 +
      (bilinear a00 a10 a01 a11 f h e g + (f0 * b10 + f1 * c10)) * x1 * y0 +
      ((bilinear a00 a10 a01 a11 e g f h + (f0 * b01 + f1 * c01)) * x0 * y1 +
        (bilinear a00 a10 a01 a11 f h f h + (f0 * b11 + f1 * c11)) * x1 * y1) +
      ((f0 * e + f1 * g) * z0 + (f0 * f + f1 * h) * z1) := by
    dsimp only [bilinear]
    ring1
  rewrite [zero00, zero10, zero01, zero11, first0, first1] at expansion
  exact expansion.trans (by ring1)

/-- The original inverse-preimage region retains its full second-jet chain into the original forward chart.

Every supplied map and first/second bank remains an independent original
owner. The coordinate factory equation and actual target sector inclusion
derive the chain even where the region Jacobian collapses.
-/
private theorem preimage_second (index : Quadrant)
    (forward : RationalMap.Expressions (Triangle.toSector index))
    (inverse : RationalMap.Expressions (Triangle.fromSector index))
    {targetRegion sourceRegion : RationalMap}
    (targetExpressions : RationalMap.Expressions targetRegion)
    (sourceExpressions : RationalMap.Expressions sourceRegion)
    (sourceOriginal : sourceRegion = (Triangle.fromSector index).compose targetRegion)
    (point : Point Rational) (targetDefined : targetRegion.Defined point)
    (targetInside : Sector.Contains index (targetRegion.eval point))
    (direction previous component : Fin 2) :
    (((targetExpressions.second.get direction).get previous).get component).eval (Point.environment point) =
      (((forward.second.get 0).get 0).get component).eval (Point.environment (sourceRegion.eval point)) *
        ((sourceExpressions.first.get direction).get 0).eval (Point.environment point) *
        ((sourceExpressions.first.get previous).get 0).eval (Point.environment point) +
      (((forward.second.get 1).get 0).get component).eval (Point.environment (sourceRegion.eval point)) *
        ((sourceExpressions.first.get direction).get 1).eval (Point.environment point) *
        ((sourceExpressions.first.get previous).get 0).eval (Point.environment point) +
      ((((forward.second.get 0).get 1).get component).eval (Point.environment (sourceRegion.eval point)) *
        ((sourceExpressions.first.get direction).get 0).eval (Point.environment point) *
        ((sourceExpressions.first.get previous).get 1).eval (Point.environment point) +
        (((forward.second.get 1).get 1).get component).eval (Point.environment (sourceRegion.eval point)) *
          ((sourceExpressions.first.get direction).get 1).eval (Point.environment point) *
          ((sourceExpressions.first.get previous).get 1).eval (Point.environment point)) +
      (((forward.first.get 0).get component).eval (Point.environment (sourceRegion.eval point)) *
        (((sourceExpressions.second.get direction).get previous).get 0).eval (Point.environment point) +
        ((forward.first.get 1).get component).eval (Point.environment (sourceRegion.eval point)) *
          (((sourceExpressions.second.get direction).get previous).get 1).eval (Point.environment point)) := by
  cases sourceOriginal
  have inverseDefined := Triangle.fromSector_defined index (targetRegion.eval point) targetInside
  have first := RationalMap.Expressions.first_compose inverse targetExpressions sourceExpressions
    point targetDefined inverseDefined
  have second := RationalMap.Expressions.second_compose inverse targetExpressions sourceExpressions
    point targetDefined inverseDefined
  have inverseSecond := Triangle.toSector_fromSector_second index forward inverse
    (targetRegion.eval point) targetInside
  have inverseFirst := Triangle.toSector_fromSector_jacobian index forward inverse
    (targetRegion.eval point) targetInside
  have value := RationalMap.compose_eval (Triangle.fromSector index) targetRegion point targetDefined inverseDefined
  rewrite [value, first direction 0, first direction 1, first previous 0, first previous 1,
    second direction previous 0, second direction previous 1]
  have components : ∀ coordinate : Fin 2, coordinate = 0 ∨ coordinate = 1 := by decide
  rcases components component with rfl | rfl
  · have first0 := congrArg Matrix2.a inverseFirst
    have first1 := congrArg Matrix2.b inverseFirst
    rewrite [forward.jacobian_eq, inverse.jacobian_eq] at first0 first1
    have actual := second_cancel
      (((forward.first.get 0).get 0).eval (Point.environment ((Triangle.fromSector index).eval
        (targetRegion.eval point))))
      (((forward.first.get 1).get 0).eval (Point.environment ((Triangle.fromSector index).eval
        (targetRegion.eval point))))
      (((inverse.first.get 0).get 0).eval (Point.environment (targetRegion.eval point)))
      (((inverse.first.get 1).get 0).eval (Point.environment (targetRegion.eval point)))
      (((inverse.first.get 0).get 1).eval (Point.environment (targetRegion.eval point)))
      (((inverse.first.get 1).get 1).eval (Point.environment (targetRegion.eval point)))
      ((((forward.second.get 0).get 0).get 0).eval (Point.environment ((Triangle.fromSector index).eval
        (targetRegion.eval point))))
      ((((forward.second.get 1).get 0).get 0).eval (Point.environment ((Triangle.fromSector index).eval
        (targetRegion.eval point))))
      ((((forward.second.get 0).get 1).get 0).eval (Point.environment ((Triangle.fromSector index).eval
        (targetRegion.eval point))))
      ((((forward.second.get 1).get 1).get 0).eval (Point.environment ((Triangle.fromSector index).eval
        (targetRegion.eval point))))
      ((((inverse.second.get 0).get 0).get 0).eval (Point.environment (targetRegion.eval point)))
      ((((inverse.second.get 1).get 0).get 0).eval (Point.environment (targetRegion.eval point)))
      ((((inverse.second.get 0).get 1).get 0).eval (Point.environment (targetRegion.eval point)))
      ((((inverse.second.get 1).get 1).get 0).eval (Point.environment (targetRegion.eval point)))
      ((((inverse.second.get 0).get 0).get 1).eval (Point.environment (targetRegion.eval point)))
      ((((inverse.second.get 1).get 0).get 1).eval (Point.environment (targetRegion.eval point)))
      ((((inverse.second.get 0).get 1).get 1).eval (Point.environment (targetRegion.eval point)))
      ((((inverse.second.get 1).get 1).get 1).eval (Point.environment (targetRegion.eval point)))
      (1)
      (0)
      (((targetExpressions.first.get direction).get 0).eval (Point.environment point))
      (((targetExpressions.first.get direction).get 1).eval (Point.environment point))
      (((targetExpressions.first.get previous).get 0).eval (Point.environment point))
      (((targetExpressions.first.get previous).get 1).eval (Point.environment point))
      ((((targetExpressions.second.get direction).get previous).get 0).eval (Point.environment point))
      ((((targetExpressions.second.get direction).get previous).get 1).eval (Point.environment point))
      first0 first1 (inverseSecond 0 0 0) (inverseSecond 1 0 0)
      (inverseSecond 0 1 0) (inverseSecond 1 1 0)
    calc
      _ = (1 : Rational) *
          (((targetExpressions.second.get direction).get previous).get 0).eval (Point.environment point) +
          0 * (((targetExpressions.second.get direction).get previous).get 1).eval
            (Point.environment point) := by ring1
      _ = _ := actual.symm
  · have first0 := congrArg Matrix2.c inverseFirst
    have first1 := congrArg Matrix2.d inverseFirst
    rewrite [forward.jacobian_eq, inverse.jacobian_eq] at first0 first1
    have actual := second_cancel
      (((forward.first.get 0).get 1).eval (Point.environment ((Triangle.fromSector index).eval
        (targetRegion.eval point))))
      (((forward.first.get 1).get 1).eval (Point.environment ((Triangle.fromSector index).eval
        (targetRegion.eval point))))
      (((inverse.first.get 0).get 0).eval (Point.environment (targetRegion.eval point)))
      (((inverse.first.get 1).get 0).eval (Point.environment (targetRegion.eval point)))
      (((inverse.first.get 0).get 1).eval (Point.environment (targetRegion.eval point)))
      (((inverse.first.get 1).get 1).eval (Point.environment (targetRegion.eval point)))
      ((((forward.second.get 0).get 0).get 1).eval (Point.environment ((Triangle.fromSector index).eval
        (targetRegion.eval point))))
      ((((forward.second.get 1).get 0).get 1).eval (Point.environment ((Triangle.fromSector index).eval
        (targetRegion.eval point))))
      ((((forward.second.get 0).get 1).get 1).eval (Point.environment ((Triangle.fromSector index).eval
        (targetRegion.eval point))))
      ((((forward.second.get 1).get 1).get 1).eval (Point.environment ((Triangle.fromSector index).eval
        (targetRegion.eval point))))
      ((((inverse.second.get 0).get 0).get 0).eval (Point.environment (targetRegion.eval point)))
      ((((inverse.second.get 1).get 0).get 0).eval (Point.environment (targetRegion.eval point)))
      ((((inverse.second.get 0).get 1).get 0).eval (Point.environment (targetRegion.eval point)))
      ((((inverse.second.get 1).get 1).get 0).eval (Point.environment (targetRegion.eval point)))
      ((((inverse.second.get 0).get 0).get 1).eval (Point.environment (targetRegion.eval point)))
      ((((inverse.second.get 1).get 0).get 1).eval (Point.environment (targetRegion.eval point)))
      ((((inverse.second.get 0).get 1).get 1).eval (Point.environment (targetRegion.eval point)))
      ((((inverse.second.get 1).get 1).get 1).eval (Point.environment (targetRegion.eval point)))
      (0)
      (1)
      (((targetExpressions.first.get direction).get 0).eval (Point.environment point))
      (((targetExpressions.first.get direction).get 1).eval (Point.environment point))
      (((targetExpressions.first.get previous).get 0).eval (Point.environment point))
      (((targetExpressions.first.get previous).get 1).eval (Point.environment point))
      ((((targetExpressions.second.get direction).get previous).get 0).eval (Point.environment point))
      ((((targetExpressions.second.get direction).get previous).get 1).eval (Point.environment point))
      first0 first1 (inverseSecond 0 0 1) (inverseSecond 1 0 1)
      (inverseSecond 0 1 1) (inverseSecond 1 1 1)
    calc
      _ = (0 : Rational) *
          (((targetExpressions.second.get direction).get previous).get 0).eval (Point.environment point) +
          1 * (((targetExpressions.second.get direction).get previous).get 1).eval
            (Point.environment point) := by ring1
      _ = _ := actual.symm

/-- The original inverse-preimage caches retain the full Jacobian variation of the same forward-chart product.

Only the actual target sector inclusion and the original coordinate
factory equation are required. The region Jacobian can be singular;
first and second jets remain the supplied original expression banks.
-/
theorem preimage_jacobianDerivative (index : Quadrant)
    (forward : RationalMap.Expressions (Triangle.toSector index))
    (inverse : RationalMap.Expressions (Triangle.fromSector index))
    {targetRegion sourceRegion : RationalMap}
    (targetExpressions : RationalMap.Expressions targetRegion)
    (sourceExpressions : RationalMap.Expressions sourceRegion)
    (sourceOriginal : sourceRegion = (Triangle.fromSector index).compose targetRegion)
    (point : Point Rational) (targetDefined : targetRegion.Defined point)
    (targetInside : Sector.Contains index (targetRegion.eval point)) (direction : Fin 2) :
    Matrix2.RationalFunctions.eval (Point.environment point)
        (targetExpressions.jacobianDerivatives.get direction) =
      Matrix2.add
        (Matrix2.mul
          (Matrix2.add
            (Matrix2.scalarScale (((sourceExpressions.first.get direction).get 0).eval (Point.environment point))
              (Matrix2.RationalFunctions.eval (Point.environment (sourceRegion.eval point))
                (forward.jacobianDerivatives.get 0)))
            (Matrix2.scalarScale (((sourceExpressions.first.get direction).get 1).eval (Point.environment point))
              (Matrix2.RationalFunctions.eval (Point.environment (sourceRegion.eval point))
                (forward.jacobianDerivatives.get 1))))
          (Matrix2.RationalFunctions.eval (Point.environment point) sourceExpressions.jacobian))
        (Matrix2.mul
          (Matrix2.RationalFunctions.eval (Point.environment (sourceRegion.eval point)) forward.jacobian)
          (Matrix2.RationalFunctions.eval (Point.environment point)
            (sourceExpressions.jacobianDerivatives.get direction))) := by
  have entry := preimage_second index forward inverse targetExpressions sourceExpressions sourceOriginal
    point targetDefined targetInside direction
  rewrite [targetExpressions.jacobianDerivatives_eq, forward.jacobianDerivatives_eq 0,
    forward.jacobianDerivatives_eq 1, sourceExpressions.jacobianDerivatives_eq,
    forward.jacobian_eq, sourceExpressions.jacobian_eq]
  apply Matrix2.ext
  · exact (entry 0 0).trans (by
      dsimp only [Matrix2.RationalFunctions.eval, Matrix2.map, Matrix2.add, Matrix2.mul, Matrix2.scalarScale]
      ring1)
  · exact (entry 1 0).trans (by
      dsimp only [Matrix2.RationalFunctions.eval, Matrix2.map, Matrix2.add, Matrix2.mul, Matrix2.scalarScale]
      ring1)
  · exact (entry 0 1).trans (by
      dsimp only [Matrix2.RationalFunctions.eval, Matrix2.map, Matrix2.add, Matrix2.mul, Matrix2.scalarScale]
      ring1)
  · exact (entry 1 1).trans (by
      dsimp only [Matrix2.RationalFunctions.eval, Matrix2.map, Matrix2.add, Matrix2.mul, Matrix2.scalarScale]
      ring1)

/-- The same retained inverse chart has positive Jacobian determinant on its genuine sector domain. -/
theorem fromSector_determinant_positive (index : Quadrant)
    (forward : RationalMap.Expressions (Triangle.toSector index))
    (inverse : RationalMap.Expressions (Triangle.fromSector index))
    (point : Point Rational) (inside : Sector.Contains index point) :
    0 < inverse.determinant.eval (Point.environment point) := by
  let first := Matrix2.RationalFunctions.eval
    (Point.environment ((Triangle.fromSector index).eval point)) forward.jacobian
  let last := Matrix2.RationalFunctions.eval (Point.environment point) inverse.jacobian
  have identity := congrArg Matrix2.determinant
    (Triangle.toSector_fromSector_jacobian index forward inverse point inside)
  have product : first.determinant * last.determinant = 1 :=
    (Matrix2.determinant_mul first last).symm.trans (identity.trans (by decide))
  have forwardPositive : 0 < first.determinant :=
    (Triangle.toSector_determinant_positive index forward _
      (Triangle.fromSector_contains index point inside)).trans_eq
        (forward.determinant_eval _ (Triangle.toSector_defined index _))
  have positive : 0 < first.determinant * last.determinant :=
    Eq.mpr (congrArg (fun scalar : Rational => 0 < scalar) product) (by decide)
  exact (Arithmetic.pos_of_mul_pos_right_direct positive forwardPositive.le).trans_eq
    (inverse.determinant_eval point (Triangle.fromSector_defined index point inside)).symm

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

end
