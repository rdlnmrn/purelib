module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.Ring

/-!
# Original cap arc and endpoint chord

The interpolation residual below uses the actual prepared map and the original
arc parameters. It is denominator-cleared, including when the two endpoints
coincide, and is expressed in the original quadrant's coordinates.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.ArcChord

open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Data.Rat

variable {boundaries : Boundaries} {index : Quadrant}

/-- The original converted arc, read in its original quadrant coordinates. -/
@[expose] def arc (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (time : Rational) : Point Rational :=
  Quadrant.unrotate index ((prepared.rationalMap 1).eval ⟨0, time⟩)

/-- The original converted cap, read at the supplied fixed scale and time. -/
@[expose] def cap (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale time : Rational) : Point Rational :=
  Quadrant.unrotate index ((Map.ofPrepared prepared).eval ⟨scale, time⟩)

/-- The actual prepared arc reads the rational unit-circle coordinates. -/
theorem arc_readback (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    arc prepared time = ⟨(1 - time ^ 2) / (time ^ 2 + 1), 2 * time / (time ^ 2 + 1)⟩ := by
  dsimp only [arc]
  have reading : (prepared.rationalMap 1).eval (⟨0, time⟩ : Point Rational) =
      boundaries.point index 1 time :=
    prepared.rationalMap_eval 1 _ (boundaries.defined index 1 time)
  rewrite [reading, boundaries.arc_coordinates, Quadrant.unrotate_rotate]
  rfl

/-- The fixed-scale cap is the original affine contraction of the actual prepared arc. -/
theorem cap_readback (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational) :
    cap prepared scale time = ⟨1 - scale + scale * (arc prepared time).x,
      scale * (arc prepared time).y⟩ := by
  dsimp only [cap]
  rewrite [Map.eval, Cap.unrotate_parameterize, arc_readback, boundaries.arc_coordinates,
    Quadrant.unrotate_rotate]
  rfl

/-- The actual arc's first coordinate has its original denominator-cleared numerator. -/
theorem arc_x_product (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    (arc prepared time).x * (time ^ 2 + 1) = 1 - time ^ 2 := by
  rewrite [arc_readback]
  exact Fraction.Field.div_mul_cancel_of_ne _ _ (Circle.denominator_real_nonzero time)

/-- The actual arc's second coordinate has its original denominator-cleared numerator. -/
theorem arc_y_product (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    (arc prepared time).y * (time ^ 2 + 1) = 2 * time := by
  rewrite [arc_readback]
  exact Fraction.Field.div_mul_cancel_of_ne _ _ (Circle.denominator_real_nonzero time)

/-- Clear all three actual arc denominators in the first endpoint-chord residual.

The identity holds for all rational parameters, including coincident endpoints.
-/
theorem arc_x_deviation (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (c t d : Rational) :
    ((d - c) * (arc prepared t).x - (d - t) * (arc prepared c).x -
      (t - c) * (arc prepared d).x) * ((t ^ 2 + 1) * (c ^ 2 + 1) * (d ^ 2 + 1)) =
      2 * (t - c) * (d - c) * (d - t) * (1 - d * t - c * (t + d)) := by
  calc
    _ = (d - c) * ((arc prepared t).x * (t ^ 2 + 1)) * (c ^ 2 + 1) * (d ^ 2 + 1) -
        (d - t) * ((arc prepared c).x * (c ^ 2 + 1)) * (t ^ 2 + 1) * (d ^ 2 + 1) -
        (t - c) * ((arc prepared d).x * (d ^ 2 + 1)) * (t ^ 2 + 1) * (c ^ 2 + 1) := by ring1
    _ = _ := by rewrite [arc_x_product, arc_x_product, arc_x_product]; ring1

/-- Clear all three actual arc denominators in the second endpoint-chord residual.

The identity holds for all rational parameters, including coincident endpoints.
-/
theorem arc_y_deviation (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (c t d : Rational) :
    ((d - c) * (arc prepared t).y - (d - t) * (arc prepared c).y -
      (t - c) * (arc prepared d).y) * ((t ^ 2 + 1) * (c ^ 2 + 1) * (d ^ 2 + 1)) =
      2 * (t - c) * (d - c) * (d - t) * (c + d + t - c * d * t) := by
  calc
    _ = (d - c) * ((arc prepared t).y * (t ^ 2 + 1)) * (c ^ 2 + 1) * (d ^ 2 + 1) -
        (d - t) * ((arc prepared c).y * (c ^ 2 + 1)) * (t ^ 2 + 1) * (d ^ 2 + 1) -
        (t - c) * ((arc prepared d).y * (d ^ 2 + 1)) * (t ^ 2 + 1) * (c ^ 2 + 1) := by ring1
    _ = _ := by rewrite [arc_y_product, arc_y_product, arc_y_product]; ring1

/-- The fixed-scale cap's first residual is the same arc residual times the original scale. -/
theorem cap_x_deviation (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale c t d : Rational) :
    ((d - c) * (cap prepared scale t).x - (d - t) * (cap prepared scale c).x -
      (t - c) * (cap prepared scale d).x) * ((t ^ 2 + 1) * (c ^ 2 + 1) * (d ^ 2 + 1)) =
      scale * (2 * (t - c) * (d - c) * (d - t) * (1 - d * t - c * (t + d))) := by
  rewrite [cap_readback, cap_readback, cap_readback]
  calc
    _ = scale * (((d - c) * (arc prepared t).x - (d - t) * (arc prepared c).x -
      (t - c) * (arc prepared d).x) * ((t ^ 2 + 1) * (c ^ 2 + 1) * (d ^ 2 + 1))) := by ring1
    _ = _ := by rewrite [arc_x_deviation]; rfl

/-- The fixed-scale cap's second residual is the same arc residual times the original scale. -/
theorem cap_y_deviation (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale c t d : Rational) :
    ((d - c) * (cap prepared scale t).y - (d - t) * (cap prepared scale c).y -
      (t - c) * (cap prepared scale d).y) * ((t ^ 2 + 1) * (c ^ 2 + 1) * (d ^ 2 + 1)) =
      scale * (2 * (t - c) * (d - c) * (d - t) * (c + d + t - c * d * t)) := by
  rewrite [cap_readback, cap_readback, cap_readback]
  calc
    _ = scale * (((d - c) * (arc prepared t).y - (d - t) * (arc prepared c).y -
      (t - c) * (arc prepared d).y) * ((t ^ 2 + 1) * (c ^ 2 + 1) * (d ^ 2 + 1))) := by ring1
    _ = _ := by rewrite [arc_y_deviation]; rfl


/-- The original endpoint-chord reading at a supplied affine weight. -/
@[expose] def chord (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (c d weight : Rational) : Point Rational :=
  ⟨(1 - weight) * (arc prepared c).x + weight * (arc prepared d).x,
    (1 - weight) * (arc prepared c).y + weight * (arc prepared d).y⟩

/-- Every actual prepared arc reading has unit squared radius. -/
theorem arc_radius (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (time : Rational) : (arc prepared time).x ^ 2 + (arc prepared time).y ^ 2 = 1 := by
  have reading : (prepared.rationalMap 1).eval (⟨0, time⟩ : Point Rational) =
      boundaries.point index 1 time :=
    prepared.rationalMap_eval 1 _ (boundaries.defined index 1 time)
  have radius := boundaries.arc_radius index time
  rewrite [radiusSquared_eval] at radius
  change (Quadrant.unrotate index ((prepared.rationalMap 1).eval ⟨0, time⟩)).x ^ 2 +
    (Quadrant.unrotate index ((prepared.rationalMap 1).eval ⟨0, time⟩)).y ^ 2 = 1
  rewrite [reading]
  calc
    _ = (Quadrant.unrotate index (boundaries.point index 1 time)).x *
          (Quadrant.unrotate index (boundaries.point index 1 time)).x +
        (Quadrant.unrotate index (boundaries.point index 1 time)).y *
          (Quadrant.unrotate index (boundaries.point index 1 time)).y := by ring1
    _ = _ := (Quadrant.unrotate_radius index _).trans radius

/-- The squared distance between two actual prepared arc points has the original rational denominator.

No endpoint ordering or nonzero interval width is required. -/
theorem arc_distance_squared (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (c d : Rational) :
    ((arc prepared c).x - (arc prepared d).x) ^ 2 +
      ((arc prepared c).y - (arc prepared d).y) ^ 2 =
      4 * (d - c) ^ 2 / ((c ^ 2 + 1) * (d ^ 2 + 1)) := by
  have denom : (c ^ 2 + 1) * (d ^ 2 + 1) ≠ 0 :=
    Fraction.Field.mul_ne_zero_direct (Circle.denominator_real_nonzero c) (Circle.denominator_real_nonzero d)
  apply Fraction.Field.mul_right_cancel_of_ne denom
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ denom]
  have rc := arc_radius prepared c
  have rd := arc_radius prepared d
  have xc := arc_x_product prepared c
  have xd := arc_x_product prepared d
  have yc := arc_y_product prepared c
  have yd := arc_y_product prepared d
  calc
    _ = ((arc prepared c).x ^ 2 + (arc prepared c).y ^ 2 +
        ((arc prepared d).x ^ 2 + (arc prepared d).y ^ 2)) *
        ((c ^ 2 + 1) * (d ^ 2 + 1)) -
        2 * (((arc prepared c).x * (c ^ 2 + 1)) * ((arc prepared d).x * (d ^ 2 + 1)) +
          ((arc prepared c).y * (c ^ 2 + 1)) * ((arc prepared d).y * (d ^ 2 + 1))) := by ring1
    _ = _ := by rewrite [rc, rd, xc, xd, yc, yd]; ring1

/-- The squared distance of prepared arc endpoints is bounded by four squared parameter widths. -/
theorem arc_distance_squared_bound (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (c d : Rational) :
    ((arc prepared c).x - (arc prepared d).x) ^ 2 +
      ((arc prepared c).y - (arc prepared d).y) ^ 2 ≤ 4 * (d - c) ^ 2 := by
  rewrite [arc_distance_squared]
  have lower (t : Rational) : 1 ≤ t ^ 2 + 1 :=
    Order.Arithmetic.add_le_add_direct (Order.Arithmetic.sq_nonneg_direct t)
      (Order.Basic.le_refl 1)
  have floor : 1 ≤ (c ^ 2 + 1) * (d ^ 2 + 1) := by
    have q := Order.Arithmetic.mul_le_mul_direct (lower c) (lower d)
      (by decide : (0 : Rational) ≤ 1) ((by decide : (0 : Rational) ≤ 1).trans (lower c))
    exact (show (1 : Rational) = 1 * 1 by ring1).trans_le q
  exact Order.Field.divide_le_self
    (Order.Arithmetic.mul_nonneg_direct (by decide) (Order.Arithmetic.sq_nonneg_direct _)) floor

/-- An affine chord's squared radius is its endpoint radius less its weighted squared distance. -/
theorem chord_radius_identity (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (c d weight : Rational) :
    (chord prepared c d weight).x ^ 2 + (chord prepared c d weight).y ^ 2 =
      1 - weight * (1 - weight) *
        (((arc prepared c).x - (arc prepared d).x) ^ 2 +
         ((arc prepared c).y - (arc prepared d).y) ^ 2) := by
  have rc := arc_radius prepared c
  have rd := arc_radius prepared d
  change ((1 - weight) * (arc prepared c).x + weight * (arc prepared d).x) ^ 2 +
    ((1 - weight) * (arc prepared c).y + weight * (arc prepared d).y) ^ 2 = _
  calc
    _ = (1 - weight) * ((arc prepared c).x ^ 2 + (arc prepared c).y ^ 2) +
        weight * ((arc prepared d).x ^ 2 + (arc prepared d).y ^ 2) -
        weight * (1 - weight) * (((arc prepared c).x - (arc prepared d).x) ^ 2 +
          ((arc prepared c).y - (arc prepared d).y) ^ 2) := by ring1
    _ = _ := by rewrite [rc, rd]; ring1

/-- Every convex point of the actual endpoint chord stays within the unit disk and the squared-width radial floor.

The bound applies to arbitrary parameters and coincident endpoints, including both endpoint weights. -/
theorem chord_radius_bounds (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (c d weight : Rational) (lower : 0 ≤ weight) (upper : weight ≤ 1) :
    1 - (d - c) ^ 2 ≤ (chord prepared c d weight).x ^ 2 + (chord prepared c d weight).y ^ 2 ∧
      (chord prepared c d weight).x ^ 2 + (chord prepared c d weight).y ^ 2 ≤ 1 := by
  have complement : 0 ≤ 1 - weight := Order.Arithmetic.sub_nonneg_direct upper
  have nonnegative : 0 ≤ weight * (1 - weight) :=
    Order.Arithmetic.mul_nonneg_direct lower complement
  have distanceNonnegative : 0 ≤ ((arc prepared c).x - (arc prepared d).x) ^ 2 +
      ((arc prepared c).y - (arc prepared d).y) ^ 2 := by
    have q := Order.Arithmetic.add_le_add_direct
      (Order.Arithmetic.sq_nonneg_direct ((arc prepared c).x - (arc prepared d).x))
      (Order.Arithmetic.sq_nonneg_direct ((arc prepared c).y - (arc prepared d).y))
    exact (show (0 : Rational) = 0 + 0 by ring1).trans_le q
  have weightBound : 4 * (weight * (1 - weight)) ≤ 1 := by
    apply Order.Arithmetic.le_of_sub_nonneg_direct
    calc
      0 ≤ (2 * weight - 1) ^ 2 := Order.Arithmetic.sq_nonneg_direct _
      _ = 1 - 4 * (weight * (1 - weight)) := by ring1
  have productBound : weight * (1 - weight) *
      (((arc prepared c).x - (arc prepared d).x) ^ 2 +
       ((arc prepared c).y - (arc prepared d).y) ^ 2) ≤ (d - c) ^ 2 := by
    calc
      _ ≤ weight * (1 - weight) * (4 * (d - c) ^ 2) :=
        Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (arc_distance_squared_bound prepared c d) nonnegative
      _ = (4 * (weight * (1 - weight))) * (d - c) ^ 2 := by ring1
      _ ≤ 1 * (d - c) ^ 2 := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct weightBound
        (Order.Arithmetic.sq_nonneg_direct _)
      _ = _ := by ring1
  rewrite [chord_radius_identity]
  constructor
  · exact Order.Arithmetic.sub_le_sub_left_direct productBound 1
  · have q := Order.Arithmetic.sub_le_sub_left_direct
      (Order.Arithmetic.mul_nonneg_direct nonnegative distanceNonnegative) 1
    exact q.trans_eq (by ring1)

/-- The affine weight turns a chord residual into the denominator-cleared interpolation residual. -/
private theorem interpolation_product (a b x c t d weight : Rational)
    (position : t - c = weight * (d - c)) :
    (x - ((1 - weight) * a + weight * b)) * (d - c) =
      (d - c) * x - (d - t) * a - (t - c) * b := by
  have timeEq : t = c + weight * (d - c) := by
    calc
      t = c + (t - c) := by ring1
      _ = _ := by rewrite [position]; rfl
  rewrite [timeEq]
  ring1

/-- For noncoincident endpoints the first actual chord deviation clears the original three arc denominators.

The supplied weight reconstructs the original time from the same endpoints. -/
theorem chord_x_product (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (c t d weight : Rational) (position : t - c = weight * (d - c)) (width : d - c ≠ 0) :
    ((arc prepared t).x - (chord prepared c d weight).x) *
      ((t ^ 2 + 1) * (c ^ 2 + 1) * (d ^ 2 + 1)) =
      2 * (t - c) * (d - t) * (1 - d * t - c * (t + d)) := by
  apply Fraction.Field.mul_right_cancel_of_ne width
  calc
    _ = (((arc prepared t).x - (chord prepared c d weight).x) * (d - c)) *
        ((t ^ 2 + 1) * (c ^ 2 + 1) * (d ^ 2 + 1)) := by ring1
    _ = ((d - c) * (arc prepared t).x - (d - t) * (arc prepared c).x -
        (t - c) * (arc prepared d).x) * ((t ^ 2 + 1) * (c ^ 2 + 1) * (d ^ 2 + 1)) := by
      change (((arc prepared t).x - ((1 - weight) * (arc prepared c).x +
        weight * (arc prepared d).x)) * (d - c)) * _ = _
      rewrite [interpolation_product _ _ _ _ _ _ _ position]; rfl
    _ = _ := by rewrite [arc_x_deviation]; ring1

/-- For noncoincident endpoints the second actual chord deviation clears the original three arc denominators.

The supplied weight reconstructs the original time from the same endpoints. -/
theorem chord_y_product (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (c t d weight : Rational) (position : t - c = weight * (d - c)) (width : d - c ≠ 0) :
    ((arc prepared t).y - (chord prepared c d weight).y) *
      ((t ^ 2 + 1) * (c ^ 2 + 1) * (d ^ 2 + 1)) =
      2 * (t - c) * (d - t) * (c + d + t - c * d * t) := by
  apply Fraction.Field.mul_right_cancel_of_ne width
  calc
    _ = (((arc prepared t).y - (chord prepared c d weight).y) * (d - c)) *
        ((t ^ 2 + 1) * (c ^ 2 + 1) * (d ^ 2 + 1)) := by ring1
    _ = ((d - c) * (arc prepared t).y - (d - t) * (arc prepared c).y -
        (t - c) * (arc prepared d).y) * ((t ^ 2 + 1) * (c ^ 2 + 1) * (d ^ 2 + 1)) := by
      change (((arc prepared t).y - ((1 - weight) * (arc prepared c).y +
        weight * (arc prepared d).y)) * (d - c)) * _ = _
      rewrite [interpolation_product _ _ _ _ _ _ _ position]; rfl
    _ = _ := by rewrite [arc_y_deviation]; ring1


/-- A nonnegative product of two ordered unit inputs is bounded by one. -/
private theorem unit_product {a b : Rational} (aLower : 0 ≤ a) (aUpper : a ≤ 1)
    (bLower : 0 ≤ b) (bUpper : b ≤ 1) : 0 ≤ a * b ∧ a * b ≤ 1 := by
  constructor
  · exact Order.Arithmetic.mul_nonneg_direct aLower bLower
  · have bound := Order.Arithmetic.mul_le_mul_direct aUpper bUpper bLower
      (by decide : (0 : Rational) ≤ 1)
    exact bound.trans_eq (by ring1)

/-- Three values in a common nonnegative interval have a controlled sum. -/
private theorem sum_three {a b c upper : Rational}
    (al : 0 ≤ a) (au : a ≤ upper) (bl : 0 ≤ b) (bu : b ≤ upper)
    (cl : 0 ≤ c) (cu : c ≤ upper) : 0 ≤ a + b + c ∧ a + b + c ≤ 3 * upper := by
  constructor
  · have q := Order.Arithmetic.add_le_add_direct
      (Order.Arithmetic.add_le_add_direct al bl) cl
    exact (show (0 : Rational) = 0 + 0 + 0 by ring1).trans_le q
  · have q := Order.Arithmetic.add_le_add_direct
      (Order.Arithmetic.add_le_add_direct au bu) cu
    exact q.trans_eq (by ring1)

/-- Both exact interpolation factors lie between minus three and three on the unit interval. -/
private theorem factor_bounds (c t d : Rational) (cLower : 0 ≤ c) (ct : c ≤ t)
    (td : t ≤ d) (dUpper : d ≤ 1) :
    (-3 : Rational) ≤ 1 - d * t - c * (t + d) ∧
      1 - d * t - c * (t + d) ≤ 3 ∧
      (-3 : Rational) ≤ c + d + t - c * d * t ∧ c + d + t - c * d * t ≤ 3 := by
  have tLower := cLower.trans ct
  have dLower := tLower.trans td
  have cUpper := (ct.trans td).trans dUpper
  have tUpper := td.trans dUpper
  have dt := unit_product dLower dUpper tLower tUpper
  have cc := unit_product cLower cUpper tLower tUpper
  have cd := unit_product cLower cUpper dLower dUpper
  have triple := unit_product cd.1 cd.2 tLower tUpper
  have products := sum_three dt.1 dt.2 cc.1 cc.2 cd.1 cd.2
  have values := sum_three cLower cUpper dLower dUpper tLower tUpper
  constructor
  · have q := Order.Arithmetic.sub_le_sub_left_direct products.2 (1 : Rational)
    have low : (-3 : Rational) ≤ 1 - 3 * 1 := by decide
    exact low.trans (q.trans_eq (by ring1))
  constructor
  · have q := Order.Arithmetic.sub_le_sub_left_direct products.1 (1 : Rational)
    have high : (1 : Rational) - 0 ≤ 3 := by decide
    exact (show 1 - d * t - c * (t + d) = 1 - (d * t + c * t + c * d) by ring1).le.trans
      (q.trans high)
  constructor
  · have q := Order.Arithmetic.sub_le_sub_direct values.1 triple.2
    have low : (-3 : Rational) ≤ 0 - 1 := by decide
    exact low.trans (q.trans_eq (by ring1))
  · have q := Order.Arithmetic.sub_le_sub_direct values.2 triple.1
    exact q.trans_eq (by ring1)


/-- Positive denominator and signed numerator factors give a two-sided rational error bound. -/
private theorem signed_quotient_bound (error denominator factor coefficient bound : Rational)
    (floor : 1 ≤ denominator) (factorNonnegative : 0 ≤ factor) (factorBound : factor ≤ bound)
    (boundNonnegative : 0 ≤ bound) (coefficientLower : -3 ≤ coefficient)
    (coefficientUpper : coefficient ≤ 3) (identity : error * denominator = factor * coefficient) :
    -(3 * bound) ≤ error ∧ error ≤ 3 * bound := by
  have positive : 0 < denominator := (by decide : (0 : Rational) < 1).trans_le floor
  have radiusNonnegative : 0 ≤ 3 * bound :=
    Order.Arithmetic.mul_nonneg_direct (by decide) boundNonnegative
  have radiusFloor : 3 * bound ≤ (3 * bound) * denominator := by
    have q := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct floor radiusNonnegative
    exact (show 3 * bound = (3 * bound) * 1 by ring1).trans_le q
  have numeratorUpper : factor * coefficient ≤ 3 * bound := by
    have q := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct coefficientUpper factorNonnegative
    have r := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct factorBound
      (by decide : (0 : Rational) ≤ 3)
    exact q.trans (r.trans_eq (by ring1))
  have numeratorLower : -(3 * bound) ≤ factor * coefficient := by
    have q := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct coefficientLower factorNonnegative
    have r := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct factorBound
      (by decide : (0 : Rational) ≤ 3)
    have neg := Order.Arithmetic.neg_le_neg_direct r
    exact (show -(3 * bound) = -(bound * 3) by ring1).trans_le
      (neg.trans ((show -(factor * 3) = factor * (-3) by ring1).trans_le q))
  constructor
  · apply Order.Arithmetic.le_of_mul_le_mul_right_direct _ positive
    have neg := Order.Arithmetic.neg_le_neg_direct radiusFloor
    calc
      (-(3 * bound)) * denominator = -((3 * bound) * denominator) := by ring1
      _ ≤ -(3 * bound) := neg
      _ ≤ error * denominator := numeratorLower.trans_eq identity.symm
  · apply Order.Arithmetic.le_of_mul_le_mul_right_direct _ positive
    exact (identity.trans_le numeratorUpper).trans radiusFloor

/-- The product of the three original positive rational arc denominators is at least one. -/
private theorem denominator_floor (c t d : Rational) :
    1 ≤ (t ^ 2 + 1) * (c ^ 2 + 1) * (d ^ 2 + 1) := by
  have lower (time : Rational) : 1 ≤ time ^ 2 + 1 :=
    Order.Arithmetic.add_le_add_direct (Order.Arithmetic.sq_nonneg_direct time)
      (Order.Basic.le_refl 1)
  have first : 1 ≤ (t ^ 2 + 1) * (c ^ 2 + 1) := by
    have q := Order.Arithmetic.mul_le_mul_direct (lower t) (lower c)
      (by decide : (0 : Rational) ≤ 1) ((by decide : (0 : Rational) ≤ 1).trans (lower t))
    exact (show (1 : Rational) = 1 * 1 by ring1).trans_le q
  have q := Order.Arithmetic.mul_le_mul_direct first (lower d)
    (by decide : (0 : Rational) ≤ 1) ((by decide : (0 : Rational) ≤ 1).trans first)
  exact (show (1 : Rational) = 1 * 1 by ring1).trans_le q

/-- The two endpoint distances are nonnegative and their product is at most the squared width. -/
private theorem distance_product (c t d : Rational) (ct : c ≤ t) (td : t ≤ d) :
    0 ≤ 2 * (t - c) * (d - t) ∧ 2 * (t - c) * (d - t) ≤ 2 * (d - c) ^ 2 := by
  have first := Order.Arithmetic.sub_nonneg_direct ct
  have last := Order.Arithmetic.sub_nonneg_direct td
  have width := Order.Arithmetic.sub_nonneg_direct (ct.trans td)
  have firstLe := Order.Arithmetic.sub_le_sub_right_direct td c
  have lastLe := Order.Arithmetic.sub_le_sub_left_direct ct d
  have product := Order.Arithmetic.mul_le_mul_direct firstLe lastLe last width
  constructor
  · exact Order.Arithmetic.mul_nonneg_direct
      (Order.Arithmetic.mul_nonneg_direct (by decide) first) last
  · have q := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct product
      (by decide : (0 : Rational) ≤ 2)
    exact (show 2 * (t - c) * (d - t) = 2 * ((t - c) * (d - t)) by ring1).trans_le
      (q.trans_eq (by ring1))


/-- Every actual prepared arc point is within six squared widths of its actual endpoint chord.

The two signed coordinate bounds use the supplied affine weight and hold even
when the endpoints coincide, without division by their width.
-/
theorem chord_bounds (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (c t d weight : Rational) (cLower : 0 ≤ c) (ct : c ≤ t) (td : t ≤ d) (dUpper : d ≤ 1)
    (position : t - c = weight * (d - c)) :
    -(6 * (d - c) ^ 2) ≤ (arc prepared t).x - (chord prepared c d weight).x ∧
      (arc prepared t).x - (chord prepared c d weight).x ≤ 6 * (d - c) ^ 2 ∧
      -(6 * (d - c) ^ 2) ≤ (arc prepared t).y - (chord prepared c d weight).y ∧
      (arc prepared t).y - (chord prepared c d weight).y ≤ 6 * (d - c) ^ 2 := by
  by_cases zero : d - c = 0
  · have dc : d = c := by
      calc
        d = c + (d - c) := by ring1
        _ = c := by rewrite [zero]; ring1
    have tc : t = c := Order.Basic.le_antisymm t c (by rewrite [← dc]; exact td) ct
    subst d
    subst t
    have xZero : (arc prepared c).x - (chord prepared c c weight).x = 0 := by
      dsimp only [chord]
      ring1
    have yZero : (arc prepared c).y - (chord prepared c c weight).y = 0 := by
      dsimp only [chord]
      ring1
    have widthZero : 6 * (c - c) ^ 2 = (0 : Rational) := by ring1
    rewrite [xZero, yZero, widthZero]
    exact ⟨Order.Basic.le_refl _, Order.Basic.le_refl _,
      Order.Basic.le_refl _, Order.Basic.le_refl _⟩
  · have factors := factor_bounds c t d cLower ct td dUpper
    have distances := distance_product c t d ct td
    have nonnegative : 0 ≤ 2 * (d - c) ^ 2 := Order.Arithmetic.mul_nonneg_direct
      (by decide) (Order.Arithmetic.sq_nonneg_direct _)
    have xBound := signed_quotient_bound _ _ _ _ _ (denominator_floor c t d) distances.1 distances.2
      nonnegative factors.1 factors.2.1 (chord_x_product prepared c t d weight position zero)
    have yBound := signed_quotient_bound _ _ _ _ _ (denominator_floor c t d) distances.1 distances.2
      nonnegative factors.2.2.1 factors.2.2.2 (chord_y_product prepared c t d weight position zero)
    have radius : 3 * (2 * (d - c) ^ 2) = 6 * (d - c) ^ 2 := by ring1
    rewrite [radius] at xBound yBound
    exact ⟨xBound.1, xBound.2, yBound.1, yBound.2⟩

/-- The endpoint chord of the actual cap at a single retained scale and affine weight. -/
@[expose] def capChord (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale c d weight : Rational) : Point Rational :=
  ⟨(1 - weight) * (cap prepared scale c).x + weight * (cap prepared scale d).x,
    (1 - weight) * (cap prepared scale c).y + weight * (cap prepared scale d).y⟩

/-- The first cap chord deviation is the original arc deviation multiplied by the retained scale. -/
theorem cap_chord_x (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale c t d weight : Rational) :
    (cap prepared scale t).x - (capChord prepared scale c d weight).x =
      scale * ((arc prepared t).x - (chord prepared c d weight).x) := by
  dsimp only [capChord, chord]
  rewrite [cap_readback, cap_readback, cap_readback]
  ring1

/-- The second cap chord deviation is the original arc deviation multiplied by the retained scale. -/
theorem cap_chord_y (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale c t d weight : Rational) :
    (cap prepared scale t).y - (capChord prepared scale c d weight).y =
      scale * ((arc prepared t).y - (chord prepared c d weight).y) := by
  dsimp only [capChord, chord]
  rewrite [cap_readback, cap_readback, cap_readback]
  ring1

/-- Scaling a signed interval by a unit-interval factor keeps the same signed interval. -/
private theorem scaled_signed_bound (scale value radius : Rational) (scaleLower : 0 ≤ scale)
    (scaleUpper : scale ≤ 1) (radiusLower : 0 ≤ radius)
    (lower : -radius ≤ value) (upper : value ≤ radius) :
    -radius ≤ scale * value ∧ scale * value ≤ radius := by
  have range := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct scaleUpper radiusLower
  have scaleRadius : scale * radius ≤ radius := range.trans_eq (by ring1)
  have neg := Order.Arithmetic.neg_le_neg_direct scaleRadius
  have lo := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct lower scaleLower
  have hi := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct upper scaleLower
  constructor
  · exact neg.trans ((show -(scale * radius) = scale * (-radius) by ring1).trans_le lo)
  · exact hi.trans scaleRadius

/-- Every original fixed-scale cap point obeys the same two-sided endpoint-chord bound.

The cap and chord use the same original map, scale and endpoint occurrences.
The endpoint coincidence case is included without a quotient.
-/
theorem cap_chord_bounds (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale c t d weight : Rational) (scaleLower : 0 ≤ scale) (scaleUpper : scale ≤ 1)
    (cLower : 0 ≤ c) (ct : c ≤ t) (td : t ≤ d) (dUpper : d ≤ 1)
    (position : t - c = weight * (d - c)) :
    -(6 * (d - c) ^ 2) ≤ (cap prepared scale t).x - (capChord prepared scale c d weight).x ∧
      (cap prepared scale t).x - (capChord prepared scale c d weight).x ≤ 6 * (d - c) ^ 2 ∧
      -(6 * (d - c) ^ 2) ≤ (cap prepared scale t).y - (capChord prepared scale c d weight).y ∧
      (cap prepared scale t).y - (capChord prepared scale c d weight).y ≤ 6 * (d - c) ^ 2 := by
  have original := chord_bounds prepared c t d weight cLower ct td dUpper position
  have radiusNonnegative : 0 ≤ 6 * (d - c) ^ 2 := Order.Arithmetic.mul_nonneg_direct
    (by decide) (Order.Arithmetic.sq_nonneg_direct _)
  have xBound := scaled_signed_bound scale _ _ scaleLower scaleUpper radiusNonnegative original.1 original.2.1
  have yBound := scaled_signed_bound scale _ _ scaleLower scaleUpper radiusNonnegative original.2.2.1 original.2.2.2
  rewrite [cap_chord_x, cap_chord_y]
  exact ⟨xBound.1, xBound.2, yBound.1, yBound.2⟩


/-- The original time's affine weight between the supplied endpoints, including zero width. -/
@[expose] def weight (c t d : Rational) : Rational :=
  if d = c then 0 else (t - c) / (d - c)

/-- The computed weight is in the unit interval and reconstructs the original time offset.

If both endpoints coincide, the computed weight is zero without division and
interval ordering forces the original time to coincide with them.
-/
theorem weight_spec (c t d : Rational) (ct : c ≤ t) (td : t ≤ d) :
    0 ≤ weight c t d ∧ weight c t d ≤ 1 ∧ t - c = weight c t d * (d - c) := by
  by_cases zero : d - c = 0
  · have dc : d = c := by
      calc
        d = c + (d - c) := by ring1
        _ = c := by rewrite [zero]; ring1
    have tc : t = c := Order.Basic.le_antisymm t c (by rewrite [← dc]; exact td) ct
    subst d
    subst t
    have offset : c - c = (0 : Rational) := by ring1
    dsimp only [weight]
    rewrite [ite_eq_left rfl, offset]
    constructor
    · exact Order.Basic.le_refl 0
    constructor
    · decide
    · ring1
  · have widthLower := Order.Arithmetic.sub_nonneg_direct (ct.trans td)
    have positive : 0 < d - c := ⟨widthLower, fun reverse => zero
      (Order.Basic.le_antisymm _ _ reverse widthLower)⟩
    have cLtD := Order.Arithmetic.lt_of_sub_pos_direct positive
    have inside := Order.Field.fraction_inside cLtD ⟨ct, td⟩
    have different : d ≠ c := fun same => zero (by rewrite [same]; ring1)
    dsimp only [weight]
    rewrite [ite_eq_right different]
    refine ⟨inside.1, inside.2, ?_⟩
    exact (Fraction.Field.div_mul_cancel_of_ne _ _ zero).symm

/-- The prepared arc has a squared Euclidean chord gap at most seventy-two times the fourth width power.

The actual chord uses the supplied affine weight and the original endpoint
occurrences. The proof includes coincident endpoints without a division.
-/
theorem chord_squared_bound (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (c t d weight : Rational) (cLower : 0 ≤ c) (ct : c ≤ t) (td : t ≤ d) (dUpper : d ≤ 1)
    (position : t - c = weight * (d - c)) :
    ((arc prepared t).x - (chord prepared c d weight).x) ^ 2 +
      ((arc prepared t).y - (chord prepared c d weight).y) ^ 2 ≤ 72 * (d - c) ^ 4 := by
  have bounds := chord_bounds prepared c t d weight cLower ct td dUpper position
  have x := Bounds.Square.sq_le_sq_of_bounds bounds.1 bounds.2.1
  have y := Bounds.Square.sq_le_sq_of_bounds bounds.2.2.1 bounds.2.2.2
  exact (Order.Arithmetic.add_le_add_direct x y).trans_eq (by ring1)

/-- The original fixed-scale cap has the same squared endpoint-chord gap bound. -/
theorem cap_chord_squared_bound (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale c t d weight : Rational) (scaleLower : 0 ≤ scale) (scaleUpper : scale ≤ 1)
    (cLower : 0 ≤ c) (ct : c ≤ t) (td : t ≤ d) (dUpper : d ≤ 1)
    (position : t - c = weight * (d - c)) :
    ((cap prepared scale t).x - (capChord prepared scale c d weight).x) ^ 2 +
      ((cap prepared scale t).y - (capChord prepared scale c d weight).y) ^ 2 ≤ 72 * (d - c) ^ 4 := by
  have bounds := cap_chord_bounds prepared scale c t d weight scaleLower scaleUpper cLower ct td dUpper position
  have x := Bounds.Square.sq_le_sq_of_bounds bounds.1 bounds.2.1
  have y := Bounds.Square.sq_le_sq_of_bounds bounds.2.2.1 bounds.2.2.2
  exact (Order.Arithmetic.add_le_add_direct x y).trans_eq (by ring1)


/-- The actual prepared arc endpoint chord in the original physical coordinates. -/
@[expose] def originalChord (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (c d weight : Rational) : Point Rational :=
  let first := (prepared.rationalMap 1).eval ⟨0, c⟩
  let last := (prepared.rationalMap 1).eval ⟨0, d⟩
  ⟨first.x + weight * (last.x - first.x), first.y + weight * (last.y - first.y)⟩

/-- The physical chord has the same retained endpoint occurrences after inverse quadrant rotation. -/
theorem unrotate_originalChord (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (c d weight : Rational) : Quadrant.unrotate index (originalChord prepared c d weight) =
      chord prepared c d weight := by
  dsimp only [originalChord]
  rewrite [Quadrant.unrotate_affine]
  apply Point.ext <;> dsimp only [chord, arc] <;> ring1

/-- The actual prepared fixed-scale cap endpoint chord in the original physical coordinates. -/
@[expose] def originalCapChord (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale c d weight : Rational) : Point Rational :=
  let first := (Map.ofPrepared prepared).eval ⟨scale, c⟩
  let last := (Map.ofPrepared prepared).eval ⟨scale, d⟩
  ⟨first.x + weight * (last.x - first.x), first.y + weight * (last.y - first.y)⟩

/-- The physical fixed-scale cap chord retains its same two map endpoints after inverse rotation. -/
theorem unrotate_originalCapChord (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale c d weight : Rational) : Quadrant.unrotate index (originalCapChord prepared scale c d weight) =
      capChord prepared scale c d weight := by
  dsimp only [originalCapChord]
  rewrite [Quadrant.unrotate_affine]
  apply Point.ext <;> dsimp only [capChord, cap] <;> ring1

/-- Original squared separation is unchanged by its indexed inverse quadrant rotation. -/
private theorem squared_unrotate (index : Quadrant) (first last : Point Rational) :
    (first.x - last.x) ^ 2 + (first.y - last.y) ^ 2 =
      ((Quadrant.unrotate index first).x - (Quadrant.unrotate index last).x) ^ 2 +
        ((Quadrant.unrotate index first).y - (Quadrant.unrotate index last).y) ^ 2 := by
  have invariant := Quadrant.unrotate_radius index (⟨first.x - last.x, first.y - last.y⟩ : Point Rational)
  rewrite [Quadrant.unrotate_sub] at invariant
  calc
    _ = (first.x - last.x) * (first.x - last.x) + (first.y - last.y) * (first.y - last.y) := by ring1
    _ = _ := invariant.symm.trans (by ring1)

/-- The original prepared arc in any quadrant obeys the explicit squared distance bound to its actual endpoint chord.

The time determines the executable affine weight from the same endpoints; the
bound and chord remain valid when the interval collapses.
-/
theorem original_chord_squared_bound (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (c t d : Rational) (cLower : 0 ≤ c) (ct : c ≤ t) (td : t ≤ d) (dUpper : d ≤ 1) :
    (((prepared.rationalMap 1).eval ⟨0, t⟩).x - (originalChord prepared c d (weight c t d)).x) ^ 2 +
      (((prepared.rationalMap 1).eval ⟨0, t⟩).y - (originalChord prepared c d (weight c t d)).y) ^ 2 ≤
        72 * (d - c) ^ 4 := by
  rewrite [squared_unrotate index, unrotate_originalChord]
  exact chord_squared_bound prepared c t d (weight c t d) cLower ct td dUpper (weight_spec c t d ct td).2.2

/-- The original prepared cap at any fixed unit scale obeys the same physical endpoint-chord distance bound. -/
theorem original_cap_chord_squared_bound (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale c t d : Rational) (scaleLower : 0 ≤ scale) (scaleUpper : scale ≤ 1)
    (cLower : 0 ≤ c) (ct : c ≤ t) (td : t ≤ d) (dUpper : d ≤ 1) :
    (((Map.ofPrepared prepared).eval ⟨scale, t⟩).x -
      (originalCapChord prepared scale c d (weight c t d)).x) ^ 2 +
      (((Map.ofPrepared prepared).eval ⟨scale, t⟩).y -
        (originalCapChord prepared scale c d (weight c t d)).y) ^ 2 ≤ 72 * (d - c) ^ 4 := by
  rewrite [squared_unrotate index, unrotate_originalCapChord]
  exact cap_chord_squared_bound prepared scale c t d (weight c t d) scaleLower scaleUpper cLower ct td dUpper
    (weight_spec c t d ct td).2.2

/-- The four actual cap corners combined in rectangle-vertex occurrence order.

The order is `(a,c), (b,c), (b,d), (a,d)`, including repeated occurrences
when an interval collapses. The two arguments are the scale and time weights.
-/
@[expose] def rectangleChord (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d u v : Rational) : Point Rational :=
  let ac := (Map.ofPrepared prepared).eval ⟨a, c⟩
  let bc := (Map.ofPrepared prepared).eval ⟨b, c⟩
  let bd := (Map.ofPrepared prepared).eval ⟨b, d⟩
  let ad := (Map.ofPrepared prepared).eval ⟨a, d⟩
  ⟨(1 - u) * (1 - v) * ac.x + u * (1 - v) * bc.x + u * v * bd.x + (1 - u) * v * ad.x,
    (1 - u) * (1 - v) * ac.y + u * (1 - v) * bc.y + u * v * bd.y + (1 - u) * v * ad.y⟩

/-- The actual fixed-scale chord is the bilinear combination of the four actual corners.

Both executable weights are in the unit interval. The identity and the bound
use the same preparation, point, endpoint occurrences and quadrant, including
either zero-width interval.
-/
theorem rectangle_chord_interpolation (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a s b c t d : Rational) (aLower : 0 ≤ a) (as : a ≤ s) (sb : s ≤ b)
    (bUpper : b ≤ 1) (cLower : 0 ≤ c) (ct : c ≤ t) (td : t ≤ d) (dUpper : d ≤ 1) :
    0 ≤ weight a s b ∧ weight a s b ≤ 1 ∧
    0 ≤ weight c t d ∧ weight c t d ≤ 1 ∧
    originalCapChord prepared s c d (weight c t d) =
      rectangleChord prepared a b c d (weight a s b) (weight c t d) ∧
    (((Map.ofPrepared prepared).eval ⟨s, t⟩).x -
      (rectangleChord prepared a b c d (weight a s b) (weight c t d)).x) ^ 2 +
      (((Map.ofPrepared prepared).eval ⟨s, t⟩).y -
        (rectangleChord prepared a b c d (weight a s b) (weight c t d)).y) ^ 2 ≤
      72 * (d - c) ^ 4 := by
  have scaleWeight := weight_spec a s b as sb
  have timeWeight := weight_spec c t d ct td
  have scaleEq : s = a + weight a s b * (b - a) := by
    calc
      s = a + (s - a) := by ring1
      _ = _ := by rewrite [scaleWeight.2.2]; rfl
  have identity : originalCapChord prepared s c d (weight c t d) =
      rectangleChord prepared a b c d (weight a s b) (weight c t d) := by
    generalize h : weight a s b = u at *
    dsimp only [originalCapChord, rectangleChord]
    rewrite [Map.eval, Map.eval, Map.eval, Map.eval, Map.eval, Map.eval]
    dsimp only [Cap.parameterize, Plane.Point.Affine.affineCombination]
    rewrite [scaleEq]
    apply Point.ext <;> ring1
  refine ⟨scaleWeight.1, scaleWeight.2.1, timeWeight.1, timeWeight.2.1, identity, ?_⟩
  rewrite [← identity]
  exact original_cap_chord_squared_bound prepared s c t d (aLower.trans as) (sb.trans bUpper)
    cLower ct td dUpper

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.ArcChord
