module
import Purelib.Geometry.Plane.Metric.Direction

public import Purelib.Geometry.Plane.Point.Affine
public import Purelib.Geometry.Plane.Quadrant
import Purelib.Data.Rat.Fraction.Order.Field

public import Purelib.Geometry.Plane.Sector.Dissection
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Actual internal-ray cuts of half-open sectors

The bounding and internal rays retain their original rational coordinates.
Strict pairwise orientation places the cut inside the original positive
sector. The partition holds at every tested vector, including its included
initial ray, excluded terminal ray, included internal seam and zero vector.
-/

public section

namespace Purelib.Geometry.Plane.Sector

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Point.Determinant (positionDeterminant)

/-- An actual positively oriented internal ray partitions the same original half-open sector.

Both children retain the original bounding rays and share the displayed
internal ray. The first excludes that seam and the second includes it;
strict orientations and the determinant identity prove exhaustive coverage.
-/
theorem split (first middle last vector : Point Rational)
    (firstMiddle : 0 < positionDeterminant first middle)
    (middleLast : 0 < positionDeterminant middle last)
    (firstLast : 0 < positionDeterminant first last) :
    Contains first last vector ↔ Contains first middle vector ∨ Contains middle last vector := by
  have reverse : positionDeterminant middle vector = -positionDeterminant vector middle := by
    unfold positionDeterminant
    ring1
  have firstIdentity : positionDeterminant first middle * positionDeterminant vector last =
      positionDeterminant first vector * positionDeterminant middle last +
        positionDeterminant vector middle * positionDeterminant first last := by
    unfold positionDeterminant
    ring1
  have lastIdentity : positionDeterminant middle last * positionDeterminant first vector =
      positionDeterminant first middle * positionDeterminant vector last +
        positionDeterminant middle vector * positionDeterminant first last := by
    unfold positionDeterminant
    ring1
  constructor
  · intro original
    by_cases before : 0 < positionDeterminant vector middle
    · exact .inl ⟨original.1, before⟩
    · apply Or.inr
      constructor
      · rewrite [reverse]
        exact Arithmetic.neg_le_neg_direct (Arithmetic.le_of_not_gt_direct before)
      · exact original.2
  · intro children
    rcases children with left | right
    · constructor
      · exact left.1
      · have product := Arithmetic.add_pos_of_nonneg_of_pos_direct
          (Arithmetic.mul_nonneg_direct left.1 middleLast.le) (Arithmetic.mul_pos_direct left.2 firstLast)
        rewrite [← firstIdentity] at product
        exact Arithmetic.pos_of_mul_pos_right_direct product firstMiddle.le
    · constructor
      · have product := Arithmetic.add_pos_of_pos_of_nonneg_direct
          (Arithmetic.mul_pos_direct firstMiddle right.2) (Arithmetic.mul_nonneg_direct right.1 firstLast.le)
        rewrite [← lastIdentity] at product
        exact (Arithmetic.pos_of_mul_pos_right_direct product middleLast.le).le
      · exact right.2

/-- The two pieces of the actual internal-ray cut are disjoint at every tested vector. -/
theorem split_disjoint (first middle last vector : Point Rational) :
    ¬ (Contains first middle vector ∧ Contains middle last vector) := adjacent_disjoint first middle last vector

end Purelib.Geometry.Plane.Sector

namespace Purelib.Geometry.Plane.Sector

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Point.Determinant (positionDeterminant)

/-- The finite projective coordinate of an actual ray in the displayed oriented basis.

The included initial ray has coordinate zero and the terminal ray has
coordinate one. Positive determinant coordinates provide its finite
nonzero denominator and a positive clearing to the original ray.
-/
def parameter (first last vector : Point Rational) : Rational :=
  positionDeterminant first vector /
    (positionDeterminant vector last + positionDeterminant first vector)

/-- The projective coordinate reads the same two original determinant coordinates. -/
theorem parameter_original (first last vector : Point Rational) :
    parameter first last vector = positionDeterminant first vector /
      (positionDeterminant vector last + positionDeterminant first vector) := by rfl

/-- The positive half-open cone gives a genuine positive denominator for its original ray coordinate. -/
theorem parameter_denominator_pos (first last vector : Point Rational)
    (inside : Contains first last vector) :
    0 < positionDeterminant vector last + positionDeterminant first vector :=
  Arithmetic.add_pos_of_pos_of_nonneg_direct inside.2 inside.1

/-- Nonnegative closed-cone coordinates give the original projective coordinate's closed unit bounds. -/
theorem parameter_bounds (first last vector : Point Rational)
    (before : 0 ≤ positionDeterminant first vector) (after : 0 ≤ positionDeterminant vector last)
    (positive : 0 < positionDeterminant vector last + positionDeterminant first vector) :
    0 ≤ parameter first last vector ∧ parameter first last vector ≤ 1 := by
  constructor
  · exact Field.div_nonneg_direct before positive.le
  · apply (Field.div_le_iff_pos positive).mpr
    have bound := Arithmetic.add_le_add_direct after (Basic.le_refl (positionDeterminant first vector))
    have zero : (0 : Rational) + positionDeterminant first vector = positionDeterminant first vector := by ring1
    have one : (1 : Rational) * (positionDeterminant vector last + positionDeterminant first vector) =
        positionDeterminant vector last + positionDeterminant first vector := by ring1
    rewrite [zero] at bound
    rewrite [one]
    exact bound

/-- The actual half-open sector excludes the terminal coordinate while retaining its initial coordinate. -/
theorem parameter_mem (first last vector : Point Rational) (inside : Contains first last vector) :
    0 ≤ parameter first last vector ∧ parameter first last vector < 1 := by
  have positive := parameter_denominator_pos first last vector inside
  constructor
  · exact Field.div_nonneg_direct inside.1 positive.le
  · apply (Field.div_lt_iff_pos positive).mpr
    have less := Arithmetic.add_lt_add_right_direct inside.2 (positionDeterminant first vector)
    have zero : (0 : Rational) + positionDeterminant first vector = positionDeterminant first vector := by ring1
    have one : (1 : Rational) * (positionDeterminant vector last + positionDeterminant first vector) =
        positionDeterminant vector last + positionDeterminant first vector := by ring1
    rewrite [zero] at less
    rewrite [one]
    exact less

/-- The included original bounding ray retains its exact projective coordinate zero. -/
theorem parameter_first (first last : Point Rational) : parameter first last first = 0 := by
  have zero : positionDeterminant first first = 0 := by dsimp only [positionDeterminant]; ring1
  rewrite [parameter_original, zero]
  exact Fraction.Field.zero_div_direct _

/-- The terminal original bounding ray retains coordinate one whenever the actual basis is nondegenerate. -/
theorem parameter_last (first last : Point Rational) (nonzero : positionDeterminant first last ≠ 0) :
    parameter first last last = 1 := by
  have zero : positionDeterminant last last = 0 := by dsimp only [positionDeterminant]; ring1
  have sum : (0 : Rational) + positionDeterminant first last = positionDeterminant first last := by ring1
  rewrite [parameter_original, zero, sum, Fraction.Field.div_eq_mul_inv_direct]
  exact Fraction.Field.mul_inv_cancel _ nonzero

/-- Clearing one affine coordinate recovers the same original scalar from its determinant data. -/
private theorem parameter_clear_scalar (a b h d t left right value : Rational)
    (hOriginal : h = a + b) (parameterOriginal : t * h = b)
    (original : d * value = a * left + b * right) (nonzero : d ≠ 0) :
    h / d * ((1 - t) * left + t * right) = value := by
  apply Fraction.mul_left_cancel_of_nonzero nonzero
  calc
    d * (h / d * ((1 - t) * left + t * right)) =
        (h / d * d) * ((1 - t) * left + t * right) := by ring1
    _ = h * ((1 - t) * left + t * right) :=
      congrArg (fun scalar => scalar * ((1 - t) * left + t * right))
        (Fraction.Field.div_mul_cancel_of_ne h d nonzero)
    _ = (h - t * h) * left + (t * h) * right := by ring1
    _ = a * left + b * right := by rewrite [parameterOriginal, hOriginal]; ring1
    _ = d * value := original.symm

/-- The original ray is a positive-denominator clearing of its actual affine projective representative.

Both original basis vectors and the original ray are operands. The identity
uses their finite determinant coordinates and actual nonzero denominator;
it does not identify rays merely from endpoint or turn information.
-/
theorem parameter_ray (first last vector : Point Rational)
    (basis : positionDeterminant first last ≠ 0)
    (denominator : positionDeterminant vector last + positionDeterminant first vector ≠ 0) :
    Point.Vector.scale
      ((positionDeterminant vector last + positionDeterminant first vector) / positionDeterminant first last)
      (Point.Affine.affineCombination (1 - parameter first last vector) first
        (parameter first last vector) last) = vector := by
  have cleared : parameter first last vector *
      (positionDeterminant vector last + positionDeterminant first vector) = positionDeterminant first vector :=
    Fraction.Field.div_mul_cancel_of_ne _ _ denominator
  have x : positionDeterminant first last * vector.x =
      positionDeterminant vector last * first.x + positionDeterminant first vector * last.x := by
    dsimp only [positionDeterminant]
    ring1
  have y : positionDeterminant first last * vector.y =
      positionDeterminant vector last * first.y + positionDeterminant first vector * last.y := by
    dsimp only [positionDeterminant]
    ring1
  apply Point.ext
  · exact parameter_clear_scalar _ _ _ _ _ _ _ _ rfl cleared x basis
  · exact parameter_clear_scalar _ _ _ _ _ _ _ _ rfl cleared y basis

/-- Positive basis and ray denominators give the exact clearing factor's strict positivity. -/
theorem parameter_factor_pos (first last vector : Point Rational)
    (basis : 0 < positionDeterminant first last)
    (denominator : 0 < positionDeterminant vector last + positionDeterminant first vector) :
    0 < (positionDeterminant vector last + positionDeterminant first vector) / positionDeterminant first last :=
  Field.div_pos_direct denominator basis

/-- The original pair determinant is exactly the cleared difference of its projective coordinates. -/
theorem parameter_determinant (first last before after : Point Rational)
    (beforeDomain : positionDeterminant before last + positionDeterminant first before ≠ 0)
    (afterDomain : positionDeterminant after last + positionDeterminant first after ≠ 0) :
    positionDeterminant first last * positionDeterminant before after =
      (positionDeterminant before last + positionDeterminant first before) *
      (positionDeterminant after last + positionDeterminant first after) *
      (parameter first last after - parameter first last before) := by
  have firstRead : parameter first last before *
      (positionDeterminant before last + positionDeterminant first before) =
      positionDeterminant first before := Fraction.Field.div_mul_cancel_of_ne _ _ beforeDomain
  have lastRead : parameter first last after *
      (positionDeterminant after last + positionDeterminant first after) =
      positionDeterminant first after := Fraction.Field.div_mul_cancel_of_ne _ _ afterDomain
  calc
    positionDeterminant first last * positionDeterminant before after =
        (positionDeterminant before last + positionDeterminant first before) * positionDeterminant first after -
        positionDeterminant first before *
          (positionDeterminant after last + positionDeterminant first after) := by
      dsimp only [positionDeterminant]
      ring1
    _ = (positionDeterminant before last + positionDeterminant first before) *
        (parameter first last after *
          (positionDeterminant after last + positionDeterminant first after)) -
        (parameter first last before *
          (positionDeterminant before last + positionDeterminant first before)) *
        (positionDeterminant after last + positionDeterminant first after) := by rewrite [firstRead, lastRead]; rfl
    _ = _ := by ring1

/-- Actual positively ordered rays in the same positive cone have strictly ordered finite coordinates. -/
theorem parameter_lt (first last before after : Point Rational)
    (basis : 0 < positionDeterminant first last)
    (beforeDomain : 0 < positionDeterminant before last + positionDeterminant first before)
    (afterDomain : 0 < positionDeterminant after last + positionDeterminant first after)
    (oriented : 0 < positionDeterminant before after) :
    parameter first last before < parameter first last after := by
  have product := Arithmetic.mul_pos_direct basis oriented
  rewrite [parameter_determinant first last before after beforeDomain.ne' afterDomain.ne'] at product
  exact Arithmetic.lt_of_sub_pos_direct (Arithmetic.pos_of_mul_pos_right_direct product
    (Arithmetic.mul_nonneg_direct beforeDomain.le afterDomain.le))

/-- A strict ray in either retained positive child also lies strictly between the original bounding rays. -/
theorem split_interior (first middle last vector : Point Rational)
    (initial : 0 < positionDeterminant first middle)
    (terminal : 0 < positionDeterminant middle last)
    (original : 0 < positionDeterminant first last)
    (inside : (0 < positionDeterminant first vector ∧ 0 < positionDeterminant vector middle) ∨
      (0 < positionDeterminant middle vector ∧ 0 < positionDeterminant vector last)) :
    0 < positionDeterminant first vector ∧ 0 < positionDeterminant vector last := by
  rcases inside with before | after
  · refine ⟨before.1, ?_⟩
    have positive := Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.mul_pos_direct before.1 terminal) (Arithmetic.mul_nonneg_direct before.2.le original.le)
    have identity : positionDeterminant first middle * positionDeterminant vector last =
        positionDeterminant first vector * positionDeterminant middle last +
          positionDeterminant vector middle * positionDeterminant first last := by
      dsimp only [positionDeterminant]
      ring1
    rewrite [← identity] at positive
    exact Arithmetic.pos_of_mul_pos_right_direct positive initial.le
  · refine ⟨?_, after.2⟩
    have positive := Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.mul_pos_direct initial after.2) (Arithmetic.mul_nonneg_direct after.1.le original.le)
    have identity : positionDeterminant middle last * positionDeterminant first vector =
        positionDeterminant first middle * positionDeterminant vector last +
          positionDeterminant middle vector * positionDeterminant first last := by
      dsimp only [positionDeterminant]
      ring1
    rewrite [← identity] at positive
    exact Arithmetic.pos_of_mul_pos_right_direct positive terminal.le

/-- Rays strictly inside the two consecutive original children retain their positive pairwise orientation. -/
theorem split_order (first middle last before after : Point Rational)
    (initial : 0 < positionDeterminant first middle)
    (terminal : 0 < positionDeterminant middle last)
    (original : 0 < positionDeterminant first last)
    (beforeInside : 0 < positionDeterminant first before ∧ 0 < positionDeterminant before middle)
    (afterInside : 0 < positionDeterminant middle after ∧ 0 < positionDeterminant after last) :
    0 < positionDeterminant before after := by
  have afterOriginal := split_interior first middle last after initial terminal original (.inr afterInside)
  have positive := Arithmetic.add_pos_of_pos_of_nonneg_direct
    (Arithmetic.mul_pos_direct beforeInside.1 afterInside.1)
    (Arithmetic.mul_nonneg_direct beforeInside.2.le afterOriginal.1.le)
  have identity : positionDeterminant first middle * positionDeterminant before after =
      positionDeterminant first before * positionDeterminant middle after +
        positionDeterminant before middle * positionDeterminant first after := by
    dsimp only [positionDeterminant]
    ring1
  rewrite [← identity] at positive
  exact Arithmetic.pos_of_mul_pos_right_direct positive initial.le

/-- The actual affine basis ray retains exactly the original nondegenerate basis determinant as its denominator. -/
theorem parameter_affine_denominator (first last : Point Rational) (time : Rational) :
    positionDeterminant (Point.Affine.affineCombination (1 - time) first time last) last +
      positionDeterminant first (Point.Affine.affineCombination (1 - time) first time last) =
      positionDeterminant first last := by
  dsimp only [Point.Affine.affineCombination, positionDeterminant]
  ring1

/-- The original affine basis ray has its exact supplied finite projective coordinate. -/
theorem parameter_affine (first last : Point Rational) (time : Rational)
    (basis : positionDeterminant first last ≠ 0) :
    parameter first last (Point.Affine.affineCombination (1 - time) first time last) = time := by
  have numerator : positionDeterminant first (Point.Affine.affineCombination (1 - time) first time last) =
      time * positionDeterminant first last := by
    dsimp only [Point.Affine.affineCombination, positionDeterminant]
    ring1
  rewrite [parameter_original, parameter_affine_denominator, numerator, Fraction.Field.div_eq_mul_inv_direct]
  calc
    time * positionDeterminant first last * (positionDeterminant first last)⁻¹ =
        time * (positionDeterminant first last * (positionDeterminant first last)⁻¹) := by ring1
    _ = time * 1 := congrArg (fun value => time * value) (Fraction.Field.mul_inv_cancel _ basis)
    _ = time := by ring1

/-- On the two actual positive ray domains, strict projective order is equivalent to positive pairwise orientation. -/
theorem parameter_lt_iff (first last before after : Point Rational)
    (basis : 0 < positionDeterminant first last)
    (beforeDomain : 0 < positionDeterminant before last + positionDeterminant first before)
    (afterDomain : 0 < positionDeterminant after last + positionDeterminant first after) :
    parameter first last before < parameter first last after ↔ 0 < positionDeterminant before after := by
  constructor
  · intro ordered
    have positive := Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct beforeDomain afterDomain)
      (Arithmetic.sub_pos_direct ordered)
    rewrite [← parameter_determinant first last before after beforeDomain.ne' afterDomain.ne'] at positive
    exact Arithmetic.pos_of_mul_pos_right_direct positive basis.le
  · exact parameter_lt first last before after basis beforeDomain afterDomain

/-- Equal finite projective coordinates retain both actual rays and their derived positive radial factor.

Both original ray domains remain explicit. This is a whole vector
identity between the two displayed rays, with no curve, derivative,
period or full-turn conclusion.
-/
theorem parameter_ray_eq (first last source target : Point Rational)
    (basis : positionDeterminant first last ≠ 0)
    (sourceDomain : 0 < positionDeterminant source last + positionDeterminant first source)
    (targetDomain : 0 < positionDeterminant target last + positionDeterminant first target)
    (same : parameter first last source = parameter first last target) :
    Point.Vector.scale
      ((positionDeterminant target last + positionDeterminant first target) /
        (positionDeterminant source last + positionDeterminant first source)) source = target := by
  have firstRay := parameter_ray first last source basis sourceDomain.ne'
  have lastRay := parameter_ray first last target basis targetDomain.ne'
  have factors : ((positionDeterminant target last + positionDeterminant first target) /
      (positionDeterminant source last + positionDeterminant first source)) *
      ((positionDeterminant source last + positionDeterminant first source) / positionDeterminant first last) =
      (positionDeterminant target last + positionDeterminant first target) / positionDeterminant first last := by
    change ((positionDeterminant target last + positionDeterminant first target) *
        (positionDeterminant source last + positionDeterminant first source)⁻¹) *
        ((positionDeterminant source last + positionDeterminant first source) *
          (positionDeterminant first last)⁻¹) =
        (positionDeterminant target last + positionDeterminant first target) * (positionDeterminant first last)⁻¹
    calc
      _ = (positionDeterminant target last + positionDeterminant first target) *
          ((positionDeterminant source last + positionDeterminant first source)⁻¹ *
            (positionDeterminant source last + positionDeterminant first source)) *
          (positionDeterminant first last)⁻¹ := by ring1
      _ = (positionDeterminant target last + positionDeterminant first target) * 1 *
          (positionDeterminant first last)⁻¹ := by
        rewrite [Fraction.Field.inv_mul_cancel _ sourceDomain.ne']
        rfl
      _ = _ := by ring1
  calc
    _ = Point.Vector.scale
        ((positionDeterminant target last + positionDeterminant first target) /
          (positionDeterminant source last + positionDeterminant first source))
        (Point.Vector.scale
          ((positionDeterminant source last + positionDeterminant first source) / positionDeterminant first last)
          (Point.Affine.affineCombination (1 - parameter first last source) first
            (parameter first last source) last)) := congrArg _ firstRay.symm
    _ = Point.Vector.scale
        (((positionDeterminant target last + positionDeterminant first target) /
          (positionDeterminant source last + positionDeterminant first source)) *
          ((positionDeterminant source last + positionDeterminant first source) / positionDeterminant first last))
        (Point.Affine.affineCombination (1 - parameter first last source) first
          (parameter first last source) last) := Point.Vector.scale_scale _ _ _
    _ = Point.Vector.scale
        ((positionDeterminant target last + positionDeterminant first target) / positionDeterminant first last)
        (Point.Affine.affineCombination (1 - parameter first last source) first
          (parameter first last source) last) := congrArg (fun factor => Point.Vector.scale factor
            (Point.Affine.affineCombination (1 - parameter first last source) first
              (parameter first last source) last)) factors
    _ = Point.Vector.scale
        ((positionDeterminant target last + positionDeterminant first target) / positionDeterminant first last)
        (Point.Affine.affineCombination (1 - parameter first last target) first
          (parameter first last target) last) := congrArg (fun value => Point.Vector.scale
            ((positionDeterminant target last + positionDeterminant first target) / positionDeterminant first last)
            (Point.Affine.affineCombination (1 - value) first value last)) same
    _ = target := lastRay

end Purelib.Geometry.Plane.Sector

namespace Purelib.Geometry.Plane.Sector

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Point.Determinant (positionDeterminant)

/-- The actual half-open axis sector reads strict initial and weak terminal local coordinates. -/
theorem quadrant_coordinates (index : Quadrant) (vector : Point Rational) :
    Contains (Quadrant.axis index) (Quadrant.axis (Quadrant.next index)) vector ↔
      0 < (Quadrant.unrotate index vector).x ∧ 0 ≤ (Quadrant.unrotate index vector).y := by
  have first := Quadrant.unrotate_determinant index (Quadrant.axis index) vector
  have last := Quadrant.unrotate_determinant index vector (Quadrant.axis (Quadrant.next index))
  have firstAxis : Quadrant.unrotate index (Quadrant.axis index) = ⟨1, 0⟩ :=
    Quadrant.unrotate_rotate index ⟨1, 0⟩
  have lastAxis : Quadrant.unrotate index (Quadrant.axis (Quadrant.next index)) = ⟨0, 1⟩ :=
    (congrArg (Quadrant.unrotate index) (Quadrant.next_axis index)).trans
      (Quadrant.unrotate_rotate index ⟨0, 1⟩)
  rewrite [firstAxis] at first
  rewrite [lastAxis] at last
  have firstScalar : positionDeterminant (Quadrant.axis index) vector =
      (Quadrant.unrotate index vector).y := by
    have scalar : positionDeterminant (Quadrant.axis index) vector =
        (Quadrant.axis index).x * vector.y - (Quadrant.axis index).y * vector.x := by
      dsimp only [positionDeterminant]
      ring1
    exact scalar.trans (first.symm.trans (by ring1))
  have lastScalar : positionDeterminant vector (Quadrant.axis (Quadrant.next index)) =
      (Quadrant.unrotate index vector).x := by
    have scalar : positionDeterminant vector (Quadrant.axis (Quadrant.next index)) =
        vector.x * (Quadrant.axis (Quadrant.next index)).y -
          vector.y * (Quadrant.axis (Quadrant.next index)).x := by
      dsimp only [positionDeterminant]
      ring1
    exact scalar.trans (last.symm.trans (by ring1))
  change (0 ≤ positionDeterminant (Quadrant.axis index) vector ∧
    0 < positionDeterminant vector (Quadrant.axis (Quadrant.next index))) ↔ _
  rewrite [firstScalar, lastScalar]
  exact ⟨fun member => ⟨member.2, member.1⟩, fun member => ⟨member.2, member.1⟩⟩

/-- An original nonzero closed-quadrant choice supplies its actual half-open sector.

The same retained choice is used off its terminal axis. On that axis the
following quadrant includes the original ray; no ray is discarded or
assigned to both sectors. The original closed selector need not be replayed.
-/
def quadrant_of_closed (vector : Point Rational)
    (selected : { index : Quadrant // Quadrant.Contains index vector }) (nonzero : vector ≠ ⟨0, 0⟩) :
    { index : Quadrant // Contains (Quadrant.axis index) (Quadrant.axis (Quadrant.next index)) vector } :=
  if initial : 0 < (Quadrant.unrotate selected.val vector).x then
    ⟨selected.val, (quadrant_coordinates selected.val vector).mpr ⟨initial, selected.property.2⟩⟩
  else
    have onAxis : (Quadrant.unrotate selected.val vector).x = 0 :=
      Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct initial) selected.property.1
    have terminal : 0 < (Quadrant.unrotate selected.val vector).y := by
      have positive := Quadrant.radius_positive selected.val vector selected.property nonzero
      rewrite [onAxis] at positive
      exact positive.trans_eq (by ring1)
    have following : 0 ≤ -(Quadrant.unrotate selected.val vector).x := by
      rewrite [onAxis]
      decide
    ⟨Quadrant.next selected.val, (quadrant_coordinates (Quadrant.next selected.val) vector).mpr (by
      rewrite [Quadrant.unrotate_next]
      exact ⟨terminal, following⟩)⟩

/-- The constructor retains the original quadrant or its single required terminal-axis successor. -/
theorem quadrant_of_closed_index (vector : Point Rational)
    (selected : { index : Quadrant // Quadrant.Contains index vector }) (nonzero : vector ≠ ⟨0, 0⟩) :
    (quadrant_of_closed vector selected nonzero).val =
      if 0 < (Quadrant.unrotate selected.val vector).x then selected.val else Quadrant.next selected.val := by
  dsimp only [quadrant_of_closed]
  split <;> rfl

/-- An actual nonzero ray belongs to only one of the four half-open axis sectors, including every axis. -/
theorem quadrant_unique (first last : Quadrant) (vector : Point Rational)
    (firstContains : Contains (Quadrant.axis first) (Quadrant.axis (Quadrant.next first)) vector)
    (lastContains : Contains (Quadrant.axis last) (Quadrant.axis (Quadrant.next last)) vector) : first = last := by
  have before := (quadrant_coordinates first vector).mp firstContains
  have after := (quadrant_coordinates last vector).mp lastContains
  have nonzero : vector ≠ ⟨0, 0⟩ := by
    intro zero
    have original := (Quadrant.unrotate_eq_origin first vector).mpr zero
    exact before.1.ne' (congrArg Point.x original)
  rcases Quadrant.intersection_nonzero first last vector
      ⟨before.1.le, before.2⟩ ⟨after.1.le, after.2⟩ nonzero with same | forward | backward
  · exact same
  · have axis := Quadrant.intersection_forward first last vector forward
      ⟨before.1.le, before.2⟩ ⟨after.1.le, after.2⟩
    exact (before.1.ne' axis.1).elim
  · have axis := Quadrant.intersection_forward last first vector backward
      ⟨after.1.le, after.2⟩ ⟨before.1.le, before.2⟩
    exact (after.1.ne' axis.1).elim

end Purelib.Geometry.Plane.Sector

public section

namespace Purelib.Geometry.Plane.Sector

section

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Point.Determinant (positionDeterminant)

/-- A nonzero vector in a proper closed cone has a genuinely positive sum of its original determinant gates. -/
theorem closed_denominator_pos (first last vector : Point Rational)
    (orientation : 0 < positionDeterminant first last) (nonzero : vector ≠ ⟨0, 0⟩)
    (before : 0 ≤ positionDeterminant first vector) (after : 0 ≤ positionDeterminant vector last) :
    0 < positionDeterminant vector last + positionDeterminant first vector := by
  by_cases firstPositive : 0 < positionDeterminant first vector
  · exact Arithmetic.add_pos_of_nonneg_of_pos_direct after firstPositive
  · have firstZero := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct firstPositive) before
    by_cases lastPositive : 0 < positionDeterminant vector last
    · exact Arithmetic.add_pos_of_pos_of_nonneg_direct lastPositive before
    · have lastZero := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct lastPositive) after
      apply (nonzero _).elim
      apply Point.ext
      · apply Fraction.mul_left_cancel_of_nonzero orientation.ne'
        calc
          positionDeterminant first last * vector.x =
              positionDeterminant vector last * first.x + positionDeterminant first vector * last.x := by
            dsimp only [positionDeterminant]
            ring1
          _ = positionDeterminant first last * 0 := by rewrite [firstZero, lastZero]; ring1
      · apply Fraction.mul_left_cancel_of_nonzero orientation.ne'
        calc
          positionDeterminant first last * vector.y =
              positionDeterminant vector last * first.y + positionDeterminant first vector * last.y := by
            dsimp only [positionDeterminant]
            ring1
          _ = positionDeterminant first last * 0 := by rewrite [firstZero, lastZero]; ring1

/-- The terminal boundary of a proper closed cone is its positive original terminal ray.

The original nonzero vector and both genuine determinant gates exclude the
antipodal ray. The displayed finite rational factor retains both original
basis vectors and the tested vector; no coordinate slope is divided by.
-/
theorem closed_terminal_ray (first last vector : Point Rational)
    (orientation : 0 < positionDeterminant first last) (nonzero : vector ≠ ⟨0, 0⟩)
    (before : 0 ≤ positionDeterminant first vector) (terminal : positionDeterminant vector last = 0) :
    0 < positionDeterminant first vector / positionDeterminant first last ∧
      Point.Vector.scale (positionDeterminant first vector / positionDeterminant first last) last = vector := by
  have positive := closed_denominator_pos first last vector orientation nonzero before
    (terminal.symm ▸ Basic.le_refl 0)
  rewrite [terminal, zero_add] at positive
  have coordinate : parameter first last vector = 1 := by
    rewrite [parameter_original, terminal, zero_add, Fraction.Field.div_eq_mul_inv_direct]
    exact Fraction.Field.mul_inv_cancel _ positive.ne'
  have domain : positionDeterminant vector last + positionDeterminant first vector ≠ 0 := by
    rewrite [terminal, zero_add]
    exact positive.ne'
  have original := parameter_ray first last vector orientation.ne' domain
  have endpoint : Point.Affine.affineCombination (1 - (1 : Rational)) first 1 last = last := by
    apply Point.ext <;> dsimp only [Point.Affine.affineCombination] <;> ring1
  rewrite [terminal, zero_add, coordinate, endpoint] at original
  exact ⟨Field.div_pos_direct positive orientation, original⟩

/-- Positive original terminal-to-initial ray incidence assigns a closed terminal boundary to its actual successor. -/
theorem successor_contains (first last nextFirst nextLast vector : Point Rational) (factor : Rational)
    (orientation : 0 < positionDeterminant first last)
    (nextOrientation : 0 < positionDeterminant nextFirst nextLast)
    (factorPositive : 0 < factor) (joined : nextFirst = Point.Vector.scale factor last)
    (nonzero : vector ≠ ⟨0, 0⟩) (before : 0 ≤ positionDeterminant first vector)
    (terminal : positionDeterminant vector last = 0) : Contains nextFirst nextLast vector := by
  have ray := closed_terminal_ray first last vector orientation nonzero before terminal
  have initial : positionDeterminant nextFirst vector = 0 := by
    rewrite [joined, ← ray.2]
    dsimp only [Point.Vector.scale, positionDeterminant]
    ring1
  have scaled (amount : Rational) (left right : Point Rational) :
      positionDeterminant (Point.Vector.scale amount left) right = amount * positionDeterminant left right := by
    dsimp only [Point.Vector.scale, positionDeterminant]
    ring1
  have vectorReading : positionDeterminant vector nextLast =
      (positionDeterminant first vector / positionDeterminant first last) * positionDeterminant last nextLast :=
    (congrArg (fun point => positionDeterminant point nextLast) ray.2).symm.trans (scaled _ _ _)
  have nextReading : positionDeterminant nextFirst nextLast = factor * positionDeterminant last nextLast := by
    rewrite [joined]
    exact scaled _ _ _
  have product := Arithmetic.mul_pos_direct ray.1 nextOrientation
  have scalar : factor * positionDeterminant vector nextLast =
      (positionDeterminant first vector / positionDeterminant first last) *
        positionDeterminant nextFirst nextLast := by
    rewrite [vectorReading, nextReading]
    ring1
  rewrite [← scalar] at product
  exact ⟨initial.symm ▸ Basic.le_refl 0,
    Arithmetic.pos_of_mul_pos_right_direct product factorPositive.le⟩

/-- Adopt a selected original closed cone as its actual half-open occurrence or its positively joined successor.

The supplied selection is retained before any boundary test. A strict
terminal gate keeps its original occurrence. Otherwise the proper original
orientation and nonzero vector derive a positive terminal ray, which the
actual positive incidence sends to the successor's included initial ray.
Coverage, uniqueness and a full-star turn are not assumed or concluded.
-/
def ofClosed {Index : Type*} (first last : Index → Point Rational) (next : Index → Index)
    (factors : Index → Rational) (orientations : ∀ index, 0 < positionDeterminant (first index) (last index))
    (factorPositive : ∀ index, 0 < factors index)
    (joined : ∀ index, first (next index) = Point.Vector.scale (factors index) (last index))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (selected : { index : Index // 0 ≤ positionDeterminant (first index) vector ∧
      0 ≤ positionDeterminant vector (last index) }) :
    { index : Index // Contains (first index) (last index) vector } :=
  if strict : 0 < positionDeterminant vector (last selected.val) then
    ⟨selected.val, selected.property.1, strict⟩
  else
    ⟨next selected.val, successor_contains _ _ _ _ vector (factors selected.val)
      (orientations selected.val) (orientations (next selected.val)) (factorPositive selected.val)
      (joined selected.val) nonzero selected.property.1
      (Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct strict) selected.property.2)⟩

/-- The complete selector factory retains the original selected occurrence and exact original successor proof branch. -/
theorem ofClosed_original {Index : Type*} (first last : Index → Point Rational) (next : Index → Index)
    (factors : Index → Rational) (orientations : ∀ index, 0 < positionDeterminant (first index) (last index))
    (factorPositive : ∀ index, 0 < factors index)
    (joined : ∀ index, first (next index) = Point.Vector.scale (factors index) (last index))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (selected : { index : Index // 0 ≤ positionDeterminant (first index) vector ∧
      0 ≤ positionDeterminant vector (last index) }) :
    ofClosed first last next factors orientations factorPositive joined vector nonzero selected =
      if strict : 0 < positionDeterminant vector (last selected.val) then
        ⟨selected.val, selected.property.1, strict⟩
      else
        ⟨next selected.val, successor_contains _ _ _ _ vector (factors selected.val)
          (orientations selected.val) (orientations (next selected.val)) (factorPositive selected.val)
          (joined selected.val) nonzero selected.property.1
          (Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct strict) selected.property.2)⟩ := by rfl

/-- The selector changes no original occurrence except the actual successor of its excluded terminal boundary. -/
theorem ofClosed_index {Index : Type*} (first last : Index → Point Rational) (next : Index → Index)
    (factors : Index → Rational) (orientations : ∀ index, 0 < positionDeterminant (first index) (last index))
    (factorPositive : ∀ index, 0 < factors index)
    (joined : ∀ index, first (next index) = Point.Vector.scale (factors index) (last index))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (selected : { index : Index // 0 ≤ positionDeterminant (first index) vector ∧
      0 ≤ positionDeterminant vector (last index) }) :
    (ofClosed first last next factors orientations factorPositive joined vector nonzero selected).val =
      if 0 < positionDeterminant vector (last selected.val) then selected.val else next selected.val := by
  dsimp only [ofClosed]
  split <;> rfl

end

section

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Point
open Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric (Gram)

/-- A finite scalar step preserves a positive affine gate and leaves a zero gate to its positive derivative. -/
private def strictStep (gate derivative : Rational) : Rational :=
  if 0 < gate then min 1 (gate / (Fraction.abs derivative + 1)) else 1

/-- Every retained scalar step is strictly positive, including the weak-boundary branch. -/
private theorem strictStep_positive (gate derivative : Rational) : 0 < strictStep gate derivative := by
  dsimp only [strictStep]
  split
  · next positive =>
      apply Basic.lt_min
      · exact (by decide : (0 : Rational) < 1)
      · exact Field.div_pos_direct positive
          (Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.abs_nonneg_direct derivative) (by decide))
  · decide

/-- A genuinely positive finite step makes an admissible weak affine gate strict.

The zero-gate case uses its actual positive derivative. The positive-gate
case retains the explicit absolute derivative bound and its original finite
minimum, without a uniform-domain or continuity premise.
-/
private theorem strict_gate (gate derivative step : Rational) (nonnegative : 0 ≤ gate)
    (boundary : gate = 0 → 0 < derivative) (stepPositive : 0 < step)
    (bounded : step ≤ strictStep gate derivative) : 0 < gate + step * derivative := by
  by_cases positive : 0 < gate
  · have limit : step ≤ min 1 (gate / (Fraction.abs derivative + 1)) := by
      change step ≤ (if 0 < gate then min 1 (gate / (Fraction.abs derivative + 1)) else 1) at bounded
      rewrite [ite_eq_left positive] at bounded
      exact bounded
    have cost := Arithmetic.abs_nonneg_direct derivative
    have below := (Arithmetic.mul_le_mul_of_nonneg_left_direct limit cost).trans_lt
      (Field.mul_min_one_div_lt cost positive)
    have original : -derivative ≤ Fraction.abs derivative := Basic.le_max_right derivative (-derivative)
    have lower := Arithmetic.neg_le_neg_direct original
    rewrite [neg_neg] at lower
    have translated := Arithmetic.add_le_add_direct (Basic.le_refl gate)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct lower stepPositive.le)
    have scalar : gate + step * (-Fraction.abs derivative) = gate - Fraction.abs derivative * step := by ring1
    rewrite [scalar] at translated
    exact (Arithmetic.sub_pos_direct below).trans_le translated
  · have zero := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct positive) nonnegative
    rewrite [zero, zero_add]
    exact Arithmetic.mul_pos_direct stepPositive (boundary zero)

/-- Compute the positive finite step bound for the two original sector gates along the tested ray's quarter turn. -/
def interiorStep (first last vector : Point Rational) : Rational :=
  let quarter := Quadrant.rotate 1 vector
  min (strictStep (positionDeterminant first vector) (positionDeterminant first quarter))
    (strictStep (positionDeterminant vector last) (positionDeterminant quarter last))

/-- The complete step reads the original two gate values and both actual quarter-turn derivatives. -/
theorem interiorStep_original (first last vector : Point Rational) : interiorStep first last vector =
    let quarter := Quadrant.rotate 1 vector
    min (if 0 < positionDeterminant first vector then
      min 1 (positionDeterminant first vector / (Fraction.abs (positionDeterminant first quarter) + 1)) else 1)
      (if 0 < positionDeterminant vector last then
        min 1 (positionDeterminant vector last / (Fraction.abs (positionDeterminant quarter last) + 1))
      else 1) := by rfl

/-- The same finite step is always positive; geometric strictness still requires the original sector evidence. -/
theorem interiorStep_positive (first last vector : Point Rational) : 0 < interiorStep first last vector :=
  Basic.lt_min (strictStep_positive _ _) (strictStep_positive _ _)

/-- Every positive bounded quarter-turn perturbation enters the original proper sector's strict interior. -/
private theorem perturb_interior (first last vector : Point Rational)
    (orientation : 0 < positionDeterminant first last) (inside : Contains first last vector)
    (step : Rational) (stepPositive : 0 < step) (bounded : step ≤ interiorStep first last vector) :
    0 < positionDeterminant first (Affine.affineCombination 1 vector step (Quadrant.rotate 1 vector)) ∧
      0 < positionDeterminant (Affine.affineCombination 1 vector step (Quadrant.rotate 1 vector)) last := by
  have firstDerivative (zero : positionDeterminant first vector = 0) :
      0 < positionDeterminant first (Quadrant.rotate 1 vector) := by
    let standard := Gram.ofCoefficients (1 : Rational) 0 1
    have positive : standard.Positive := by
      constructor
      · change (0 : Rational) < 1
        decide
      · change (0 : Rational) < 1 * 1 - 0 * 0
        decide
    have original := (initial_ray_iff standard positive first last vector orientation zero).mpr inside.2
    have scalar : standard.pairing first vector = positionDeterminant first (Quadrant.rotate 1 vector) := by
      change 1 * first.x * vector.x + 0 * first.x * vector.y +
        0 * first.y * vector.x + 1 * first.y * vector.y = first.x * vector.x - (-vector.y) * first.y
      ring1
    exact scalar ▸ original
  have lastDerivative (zero : positionDeterminant vector last = 0) :
      0 < positionDeterminant (Quadrant.rotate 1 vector) last := (inside.2.ne' zero).elim
  have before := strict_gate _ _ step inside.1 firstDerivative stepPositive
    (Basic.le_trans _ _ _ bounded (Basic.min_le_left _ _))
  have after := strict_gate _ _ step inside.2.le lastDerivative stepPositive
    (Basic.le_trans _ _ _ bounded (Basic.min_le_right _ _))
  have firstReading : positionDeterminant first
      (Affine.affineCombination 1 vector step (Quadrant.rotate 1 vector)) =
        positionDeterminant first vector + step * positionDeterminant first (Quadrant.rotate 1 vector) := by
    dsimp only [Affine.affineCombination, positionDeterminant]
    ring1
  have lastReading : positionDeterminant
      (Affine.affineCombination 1 vector step (Quadrant.rotate 1 vector)) last =
        positionDeterminant vector last + step * positionDeterminant (Quadrant.rotate 1 vector) last := by
    dsimp only [Affine.affineCombination, positionDeterminant]
    ring1
  exact ⟨firstReading.symm ▸ before, lastReading.symm ▸ after⟩

/-- Perturb the original overlap vector by the retained minimum of its two sector step bounds. -/
def interiorPoint (first last otherFirst otherLast vector : Point Rational) : Point Rational :=
  let step := min (interiorStep first last vector) (interiorStep otherFirst otherLast vector)
  Affine.affineCombination 1 vector step (Quadrant.rotate 1 vector)

/-- The interior point retains all four original rays and the same explicit finite quarter-turn step. -/
theorem interiorPoint_original (first last otherFirst otherLast vector : Point Rational) :
    interiorPoint first last otherFirst otherLast vector =
      let step := min (interiorStep first last vector) (interiorStep otherFirst otherLast vector)
      Affine.affineCombination 1 vector step (Quadrant.rotate 1 vector) := by rfl

/-- Actual half-open overlap of two proper sectors gives the displayed point strictly inside both.

Either original initial gate may be zero. Its actual proper orientation and
strict terminal gate make the quarter-turn derivative positive. The finite
bounds protect every already strict gate, retaining the same four rays.
-/
theorem interiorPoint_strict (first last otherFirst otherLast vector : Point Rational)
    (orientation : 0 < positionDeterminant first last)
    (otherOrientation : 0 < positionDeterminant otherFirst otherLast)
    (inside : Contains first last vector) (otherInside : Contains otherFirst otherLast vector) :
    let point := interiorPoint first last otherFirst otherLast vector
    (0 < positionDeterminant first point ∧ 0 < positionDeterminant point last) ∧
      (0 < positionDeterminant otherFirst point ∧ 0 < positionDeterminant point otherLast) :=
  let positive := Basic.lt_min (interiorStep_positive first last vector)
    (interiorStep_positive otherFirst otherLast vector)
  ⟨perturb_interior first last vector orientation inside _ positive (Basic.min_le_left _ _),
    perturb_interior otherFirst otherLast vector otherOrientation otherInside _ positive (Basic.min_le_right _ _)⟩

/-- Construct a strict-overlap witness from the original rays and half-open evidence. -/
def interiorOfOverlap (first last otherFirst otherLast vector : Point Rational)
    (orientation : 0 < positionDeterminant first last)
    (otherOrientation : 0 < positionDeterminant otherFirst otherLast)
    (inside : Contains first last vector) (otherInside : Contains otherFirst otherLast vector) :
    { point : Point Rational //
      (0 < positionDeterminant first point ∧ 0 < positionDeterminant point last) ∧
        (0 < positionDeterminant otherFirst point ∧ 0 < positionDeterminant point otherLast) } :=
  ⟨interiorPoint first last otherFirst otherLast vector,
    interiorPoint_strict first last otherFirst otherLast vector orientation otherOrientation inside otherInside⟩

/-- The complete factory retains exactly the displayed original point and its genuine strict gate certificate. -/
theorem interiorOfOverlap_original (first last otherFirst otherLast vector : Point Rational)
    (orientation : 0 < positionDeterminant first last)
    (otherOrientation : 0 < positionDeterminant otherFirst otherLast)
    (inside : Contains first last vector) (otherInside : Contains otherFirst otherLast vector) :
    interiorOfOverlap first last otherFirst otherLast vector orientation otherOrientation inside otherInside =
      ⟨interiorPoint first last otherFirst otherLast vector,
        interiorPoint_strict first last otherFirst otherLast vector orientation otherOrientation
          inside otherInside⟩ := by
  rfl

/-- Independently disjoint strict interiors imply disjoint original half-open proper sectors.

The contradiction uses the explicit positive finite perturbation of the
actual overlap vector. No full turn, sector count or global coverage is
supplied or derived by this local nonoverlap implication.
-/
theorem disjoint_of_interiors_disjoint (first last otherFirst otherLast : Point Rational)
    (orientation : 0 < positionDeterminant first last)
    (otherOrientation : 0 < positionDeterminant otherFirst otherLast)
    (separated : ∀ point : Point Rational,
      ¬ ((0 < positionDeterminant first point ∧ 0 < positionDeterminant point last) ∧
        (0 < positionDeterminant otherFirst point ∧ 0 < positionDeterminant point otherLast))) :
    ∀ vector : Point Rational, ¬ (Contains first last vector ∧ Contains otherFirst otherLast vector) := by
  intro vector overlap
  let actual := interiorOfOverlap first last otherFirst otherLast vector
    orientation otherOrientation overlap.1 overlap.2
  exact separated actual.val actual.property

end

end Purelib.Geometry.Plane.Sector

public section

namespace Purelib.Geometry.Plane.Sector

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Metric (Gram)
open Point.Determinant (positionDeterminant)

/-- An actual positive intermediate ray splits the half-open metric half-plane into two original sectors.

The initial ray is included and its opposite is excluded. The first sector
excludes the shared intermediate ray and the second includes it, including
all boundary and zero-vector cases.
-/
theorem split_halfTurn (form : Gram Rational) (positive : form.Positive)
    (first middle vector : Point Rational) (orientation : 0 < positionDeterminant first middle) :
    HalfTurnContains form first vector ↔
      Contains first middle vector ∨ Contains middle ⟨-first.x, -first.y⟩ vector := by
  have firstCut : 0 < positionDeterminant middle ⟨middle.x - first.x, middle.y - first.y⟩ := by
    have same : positionDeterminant middle ⟨middle.x - first.x, middle.y - first.y⟩ =
        positionDeterminant first middle := by
      dsimp only [positionDeterminant]
      ring1
    exact same.symm ▸ orientation
  have lastCut : 0 < positionDeterminant ⟨middle.x - first.x, middle.y - first.y⟩
      ⟨-first.x, -first.y⟩ := by
    have same : positionDeterminant ⟨middle.x - first.x, middle.y - first.y⟩ ⟨-first.x, -first.y⟩ =
        positionDeterminant first middle := by
      dsimp only [positionDeterminant]
      ring1
    exact same.symm ▸ orientation
  have whole : 0 < positionDeterminant middle ⟨-first.x, -first.y⟩ := by
    have same : positionDeterminant middle ⟨-first.x, -first.y⟩ = positionDeterminant first middle := by
      dsimp only [positionDeterminant]
      ring1
    exact same.symm ▸ orientation
  have merged := split middle ⟨middle.x - first.x, middle.y - first.y⟩ ⟨-first.x, -first.y⟩ vector
    firstCut lastCut whole
  have original := triangle_partition form positive first middle vector orientation
  constructor
  · intro inside
    rcases original.mp inside with first | remaining
    · exact .inl first
    · exact .inr (merged.mpr remaining)
  · intro inside
    rcases inside with first | remaining
    · exact original.mpr (.inl first)
    · exact original.mpr (.inr (merged.mp remaining))

end Purelib.Geometry.Plane.Sector

end

public section

namespace Purelib.Geometry.Plane.Sector

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Point.Vector (opposite)
open Point.Determinant (positionDeterminant)

/-- The zero vector belongs to no original metric half-plane. -/
private theorem halfTurn_zero (form : Gram Rational) (first : Point Rational) :
    ¬ HalfTurnContains form first ⟨0, 0⟩ := by
  have determinant : positionDeterminant first ⟨0, 0⟩ = 0 := by
    dsimp only [positionDeterminant]
    ring1
  have pairing : form.pairing first ⟨0, 0⟩ = 0 := by
    dsimp only [Gram.pairing]
    ring1
  intro inside
  rcases inside with strict | ⟨_, strict⟩
  · rewrite [determinant] at strict
    exact strict.false
  · rewrite [pairing] at strict
    exact strict.false

/-- The two actual opposite half-open metric half-planes cover exactly the nonzero vectors.

The same original nonzero initial ray and positive Gram form determine
both halves. Their normalized directions are opposite, and the original
half-open directional cut supplies coverage with both axis conventions.
-/
theorem halfTurn_partition (form : Gram Rational) (positive : form.Positive) (first vector : Point Rational)
    (firstNonzero : first ≠ ⟨0, 0⟩) :
    (HalfTurnContains form first vector ∨ HalfTurnContains form (opposite first) vector) ↔
      vector ≠ ⟨0, 0⟩ := by
  constructor
  · intro inside zero
    rcases inside with initial | terminal
    · exact halfTurn_zero form first (zero ▸ initial)
    · exact halfTurn_zero form (opposite first) (zero ▸ terminal)
  · intro vectorNonzero
    have oppositeNonzero : opposite first ≠ ⟨0, 0⟩ := by
      intro zero
      have twice := congrArg opposite zero
      rewrite [Point.Vector.opposite_opposite] at twice
      exact firstNonzero twice
    let reading := form.direction positive first vector firstNonzero vectorNonzero
    by_cases selected : reading.Upper
    · exact .inl ((form.direction_upper positive first vector firstNonzero vectorNonzero).mp selected)
    · apply Or.inr
      apply (form.direction_upper positive (opposite first) vector oppositeNonzero vectorNonzero).mp
      rewrite [form.direction_opposite_left positive first vector firstNonzero oppositeNonzero vectorNonzero]
      exact (Direction.upper_opposite_iff reading).mpr selected

/-- No original vector belongs to both actual opposite half-open metric half-planes.

The original cut includes the initial axis and excludes its opposite. The
same nonzero-vector witness is derived from membership before normalizing;
no new direction, fan or coverage certificate is supplied as input.
-/
theorem halfTurn_disjoint (form : Gram Rational) (positive : form.Positive) (first vector : Point Rational)
    (firstNonzero : first ≠ ⟨0, 0⟩) :
    ¬ (HalfTurnContains form first vector ∧ HalfTurnContains form (opposite first) vector) := by
  intro both
  have vectorNonzero : vector ≠ ⟨0, 0⟩ := by
    intro zero
    exact halfTurn_zero form first (zero ▸ both.1)
  have oppositeNonzero : opposite first ≠ ⟨0, 0⟩ := by
    intro zero
    have twice := congrArg opposite zero
    rewrite [Point.Vector.opposite_opposite] at twice
    exact firstNonzero twice
  let reading := form.direction positive first vector firstNonzero vectorNonzero
  have initial : reading.Upper :=
    (form.direction_upper positive first vector firstNonzero vectorNonzero).mpr both.1
  have terminal :=
    (form.direction_upper positive (opposite first) vector oppositeNonzero vectorNonzero).mpr both.2
  rewrite [form.direction_opposite_left positive first vector firstNonzero oppositeNonzero vectorNonzero] at terminal
  exact (Direction.upper_opposite_iff reading).mp terminal initial

end Purelib.Geometry.Plane.Sector

end

public section

namespace Purelib.Geometry.Plane.Sector

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Point.Determinant (positionDeterminant)
open Point.Vector (scale)

/-- An original selected occurrence with its two closed determinant gates. -/
abbrev ClosedSelection {Index : Type*} (first last : Index → Point Rational) (vector : Point Rational) : Type _ :=
  { index : Index // 0 ≤ positionDeterminant (first index) vector ∧ 0 ≤ positionDeterminant vector (last index) }

/-- An original half-open occurrence or a positive factor of the same retained final ray. -/
abbrev OpenSelection {Index : Type*} (first last : Index → Point Rational)
    (terminal : Index) (vector : Point Rational) : Type _ :=
  Sum { index : Index // Contains (first index) (last index) vector }
    { factor : Rational // 0 < factor ∧ scale factor (last terminal) = vector }

variable {Index : Type*} (first last : Index → Point Rational) (next : Index → Option Index)
  (factors : Index → Rational) (terminal : Index)
  (orientations : ∀ index, 0 < positionDeterminant (first index) (last index))
  (factorPositive : ∀ index following, next index = some following → 0 < factors index)
  (joined : ∀ index following, next index = some following → first following = scale (factors index) (last index))
  (ends : ∀ index, next index = none → index = terminal)
  (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) (selected : ClosedSelection first last vector)

/-- Adopt an already retained partial successor at a genuine closed terminal gate.

The saved Option keeps its exact original lookup equation. A real next
occurrence consumes its positive ray incidence; None derives the explicit
positive factor of the original final ray. No successor or factor lookup
is executed by this adopter.
-/
def ofClosedSuccessor (terminalGate : positionDeterminant vector (last selected.val) = 0)
    (saved : { value : Option Index // value = next selected.val }) : OpenSelection first last terminal vector := by
  rcases saved with ⟨value, original⟩
  cases value with
  | none =>
      let amount := positionDeterminant (first selected.val) vector /
        positionDeterminant (first selected.val) (last selected.val)
      have ray := closed_terminal_ray (first selected.val) (last selected.val) vector
        (orientations selected.val) nonzero selected.property.1 terminalGate
      exact .inr ⟨amount, ray.1,
        (congrArg (fun index => scale amount (last index)) (ends selected.val original.symm).symm).trans ray.2⟩
  | some following =>
      exact .inl ⟨following, successor_contains (first selected.val) (last selected.val)
        (first following) (last following) vector (factors selected.val)
        (orientations selected.val) (orientations following)
        (factorPositive selected.val following original.symm) (joined selected.val following original.symm)
        nonzero selected.property.1 terminalGate⟩

/-- The complete cached-successor factory retains both original Option branches and the genuine final-ray factor. -/
theorem ofClosedSuccessor_factory (terminalGate : positionDeterminant vector (last selected.val) = 0)
    (saved : { value : Option Index // value = next selected.val }) :
    ofClosedSuccessor first last next factors terminal orientations factorPositive joined ends vector nonzero
      selected terminalGate saved =
      Option.recOn
        (motive := fun value : Option Index => value = next selected.val → OpenSelection first last terminal vector)
        saved.val
        (fun original =>
          let amount := positionDeterminant (first selected.val) vector /
            positionDeterminant (first selected.val) (last selected.val)
          let ray := closed_terminal_ray (first selected.val) (last selected.val) vector
            (orientations selected.val) nonzero selected.property.1 terminalGate
          .inr ⟨amount, ray.1,
            (congrArg (fun index => scale amount (last index)) (ends selected.val original.symm).symm).trans ray.2⟩)
        (fun following original =>
          .inl ⟨following, successor_contains (first selected.val) (last selected.val)
            (first following) (last following) vector (factors selected.val)
            (orientations selected.val) (orientations following)
            (factorPositive selected.val following original.symm) (joined selected.val following original.symm)
            nonzero selected.property.1 terminalGate⟩) saved.property := by
  rcases saved with ⟨value, original⟩
  cases value <;> rfl

/-- A cached internal successor adopts its complete same original angular occurrence and ray-incidence proof. -/
theorem ofClosedSuccessor_some (terminalGate : positionDeterminant vector (last selected.val) = 0)
    (following : Index) (original : next selected.val = some following) :
    ofClosedSuccessor first last next factors terminal orientations factorPositive joined ends vector nonzero
      selected terminalGate ⟨some following, original.symm⟩ =
      .inl ⟨following, successor_contains (first selected.val) (last selected.val)
        (first following) (last following) vector (factors selected.val)
        (orientations selected.val) (orientations following)
        (factorPositive selected.val following original) (joined selected.val following original)
        nonzero selected.property.1 terminalGate⟩ := by rfl

/-- A cached final endpoint retains the explicit positive factor of the original selected final ray. -/
theorem ofClosedSuccessor_none (terminalGate : positionDeterminant vector (last selected.val) = 0)
    (original : next selected.val = none) :
    ofClosedSuccessor first last next factors terminal orientations factorPositive joined ends vector nonzero
      selected terminalGate ⟨none, original.symm⟩ =
      let amount := positionDeterminant (first selected.val) vector /
        positionDeterminant (first selected.val) (last selected.val)
      let ray := closed_terminal_ray (first selected.val) (last selected.val) vector
        (orientations selected.val) nonzero selected.property.1 terminalGate
      .inr ⟨amount, ray.1,
        (congrArg (fun index => scale amount (last index)) (ends selected.val original).symm).trans ray.2⟩ := by rfl

/-- The angular index is the saved next occurrence; None remains the distinct final endpoint. -/
theorem ofClosedSuccessor_index (terminalGate : positionDeterminant vector (last selected.val) = 0)
    (saved : { value : Option Index // value = next selected.val }) :
    Sum.elim (fun chosen => some chosen.val) (fun _ => none)
      (ofClosedSuccessor first last next factors terminal orientations factorPositive joined ends vector nonzero
        selected terminalGate saved) = saved.val := by
  rcases saved with ⟨value, original⟩
  cases value <;> rfl

/-- Adopt a saved closed occurrence along its original partial successor, preserving the actual final endpoint.

A strict terminal gate retains its occurrence without reading the
successor. Only a genuine internal seam uses its retained positive ray
incidence. At the final occurrence, the original nonzero closed vector
supplies its explicit positive terminal factor. No cyclic next, coverage,
uniqueness, opening or charge is assumed or constructed.
-/
def ofClosedPath : OpenSelection first last terminal vector :=
  if strict : 0 < positionDeterminant vector (last selected.val) then
    .inl ⟨selected.val, selected.property.1, strict⟩
  else
    ofClosedSuccessor first last next factors terminal orientations factorPositive joined ends vector nonzero
      selected (Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct strict) selected.property.2)
      ⟨next selected.val, rfl⟩

/-- The complete path factory retains its strict branch and reads its original partial successor only when needed. -/
theorem ofClosedPath_factory :
    ofClosedPath first last next factors terminal orientations factorPositive joined ends vector nonzero selected =
      if strict : 0 < positionDeterminant vector (last selected.val) then
        .inl ⟨selected.val, selected.property.1, strict⟩
      else
        ofClosedSuccessor first last next factors terminal orientations factorPositive joined ends vector nonzero
          selected (Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct strict) selected.property.2)
          ⟨next selected.val, rfl⟩ := by rfl

/-- A strict terminal gate adopts the same complete original half-open occurrence. -/
theorem ofClosedPath_strict (strict : 0 < positionDeterminant vector (last selected.val)) :
    ofClosedPath first last next factors terminal orientations factorPositive joined ends vector nonzero selected =
      .inl ⟨selected.val, selected.property.1, strict⟩ := by
  dsimp only [ofClosedPath]
  rewrite [dite_eq_left strict]
  rfl

/-- An internal terminal seam adopts its actual partial successor and retained positive incidence. -/
theorem ofClosedPath_some (strict : ¬ 0 < positionDeterminant vector (last selected.val))
    (following : Index) (original : next selected.val = some following) :
    ofClosedPath first last next factors terminal orientations factorPositive joined ends vector nonzero selected =
      .inl ⟨following, successor_contains (first selected.val) (last selected.val)
        (first following) (last following) vector (factors selected.val)
        (orientations selected.val) (orientations following)
        (factorPositive selected.val following original) (joined selected.val following original)
        nonzero selected.property.1
        (Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct strict) selected.property.2)⟩ := by
  dsimp only [ofClosedPath]
  rewrite [dite_eq_right strict]
  have same : (⟨next selected.val, rfl⟩ : { value : Option Index // value = next selected.val }) =
      ⟨some following, original.symm⟩ := Subtype.ext original
  exact (congrArg (ofClosedSuccessor first last next factors terminal orientations factorPositive joined ends
    vector nonzero selected _) same).trans
      (ofClosedSuccessor_some first last next factors terminal orientations factorPositive joined ends
        vector nonzero selected _ following original)

/-- A final terminal seam retains its positive original ray factor rather than inventing a cyclic successor. -/
theorem ofClosedPath_none (strict : ¬ 0 < positionDeterminant vector (last selected.val))
    (original : next selected.val = none) :
    ofClosedPath first last next factors terminal orientations factorPositive joined ends vector nonzero selected =
      let amount := positionDeterminant (first selected.val) vector /
        positionDeterminant (first selected.val) (last selected.val)
      let ray := closed_terminal_ray (first selected.val) (last selected.val) vector
        (orientations selected.val) nonzero selected.property.1
        (Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct strict) selected.property.2)
      .inr ⟨amount, ray.1,
        (congrArg (fun index => scale amount (last index)) (ends selected.val original).symm).trans ray.2⟩ := by
  dsimp only [ofClosedPath]
  rewrite [dite_eq_right strict]
  have same : (⟨next selected.val, rfl⟩ : { value : Option Index // value = next selected.val }) =
      ⟨none, original.symm⟩ := Subtype.ext original
  exact (congrArg (ofClosedSuccessor first last next factors terminal orientations factorPositive joined ends
    vector nonzero selected _) same).trans
      (ofClosedSuccessor_none first last next factors terminal orientations factorPositive joined ends
        vector nonzero selected _ original)

/-- The angular index is the original selected occurrence or its actual partial successor.

The final endpoint is represented by None, keeping it distinct from every
half-open angular occurrence and preserving the same original indices.
-/
theorem ofClosedPath_index :
    Sum.elim (fun chosen => some chosen.val) (fun _ => none)
      (ofClosedPath first last next factors terminal orientations factorPositive joined ends vector nonzero selected) =
        if 0 < positionDeterminant vector (last selected.val) then some selected.val else next selected.val := by
  dsimp only [ofClosedPath]
  split
  · rfl
  · exact ofClosedSuccessor_index first last next factors terminal orientations factorPositive joined ends
      vector nonzero selected _ ⟨next selected.val, rfl⟩

end Purelib.Geometry.Plane.Sector

end

public section

namespace Purelib.Geometry.Plane.Sector

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Point.Determinant (positionDeterminant)

/-- Two strict cone realizations in independently disjoint physical interiors separate the original half-open sectors.

Both certified budgets concern the same host ray at the same direction.
Half their positive minimum supplies one point in both physical interiors.
The original proper-sector perturbation handles weak initial gates and
excluded terminal rays without changing the four bounding rays.
-/
theorem disjoint_of_short_rays {Ambient : Type*}
    (first last otherFirst otherLast : Point Rational)
    (orientation : 0 < positionDeterminant first last)
    (otherOrientation : 0 < positionDeterminant otherFirst otherLast)
    (ray : Point Rational → Rational → Ambient) (firstInterior lastInterior : Ambient → Prop)
    (firstRadius lastRadius : Point Rational → Rational)
    (firstPositive : ∀ direction,
      0 < positionDeterminant first direction ∧ 0 < positionDeterminant direction last →
      0 < firstRadius direction)
    (lastPositive : ∀ direction,
      0 < positionDeterminant otherFirst direction ∧ 0 < positionDeterminant direction otherLast →
      0 < lastRadius direction)
    (firstInside : ∀ direction,
      0 < positionDeterminant first direction ∧ 0 < positionDeterminant direction last →
      ∀ time, 0 < time → time < firstRadius direction → firstInterior (ray direction time))
    (lastInside : ∀ direction,
      0 < positionDeterminant otherFirst direction ∧ 0 < positionDeterminant direction otherLast →
      ∀ time, 0 < time → time < lastRadius direction → lastInterior (ray direction time))
    (separated : ∀ point, ¬ (firstInterior point ∧ lastInterior point)) :
    ∀ direction, ¬ (Contains first last direction ∧ Contains otherFirst otherLast direction) := by
  apply disjoint_of_interiors_disjoint first last otherFirst otherLast orientation otherOrientation
  intro direction overlap
  let radius := min (firstRadius direction) (lastRadius direction)
  let time := radius / 2
  have radiusPositive : 0 < radius := Basic.lt_min
    (firstPositive direction overlap.1) (lastPositive direction overlap.2)
  have positive : 0 < time := Field.div_pos_direct radiusPositive (by decide)
  have bounded : time < radius := by
    apply (Field.div_lt_iff_pos (by decide : (0 : Rational) < 2)).mpr
    have translated := Arithmetic.add_lt_add_left_direct radiusPositive radius
    exact (show radius = radius + 0 by ring1).trans_lt (translated.trans_eq (by ring1))
  exact separated (ray direction time)
    ⟨firstInside direction overlap.1 time positive (bounded.trans_le (Basic.min_le_left _ _)),
      lastInside direction overlap.2 time positive (bounded.trans_le (Basic.min_le_right _ _))⟩

end Purelib.Geometry.Plane.Sector

end
