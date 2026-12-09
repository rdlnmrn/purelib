module
import Purelib.Data.Rat.Fraction.Field

public import Purelib.Geometry.Space.Sphere.Stereographic.Transition
public import Purelib.Geometry.Surfaces.Atlas
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Original sphere chart inverses and constructive hemisphere coverage

The original ambient vector and unit-quadrance evidence supply actual inverse
coordinates and denominator witnesses. A certified sum selects one retained
inverse-coordinate point in a hemisphere disk; it introduces no second
sphere-point owner or radial inverse.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry
open Purelib.Geometry.Surfaces.Atlas (Chart)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The primary chart's actual inverse coordinates retain the original ambient coordinate order. -/
@[expose] def inverse (ambient : Vector3 Rational) : Point Rational :=
  ⟨ambient.t / (1 - ambient.s), ambient.r / (1 - ambient.s)⟩

/-- Excluding the original north pole gives the actual inverse-coordinate denominator witness. -/
theorem inverse_denominator (ambient : Vector3 Rational) (domain : ambient.s ≠ 1) : 1 - ambient.s ≠ 0 := by
  intro zero
  have value : ambient.s = 1 := by
    calc
      ambient.s = (1 - ambient.s) + ambient.s := by rewrite [zero]; ring1
      _ = 1 := by ring1
  exact domain value

/-- The original unit-quadrance equation factors its horizontal squared radius by its two pole denominators. -/
private theorem unit_factor (ambient : Vector3 Rational) (unit : ambient.quadrance = 1) :
    ambient.t * ambient.t + ambient.r * ambient.r = (1 - ambient.s) * (1 + ambient.s) := by
  change ambient.t * ambient.t + ambient.r * ambient.r + ambient.s * ambient.s = 1 at unit
  calc
    _ = (ambient.t * ambient.t + ambient.r * ambient.r + ambient.s * ambient.s) - ambient.s * ambient.s := by
      ring1
    _ = 1 - ambient.s * ambient.s := congrArg (fun value : Rational => value - ambient.s * ambient.s) unit
    _ = _ := by ring1

/-- The actual inverse point's original squared-radius reading has the corresponding original pole scale. -/
theorem inverse_radius_mul (ambient : Vector3 Rational) (unit : ambient.quadrance = 1)
    (domain : ambient.s ≠ 1) :
    radiusSquared.eval (Point.environment (inverse ambient)) * (1 - ambient.s) = 1 + ambient.s := by
  have cancel := Fraction.Field.mul_inv_cancel _ (inverse_denominator ambient domain)
  rewrite [radiusSquared_eval]
  dsimp only [inverse]
  calc
    _ = (ambient.t * ambient.t + ambient.r * ambient.r) *
        ((1 - ambient.s)⁻¹ * (1 - ambient.s)⁻¹) * (1 - ambient.s) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = ((1 - ambient.s) * (1 - ambient.s)⁻¹) *
        ((1 - ambient.s) * (1 - ambient.s)⁻¹) * (1 + ambient.s) := by
      rewrite [unit_factor ambient unit]
      ring1
    _ = _ := by rewrite [cancel]; ring1

/-- The retained primary-chart denominator at the actual inverse point has scalar pole product two. -/
theorem inverse_chart_denominator (ambient : Vector3 Rational) (unit : ambient.quadrance = 1)
    (domain : ambient.s ≠ 1) :
    denominator.eval (Point.environment (inverse ambient)) * (1 - ambient.s) = 2 := by
  have radius := inverse_radius_mul ambient unit domain
  have original : denominator.eval (Point.environment (inverse ambient)) =
      1 + radiusSquared.eval (Point.environment (inverse ambient)) := by
    rewrite [denominator_eval, radiusSquared_eval]
    ring1
  rewrite [original]
  calc
    _ = (1 - ambient.s) + radiusSquared.eval (Point.environment (inverse ambient)) * (1 - ambient.s) := by ring1
    _ = _ := by rewrite [radius]; ring1

/-- A retained quotient with the same nonzero scale and doubled numerator reading recovers its original scalar. -/
private theorem quotientReadback (numerator denominator scale value : Rational)
    (denominatorNonzero : denominator ≠ 0) (scaleNonzero : scale ≠ 0)
    (denominator_eq : denominator * scale = 2) (numerator_eq : numerator * scale = 2 * value) :
    numerator / denominator = value := by
  apply Fraction.Field.mul_right_cancel_of_ne denominatorNonzero
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ denominatorNonzero]
  apply Fraction.Field.mul_right_cancel_of_ne scaleNonzero
  calc
    _ = 2 * value := numerator_eq
    _ = value * (denominator * scale) := by rewrite [denominator_eq]; ring1
    _ = _ := by ring1

/-- The primary chart at the actual original inverse coordinates recovers the same ambient unit vector.

The unit equation gives the inverse point's radius and denominator scales.
Their actual quotient readbacks recover all three original ambient entries,
using the original excluded-pole denominator evidence.
-/
theorem position_inverse (ambient : Vector3 Rational) (unit : ambient.quadrance = 1)
    (domain : ambient.s ≠ 1) : position (inverse ambient) = ambient := by
  have nonzero := inverse_denominator ambient domain
  have denominators := inverse_chart_denominator ambient unit domain
  have radius := inverse_radius_mul ambient unit domain
  have reading : position (inverse ambient) =
      ⟨2 * (inverse ambient).x / denominator.eval (Point.environment (inverse ambient)),
        2 * (inverse ambient).y / denominator.eval (Point.environment (inverse ambient)),
        (radiusSquared.eval (Point.environment (inverse ambient)) - 1) /
          denominator.eval (Point.environment (inverse ambient))⟩ := by
    rewrite [position_readback, denominator_eval, radiusSquared_eval]
    rfl
  rewrite [reading]
  apply Vector3.ext
  · apply quotientReadback _ _ _ _ (denominator_positive (inverse ambient)).ne' nonzero denominators
    dsimp only [inverse]
    calc
      _ = 2 * ((ambient.t / (1 - ambient.s)) * (1 - ambient.s)) := by ring1
      _ = _ := congrArg (fun value : Rational => 2 * value) (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero)
  · apply quotientReadback _ _ _ _ (denominator_positive (inverse ambient)).ne' nonzero denominators
    dsimp only [inverse]
    calc
      _ = 2 * ((ambient.r / (1 - ambient.s)) * (1 - ambient.s)) := by ring1
      _ = _ := congrArg (fun value : Rational => 2 * value) (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero)
  · apply quotientReadback _ _ _ _ (denominator_positive (inverse ambient)).ne' nonzero denominators
    calc
      _ = radiusSquared.eval (Point.environment (inverse ambient)) * (1 - ambient.s) - (1 - ambient.s) := by ring1
      _ = _ := by rewrite [radius]; ring1

/-- The original chart position's missing-pole denominator has product two with its same retained chart denominator. -/
theorem position_pole_product (point : Point Rational) :
    (1 - (position point).s) * denominator.eval (Point.environment point) = 2 := by
  have nonzero := (denominator_positive point).ne'
  rewrite [position_readback, denominator_eval]
  have numerator := Fraction.Field.div_mul_cancel_of_ne
    (point.x * point.x + point.y * point.y - 1)
    (1 + point.x * point.x + point.y * point.y)
    (by rewrite [← denominator_eval]; exact nonzero)
  calc
    _ = (1 + point.x * point.x + point.y * point.y) -
        ((point.x * point.x + point.y * point.y - 1) /
          (1 + point.x * point.x + point.y * point.y)) * (1 + point.x * point.x + point.y * point.y) := by ring1
    _ = _ := by rewrite [numerator]; ring1

/-- Every actual original primary-chart position excludes its missing north pole. -/
theorem position_ne_north (point : Point Rational) : (position point).s ≠ 1 := by
  intro pole
  have product := position_pole_product point
  rewrite [pole] at product
  have zero : (1 - (1 : Rational)) * denominator.eval (Point.environment point) = 0 := by ring1
  exact (by decide : (0 : Rational) ≠ 2) (zero.symm.trans product)

/-- The actual primary inverse recovers both original chart coordinates, with their original denominator evidence. -/
theorem inverse_position (point : Point Rational) : inverse (position point) = point := by
  have pole := inverse_denominator (position point) (position_ne_north point)
  have denominators := position_pole_product point
  dsimp only [inverse]
  apply Point.ext
  · apply quotientReadback _ _ _ _ pole (denominator_positive point).ne' denominators
    rewrite [position_readback, denominator_eval]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (by
      rewrite [← denominator_eval]; exact (denominator_positive point).ne')
  · apply quotientReadback _ _ _ _ pole (denominator_positive point).ne' denominators
    rewrite [position_readback, denominator_eval]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (by
      rewrite [← denominator_eval]; exact (denominator_positive point).ne')

namespace Opposite

/-- The opposite chart's actual inverse reflects the second ambient coordinate and uses its south-pole denominator. -/
@[expose] def inverse (ambient : Vector3 Rational) : Point Rational :=
  ⟨ambient.t / (1 + ambient.s), -(ambient.r / (1 + ambient.s))⟩

/-- Excluding the original south pole gives the actual opposite inverse-coordinate denominator witness. -/
theorem inverse_denominator (ambient : Vector3 Rational) (domain : ambient.s ≠ -1) : 1 + ambient.s ≠ 0 := by
  intro zero
  have value : ambient.s = -1 := by
    calc
      ambient.s = (1 + ambient.s) - 1 := by ring1
      _ = -1 := by rewrite [zero]; ring1
  exact domain value

/-- The opposite chart at its actual inverse coordinates recovers the same original ambient unit vector. -/
theorem position_inverse (ambient : Vector3 Rational) (unit : ambient.quadrance = 1)
    (domain : ambient.s ≠ -1) : position (inverse ambient) = ambient := by
  let reflected : Vector3 Rational := ⟨ambient.t, -ambient.r, -ambient.s⟩
  have reflectedUnit : reflected.quadrance = 1 := by
    calc
      _ = ambient.quadrance := by dsimp only [reflected, Vector3.quadrance, Vector3.dot]; ring1
      _ = 1 := unit
  have reflectedDomain : reflected.s ≠ 1 := by
    intro equal
    have original : ambient.s = -1 := by
      calc
        ambient.s = -(-ambient.s) := by ring1
        _ = -1 := congrArg (fun value : Rational => -value) equal
    exact domain original
  have coordinates : Stereographic.inverse reflected = inverse ambient := by
    dsimp only [Stereographic.inverse, inverse, reflected]
    have denominator : 1 - (-ambient.s) = 1 + ambient.s := by ring1
    rewrite [denominator]
    apply Point.ext
    · rfl
    · simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
  have original := Stereographic.position_inverse reflected reflectedUnit reflectedDomain
  rewrite [position_reflection, ← coordinates, original]
  apply Vector3.ext <;> dsimp only [reflected] <;> ring1

/-- Every actual opposite chart position excludes its missing south pole. -/
theorem position_ne_south (point : Point Rational) : (position point).s ≠ -1 := by
  intro equal
  rewrite [position_reflection] at equal
  have original : (Stereographic.position point).s = 1 := by
    calc
      _ = -(-(Stereographic.position point).s) := by ring1
      _ = -(-1) := congrArg (fun value : Rational => -value) equal
      _ = 1 := by ring1
  exact Stereographic.position_ne_north point original

/-- The actual opposite inverse recovers both original opposite-chart coordinates. -/
theorem inverse_position (point : Point Rational) : inverse (position point) = point := by
  have original := Stereographic.inverse_position point
  rewrite [position_reflection]
  dsimp only [inverse]
  dsimp only [Stereographic.inverse] at original
  have denominator : 1 + (-(Stereographic.position point).s) = 1 - (Stereographic.position point).s := by ring1
  rewrite [denominator]
  apply Point.ext
  · change (Stereographic.position point).t / (1 - (Stereographic.position point).s) = point.x
    exact congrArg (fun value : Point Rational => value.x) original
  · change -(-(Stereographic.position point).r / (1 - (Stereographic.position point).s)) = point.y
    have negDiv (a b : Rational) : -(-a / b) = a / b := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    have originalY : (Stereographic.position point).r / (1 - (Stereographic.position point).s) = point.y := by
      have h := congrArg (fun value : Point Rational => value.y) original
      exact h
    rewrite [negDiv]
    exact originalY

end Opposite

/-- The actual opposite inverse of the original primary position is the same original overlap-map image. -/
theorem opposite_inverse_transition (point : Point Rational) (overlap : Transition.Overlap point) :
    Opposite.inverse (position point) = Transition.map.eval point := by
  calc
    _ = Opposite.inverse (Opposite.position (Transition.map.eval point)) :=
      congrArg Opposite.inverse (Transition.position_agreement point overlap).symm
    _ = _ := Opposite.inverse_position _

/-- The actual primary inverse of the original opposite position is the same original overlap-map image. -/
theorem primary_inverse_transition (point : Point Rational) (overlap : Transition.Overlap point) :
    inverse (Opposite.position point) = Transition.map.eval point := by
  have agreement := Transition.position_agreement (Transition.map.eval point) (Transition.image_overlap point overlap)
  rewrite [Transition.map_involutive point overlap] at agreement
  calc
    _ = inverse (position (Transition.map.eval point)) := congrArg inverse agreement
    _ = _ := inverse_position _

/-- The actual closed unit-disk condition uses the original squared-radius expression at the original chart point. -/
@[expose] def InDisk (point : Point Rational) : Prop := radiusSquared.eval (Point.environment point) ≤ 1

/-- Decide the actual original closed-disk condition by exact rational comparison. -/
instance inDiskDecidable (point : Point Rational) : Decidable (InDisk point) :=
  inferInstanceAs (Decidable (radiusSquared.eval (Point.environment point) ≤ 1))

/-- The primary chart's actual closed unit disk is exactly its lower-hemisphere region. -/
theorem disk_iff_lower (point : Point Rational) : InDisk point ↔ (position point).s ≤ 0 := by
  have height : (position point).s = (radiusSquared.eval (Point.environment point) - 1) /
      denominator.eval (Point.environment point) := by
    rewrite [position_readback, radiusSquared_eval, denominator_eval]
    rfl
  rewrite [height]
  constructor
  · intro disk
    apply (Fraction.Order.Field.div_le_iff_pos (denominator_positive point)).mpr
    have translated := (Arithmetic.sub_le_iff_le_add_direct
      (left := radiusSquared.eval (Point.environment point)) (right := 1) (bound := 0)).mpr
      (by change radiusSquared.eval (Point.environment point) ≤ 1 at disk; exact disk)
    have zero : (0 : Rational) * denominator.eval (Point.environment point) = 0 := by ring1
    rewrite [zero]
    exact translated
  · intro lower
    have numerator := (Fraction.Order.Field.div_le_iff_pos (denominator_positive point)).mp lower
    have zero : (0 : Rational) * denominator.eval (Point.environment point) = 0 := by ring1
    rewrite [zero] at numerator
    exact (Arithmetic.sub_le_iff_le_add_direct
      (left := radiusSquared.eval (Point.environment point)) (right := 1) (bound := 0)).mp numerator

namespace Opposite

/-- The opposite chart's actual closed unit disk is exactly its upper-hemisphere region. -/
theorem disk_iff_upper (point : Point Rational) : InDisk point ↔ 0 ≤ (position point).s := by
  rewrite [position_reflection]
  constructor
  · intro disk
    have lower := (Stereographic.disk_iff_lower point).mp disk
    have reflected := Arithmetic.neg_le_neg_direct lower
    have zero : -(0 : Rational) = 0 := by ring1
    rewrite [zero] at reflected
    exact reflected
  · intro upper
    have reflected := Arithmetic.neg_le_neg_direct upper
    have zero : -(0 : Rational) = 0 := by ring1
    have original : -(-(Stereographic.position point).s) = (Stereographic.position point).s := by ring1
    rewrite [zero, original] at reflected
    exact (Stereographic.disk_iff_lower point).mpr reflected

end Opposite

/-- The actual primary inverse lies in the closed disk exactly when its original unit vector has nonpositive height. -/
theorem inverse_disk_iff_lower (ambient : Vector3 Rational) (unit : ambient.quadrance = 1)
    (domain : ambient.s ≠ 1) : InDisk (inverse ambient) ↔ ambient.s ≤ 0 := by
  have disk := disk_iff_lower (inverse ambient)
  rewrite [position_inverse ambient unit domain] at disk
  exact disk

namespace Opposite

/-- The actual opposite inverse lies in the closed disk exactly when its original unit vector has nonnegative height. -/
theorem inverse_disk_iff_upper (ambient : Vector3 Rational) (unit : ambient.quadrance = 1)
    (domain : ambient.s ≠ -1) : InDisk (inverse ambient) ↔ 0 ≤ ambient.s := by
  have disk := disk_iff_upper (inverse ambient)
  rewrite [position_inverse ambient unit domain] at disk
  exact disk

end Opposite

/-- The original chart height and denominator readings have the actual squared-radius-minus-one product. -/
theorem position_height_product (point : Point Rational) :
    (position point).s * denominator.eval (Point.environment point) =
      radiusSquared.eval (Point.environment point) - 1 := by
  rewrite [position_readback, denominator_eval, radiusSquared_eval]
  exact Fraction.Field.div_mul_cancel_of_ne _ _ (by
    rewrite [← denominator_eval]; exact (denominator_positive point).ne')

/-- The actual primary-chart unit circle is exactly its ambient equator. -/
theorem circle_iff_equator (point : Point Rational) :
    radiusSquared.eval (Point.environment point) = 1 ↔ (position point).s = 0 := by
  constructor
  · intro circle
    apply Fraction.Field.mul_right_cancel_of_ne (denominator_positive point).ne'
    rewrite [position_height_product, circle]
    ring1
  · intro equator
    have height := position_height_product point
    rewrite [equator] at height
    calc
      _ = (radiusSquared.eval (Point.environment point) - 1) + 1 := by ring1
      _ = (0 : Rational) * denominator.eval (Point.environment point) + 1 :=
        congrArg (fun value : Rational => value + 1) height.symm
      _ = 1 := by ring1

namespace Opposite

/-- The actual opposite-chart unit circle is exactly the same ambient equator. -/
theorem circle_iff_equator (point : Point Rational) :
    radiusSquared.eval (Point.environment point) = 1 ↔ (position point).s = 0 := by
  rewrite [position_reflection]
  constructor
  · intro circle
    rewrite [(Stereographic.circle_iff_equator point).mp circle]
    ring1
  · intro equator
    apply (Stereographic.circle_iff_equator point).mpr
    calc
      _ = -(-(Stereographic.position point).s) := by ring1
      _ = -(0 : Rational) := congrArg (fun value : Rational => -value) equator
      _ = 0 := by ring1

end Opposite

/-- The actual primary inverse lies on the original unit circle exactly when its ambient unit owner is equatorial. -/
theorem inverse_circle_iff_equator (ambient : Vector3 Rational) (unit : ambient.quadrance = 1)
    (domain : ambient.s ≠ 1) :
    radiusSquared.eval (Point.environment (inverse ambient)) = 1 ↔ ambient.s = 0 := by
  have circle := circle_iff_equator (inverse ambient)
  rewrite [position_inverse ambient unit domain] at circle
  exact circle

namespace Opposite

/-- The actual opposite inverse lies on the original unit circle exactly when its ambient unit owner is equatorial. -/
theorem inverse_circle_iff_equator (ambient : Vector3 Rational) (unit : ambient.quadrance = 1)
    (domain : ambient.s ≠ -1) :
    radiusSquared.eval (Point.environment (inverse ambient)) = 1 ↔ ambient.s = 0 := by
  have circle := circle_iff_equator (inverse ambient)
  rewrite [position_inverse ambient unit domain] at circle
  exact circle

end Opposite

/-- A primary covered point retains its inverse cache, pole condition, position equality and disk admission. -/
@[expose] def PrimaryCovered (ambient : Vector3 Rational) (point : Point Rational) : Prop :=
  ambient.s ≠ 1 ∧ point = inverse ambient ∧ position point = ambient ∧ InDisk point

namespace Opposite

/-- An opposite covered point retains its actual inverse cache, pole condition, position equality and disk admission. -/
@[expose] def Covered (ambient : Vector3 Rational) (point : Point Rational) : Prop :=
  ambient.s ≠ -1 ∧ point = inverse ambient ∧ position point = ambient ∧ InDisk point

end Opposite

/-- A certified hemisphere chart choice retains its inverse-coordinate point for the original ambient vector.

This is a sum of certified views of the existing plane point, indexed by the
original ambient vector. It introduces no sphere-point record: either branch
retains the actual denominator evidence, inverse cache equality, ambient
position agreement and closed-disk admission.
-/
@[expose] def Coverage (ambient : Vector3 Rational) : Type :=
  Sum { point : Point Rational // PrimaryCovered ambient point }
    { point : Point Rational // Opposite.Covered ambient point }

namespace Coverage

/-- Cover an original lower unit hemisphere point using its actual primary inverse cache. -/
@[expose] def primary (ambient : Vector3 Rational) (unit : ambient.quadrance = 1)
    (lower : ambient.s ≤ 0) : Coverage ambient :=
  let domain : ambient.s ≠ 1 := fun pole => by
    rewrite [pole] at lower
    exact (by decide : ¬ ((1 : Rational) ≤ 0)) lower
  let point := inverse ambient
  .inl ⟨point, domain, rfl, position_inverse ambient unit domain,
    (inverse_disk_iff_lower ambient unit domain).mpr lower⟩

/-- Cover an original upper unit hemisphere point using its actual opposite inverse cache. -/
@[expose] def opposite (ambient : Vector3 Rational) (unit : ambient.quadrance = 1)
    (upper : 0 ≤ ambient.s) : Coverage ambient :=
  let domain : ambient.s ≠ -1 := fun pole => by
    rewrite [pole] at upper
    exact (by decide : ¬ ((0 : Rational) ≤ -1)) upper
  let point := Opposite.inverse ambient
  .inr ⟨point, domain, rfl, Opposite.position_inverse ambient unit domain,
    (Opposite.inverse_disk_iff_upper ambient unit domain).mpr upper⟩

/-- Adopt an original primary chart point as its hemisphere inverse cache without recomputing that point. -/
@[expose] def ofPosition (point : Point Rational) (disk : InDisk point) : Coverage (Stereographic.position point) :=
  .inl ⟨point, position_ne_north point, (inverse_position point).symm, rfl, disk⟩

/-- Adopt an original opposite chart point as its hemisphere inverse cache without recomputing that point. -/
@[expose] def ofOppositePosition (point : Point Rational) (disk : InDisk point) : Coverage (Opposite.position point) :=
  .inr ⟨point, Opposite.position_ne_south point, (Opposite.inverse_position point).symm, rfl, disk⟩

/-- Read the same retained original inverse-coordinate point from the selected hemisphere chart. -/
@[expose] def coordinates {ambient : Vector3 Rational} (coverage : Coverage ambient) : Point Rational :=
  match coverage with
  | .inl point => point.val
  | .inr point => point.val

/-- Read the selected chart's actual position at that same retained inverse-coordinate cache. -/
@[expose] def position {ambient : Vector3 Rational} (coverage : Coverage ambient) : Vector3 Rational :=
  match coverage with
  | .inl point => Stereographic.position point.val
  | .inr point => Opposite.position point.val

/-- The selected original hemisphere chart reads precisely its original ambient owner. -/
theorem position_eq {ambient : Vector3 Rational} (coverage : Coverage ambient) : coverage.position = ambient := by
  cases coverage with
  | inl point => exact point.property.2.2.1
  | inr point => exact point.property.2.2.1

/-- The selected actual inverse-coordinate cache belongs to its original closed unit disk. -/
theorem inDisk {ambient : Vector3 Rational} (coverage : Coverage ambient) : InDisk coverage.coordinates := by
  cases coverage with
  | inl point => exact point.property.2.2.2
  | inr point => exact point.property.2.2.2

/-- The adopted primary inverse is the same supplied original chart point. -/
theorem ofPosition_coordinates (point : Point Rational) (disk : InDisk point) :
    (ofPosition point disk).coordinates = point := rfl

/-- The adopted opposite inverse is the same supplied original chart point. -/
theorem ofOppositePosition_coordinates (point : Point Rational) (disk : InDisk point) :
    (ofOppositePosition point disk).coordinates = point := rfl

end Coverage

/-- Select an actual hemisphere chart constructively for every original rational ambient unit vector.

The original height comparison chooses the primary lower chart at and below
the equator and the opposite upper chart above it. Each branch computes its
inverse coordinates once and returns their denominator, position and disk
certificates for the same ambient owner.
-/
@[expose] def cover (ambient : Vector3 Rational) (unit : ambient.quadrance = 1) : Coverage ambient :=
  if lower : ambient.s ≤ 0 then Coverage.primary ambient unit lower
  else Coverage.opposite ambient unit (Arithmetic.lt_of_not_ge_direct lower).le

/-- Original primary disk points select the same adopted chart cache under ambient hemisphere coverage. -/
theorem cover_position (point : Point Rational) (disk : InDisk point) :
    cover (Stereographic.position point) (position_unit point) = Coverage.ofPosition point disk := by
  unfold cover
  rewrite [dite_eq_left ((disk_iff_lower point).mp disk)]
  apply congrArg Sum.inl
  apply Subtype.ext
  exact inverse_position point

/-- Original opposite points above the equator select the same adopted opposite chart cache. -/
theorem cover_opposite_position (point : Point Rational) (disk : InDisk point)
    (upper : 0 < (Opposite.position point).s) :
    cover (Opposite.position point) (Opposite.position_unit point) =
      Coverage.ofOppositePosition point disk := by
  unfold cover
  have above : ¬ (Opposite.position point).s ≤ 0 := upper.2
  rewrite [dite_eq_right above]
  apply congrArg Sum.inr
  apply Subtype.ext
  exact Opposite.inverse_position point

/-- A nonpositive original height excludes the primary chart's missing north pole. -/
private theorem lower_ne_north (ambient : Vector3 Rational) (lower : ambient.s ≤ 0) : ambient.s ≠ 1 := by
  intro pole
  rewrite [pole] at lower
  exact (by decide : ¬ ((1 : Rational) ≤ 0)) lower

/-- The original primary chart and inverse identify its closed disk with the lower unit hemisphere. -/
theorem chart : Chart position inverse InDisk
    (fun ambient : Vector3 Rational => ambient.quadrance = 1 ∧ ambient.s ≤ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro point inside
    exact ⟨position_unit point, (disk_iff_lower point).mp inside⟩
  · intro ambient member
    exact (inverse_disk_iff_lower ambient member.1 (lower_ne_north ambient member.2)).mpr member.2
  · intro point _
    exact inverse_position point
  · intro ambient member
    exact position_inverse ambient member.1 (lower_ne_north ambient member.2)

namespace Opposite

/-- A nonnegative original height excludes the opposite chart's missing south pole. -/
private theorem upper_ne_south (ambient : Vector3 Rational) (upper : 0 ≤ ambient.s) : ambient.s ≠ -1 := by
  intro pole
  rewrite [pole] at upper
  exact (by decide : ¬ ((0 : Rational) ≤ -1)) upper

/-- The original opposite chart and inverse identify its closed disk with the upper unit hemisphere. -/
theorem chart : Chart position inverse InDisk
    (fun ambient : Vector3 Rational => ambient.quadrance = 1 ∧ 0 ≤ ambient.s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro point inside
    exact ⟨position_unit point, (disk_iff_upper point).mp inside⟩
  · intro ambient member
    exact (inverse_disk_iff_upper ambient member.1 (upper_ne_south ambient member.2)).mpr member.2
  · intro point _
    exact inverse_position point
  · intro ambient member
    exact position_inverse ambient member.1 (upper_ne_south ambient member.2)

end Opposite

/-- The actual primary-to-opposite overlap map retains its two coordinate denominators and inverse reading.

Membership in both original closed hemispheres forces the actual equator.
The original circle and overlap laws then supply the map's positive-radius
domain, without replacing the selected coordinate or chart caches.
-/
theorem chart_transition : Surfaces.Atlas.Transition position Opposite.inverse InDisk
    (fun ambient : Vector3 Rational => ambient.quadrance = 1 ∧ 0 ≤ ambient.s) Transition.map := by
  intro point inside overlap
  have equator : (position point).s = 0 :=
    Fraction.Order.Basic.le_antisymm _ _ ((disk_iff_lower point).mp inside) overlap.2
  have circle := (circle_iff_equator point).mpr equator
  have admitted : Transition.Overlap point := by
    change 0 < radiusSquared.eval (Point.environment point)
    rewrite [circle]
    decide
  exact ⟨Transition.map_defined point admitted, (opposite_inverse_transition point admitted).symm⟩

namespace Opposite

/-- The actual opposite-to-primary overlap retains its original domain and target inverse reading. -/
theorem chart_transition : Surfaces.Atlas.Transition position Stereographic.inverse InDisk
    (fun ambient : Vector3 Rational => ambient.quadrance = 1 ∧ ambient.s ≤ 0) Transition.map := by
  intro point inside overlap
  have equator : (position point).s = 0 :=
    Fraction.Order.Basic.le_antisymm _ _ overlap.2 ((disk_iff_upper point).mp inside)
  have circle := (circle_iff_equator point).mpr equator
  have admitted : Transition.Overlap point := by
    change 0 < radiusSquared.eval (Point.environment point)
    rewrite [circle]
    decide
  exact ⟨Transition.map_defined point admitted, (primary_inverse_transition point admitted).symm⟩

end Opposite

/-- The same original overlap map takes every admitted hemisphere intersection into the target closed disk. -/
theorem chart_transition_inDisk (point : Point Rational) (inside : InDisk point)
    (overlap : (position point).quadrance = 1 ∧ 0 ≤ (position point).s) :
    InDisk (Transition.map.eval point) :=
  chart_transition.target_mem Opposite.chart point inside overlap

/-- The two original hemisphere overlap occurrences recover the original admitted coordinate. -/
theorem chart_transition_inverse (point : Point Rational) (inside : InDisk point)
    (overlap : (position point).quadrance = 1 ∧ 0 ≤ (position point).s) :
    Transition.map.eval (Transition.map.eval point) = point :=
  chart_transition.inverse Opposite.chart_transition chart Opposite.chart point inside overlap

end Purelib.Geometry.Space.Sphere.Stereographic

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces.Atlas (Chart)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Both original ambient coordinate readings retain their true common chart denominator and coordinate numerators. -/
theorem position_coordinates_product (point : Point Rational) :
    (position point).t * denominator.eval (Point.environment point) = 2 * point.x ∧
      (position point).r * denominator.eval (Point.environment point) = 2 * point.y := by
  have positive := denominator_positive point
  have same := denominator_eval point
  constructor
  · rewrite [position_readback, same]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (same ▸ positive).ne'
  · rewrite [position_readback, same]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (same ▸ positive).ne'

/-- The original total stereographic formulas identify the full plane with the unit sphere minus its north pole.

This is a larger certified domain for the same original forward and inverse
functions. The original closed-disk chart and its hemisphere region remain
distinct retained certificates.
-/
theorem chart_nonpole : Chart position inverse (fun _ => True)
    (fun ambient : Vector3 Rational => ambient.quadrance = 1 ∧ ambient.s ≠ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro point _
    exact ⟨position_unit point, position_ne_north point⟩
  · intro _ _
    trivial
  · intro point _
    exact inverse_position point
  · intro ambient member
    exact position_inverse ambient member.1 member.2

/-- The unchanged disk-chart domain and physical hemisphere are included in that same-function punctured extension. -/
theorem chart_nonpole_extends :
    (∀ point : Point Rational, InDisk point → True) ∧
      (∀ ambient : Vector3 Rational, ambient.quadrance = 1 ∧ ambient.s ≤ 0 →
        ambient.quadrance = 1 ∧ ambient.s ≠ 1) :=
  ⟨fun _ _ => True.intro, fun ambient member => ⟨member.1, lower_ne_north ambient member.2⟩⟩

namespace Opposite

/-- The same original opposite-chart functions identify the plane with the unit sphere minus its south pole. -/
theorem chart_nonpole : Chart position inverse (fun _ => True)
    (fun ambient : Vector3 Rational => ambient.quadrance = 1 ∧ ambient.s ≠ -1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro point _
    exact ⟨position_unit point, position_ne_south point⟩
  · intro _ _
    trivial
  · intro point _
    exact inverse_position point
  · intro ambient member
    exact position_inverse ambient member.1 member.2

/-- The unchanged opposite disk and upper hemisphere are included without identifying their domains or chart records. -/
theorem chart_nonpole_extends :
    (∀ point : Point Rational, InDisk point → True) ∧
      (∀ ambient : Vector3 Rational, ambient.quadrance = 1 ∧ 0 ≤ ambient.s →
        ambient.quadrance = 1 ∧ ambient.s ≠ -1) :=
  ⟨fun _ _ => True.intro, fun ambient member => ⟨member.1, upper_ne_south ambient member.2⟩⟩

end Opposite

end Purelib.Geometry.Space.Sphere.Stereographic

end

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The same original transition reads the opposite punctured-chart inverse on its genuine larger overlap.

Both same-function nonpole charts remain distinct from their closed-disk
parents. The actual missing-pole exclusion forces nonzero source coordinates,
which derive both retained rational denominator domains and the original
inverse readback; no disk membership is extended across the equator.
-/
theorem chart_transition_nonpole : Atlas.Transition position Opposite.inverse (fun _ => True)
    (fun ambient : Vector3 Rational => ambient.quadrance = 1 ∧ ambient.s ≠ -1) Transition.map := by
  intro point _ overlap
  have nonzero : point ≠ (⟨0, 0⟩ : Point Rational) := by
    intro zero
    apply overlap.2
    rewrite [zero]
    decide
  have admitted := Transition.overlap_of_ne_zero point nonzero
  exact ⟨Transition.map_defined point admitted, (opposite_inverse_transition point admitted).symm⟩

end Purelib.Geometry.Space.Sphere.Stereographic

end
