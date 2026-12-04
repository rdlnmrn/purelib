module

public import Purelib.Geometry.Space.Torus.Implicit
public import Purelib.Geometry.Gaussian.UnitCircle.Basic
import Purelib.Data.Rat.Fraction.Compatibility
import Purelib.Tactic.Ring

/-! # The two original rational circle coordinates of the ring torus

Longitude and the profile angle parameterize the entire rational zero
level of the original quartic. The inverse uses the cylindrical radius
recovered from that same quartic and retains both unit-circle witnesses.
-/

namespace Purelib.Geometry.Space.Torus

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The distance of a profile-circle point from the central axis. -/
@[expose] public def profileRadius (radii : Radii) (profile : UnitVertex) : Rational :=
  radii.major + radii.minor * profile.value.re

/-- Embed the supplied longitude and profile in the original ambient coordinates. -/
@[expose] public def position (radii : Radii) (longitude profile : UnitVertex) : Vector3 Rational :=
  let radius := profileRadius radii profile
  ⟨radius * longitude.value.re, radius * longitude.value.im, radii.minor * profile.value.im⟩

/-- The original unit vertex has unit sum of squared Cartesian coordinates. -/
private theorem unit_coordinates (point : UnitVertex) : point.value.re ^ 2 + point.value.im ^ 2 = 1 :=
  point.unit

/-- The circle parameters give an original quartic zero and recover their exact horizontal radius. -/
public theorem position_profile (radii : Radii) (longitude profile : UnitVertex) :
    quartic radii (position radii longitude profile) = 0 ∧
      horizontalRadius radii (position radii longitude profile) = profileRadius radii profile := by
  apply quartic_eq_zero_of_profile
  · rw [horizontalQuadrance_eq]
    dsimp only [position]
    calc
      _ = (profileRadius radii profile) ^ 2 * (longitude.value.re ^ 2 + longitude.value.im ^ 2) := by ring1
      _ = _ := by rw [unit_coordinates]; ring1
  · dsimp only [position, profileRadius]
    calc
      _ = radii.minor ^ 2 * (profile.value.re ^ 2 + profile.value.im ^ 2) := by ring1
      _ = _ := by rw [unit_coordinates]; ring1

/-- Every original pair of circle parameters maps to a point of the ring torus quartic. -/
public theorem position_quartic (radii : Radii) (longitude profile : UnitVertex) :
    quartic radii (position radii longitude profile) = 0 :=
  (position_profile radii longitude profile).1

/-- The reconstructed cylindrical radius is the same original profile radius. -/
public theorem position_horizontalRadius (radii : Radii) (longitude profile : UnitVertex) :
    horizontalRadius radii (position radii longitude profile) = profileRadius radii profile :=
  (position_profile radii longitude profile).2

/-- Every profile point has positive radius in the original torus embedding. -/
public theorem profileRadius_pos (radii : Radii) (profile : UnitVertex) : 0 < profileRadius radii profile := by
  let one : UnitVertex := ⟨1, Norm.Basic.normSq_one⟩
  exact (horizontalRadius_pos radii (position radii one profile)).trans_eq
    (position_horizontalRadius radii one profile)

/-- Normalize two original coordinates by one nonzero factor whose square is their quadrance. -/
private theorem normalize_unit (x y scale : Rational) (nonzero : scale ≠ 0)
    (squared : x ^ 2 + y ^ 2 = scale ^ 2) :
    Norm.Basic.normSq ⟨x / scale, y / scale⟩ = 1 := by
  apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.pow_ne_zero_direct scale nonzero 2)
  change ((x / scale) ^ 2 + (y / scale) ^ 2) * scale ^ 2 = _
  calc
    _ = (x / scale * scale) ^ 2 + (y / scale * scale) ^ 2 := by ring1
    _ = x ^ 2 + y ^ 2 := by rw [Fraction.Field.div_mul_cancel_of_ne x scale nonzero,
      Fraction.Field.div_mul_cancel_of_ne y scale nonzero]
    _ = _ := by rw [squared]; ring1

/-- Recover the two original rational unit-circle coordinates of a quartic zero.

The longitude divides the horizontal coordinates by the recovered
cylindrical radius. The profile uses the radial offset and height
divided by the original minor radius. Both divisions have a positive
denominator.
-/
public def parameters (radii : Radii) (point : Vector3 Rational) (onLevel : quartic radii point = 0) :
    UnitVertex × UnitVertex :=
  let radius := horizontalRadius radii point
  let longitude := ⟨⟨point.t / radius, point.r / radius⟩,
    normalize_unit point.t point.r radius (horizontalRadius_pos radii point).ne'
      ((horizontalQuadrance_eq point).symm.trans (horizontalRadius_sq radii point onLevel).symm)⟩
  let profile := ⟨⟨(radius - radii.major) / radii.minor, point.s / radii.minor⟩,
    normalize_unit (radius - radii.major) point.s radii.minor radii.minor_pos.ne'
      (profile_circle radii point onLevel)⟩
  ⟨longitude, profile⟩

/-- Executable longitude recovery reads the original point divided by its quartic radius. -/
public theorem parameters_longitude (radii : Radii) (point : Vector3 Rational) (onLevel : quartic radii point = 0) :
    (parameters radii point onLevel).1.value =
      ⟨point.t / horizontalRadius radii point, point.r / horizontalRadius radii point⟩ := (rfl)

/-- Executable profile recovery reads the original radial offset and height in minor-radius units. -/
public theorem parameters_profile (radii : Radii) (point : Vector3 Rational) (onLevel : quartic radii point = 0) :
    (parameters radii point onLevel).2.value =
      ⟨(horizontalRadius radii point - radii.major) / radii.minor, point.s / radii.minor⟩ := (rfl)

/-- Re-embedding the recovered circle parameters gives the same original quartic point. -/
public theorem position_parameters (radii : Radii) (point : Vector3 Rational) (onLevel : quartic radii point = 0) :
    position radii (parameters radii point onLevel).1 (parameters radii point onLevel).2 = point := by
  let radius := horizontalRadius radii point
  have radiusNonzero := (horizontalRadius_pos radii point).ne'
  have profileRadius_eq : profileRadius radii (parameters radii point onLevel).2 = radius := by
    rw [profileRadius, parameters_profile]
    change radii.major + radii.minor * ((radius - radii.major) / radii.minor) = radius
    rw [Fraction.Compatibility.scale_mul_div_cancel _ _ radii.minor_pos.ne']
    ring1
  apply Vector3.ext
  · change profileRadius radii (parameters radii point onLevel).2 * (point.t / radius) = point.t
    rw [profileRadius_eq]
    exact Fraction.Compatibility.scale_mul_div_cancel _ _ radiusNonzero
  · change profileRadius radii (parameters radii point onLevel).2 * (point.r / radius) = point.r
    rw [profileRadius_eq]
    exact Fraction.Compatibility.scale_mul_div_cancel _ _ radiusNonzero
  · change radii.minor * (point.s / radii.minor) = point.s
    exact Fraction.Compatibility.scale_mul_div_cancel _ _ radii.minor_pos.ne'

/-- Dividing a displayed scaled coordinate by the original nonzero scale recovers that coordinate. -/
private theorem scaled_div (scale coordinate : Rational) (nonzero : scale ≠ 0) :
    (scale * coordinate) / scale = coordinate := by
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
  ring1

/-- The inverse recovers both original circle owners from their embedded point. -/
public theorem parameters_position (radii : Radii) (longitude profile : UnitVertex) :
    parameters radii (position radii longitude profile) (position_quartic radii longitude profile) =
      (longitude, profile) := by
  have radiusNonzero := (profileRadius_pos radii profile).ne'
  apply Prod.ext
  · apply UnitVertex.eq_of_value_eq
    rw [parameters_longitude, position_horizontalRadius]
    apply Basic.Canonical.ext
    · exact scaled_div _ _ radiusNonzero
    · exact scaled_div _ _ radiusNonzero
  · apply UnitVertex.eq_of_value_eq
    rw [parameters_profile, position_horizontalRadius]
    apply Basic.Canonical.ext
    · change (profileRadius radii profile - radii.major) / radii.minor = profile.value.re
      rw [show profileRadius radii profile - radii.major = radii.minor * profile.value.re by
        unfold profileRadius
        ring1]
      exact scaled_div _ _ radii.minor_pos.ne'
    · exact scaled_div _ _ radii.minor_pos.ne'

end Purelib.Geometry.Space.Torus
