module

public import Purelib.Geometry.Space.Torus.Parametrization
public import Purelib.Geometry.Surfaces.Implicit.Curvature
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Exact Gaussian curvature of the original ring torus quartic -/

namespace Purelib.Geometry.Space.Torus

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Surfaces
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The unit longitude tangent of the two original circle coordinates. -/
@[expose] public def longitudeTangent (longitude : UnitVertex) : Vector3 Rational :=
  ⟨-longitude.value.im, longitude.value.re, 0⟩

/-- The unit profile tangent of the two original circle coordinates. -/
@[expose] public def profileTangent (longitude profile : UnitVertex) : Vector3 Rational :=
  ⟨-profile.value.im * longitude.value.re, -profile.value.im * longitude.value.im, profile.value.re⟩

/-- The oriented unit normal of the two original circle coordinates. -/
@[expose] public def unitNormal (longitude profile : UnitVertex) : Vector3 Rational :=
  ⟨profile.value.re * longitude.value.re, profile.value.re * longitude.value.im, profile.value.im⟩

/-- The original tangents have unit quadrance and are orthogonal. -/
public theorem tangents_orthogonal (longitude profile : UnitVertex) :
    (longitudeTangent longitude).quadrance = 1 ∧ (profileTangent longitude profile).quadrance = 1 ∧
      (longitudeTangent longitude).dot (profileTangent longitude profile) = 0 := by
  have u : longitude.value.re ^ 2 + longitude.value.im ^ 2 = 1 := longitude.unit
  have p : profile.value.re ^ 2 + profile.value.im ^ 2 = 1 := profile.unit
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [longitudeTangent, Vector3.quadrance, Vector3.dot]
    calc
      _ = longitude.value.re ^ 2 + longitude.value.im ^ 2 := by ring1
      _ = _ := u
  · dsimp only [profileTangent, Vector3.quadrance, Vector3.dot]
    calc
      _ = profile.value.re ^ 2 + profile.value.im ^ 2 * (longitude.value.re ^ 2 + longitude.value.im ^ 2) := by ring1
      _ = _ := by rw [u]; exact (by ring1 : _ = _).trans p
  · dsimp only [longitudeTangent, profileTangent, Vector3.dot]; ring1

/-- The original unit normal is the cross product of the two original tangents. -/
public theorem tangents_cross (longitude profile : UnitVertex) :
    (longitudeTangent longitude).cross (profileTangent longitude profile) = unitNormal longitude profile := by
  have u : longitude.value.re ^ 2 + longitude.value.im ^ 2 = 1 := longitude.unit
  apply Vector3.ext
  · dsimp only [longitudeTangent, profileTangent, unitNormal, Vector3.cross]; ring1
  · dsimp only [longitudeTangent, profileTangent, unitNormal, Vector3.cross]; ring1
  · dsimp only [longitudeTangent, profileTangent, unitNormal, Vector3.cross]
    calc
      _ = profile.value.im * (longitude.value.re ^ 2 + longitude.value.im ^ 2) := by ring1
      _ = _ := by rw [u, Fraction.Field.mul_one_direct]

/-- The outward normal retained by the circle coordinates has unit quadrance. -/
private theorem normal_quadrance (longitude profile : UnitVertex) : (unitNormal longitude profile).quadrance = 1 := by
  have u : longitude.value.re ^ 2 + longitude.value.im ^ 2 = 1 := longitude.unit
  have p : profile.value.re ^ 2 + profile.value.im ^ 2 = 1 := profile.unit
  dsimp only [unitNormal, Vector3.quadrance, Vector3.dot]
  calc
    _ = profile.value.re ^ 2 * (longitude.value.re ^ 2 + longitude.value.im ^ 2) + profile.value.im ^ 2 := by ring1
    _ = _ := by rw [u, Fraction.Field.mul_one_direct]; exact p

/-- The quartic quadratic factor reads the same original cylindrical radius on the chart. -/
private theorem quadraticFactor_position (radii : Radii) (longitude profile : UnitVertex) :
    quadraticFactor radii (position radii longitude profile) = 2 * radii.major * profileRadius radii profile := by
  rw [← horizontalRadius_mul, position_horizontalRadius]
  ring1

/-- The original quartic gradient has the exact positive factor in the outward unit normal. -/
public theorem gradient_position (radii : Radii) (longitude profile : UnitVertex) :
    gradient radii (position radii longitude profile) =
      Vector3.scale (8 * radii.major * profileRadius radii profile * radii.minor) (unitNormal longitude profile) := by
  rw [gradient_eq, quadraticFactor_position]
  apply Vector3.ext <;> dsimp only [position, profileRadius, Vector3.scale, unitNormal] <;> ring1

/-- Contract the original Hessian directly through its rank-one and diagonal terms. -/
private theorem hessian_pair (radii : Radii) (point first last : Vector3 Rational) :
    Implicit.Graph.pairing (hessian radii point) first last =
      8 * point.dot first * point.dot last +
        4 * (quadraticFactor radii point - 2 * radii.major ^ 2) * (first.t * last.t + first.r * last.r) +
        4 * quadraticFactor radii point * (first.s * last.s) := by
  dsimp only [hessian, Implicit.Graph.pairing, Matrix3.rowMul, Vector3.dot]
  ring1

/-- The original Hessian is diagonal in the two displayed unit tangents.

The longitude entry retains the sign of the original profile's horizontal
coordinate. The profile entry has the original positive cylindrical radius.
-/
public theorem hessian_tangent (radii : Radii) (longitude profile : UnitVertex) :
    let atPoint := hessian radii (position radii longitude profile)
    let first := longitudeTangent longitude
    let last := profileTangent longitude profile
    Implicit.Graph.pairing atPoint first first = 8 * radii.major * radii.minor * profile.value.re ∧
      Implicit.Graph.pairing atPoint last last = 8 * radii.major * profileRadius radii profile ∧
      Implicit.Graph.pairing atPoint first last = 0 ∧ Implicit.Graph.pairing atPoint last first = 0 := by
  let point := position radii longitude profile
  let first := longitudeTangent longitude
  let last := profileTangent longitude profile
  have u : longitude.value.re ^ 2 + longitude.value.im ^ 2 = 1 := longitude.unit
  have p : profile.value.re ^ 2 + profile.value.im ^ 2 = 1 := profile.unit
  have tangentFirst : point.dot first = 0 := by
    dsimp only [point, position, first, longitudeTangent, Vector3.dot]
    ring1
  have tangentLast : point.dot last = -radii.major * profile.value.im := by
    dsimp only [point, position, last, profileTangent, Vector3.dot]
    calc
      _ = -profileRadius radii profile * profile.value.im * (longitude.value.re ^ 2 + longitude.value.im ^ 2) +
          radii.minor * profile.value.im * profile.value.re := by ring1
      _ = _ := by rw [u]; unfold profileRadius; ring1
  have horizontalFirst : first.t * first.t + first.r * first.r = 1 := by
    dsimp only [first, longitudeTangent]
    calc
      _ = longitude.value.re ^ 2 + longitude.value.im ^ 2 := by ring1
      _ = _ := u
  have horizontalLast : last.t * last.t + last.r * last.r = profile.value.im ^ 2 := by
    dsimp only [last, profileTangent]
    calc
      _ = profile.value.im ^ 2 * (longitude.value.re ^ 2 + longitude.value.im ^ 2) := by ring1
      _ = _ := by rw [u, Fraction.Field.mul_one_direct]
  have mixed : first.t * last.t + first.r * last.r = 0 := by
    dsimp only [first, last, longitudeTangent, profileTangent]; ring1
  have reversed : last.t * first.t + last.r * first.r = 0 := by
    exact (by ring1 : _ = first.t * last.t + first.r * last.r).trans mixed
  change Implicit.Graph.pairing (hessian radii point) first first = _ ∧
    Implicit.Graph.pairing (hessian radii point) last last = _ ∧
    Implicit.Graph.pairing (hessian radii point) first last = 0 ∧
    Implicit.Graph.pairing (hessian radii point) last first = 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hessian_pair, tangentFirst, horizontalFirst]
    change 8 * 0 * 0 + 4 * (quadraticFactor radii (position radii longitude profile) - 2 * radii.major ^ 2) * 1 +
      4 * quadraticFactor radii (position radii longitude profile) * (0 * 0) = _
    rw [quadraticFactor_position]
    unfold profileRadius
    ring1
  · rw [hessian_pair, tangentLast, horizontalLast]
    change 8 * (-radii.major * profile.value.im) * (-radii.major * profile.value.im) +
      4 * (quadraticFactor radii (position radii longitude profile) - 2 * radii.major ^ 2) * profile.value.im ^ 2 +
      4 * quadraticFactor radii (position radii longitude profile) * (profile.value.re * profile.value.re) = _
    rw [quadraticFactor_position]
    calc
      _ = 8 * radii.major * profileRadius radii profile * (profile.value.re ^ 2 + profile.value.im ^ 2) := by ring1
      _ = _ := by rw [p, Fraction.Field.mul_one_direct]
  · rw [hessian_pair, tangentFirst, mixed]
    dsimp only [first, longitudeTangent]; ring1
  · rw [hessian_pair, tangentFirst, reversed]
    dsimp only [first, longitudeTangent]; ring1

/-- The adjugate contracted with a cross product reads the tangential two-by-two determinant. -/
private theorem cross_cofactor (matrix : Matrix3 Rational) (first last : Vector3 Rational) :
    Implicit.Graph.pairing matrix.adjugate (first.cross last) (first.cross last) =
      Implicit.Graph.pairing matrix first first * Implicit.Graph.pairing matrix last last -
        Implicit.Graph.pairing matrix first last * Implicit.Graph.pairing matrix last first := by
  dsimp only [Implicit.Graph.pairing, Matrix3.adjugate, Matrix3.rowMul, Vector3.cross, Vector3.dot]
  ring1

/-- The actual signed Gaussian quotient of the original quartic in its original circle coordinates. -/
public theorem gaussian_position (radii : Radii) (longitude profile : UnitVertex) :
    let point := position radii longitude profile
    Implicit.gaussian (gradient radii point) (hessian radii point) =
      profile.value.re / (radii.minor * profileRadius radii profile) := by
  let point := position radii longitude profile
  let area := radii.minor * profileRadius radii profile
  let factor := 8 * radii.major * profileRadius radii profile * radii.minor
  let normal := unitNormal longitude profile
  let original := hessian radii point
  have areaPositive := Arithmetic.mul_pos_direct radii.minor_pos (profileRadius_pos radii profile)
  have factorPositive : 0 < factor := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) radii.major_pos)
      (profileRadius_pos radii profile)) radii.minor_pos
  have tangent := hessian_tangent radii longitude profile
  have determinant : Implicit.Graph.pairing original.adjugate normal normal =
      (8 * radii.major * radii.minor * profile.value.re) * (8 * radii.major * profileRadius radii profile) := by
    change Implicit.Graph.pairing (hessian radii (position radii longitude profile)).adjugate
      (unitNormal longitude profile) (unitNormal longitude profile) = _
    rw [← tangents_cross, cross_cofactor, tangent.1, tangent.2.1, tangent.2.2.1, tangent.2.2.2]
    ring1
  have scaled : Implicit.Graph.pairing original.adjugate (Vector3.scale factor normal) (Vector3.scale factor normal) =
      factor ^ 2 * Implicit.Graph.pairing original.adjugate normal normal := by
    dsimp only [Implicit.Graph.pairing, Matrix3.rowMul, Vector3.scale, Vector3.dot]; ring1
  change Implicit.gaussian (gradient radii point) original = profile.value.re / area
  rw [Implicit.gaussian_eq_adjugate, gradient_position, scaled, Vector3.quadrance_scale,
    normal_quadrance, Fraction.Field.mul_one_direct, determinant]
  apply Fraction.Field.div_eq_div_of_cross_mul
    (Fraction.Field.pow_ne_zero_direct _ (Fraction.Field.pow_ne_zero_direct factor factorPositive.ne' 2) 2)
    areaPositive.ne'
  dsimp only [factor, area]
  ring1

end Purelib.Geometry.Space.Torus
