module

public import Purelib.LinearAlgebra.Coordinates3.Matrix
public import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Fin.Cases
import Purelib.Tactic.Ring

/-! # Exact radial coordinates of the implicit ring torus

The positive quartic equation specifies a rational radial coordinate on
each rational point of the ring torus. Its two circle equations follow by
rational arithmetic and supply the nonzero-gradient certificate.
-/

namespace Purelib.Geometry.Space.Torus

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate

set_option genInjectivity false in
/-- The major and minor radii of a ring torus with a positive central clearance. -/
public structure Radii where
  /-- The radius of the circle through the tube centers. -/
  major : Rational
  /-- The radius of each tube cross-section. -/
  minor : Rational
  /-- The tube cross-section has positive radius. -/
  minor_pos : 0 < minor
  /-- The tube stays away from the central axis. -/
  minor_lt_major : minor < major

namespace Radii

/-- The original major radius is positive. -/
public theorem major_pos (radii : Radii) : 0 < radii.major :=
  radii.minor_pos.trans radii.minor_lt_major

end Radii

/-- The horizontal squared distance of the point from the central axis. -/
public def horizontalQuadrance (point : Vector3 Rational) : Rational :=
  point.t ^ 2 + point.r ^ 2

/-- The positive quadratic factor in the quartic equation. -/
public def quadraticFactor (radii : Radii) (point : Vector3 Rational) : Rational :=
  horizontalQuadrance point + point.s ^ 2 + radii.major ^ 2 - radii.minor ^ 2

/-- The original quartic whose zero level describes the ring torus. -/
public def quartic (radii : Radii) (point : Vector3 Rational) : Rational :=
  (quadraticFactor radii point) ^ 2 - 4 * radii.major ^ 2 * horizontalQuadrance point

/-- The three explicit scalar partials of the ring torus quartic. -/
public def gradient (radii : Radii) (point : Vector3 Rational) : Vector3 Rational :=
  let factor := quadraticFactor radii point
  let radial := factor - 2 * radii.major ^ 2
  ⟨4 * point.t * radial, 4 * point.r * radial, 4 * point.s * factor⟩

/-- The retained gradient is expressed by the original quadratic factor at the same point. -/
public theorem gradient_eq (radii : Radii) (point : Vector3 Rational) :
    let q := quadraticFactor radii point
    gradient radii point =
      ⟨4 * point.t * (q - 2 * radii.major ^ 2), 4 * point.r * (q - 2 * radii.major ^ 2), 4 * point.s * q⟩ := (rfl)

/-- The quadratic factor determines the cylindrical radius at a point of the quartic. -/
public def horizontalRadius (radii : Radii) (point : Vector3 Rational) : Rational :=
  quadraticFactor radii point / (2 * radii.major)

/-- The quadratic factor is positive throughout rational space. -/
public theorem quadraticFactor_pos (radii : Radii) (point : Vector3 Rational) :
    0 < quadraticFactor radii point := by
  have gap := Arithmetic.sub_pos_direct radii.minor_lt_major
  have sum := Arithmetic.add_pos_of_pos_of_nonneg_direct radii.major_pos radii.minor_pos.le
  have positional := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct point.t)
      (Arithmetic.sq_nonneg_direct point.r)) (Arithmetic.sq_nonneg_direct point.s)
  rw [show (0 : Rational) + 0 + 0 = 0 by ring1] at positional
  have positive := Arithmetic.add_pos_of_nonneg_of_pos_direct positional (Arithmetic.mul_pos_direct gap sum)
  exact positive.trans_eq (by unfold quadraticFactor horizontalQuadrance; ring1)

/-- The recovered cylindrical radius stays strictly above the central axis. -/
public theorem horizontalRadius_pos (radii : Radii) (point : Vector3 Rational) :
    0 < horizontalRadius radii point :=
  Fraction.Order.Field.div_pos_direct (quadraticFactor_pos radii point)
    (Arithmetic.mul_pos_direct (by decide +kernel) radii.major_pos)

/-- The recovered radius times the original denominator reads back the quadratic factor. -/
public theorem horizontalRadius_mul (radii : Radii) (point : Vector3 Rational) :
    horizontalRadius radii point * (2 * radii.major) = quadraticFactor radii point :=
  Fraction.Field.div_mul_cancel_of_ne _ _
    (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 2) radii.major_pos).ne'

/-- On the quartic, the recovered positive radius has exactly the horizontal quadrance.

The quotient uses the equation's positive quadratic factor. The identity
identifies the original radius without an additional square-root operation.
-/
public theorem horizontalRadius_sq (radii : Radii) (point : Vector3 Rational)
    (onLevel : quartic radii point = 0) :
    (horizontalRadius radii point) ^ 2 = horizontalQuadrance point := by
  let denominator := 2 * radii.major
  have denominatorPos : 0 < denominator :=
    Arithmetic.mul_pos_direct (by decide +kernel) radii.major_pos
  have factorEq : (quadraticFactor radii point) ^ 2 = 4 * radii.major ^ 2 * horizontalQuadrance point := by
    change (quadraticFactor radii point) ^ 2 - 4 * radii.major ^ 2 * horizontalQuadrance point = 0 at onLevel
    calc
      (quadraticFactor radii point) ^ 2 =
          ((quadraticFactor radii point) ^ 2 - 4 * radii.major ^ 2 * horizontalQuadrance point) +
            4 * radii.major ^ 2 * horizontalQuadrance point := by ring1
      _ = _ := by rw [onLevel]; ring1
  apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.pow_ne_zero_direct _ denominatorPos.ne' 2)
  calc
    _ = (horizontalRadius radii point * denominator) ^ 2 := by ring1
    _ = (quadraticFactor radii point) ^ 2 := by rw [horizontalRadius_mul]
    _ = _ := by rw [factorEq]; dsimp only [denominator]; ring1

/-- The original point's recovered radial and vertical coordinates lie on the tube circle. -/
public theorem profile_circle (radii : Radii) (point : Vector3 Rational)
    (onLevel : quartic radii point = 0) :
    (horizontalRadius radii point - radii.major) ^ 2 + point.s ^ 2 = radii.minor ^ 2 := by
  have squares := horizontalRadius_sq radii point onLevel
  have factor := horizontalRadius_mul radii point
  calc
    _ = (horizontalRadius radii point) ^ 2 + point.s ^ 2 + radii.major ^ 2 -
        horizontalRadius radii point * (2 * radii.major) := by ring1
    _ = _ := by rw [squares, factor]; unfold quadraticFactor; ring1

/-- The two recovered circle equations give the original quartic and its exact cylindrical radius. -/
public theorem quartic_eq_zero_of_profile (radii : Radii) (point : Vector3 Rational) (radius : Rational)
    (horizontal : horizontalQuadrance point = radius ^ 2)
    (profile : (radius - radii.major) ^ 2 + point.s ^ 2 = radii.minor ^ 2) :
    quartic radii point = 0 ∧ horizontalRadius radii point = radius := by
  have factor : quadraticFactor radii point = radius * (2 * radii.major) := by
    rw [quadraticFactor, horizontal]
    calc
      _ = radius * (2 * radii.major) +
          ((radius - radii.major) ^ 2 + point.s ^ 2 - radii.minor ^ 2) := by ring1
      _ = _ := by rw [profile]; ring1
  constructor
  · rw [quartic, factor, horizontal]
    ring1
  · apply Fraction.Field.mul_right_cancel_of_ne
      (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 2) radii.major_pos).ne'
    rw [horizontalRadius_mul, factor]

/-- The cylindrical quadrance reads the original two horizontal coordinates. -/
public theorem horizontalQuadrance_eq (point : Vector3 Rational) :
    horizontalQuadrance point = point.t ^ 2 + point.r ^ 2 := (rfl)

/-- The original ring torus quartic has a nonzero gradient on its entire rational zero level.

The profile circle supplies a contradiction at a putative critical point:
its vertical coordinate vanishes and its recovered radius is the major
radius, forcing the strictly positive minor radius to have zero square.
-/
public theorem gradient_ne_zero (radii : Radii) (point : Vector3 Rational)
    (onLevel : quartic radii point = 0) : gradient radii point ≠ ⟨0, 0, 0⟩ := by
  intro vanishes
  have nonzeroFour : (4 : Rational) ≠ 0 := by decide +kernel
  have factorNonzero := (quadraticFactor_pos radii point).ne'
  have vertical : 4 * point.s * quadraticFactor radii point = 0 := congrArg Vector3.s vanishes
  have zScaled : 4 * point.s = 0 :=
    Fraction.Field.mul_right_cancel_of_ne factorNonzero
      (vertical.trans (Fraction.Field.zero_mul_direct _).symm)
  have z : point.s = 0 :=
    Fraction.mul_left_cancel_of_nonzero nonzeroFour (zScaled.trans (Fraction.Field.mul_zero_direct _).symm)
  have radiusPos := horizontalRadius_pos radii point
  have radiusSq := horizontalRadius_sq radii point onLevel
  have horizontal : horizontalQuadrance point ≠ 0 :=
    ((Arithmetic.exact_rational_sq_pos radiusPos.ne').trans_eq radiusSq).ne'
  have radial : quadraticFactor radii point - 2 * radii.major ^ 2 = 0 := by
    by_cases xZero : point.t = 0
    · have yNonzero : point.r ≠ 0 := by
        intro yZero
        apply horizontal
        rw [horizontalQuadrance, xZero, yZero]
        decide +kernel
      have alongY : 4 * point.r * (quadraticFactor radii point - 2 * radii.major ^ 2) = 0 :=
        congrArg Vector3.r vanishes
      exact Fraction.mul_left_cancel_of_nonzero (Fraction.Field.mul_ne_zero_direct nonzeroFour yNonzero)
        (alongY.trans (Fraction.Field.mul_zero_direct _).symm)
    · have alongX : 4 * point.t * (quadraticFactor radii point - 2 * radii.major ^ 2) = 0 :=
        congrArg Vector3.t vanishes
      exact Fraction.mul_left_cancel_of_nonzero (Fraction.Field.mul_ne_zero_direct nonzeroFour xZero)
        (alongX.trans (Fraction.Field.mul_zero_direct _).symm)
  have factor : quadraticFactor radii point = 2 * radii.major ^ 2 := by
    calc
      _ = (quadraticFactor radii point - 2 * radii.major ^ 2) + 2 * radii.major ^ 2 := by ring1
      _ = _ := by rw [radial]; ring1
  have radiusEq : horizontalRadius radii point = radii.major := by
    apply Fraction.Field.mul_right_cancel_of_ne
      (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 2) radii.major_pos).ne'
    rw [horizontalRadius_mul, factor]
    ring1
  have profile := profile_circle radii point onLevel
  rw [radiusEq, z] at profile
  have zeroSquare : radii.minor ^ 2 = 0 := profile.symm.trans (by ring1)
  exact (Arithmetic.exact_rational_sq_pos radii.minor_pos.ne').ne' zeroSquare

/-- A displayed monomial with its coefficient in three variables. -/
private def monomial (x y z : Nat) (coefficient : Rational) : Term Rational 3 :=
  ⟨.cons x (.cons y (.cons z .nil)), coefficient⟩

/-- The displayed term evaluates in the original coordinate order. -/
private theorem monomial_eval (point : Fin 3 → Rational) (x y z : Nat) (coefficient : Rational) :
    (monomial x y z coefficient).eval point =
      coefficient * (point 0 ^ x * (point 1 ^ y * (point 2 ^ z * 1))) := rfl

/-- The first finite coordinate lowers the first exponent. -/
private theorem monomial_derivative_x (x y z : Nat) (coefficient : Rational) :
    (monomial x y z coefficient).coordinateDerivative 0 =
      monomial (x - 1) y z (coefficient * (x : Rational)) := rfl

/-- The second finite coordinate lowers the second exponent. -/
private theorem monomial_derivative_y (x y z : Nat) (coefficient : Rational) :
    (monomial x y z coefficient).coordinateDerivative 1 =
      monomial x (y - 1) z (coefficient * (y : Rational)) := rfl

/-- The third finite coordinate lowers the third exponent. -/
private theorem monomial_derivative_z (x y z : Nat) (coefficient : Rational) :
    (monomial x y z coefficient).coordinateDerivative 2 =
      monomial x y (z - 1) (coefficient * (z : Rational)) := rfl

/-- Expand the original ring torus quartic as its finite list of terms. -/
private def terms (radii : Radii) : List (Term Rational 3) :=
  let middle := radii.major ^ 2 - radii.minor ^ 2
  let horizontal := -2 * (radii.major ^ 2 + radii.minor ^ 2)
  [monomial 4 0 0 1, monomial 0 4 0 1, monomial 0 0 4 1,
    monomial 2 2 0 2, monomial 2 0 2 2, monomial 0 2 2 2,
    monomial 2 0 0 horizontal, monomial 0 2 0 horizontal, monomial 0 0 2 (2 * middle),
    monomial 0 0 0 (middle ^ 2)]

/-- The ring torus quartic in the original finite coordinate order. -/
public def equation (radii : Radii) : Sparse Rational 3 :=
  Sparse.ofTerms (terms radii)

/-- The original sparse polynomial evaluates to the ring torus quartic. -/
public theorem equation_eval (radii : Radii) (point : Fin 3 → Rational) :
    (equation radii).eval point = quartic radii ⟨point 0, point 1, point 2⟩ := by
  rw [equation, Sparse.eval_ofTerms, quartic, quadraticFactor, horizontalQuadrance]
  simp only [terms, Terms.eval, monomial_eval]
  ring1

/-- Evaluate the original term list's derivative in the selected finite coordinate. -/
public theorem equation_derivative (radii : Radii) (point : Fin 3 → Rational) (direction : Fin 3) :
    ((equation radii).coordinateDerivative direction).eval point =
      let derived := gradient radii ⟨point 0, point 1, point 2⟩
      Fin.cases derived.t (fun tail => Fin.cases derived.r (fun _ => derived.s) tail) direction := by
  rw [equation, Sparse.eval_coordinateDerivative_ofTerms]
  rcases Purelib.Data.Fin.Cases.three direction with rfl | rfl | rfl
  · change _ = (gradient radii ⟨point 0, point 1, point 2⟩).t
    simp only [terms, List.map, Terms.eval, monomial_derivative_x, monomial_eval]
    rw [show (4 : Nat) - 1 = 3 from rfl, show (2 : Nat) - 1 = 1 from rfl, show (0 : Nat) - 1 = 0 from rfl]
    dsimp only [gradient, quadraticFactor, horizontalQuadrance]
    ring1
  · change _ = (gradient radii ⟨point 0, point 1, point 2⟩).r
    simp only [terms, List.map, Terms.eval, monomial_derivative_y, monomial_eval]
    rw [show (4 : Nat) - 1 = 3 from rfl, show (2 : Nat) - 1 = 1 from rfl, show (0 : Nat) - 1 = 0 from rfl]
    dsimp only [gradient, quadraticFactor, horizontalQuadrance]
    ring1
  · change _ = (gradient radii ⟨point 0, point 1, point 2⟩).s
    simp only [terms, List.map, Terms.eval, monomial_derivative_z, monomial_eval]
    rw [show (4 : Nat) - 1 = 3 from rfl, show (2 : Nat) - 1 = 1 from rfl, show (0 : Nat) - 1 = 0 from rfl]
    dsimp only [gradient, quadraticFactor, horizontalQuadrance]
    ring1

/-- The exact ambient Hessian of the original ring torus quartic. -/
@[expose] public def hessian (radii : Radii) (point : Vector3 Rational) : Matrix3 Rational :=
  let q := quadraticFactor radii point
  let horizontal := 4 * (q - 2 * radii.major ^ 2)
  let vertical := 4 * q
  ⟨8 * point.t ^ 2 + horizontal, 8 * point.t * point.r, 8 * point.t * point.s,
    8 * point.r * point.t, 8 * point.r ^ 2 + horizontal, 8 * point.r * point.s,
    8 * point.s * point.t, 8 * point.s * point.r, 8 * point.s ^ 2 + vertical⟩

/-- Read the original ambient Hessian in the original finite coordinate order. -/
@[expose] public def hessianEntry (matrix : Matrix3 Rational) (row column : Fin 3) : Rational :=
  Fin.cases (Fin.cases matrix.tt (fun index => Fin.cases matrix.tr (fun _ => matrix.ts) index) column)
    (fun index => Fin.cases
      (Fin.cases matrix.rt (fun tail => Fin.cases matrix.rr (fun _ => matrix.rs) tail) column)
      (fun _ => Fin.cases matrix.st (fun tail => Fin.cases matrix.sr (fun _ => matrix.ss) tail) column) index) row

/-- Each displayed Hessian entry is the actual twice-differentiated original sparse coefficient polynomial. -/
public theorem equation_hessian (radii : Radii) (point : Fin 3 → Rational) (row column : Fin 3) :
    (((equation radii).coordinateDerivative row).coordinateDerivative column).eval point =
      hessianEntry (hessian radii ⟨point 0, point 1, point 2⟩) row column := by
  rw [equation, Sparse.eval_secondCoordinateDerivative_ofTerms]
  let ambient : Vector3 Rational := ⟨point 0, point 1, point 2⟩
  rcases Purelib.Data.Fin.Cases.three row with rfl | rfl | rfl <;>
    rcases Purelib.Data.Fin.Cases.three column with rfl | rfl | rfl
  all_goals
    first
    | change _ = (hessian radii ambient).tt
    | change _ = (hessian radii ambient).tr
    | change _ = (hessian radii ambient).ts
    | change _ = (hessian radii ambient).rt
    | change _ = (hessian radii ambient).rr
    | change _ = (hessian radii ambient).rs
    | change _ = (hessian radii ambient).st
    | change _ = (hessian radii ambient).sr
    | change _ = (hessian radii ambient).ss
  all_goals
    dsimp only [-eq_self, -iff_self, terms, List.map, Terms.eval, monomial_derivative_x, monomial_derivative_y,
      monomial_derivative_z, monomial_eval, ambient, hessian, quadraticFactor, horizontalQuadrance]
    simp only [-eq_self, -iff_self, show (4 : Nat) - 1 = 3 from rfl, show (3 : Nat) - 1 = 2 from rfl,
      show (2 : Nat) - 1 = 1 from rfl, show (1 : Nat) - 1 = 0 from rfl]
    ring1

/-- The checked sparse ring torus equation has a certified nonzero derivative at each rational zero. -/
public def regularDirection (radii : Radii) (point : Fin 3 → Rational)
    (onLevel : (equation radii).eval point = 0) :
    { direction : Fin 3 // ((equation radii).coordinateDerivative direction).eval point ≠ 0 } :=
  let ambient : Vector3 Rational := ⟨point 0, point 1, point 2⟩
  let actual := gradient radii ambient
  if first : actual.t = 0 then
    if second : actual.r = 0 then
      ⟨2, by
        rw [equation_derivative]
        change actual.s ≠ 0
        intro third
        have nonzero := gradient_ne_zero radii ambient ((equation_eval radii point).symm.trans onLevel)
        exact nonzero (Vector3.ext first second third)⟩
    else ⟨1, by rw [equation_derivative]; exact second⟩
  else ⟨0, by rw [equation_derivative]; exact first⟩

end Purelib.Geometry.Space.Torus
