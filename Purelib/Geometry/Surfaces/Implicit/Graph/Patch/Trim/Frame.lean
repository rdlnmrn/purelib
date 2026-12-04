module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Geodesic
public import Purelib.Geometry.Rational.Plane.Turn.Differential.VariableParameter
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The actual moving first-axis frame of an implicit trim jet -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Differential

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational.Plane.Turn.Differential.VariableParameter (eta)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {first last : Vector3 Rational} {firstHessian lastHessian : Matrix3 Rational} {clock : Bool}
  (motion : Differential first last firstHessian lastHessian clock)

/-- The original polynomial's second graph slope changes along the actual trim direction. -/
@[expose] public def secondSlopeRate : Rational :=
  -pairing firstHessian motion.velocity (tangentY (slope first)) / first.s

/-- The genuine first-axis frame ray retains the actual graph determinant as its parameter. -/
@[expose] public def frameRay : Pair Rational (areaDeterminant first) :=
  let h := slope first
  let v := motion.velocity
  ⟨(1 + h.x ^ 2) * v.t + (h.x * h.y) * v.r, v.r⟩

/-- Differentiate the original covariant first row and the original planar tangent in the same clock. -/
@[expose] public def frameRayRate : Pair Rational (areaDeterminant first) :=
  let h := slope first
  let dx := motion.firstSlopeRate
  let dy := motion.secondSlopeRate
  let v := motion.velocity
  let a := motion.acceleration
  ⟨(1 + h.x ^ 2) * a.t + (h.x * h.y) * a.r +
      2 * h.x * dx * v.t + (dx * h.y + h.x * dy) * v.r, a.r⟩

/-- The original determinant changes with both actual graph slope rates. -/
@[expose] public def areaDeterminantRate : Rational :=
  let h := slope first
  2 * h.x * motion.firstSlopeRate + 2 * h.y * motion.secondSlopeRate

/-- The angular part on the same actual moving graph frame and normalized trim clock. -/
@[expose] public def angularRate : Rational :=
  eta motion.frameRay motion.frameRayRate motion.areaDeterminantRate

/-- The two original slope rates contract to the actual differentiated height. -/
private theorem heightSecond_eq (regular : first.s ≠ 0) :
    motion.heightSecond = motion.firstSlopeRate * motion.velocity.t + motion.secondSlopeRate * motion.velocity.r := by
  let h := slope first
  let v := motion.velocity
  have asTangents : v = ((tangentX h).scale v.t).add ((tangentY h).scale v.r) := by
    apply Vector3.ext
    · dsimp only [tangentX, tangentY, Vector3.add, Vector3.scale]
      ring1
    · dsimp only [tangentX, tangentY, Vector3.add, Vector3.scale]
      ring1
    · rw [show v.s = h.x * v.t + h.y * v.r from motion.velocity_height regular]
      dsimp only [tangentX, tangentY, Vector3.add, Vector3.scale]
      ring1
  have contraction : pairing firstHessian v v =
      v.t * pairing firstHessian v (tangentX h) + v.r * pairing firstHessian v (tangentY h) := by
    calc
      _ = pairing firstHessian v (((tangentX h).scale v.t).add ((tangentY h).scale v.r)) :=
        congrArg (pairing firstHessian v) asTangents
      _ = _ := by dsimp only [pairing, Vector3.dot, Vector3.scale, Vector3.add]; ring1
  unfold heightSecond firstSlopeRate secondSlopeRate
  change -pairing firstHessian v v / first.s =
    -pairing firstHessian v (tangentX h) / first.s * v.t +
      -pairing firstHessian v (tangentY h) / first.s * v.r
  rw [contraction, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The first-axis ray norm is the physical velocity quadrance times the actual first metric coefficient. -/
public theorem frameNorm (regular : first.s ≠ 0) :
    motion.frameRay.norm = (1 + (slope first).x ^ 2) * motion.velocity.quadrance := by
  have read := motion.velocity_height regular
  have metric : areaDeterminant first = 1 + (slope first).x ^ 2 + (slope first).y ^ 2 := gram_determinant _
  dsimp only [frameRay, Pair.norm, Vector3.quadrance, Vector3.dot]
  rw [read, metric]
  ring1

/-- The actual graph-frame eta and connection recover the original covariant trim rate.

Both differentiated equations give the same original velocity and
acceleration. The determinant variation in the moving frame cancels
with the original first-axis connection term by rational identities.
-/
public theorem geodesicRate_eq_angular_add_connection (regular : first.s ≠ 0) :
    motion.geodesicRate = motion.angularRate + motion.connectionRate := by
  let h := slope first
  let dx := motion.firstSlopeRate
  let dy := motion.secondSlopeRate
  let v := motion.velocity
  let a := motion.acceleration
  let e := 1 + h.x ^ 2
  let d := areaDeterminant first
  let q := v.quadrance
  let raw := (v.t * a.r - v.r * a.t)
  let cross := (v.t * h.y - v.r * h.x)
  let k := motion.heightSecond
  let frame := motion.frameRay
  let velocity := motion.frameRayRate
  let trace := motion.areaDeterminantRate
  let numerator := frame.re * velocity.im - frame.im * velocity.re +
    frame.re * frame.im * (trace / (2 * d))
  have simpleE : (1 : Rational) ≤ e := by
    unfold e
    exact (show (1 : Rational) = 1 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct _))
  have onePositive : (0 : Rational) < 1 := by decide +kernel
  have ePos : 0 < e := onePositive.trans_le simpleE
  have dPos : 0 < d := onePositive.trans_le (gram_determinant_floor h)
  have qPos : 0 < q := onePositive.trans_le motion.velocityQuadrance_floor
  let factor := (d * e) * q
  have factorPos : 0 < factor := Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct dPos ePos) qPos
  have traceClear : (trace / (2 * d)) * d = h.x * dx + h.y * dy := by
    have two : (0 : Rational) < 2 := by decide +kernel
    apply Fraction.Field.mul_right_cancel_of_ne two.ne'
    calc
      _ = (trace / (2 * d)) * (2 * d) := by ring1
      _ = trace := Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.mul_pos_direct two dPos).ne'
      _ = _ := by unfold trace areaDeterminantRate h dx dy; ring1
  have turnClear : motion.geodesicRate * factor = e * (d * raw + cross * k) := by
    change positionDeterminant motion.planarVelocity motion.covariantAcceleration / q * ((d * e) * q) = _
    let top := positionDeterminant motion.planarVelocity motion.covariantAcceleration
    change top / q * ((d * e) * q) = _
    rw [show top / q * ((d * e) * q) = (top / q * q) * (d * e) by ring1,
      Fraction.Field.div_mul_cancel_of_ne _ _ qPos.ne']
    have scaled : top = raw + cross * (k / d) := by
      unfold top raw cross
      dsimp only [planarVelocity, covariantAcceleration, positionDeterminant, v, a, h, k, d]
      ring1
    rw [scaled]
    calc
      _ = e * (d * raw + cross * ((k / d) * d)) := by ring1
      _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ dPos.ne']
  have angleClear : motion.angularRate * factor = d * numerator := by
    have norm_eq : frame.norm = e * q := motion.frameNorm regular
    change numerator / frame.norm * ((d * e) * q) = _
    rw [norm_eq, show numerator / (e * q) * ((d * e) * q) = (numerator / (e * q) * (e * q)) * d by ring1,
      Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.mul_pos_direct ePos qPos).ne']
    ring1
  have connectionClear : motion.connectionRate * factor = h.y * dx * q := by
    change h.y * dx / (d * e) * ((d * e) * q) = _
    rw [← mul_assoc, Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.mul_pos_direct dPos ePos).ne']
  apply Fraction.Field.mul_right_cancel_of_ne factorPos.ne'
  rw [show (motion.angularRate + motion.connectionRate) * factor =
    motion.angularRate * factor + motion.connectionRate * factor by ring1, turnClear, angleClear, connectionClear]
  have shape : d = 1 + h.x ^ 2 + h.y ^ 2 := gram_determinant h
  have scaledAngle :
      d * numerator = d * (frame.re * velocity.im - frame.im * velocity.re) +
        frame.re * frame.im * ((trace / (2 * d)) * d) := by unfold numerator; ring1
  rw [scaledAngle, traceClear, show k = dx * v.t + dy * v.r from motion.heightSecond_eq regular]
  have speed : q = v.t ^ 2 + v.r ^ 2 + (h.x * v.t + h.y * v.r) ^ 2 := by
    unfold q Vector3.quadrance Vector3.dot
    rw [show v.s = h.x * v.t + h.y * v.r from motion.velocity_height regular]
    ring1
  rw [shape, speed]
  dsimp only [frame, velocity, frameRay, frameRayRate, e, raw, cross, h, v, a, dx, dy]
  ring1

/-- Calibrate the same original frame turn in signed full-turn units. -/
public def periodAngular (grid : Quadrature) (forward : Bool) : Rational :=
  directed forward motion.angularRate * (grid.density (areaDeterminant first) / grid.fullTurnDenominator)

/-- The original signed angular rate uses the same determinant density as the geodesic rate. -/
public theorem periodAngular_read (grid : Quadrature) (forward : Bool) :
    motion.periodAngular grid forward =
      directed forward motion.angularRate * (grid.density (areaDeterminant first) / grid.fullTurnDenominator) := (rfl)

/-- The exact original signed geodesic reading is the sum of its angular and connection terms. -/
public theorem periodGeodesic_eq (regular : first.s ≠ 0) (grid : Quadrature) (forward : Bool) :
    motion.periodGeodesic grid forward = motion.periodAngular grid forward + motion.periodConnection grid forward := by
  unfold periodAngular
  rw [motion.periodGeodesic_read, motion.periodConnection_read,
    motion.geodesicRate_eq_angular_add_connection regular]
  let weight := grid.density (areaDeterminant first) / grid.fullTurnDenominator
  cases forward
  · change -(motion.angularRate + motion.connectionRate) * weight =
      -motion.angularRate * weight + -motion.connectionRate * weight
    ring1
  · change (motion.angularRate + motion.connectionRate) * weight =
      motion.angularRate * weight + motion.connectionRate * weight
    ring1

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Differential
