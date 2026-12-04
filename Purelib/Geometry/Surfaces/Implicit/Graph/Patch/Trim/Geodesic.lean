module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Differential
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.NormalizedDensity
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Root-free geodesic turning of the original implicit trim jet -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature (densityTimeSlope)

variable {first last : Vector3 Rational} {firstHessian lastHessian : Matrix3 Rational} {clock : Bool}

namespace Differential

/-- The original planar velocity is the transverse part of the differentiated spatial crossing. -/
@[expose] public def planarVelocity (motion : Differential first last firstHessian lastHessian clock) :
    Point Rational :=
  ⟨motion.velocity.t, motion.velocity.r⟩

/-- The original planar acceleration is the transverse part of the spatial second derivative. -/
@[expose] public def planarAcceleration (motion : Differential first last firstHessian lastHessian clock) :
    Point Rational :=
  ⟨motion.acceleration.t, motion.acceleration.r⟩

/-- The ambient velocity norm has a uniform floor one in its original normalized clock. -/
public theorem velocityQuadrance_floor (motion : Differential first last firstHessian lastHessian clock) :
    1 ≤ motion.velocity.quadrance := by
  have paid := motion.velocity_clock
  have vertical := Arithmetic.sq_nonneg_direct motion.velocity.s
  cases clock with
  | false =>
    change motion.velocity.r = 1 at paid
    have across := Arithmetic.sq_nonneg_direct motion.velocity.t
    have all := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct across (le_rfl : (1 : Rational) ≤ 1))
      vertical
    refine (show (1 : Rational) = (0 + 1) + 0 by decide +kernel).trans_le (all.trans_eq ?_)
    unfold Vector3.quadrance Vector3.dot
    rw [paid]
    ring1
  | true =>
    change motion.velocity.t = 1 at paid
    have across := Arithmetic.sq_nonneg_direct motion.velocity.r
    have all := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (le_rfl : (1 : Rational) ≤ 1) across)
      vertical
    refine (show (1 : Rational) = (1 + 0) + 0 by decide +kernel).trans_le (all.trans_eq ?_)
    unfold Vector3.quadrance Vector3.dot
    rw [paid]
    ring1

/-- The height's Hessian contraction in the actual normalized spatial direction. -/
@[expose] public def heightSecond (motion : Differential first last firstHessian lastHessian clock) : Rational :=
  -pairing firstHessian motion.velocity motion.velocity / first.s

/-- The original graph height velocity reads its slope in the same original planar direction. -/
public theorem velocity_height (motion : Differential first last firstHessian lastHessian clock)
    (nonzero : first.s ≠ 0) :
    motion.velocity.s = (slope first).x * motion.velocity.t + (slope first).y * motion.velocity.r := by
  let v := motion.velocity
  have original := motion.first_tangent
  have normal := slope_mul first nonzero
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  have cleared : ((slope first).x * v.t + (slope first).y * v.r) * first.s =
      (slope first).x * first.s * v.t + (slope first).y * first.s * v.r := by ring1
  change v.s * first.s = _
  rw [cleared, normal.1, normal.2]
  change first.t * v.t + first.r * v.r + first.s * v.s = 0 at original
  calc
    _ = (first.t * v.t + first.r * v.r + first.s * v.s) -
          (first.t * v.t + first.r * v.r) := by ring1
    _ = _ := by rw [original]; ring1

/-- The actual second derivative of the graph adds the original Hessian contraction to its slope term. -/
public theorem acceleration_height (motion : Differential first last firstHessian lastHessian clock)
    (nonzero : first.s ≠ 0) :
    motion.acceleration.s =
      (slope first).x * motion.acceleration.t + (slope first).y * motion.acceleration.r + motion.heightSecond := by
  let a := motion.acceleration
  have original := motion.first_acceleration
  have normal := slope_mul first nonzero
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  have cleared : ((slope first).x * a.t + (slope first).y * a.r + motion.heightSecond) * first.s =
      (slope first).x * first.s * a.t + (slope first).y * first.s * a.r + motion.heightSecond * first.s := by ring1
  change a.s * first.s = _
  rw [cleared, normal.1, normal.2, heightSecond, Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
  change first.t * a.t + first.r * a.r + first.s * a.s =
    -pairing firstHessian motion.velocity motion.velocity at original
  calc
    _ = (first.t * a.t + first.r * a.r + first.s * a.s) -
          (first.t * a.t + first.r * a.r) := by ring1
    _ = _ := by rw [original]; ring1

/-- The original graph area determinant, with no choice of square root. -/
@[expose] public def areaDeterminant (first : Vector3 Rational) : Rational :=
  (gram (slope first)).determinant

/-- The normal's tangential projection gives the graph's covariant acceleration in its original coordinates. -/
@[expose] public def covariantAcceleration (motion : Differential first last firstHessian lastHessian clock) :
    Point Rational :=
  let h := slope first
  let d := areaDeterminant first
  let change := motion.heightSecond / d
  ⟨motion.acceleration.t + h.x * change, motion.acceleration.r + h.y * change⟩

/-- The actual ambient oriented determinant agrees with the original covariant alternating product.

The nonunit graph normal is the original gradient divided by its
normal partial. Its oriented volume equals the covariant numerator
times the actual graph metric determinant.
-/
public theorem ambientTurning_eq (motion : Differential first last firstHessian lastHessian clock)
    (nonzero : first.s ≠ 0) :
    Vector3.determinant motion.velocity motion.acceleration (first.scale first.s⁻¹) =
      areaDeterminant first * positionDeterminant motion.planarVelocity motion.covariantAcceleration := by
  let h := slope first
  let v := motion.velocity
  let a := motion.acceleration
  let d := areaDeterminant first
  let k := motion.heightSecond
  have normal : first.scale first.s⁻¹ = ⟨-h.x, -h.y, 1⟩ := by
    apply Vector3.ext
    · unfold h slope
      dsimp only [Vector3.scale]
      rw [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    · unfold h slope
      dsimp only [Vector3.scale]
      rw [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    · exact Fraction.Field.inv_mul_cancel _ nonzero
  have determinant : d = 1 + h.x ^ 2 + h.y ^ 2 := gram_determinant h
  have positive : 0 < d :=
    (show (0 : Rational) < 1 by decide +kernel).trans_le (gram_determinant_floor h)
  have cleared : d * (k / d) = k := by
    rw [mul_comm, Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
  rw [normal]
  change Vector3.determinant v a ⟨-h.x, -h.y, 1⟩ =
    d * positionDeterminant ⟨v.t, v.r⟩ ⟨a.t + h.x * (k / d), a.r + h.y * (k / d)⟩
  calc
    _ = d * (v.t * a.r - v.r * a.t) + (v.t * h.y - v.r * h.x) * k := by
      dsimp only [Vector3.determinant]
      rw [show v.s = h.x * v.t + h.y * v.r from motion.velocity_height nonzero,
        show a.s = h.x * a.t + h.y * a.r + k from motion.acceleration_height nonzero, determinant]
      ring1
    _ = d * (v.t * a.r - v.r * a.t) + (v.t * h.y - v.r * h.x) * (d * (k / d)) :=
      congrArg (fun scalar => d * (v.t * a.r - v.r * a.t) + (v.t * h.y - v.r * h.x) * scalar) cleared.symm
    _ = _ := by dsimp only [positionDeterminant]; ring1

/-- The unweighted intrinsic turning coefficient on the original normalized trim clock. -/
@[expose] public def geodesicRate (motion : Differential first last firstHessian lastHessian clock) : Rational :=
  positionDeterminant motion.planarVelocity motion.covariantAcceleration / motion.velocity.quadrance

/-- The first graph slope changes by differentiating the original polynomial along the actual trim direction. -/
@[expose] public def firstSlopeRate (motion : Differential first last firstHessian lastHessian clock) : Rational :=
  -pairing firstHessian motion.velocity (tangentX (slope first)) / first.s

/-- The exact first-axis frame connection contraction on the actual original trim jet. -/
@[expose] public def connectionRate (motion : Differential first last firstHessian lastHessian clock) : Rational :=
  let h := slope first
  h.y * motion.firstSlopeRate / (areaDeterminant first * (1 + h.x ^ 2))

/-- The positive chart orientation traverses the boundary of the original sublevel in this clock direction. -/
public def boundaryForward (clock : Bool) {range : Interval.Bounds} (signed : StrictSign range) : Bool :=
  match signed with
  | .positive _ => !clock
  | .negative _ => clock

/-- A positive solve derivative traverses the boundary forward only on the second chart clock. -/
public theorem boundaryForward_positive (clock : Bool) {range : Interval.Bounds}
    (signed : 0 < range.lower) : boundaryForward clock (.positive signed) = !clock :=
  (rfl)

/-- A negative solve derivative traverses the boundary forward only on the first chart clock. -/
public theorem boundaryForward_negative (clock : Bool) {range : Interval.Bounds}
    (signed : range.upper < 0) : boundaryForward clock (.negative signed) = clock :=
  (rfl)

/-- Read the actual directed rate without changing its original parameter tag or rechecking the original jet. -/
@[expose] public def directed (forward : Bool) (rate : Rational) : Rational :=
  if forward then rate else -rate

/-- Signed geodesic turning on the original tag in rational full-turn units. -/
public def periodGeodesic (motion : Differential first last firstHessian lastHessian clock)
    (grid : Quadrature) (forward : Bool) : Rational :=
  directed forward motion.geodesicRate * (grid.density (areaDeterminant first) / grid.fullTurnDenominator)

/-- The same original physical tag with its signed first-axis connection in full-turn units. -/
public def periodConnection (motion : Differential first last firstHessian lastHessian clock)
    (grid : Quadrature) (forward : Bool) : Rational :=
  directed forward motion.connectionRate * (grid.density (areaDeterminant first) / grid.fullTurnDenominator)

/-- The full-turn geodesic reading uses the original covariant rate and the actual determinant density. -/
public theorem periodGeodesic_read (motion : Differential first last firstHessian lastHessian clock)
    (grid : Quadrature) (forward : Bool) :
    motion.periodGeodesic grid forward =
      directed forward motion.geodesicRate * (grid.density (areaDeterminant first) / grid.fullTurnDenominator) := by
  unfold periodGeodesic
  rfl

/-- The full-turn connection reading uses the original first-axis form and the same determinant density. -/
public theorem periodConnection_read (motion : Differential first last firstHessian lastHessian clock)
    (grid : Quadrature) (forward : Bool) :
    motion.periodConnection grid forward =
      directed forward motion.connectionRate * (grid.density (areaDeterminant first) / grid.fullTurnDenominator) := by
  unfold periodConnection
  rfl

/-- Independent period clocks compare the actual signed geodesic coefficient at the same original trim tag. -/
public theorem periodGeodesic_gap (motion : Differential first last firstHessian lastHessian clock)
    (earlier later : Quadrature) (forward : Bool) :
    let d := areaDeterminant first
    Fraction.abs (motion.periodGeodesic earlier forward - motion.periodGeodesic later forward) ≤
      Fraction.abs (directed forward motion.geodesicRate) *
        (densityTimeSlope 1 d + d * ((1 : Rational) / 2)⁻¹ * (16 * densityTimeSlope 1 1)) *
        ((1 / 2 : Rational) ^ earlier.depth + (1 / 2 : Rational) ^ later.depth) := by
  let d := areaDeterminant first
  let rate := directed forward motion.geodesicRate
  let a := earlier.density d / earlier.fullTurnDenominator
  let b := later.density d / later.fullTurnDenominator
  have bound := earlier.normalized_density_depth_error later (by decide +kernel : (0 : Rational) < 1)
    le_rfl (gram_determinant_floor (slope first)) (show d ≤ d from le_rfl)
  change Fraction.abs (rate * a - rate * b) ≤ _
  rw [show rate * a - rate * b = rate * (a - b) by ring1, Bounds.Abs.abs_mul_direct]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct bound (Arithmetic.abs_nonneg_direct rate)).trans_eq
    (by ring1)

end Differential

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim
