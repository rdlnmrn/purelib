module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The actual differentiated intersection of a graph patch and a trim level -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

/-- Select the original transverse coordinate used as the clock, in the graph's positive cyclic order. -/
@[expose] public def clockCoordinate (firstClock : Bool) (vector : Vector3 Rational) : Rational :=
  if firstClock then vector.t else vector.r

/-- The corresponding original ambient axis of the clock. -/
@[expose] public def clockAxis (normal : Fin 3) (firstClock : Bool) : Fin 3 :=
  if firstClock then (graphAxes normal).t else (graphAxes normal).r

/-- The other original transverse axis, solved from the trim equation. -/
@[expose] public def solvingAxis (normal : Fin 3) (firstClock : Bool) : Fin 3 :=
  clockAxis normal (!firstClock)

/-- The two actual clock axes are distinct from the original dependent axis. -/
public theorem clockAxis_ne_normal (normal : Fin 3) (firstClock : Bool) :
    clockAxis normal firstClock ≠ normal := by
  cases firstClock
  · exact (graphAxes_distinct normal).2.2
  · exact (graphAxes_distinct normal).2.1

/-- The clock reads the same original component after scaling a spatial vector. -/
private theorem clock_scale (clock : Bool) (scalar : Rational) (vector : Vector3 Rational) :
    clockCoordinate clock (vector.scale scalar) = scalar * clockCoordinate clock vector := by
  cases clock <;> rfl

/-- The clock commutes with subtraction of two original vectors. -/
private theorem clock_sub (clock : Bool) (first last : Vector3 Rational) :
    clockCoordinate clock (first.sub last) = clockCoordinate clock first - clockCoordinate clock last := by
  cases clock <;> rfl

set_option genInjectivity false in
/-- The first and second derivatives determined by the two original level equations.

Coordinates are in positive cyclic graph order. The displayed clock has
first derivative one and second derivative zero. Both level equations
use their own original gradients and ordered Hessian entries.
-/
public structure Differential (first last : Vector3 Rational)
    (firstHessian lastHessian : Matrix3 Rational) (clock : Bool) where
  /-- The normalized velocity in the original ambient frame. -/
  velocity : Vector3 Rational
  /-- The normalized acceleration at the same original frame and clock. -/
  acceleration : Vector3 Rational
  /-- The original clock is the parameter. -/
  velocity_clock : clockCoordinate clock velocity = 1
  /-- The original clock has no second derivative. -/
  acceleration_clock : clockCoordinate clock acceleration = 0
  /-- Velocity is tangent to the original first level. -/
  first_tangent : first.dot velocity = 0
  /-- Velocity is tangent to the original second level. -/
  last_tangent : last.dot velocity = 0
  /-- Second differentiation of the original first level is zero. -/
  first_acceleration : first.dot acceleration = -pairing firstHessian velocity velocity
  /-- Second differentiation of the original second level is zero. -/
  last_acceleration : last.dot acceleration = -pairing lastHessian velocity velocity

namespace Differential

/-- The two true original level jets determine the normalized crossing derivative without a square root. -/
public def ofJets (first last : Vector3 Rational) (firstHessian lastHessian : Matrix3 Rational) (clock : Bool)
    (nonzero : clockCoordinate clock (first.cross last) ≠ 0) :
    Differential first last firstHessian lastHessian clock := by
  let direction := first.cross last
  let pivot := clockCoordinate clock direction
  let v := direction.scale pivot⁻¹
  let df := firstHessian.rowMul v
  let dg := lastHessian.rowMul v
  let variation := (df.cross last).add (first.cross dg)
  let a := (variation.sub (v.scale (clockCoordinate clock variation))).scale pivot⁻¹
  have readV : clockCoordinate clock v = 1 := by
    unfold v
    rw [clock_scale]
    exact Fraction.Field.inv_mul_cancel pivot nonzero
  have readA : clockCoordinate clock a = 0 := by
    unfold a
    rw [clock_scale, clock_sub, clock_scale, readV]
    ring1
  have firstZero : first.dot v = 0 := by
    unfold v direction
    rw [Vector3.dot_scale_right, Vector3.dot_comm first, Vector3.cross_dot_left]
    ring1
  have lastZero : last.dot v = 0 := by
    unfold v direction
    rw [Vector3.dot_scale_right, Vector3.dot_comm last, Vector3.cross_dot_right]
    ring1
  have basis : v.scale pivot = direction := by
    unfold v
    rw [Vector3.scale_scale, Fraction.Field.mul_inv_cancel _ nonzero, Vector3.one_scale]
  have firstVary : first.dot variation = -(df.dot direction) := by
    dsimp only [variation, direction, Vector3.dot, Vector3.cross, Vector3.add]
    ring1
  have lastVary : last.dot variation = -(dg.dot direction) := by
    dsimp only [variation, direction, Vector3.dot, Vector3.cross, Vector3.add]
    ring1
  have paid (gradient change : Vector3 Rational) (tangent : gradient.dot v = 0)
      (rate : gradient.dot variation = -(change.dot direction)) :
      gradient.dot a = -(change.dot v) := by
    unfold a
    rw [Vector3.dot_scale_right]
    rw [show gradient.dot (variation.sub (v.scale (clockCoordinate clock variation))) =
      gradient.dot variation - clockCoordinate clock variation * gradient.dot v by
        dsimp only [Vector3.dot, Vector3.sub, Vector3.scale]
        ring1, tangent, rate, ← basis, Vector3.dot_scale_right]
    calc
      _ = -(pivot⁻¹ * pivot) * change.dot v := by ring1
      _ = _ := by rw [Fraction.Field.inv_mul_cancel _ nonzero]; ring1
  exact ⟨v, a, readV, readA, firstZero, lastZero, paid first df firstZero firstVary,
    paid last dg lastZero lastVary⟩

/-- The normalized crossing derivative reads the cross product of the same original gradients. -/
private theorem ofJets_velocity (first last : Vector3 Rational) (firstHessian lastHessian : Matrix3 Rational)
    (clock : Bool) (nonzero : clockCoordinate clock (first.cross last) ≠ 0) :
    (ofJets first last firstHessian lastHessian clock nonzero).velocity =
      (first.cross last).scale (clockCoordinate clock (first.cross last))⁻¹ := by
  unfold ofJets
  rfl

/-- Differentiate the original cross product and remove its clock variation before normalization. -/
private theorem ofJets_acceleration (first last : Vector3 Rational) (firstHessian lastHessian : Matrix3 Rational)
    (clock : Bool) (nonzero : clockCoordinate clock (first.cross last) ≠ 0) :
    let pivot := clockCoordinate clock (first.cross last)
    let v := (ofJets first last firstHessian lastHessian clock nonzero).velocity
    let change := ((firstHessian.rowMul v).cross last).add (first.cross (lastHessian.rowMul v))
    (ofJets first last firstHessian lastHessian clock nonzero).acceleration =
      (change.sub (v.scale (clockCoordinate clock change))).scale pivot⁻¹ := by
  unfold ofJets
  rfl

end Differential

variable {equation clip : Sparse Rational 3} {box : Box} {normal : Fin 3}
  {first : DerivativeRanges equation box} {last : DerivativeRanges clip box}

/-- The checked trim slope and graph normal certify the normalized crossing's original clock divisor.

The two original retained sign margins multiply to bound the component
of the true gradient cross product. Both gradients are evaluated in
the actual cyclic graph frame at the same original point.
-/
public theorem crossing_margin (patch : Patch equation box normal) (ranges : SecantRanges clip box)
    (clock : Bool) (signed : StrictSign (patch.trimSlopeRange ranges (solvingAxis normal clock)))
    {point : Fin 3 → Rational} (inside : box.Contains point) :
    patch.orientation.margin * signed.margin ≤
      Fraction.abs (clockCoordinate clock
        ((PolynomialJet.gradient first normal point).cross (PolynomialJet.gradient last normal point))) := by
  let f := fun axis => (equation.coordinateDerivative axis).eval point
  let g := fun axis => (clip.coordinateDerivative axis).eval point
  let axis := solvingAxis normal clock
  let minor := g axis * f normal - f axis * g normal
  have firstRange := (patch.tests.secants normal).derivative_contains inside
  have secondRange := patch.trimSlopeRange_contains_derivative ranges axis inside
  have normalNonzero : f normal ≠ 0 := patch.orientation.ne_zero firstRange
  have read : f normal * (minor / f normal) = minor := by
    rw [mul_comm, Fraction.Field.div_mul_cancel_of_ne _ _ normalNonzero]
  have absRead : Fraction.abs (f normal) * Fraction.abs (minor / f normal) = Fraction.abs minor := by
    rw [← Bounds.Abs.abs_mul_direct, read]
  have bounded := Arithmetic.mul_le_mul_direct (patch.orientation.margin_le_abs firstRange)
    (signed.margin_le_abs secondRange) signed.margin_pos.le (Arithmetic.abs_nonneg_direct _)
  apply bounded.trans_eq
  rw [absRead, PolynomialJet.gradient_original, PolynomialJet.gradient_original]
  cases clock
  · change Fraction.abs minor = Fraction.abs (f normal * g (graphAxes normal).t -
      g normal * f (graphAxes normal).t)
    unfold minor axis solvingAxis clockAxis
    change Fraction.abs (g (graphAxes normal).t * f normal - f (graphAxes normal).t * g normal) = _
    apply congrArg Fraction.abs
    ring1
  · change Fraction.abs minor = Fraction.abs (f (graphAxes normal).r * g normal -
      g (graphAxes normal).r * f normal)
    rw [← Bounds.Abs.abs_neg_direct minor]
    apply congrArg Fraction.abs
    unfold minor axis solvingAxis clockAxis
    change -(g (graphAxes normal).r * f normal - f (graphAxes normal).r * g normal) = _
    ring1

/-- Evaluate both retained original polynomial jets at the same checked trim tag.

A strict sign of the other graph-trim derivative pays the clock
divisor using the actual retained ambient normal and trim ranges.
-/
public def differentialAt (patch : Patch equation box normal) (ranges : SecantRanges clip box)
    (firstJet : PolynomialJet first) (lastJet : PolynomialJet last) (clock : Bool)
    (signed : StrictSign (patch.trimSlopeRange ranges (solvingAxis normal clock)))
    (point : Fin 3 → Rational) (inside : box.Contains point) :
    Differential (PolynomialJet.gradient first normal point) (PolynomialJet.gradient last normal point)
      (firstJet.hessian normal point) (lastJet.hessian normal point) clock :=
  Differential.ofJets _ _ _ _ _ (fun zero => by
    have floor := crossing_margin (first := first) (last := last) patch ranges clock signed inside
    rw [zero, show Fraction.abs (0 : Rational) = 0 by decide +kernel] at floor
    exact (Arithmetic.mul_pos_direct patch.orientation.margin_pos signed.margin_pos).2 floor)

/-- Read both normalized ambient derivatives of the same original trim evaluation.

The velocity uses the actual two gradient rows. The acceleration uses
the actual two Hessians along that retained velocity.
-/
public theorem differentialAt_vectors (patch : Patch equation box normal) (ranges : SecantRanges clip box)
    (firstJet : PolynomialJet first) (lastJet : PolynomialJet last) (clock : Bool)
    (signed : StrictSign (patch.trimSlopeRange ranges (solvingAxis normal clock)))
    (point : Fin 3 → Rational) (inside : box.Contains point) :
    let f := PolynomialJet.gradient first normal point
    let g := PolynomialJet.gradient last normal point
    let pivot := clockCoordinate clock (f.cross g)
    let motion := differentialAt patch ranges firstJet lastJet clock signed point inside
    let v := motion.velocity
    let change := (((firstJet.hessian normal point).rowMul v).cross g).add
      (f.cross ((lastJet.hessian normal point).rowMul v))
    v = (f.cross g).scale pivot⁻¹ ∧
      motion.acceleration = (change.sub (v.scale (clockCoordinate clock change))).scale pivot⁻¹ := by
  unfold differentialAt
  exact ⟨Differential.ofJets_velocity _ _ _ _ _ _, Differential.ofJets_acceleration _ _ _ _ _ _⟩

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim
