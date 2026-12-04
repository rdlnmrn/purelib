module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Frame.Calibration
public import Purelib.Data.Gaussian.Basic
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Orientation
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
import Purelib.Tactic.Ring

/-! # Calibrated directions of the original implicit graph metric -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- Apply the original metric frame and the retained period grid to an arbitrary projected ray.

The first component is the original covariant first row. The second
component uses the same finite positive determinant scale as the
calibrated differential frame.
-/
public def calibratedDirection (first : Vector3 Rational) (grid : Quadrature) (ray : Canonical) : Canonical :=
  let h := slope first
  ⟨(1 + h.x ^ 2) * ray.re + (h.x * h.y) * ray.im,
    (grid.density (Differential.areaDeterminant first) / grid.read 1) * ray.im⟩

/-- The exact vertical scale in the original calibrated frame is positive. -/
public theorem calibratedDirection_vertical_pos (first : Vector3 Rational) (grid : Quadrature) :
    0 < grid.density (Differential.areaDeterminant first) / grid.read 1 := by
  let d := Differential.areaDeterminant first
  have one : (0 : Rational) < 1 := by decide +kernel
  have dPos : 0 < d := one.trans_le (gram_determinant_floor (slope first))
  have qPos : 0 < grid.read 1 := one.trans_le grid.one_le_read_one
  have denominator := Arithmetic.add_pos_of_pos_of_nonneg_direct one dPos.le
  have densityFloor : d / (1 + d) ≤ grid.density d :=
    grid.density_lower (parameter := d) (lower := d) (upper := d) dPos le_rfl le_rfl
  exact Field.div_pos_direct ((Field.div_pos_direct dPos denominator).trans_le densityFloor) qPos

/-- The second component of the calibrated direction uses only the original second component. -/
public theorem calibratedDirection_im (first : Vector3 Rational) (grid : Quadrature) (ray : Canonical) :
    (calibratedDirection first grid ray).im =
      grid.density (Differential.areaDeterminant first) / grid.read 1 * ray.im := (rfl)

/-- A calibrated ray preserves either strict sign in the original vertical coordinate. -/
public theorem calibratedDirection_directed_im_pos (first : Vector3 Rational) (grid : Quadrature)
    (ray : Canonical) (forward : Bool) (strict : 0 < Differential.directed forward ray.im) :
    0 < Differential.directed forward (calibratedDirection first grid ray).im := by
  let scale := grid.density (Differential.areaDeterminant first) / grid.read 1
  have positive := calibratedDirection_vertical_pos first grid
  rw [calibratedDirection_im]
  cases forward
  · change 0 < -(scale * ray.im)
    exact (Arithmetic.mul_pos_direct positive strict).trans_eq (by
      change scale * -ray.im = -(scale * ray.im)
      ring1)
  · exact Arithmetic.mul_pos_direct positive strict

/-- The original metric's first positive coefficient and shear give the exact horizontal image. -/
public theorem calibratedDirection_re (first : Vector3 Rational) (grid : Quadrature) (ray : Canonical) :
    (calibratedDirection first grid ray).re =
      (1 + (slope first).x ^ 2) * ray.re + ((slope first).x * (slope first).y) * ray.im := (rfl)

/-- The calibrated ray commutes with a scalar change in the original velocity normalization. -/
public theorem calibratedDirection_scale (first : Vector3 Rational) (grid : Quadrature) (ray : Canonical)
    (scale : Rational) :
    calibratedDirection first grid ⟨scale * ray.re, scale * ray.im⟩ =
      ⟨scale * (calibratedDirection first grid ray).re, scale * (calibratedDirection first grid ray).im⟩ := by
  apply Canonical.ext
  · rw [calibratedDirection_re, calibratedDirection_re]
    change (1 + (slope first).x ^ 2) * (scale * ray.re) + ((slope first).x * (slope first).y) * (scale * ray.im) = _
    ring1
  · rw [calibratedDirection_im, calibratedDirection_im]
    change grid.density (Differential.areaDeterminant first) / grid.read 1 * (scale * ray.im) = _
    ring1

namespace Differential

/-- The retained calibrated frame jet's ray is the calibration of the actual normalized clock velocity. -/
public theorem calibratedFrameJet_direction {first last : Vector3 Rational}
    {firstHessian lastHessian : Matrix3 Rational} {clock : Bool}
    (motion : Differential first last firstHessian lastHessian clock) (grid : Quadrature) :
    (motion.calibratedFrameJet grid).1 =
      let transformed := calibratedDirection first grid ⟨motion.velocity.t, motion.velocity.r⟩
      (⟨transformed.re, transformed.im⟩ : Pair Rational 1) := by
  rw [motion.calibratedFrameRay_eq]
  rfl

end Differential

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
variable {first : DerivativeRanges equation box} {last : DerivativeRanges trim box}

/-- The evaluated original calibrated jet is the original calibrated cross product divided by its clock component.

The signed scalar is determined by the actual original cross product.
Taking both rays in the original directed clock therefore uses the
positive magnitude of this scalar.
-/
public theorem calibratedFrameJet_projected (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (firstJet : PolynomialJet first) (lastJet : PolynomialJet last) (clock : Bool)
    (signed : StrictSign (patch.trimSlopeRange ranges (solvingAxis normal clock)))
    (point : Fin 3 → Rational) (inside : box.Contains point) (grid : Quadrature) :
    let f := PolynomialJet.gradient first normal point
    let g := PolynomialJet.gradient last normal point
    let ray := calibratedDirection f grid (Orientation.projectedTangent equation trim normal point)
    let scalar := (clockCoordinate clock (f.cross g))⁻¹
    ((differentialAt patch ranges firstJet lastJet clock signed point inside).calibratedFrameJet grid).1 =
      (⟨scalar * ray.re, scalar * ray.im⟩ : Pair Rational 1) := by
  let f := PolynomialJet.gradient first normal point
  let g := PolynomialJet.gradient last normal point
  let raw := Orientation.projectedTangent equation trim normal point
  let scalar := (clockCoordinate clock (f.cross g))⁻¹
  let motion := differentialAt patch ranges firstJet lastJet clock signed point inside
  let ray := calibratedDirection f grid raw
  change (motion.calibratedFrameJet grid).1 = ⟨scalar * ray.re, scalar * ray.im⟩
  have crossRead : (⟨(f.cross g).t, (f.cross g).r⟩ : Canonical) = raw := by
    unfold f g raw
    rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original, Orientation.projectedTangent_read]
  have v : motion.velocity = (f.cross g).scale scalar :=
    (differentialAt_vectors patch ranges firstJet lastJet clock signed point inside).1
  rw [motion.calibratedFrameJet_direction, v]
  have projected : (⟨((f.cross g).scale scalar).t, ((f.cross g).scale scalar).r⟩ : Canonical) =
      ⟨scalar * raw.re, scalar * raw.im⟩ := by
    rw [← crossRead]
    rfl
  rw [projected, calibratedDirection_scale]

/-- Read the actual angular quadrature clock component of the original ambient cross product. -/
public theorem clockCoordinate_cross_eq (clock : Bool) (point : Fin 3 → Rational)
    (first : DerivativeRanges equation box) (last : DerivativeRanges trim box) :
    clockCoordinate clock ((PolynomialJet.gradient first normal point).cross
      (PolynomialJet.gradient last normal point)) =
      Orientation.clockTangent equation trim normal (solvingAxis normal clock) point := by
  rw [Orientation.clockTangent_eq, Orientation.projectedTangent_read, PolynomialJet.gradient_original,
    PolynomialJet.gradient_original]
  cases clock
  · have axis : solvingAxis normal false = (graphAxes normal).t := rfl
    rw [ite_eq_left axis]
    rfl
  · have axis : solvingAxis normal true ≠ (graphAxes normal).t := (graphAxes_distinct normal).1.symm
    rw [ite_eq_right axis]
    rfl

/-- Orienting an original frame jet in the cross-product clock gives a positive ray rescaling.

The local derivative jet uses an increasing physical clock. Reversing
its ray when the actual original tangent has a decreasing clock makes
its magnitude normalization positive in either original orientation.
-/
public theorem calibratedFrameJet_directed_projected (patch : Patch equation box normal)
    (ranges : SecantRanges trim box) (firstJet : PolynomialJet first) (lastJet : PolynomialJet last)
    (clock : Bool) (signed : StrictSign (patch.trimSlopeRange ranges (solvingAxis normal clock)))
    (point : Fin 3 → Rational) (inside : box.Contains point) (grid : Quadrature) (ascending : Bool)
    (moves : 0 < Differential.directed ascending
      (clockCoordinate clock ((PolynomialJet.gradient first normal point).cross
        (PolynomialJet.gradient last normal point)))) :
    let f := PolynomialJet.gradient first normal point
    let g := PolynomialJet.gradient last normal point
    let scale := (Differential.directed ascending (clockCoordinate clock (f.cross g)))⁻¹
    let raw := calibratedDirection f grid (Orientation.projectedTangent equation trim normal point)
    let frame := ((differentialAt patch ranges firstJet lastJet clock signed point inside).calibratedFrameJet grid).1
    0 < scale ∧ (⟨Differential.directed ascending frame.re, Differential.directed ascending frame.im⟩ :
      Pair Rational 1) = ⟨scale * raw.re, scale * raw.im⟩ := by
  dsimp only
  refine ⟨Field.inv_pos_direct moves, ?_⟩
  rw [calibratedFrameJet_projected]
  cases ascending
  · let f := PolynomialJet.gradient first normal point
    let g := PolynomialJet.gradient last normal point
    let k := clockCoordinate clock (f.cross g)
    let raw := calibratedDirection f grid (Orientation.projectedTangent equation trim normal point)
    change (⟨-(k⁻¹ * raw.re), -(k⁻¹ * raw.im)⟩ : Pair Rational 1) =
      ⟨(-k)⁻¹ * raw.re, (-k)⁻¹ * raw.im⟩
    rw [show (-k)⁻¹ = -(k⁻¹) from Fraction.Field.inv_neg_direct k]
    apply Pair.ext <;> ring1
  · rfl

/-- The exact original solve sign gives the directed calibrated jet's positive normalization. -/
public theorem calibratedFrameJet_original (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (firstJet : PolynomialJet first) (lastJet : PolynomialJet last) (clock : Bool)
    (signed : StrictSign (patch.trimSlopeRange ranges (solvingAxis normal clock)))
    (point : Fin 3 → Rational) (inside : box.Contains point) (grid : Quadrature) :
    let ascending := Orientation.clockAscending patch (solvingAxis normal clock) signed
    let f := PolynomialJet.gradient first normal point
    let g := PolynomialJet.gradient last normal point
    let scale := (Differential.directed ascending (clockCoordinate clock (f.cross g)))⁻¹
    let raw := calibratedDirection f grid (Orientation.projectedTangent equation trim normal point)
    let frame := ((differentialAt patch ranges firstJet lastJet clock signed point inside).calibratedFrameJet grid).1
    0 < scale ∧ (⟨Differential.directed ascending frame.re, Differential.directed ascending frame.im⟩ :
      Pair Rational 1) = ⟨scale * raw.re, scale * raw.im⟩ := by
  have actual := Orientation.clockTangent_signed patch ranges (solvingAxis normal clock)
    (clockAxis_ne_normal normal (!clock)) signed inside
  rw [← clockCoordinate_cross_eq clock point first last] at actual
  apply calibratedFrameJet_directed_projected patch ranges firstJet lastJet clock signed point inside grid
  generalize Orientation.clockAscending patch (solvingAxis normal clock) signed = ascending at actual ⊢
  cases ascending with
  | false =>
    change 0 < -clockCoordinate clock ((PolynomialJet.gradient first normal point).cross
      (PolynomialJet.gradient last normal point))
    exact (show (0 : Rational) = -0 by decide +kernel).trans_lt (Arithmetic.neg_lt_neg_direct actual)
  | true => exact actual

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim
