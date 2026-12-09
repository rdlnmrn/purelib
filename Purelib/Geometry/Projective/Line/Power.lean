module

public import Purelib.Geometry.Projective.Line.Gaussian
import Purelib.Data.Gaussian.Power
public import Purelib.Geometry.Projective.Line.Matrix

/-! Homogeneous coordinate powers and their reciprocal chart on the Gaussian projective line. -/

open Purelib.Data
open Purelib.Geometry.Projective.Line
open Purelib.Geometry.Projective.Line.Gaussian.Proj (HasNonzeroCoordinate)

namespace Purelib.Geometry.Projective.Line.Proj

/-- Raise both original homogeneous coordinates to a natural power. -/
@[expose] public def power (x : GaussianLine) (m : Nat) : GaussianLine := ⟨x.p ^ m, x.q ^ m⟩

/-- Coordinate powers preserve validity, including the constant degree-zero map. -/
public theorem power_valid {x : GaussianLine} (hx : HasNonzeroCoordinate x) (m : Nat) :
    HasNonzeroCoordinate (x.power m) := by
  rcases hx with hp | hq
  · exact Or.inl (Data.Gaussian.Power.pow_ne_zero_direct _ hp m)
  · exact Or.inr (Data.Gaussian.Power.pow_ne_zero_direct _ hq m)

/-- Homogeneous powers respect cross-multiplication equivalence for arbitrary representatives. -/
public theorem power_equivalent {x y : GaussianLine} (h : x.Equivalent y) (m : Nat) :
    (x.power m).Equivalent (y.power m) := by
  change x.p ^ m * y.q ^ m = y.p ^ m * x.q ^ m
  rw [← Data.Gaussian.Power.mul_pow, ← Data.Gaussian.Power.mul_pow]
  exact congrArg (· ^ m) h

/-- Read a reciprocal power by exchanging the powered homogeneous coordinates. -/
@[expose] public def reciprocalPower (x : GaussianLine) (m : Nat) : GaussianLine :=
  ⟨x.q ^ m, x.p ^ m⟩

/-- The homogeneous reciprocal power is the unit-inversion matrix acting on the powered point. -/
public theorem reciprocalPower_eq_invert (x : GaussianLine) (m : Nat) :
    x.reciprocalPower m = Matrix.act (Matrix.invert 1) (x.power m) :=
  (Matrix.act_invert_one (x.power m)).symm

/-- Swapping the powered coordinates preserves a valid representative at every exponent. -/
public theorem reciprocalPower_valid {x : GaussianLine} (valid : HasNonzeroCoordinate x) (m : Nat) :
    HasNonzeroCoordinate (x.reciprocalPower m) :=
  (power_valid valid m).elim Or.inr Or.inl

/-- Equivalent parameters also represent the same reciprocal power. -/
public theorem reciprocalPower_equivalent {x y : GaussianLine} (same : x.Equivalent y) (m : Nat) :
    (x.reciprocalPower m).Equivalent (y.reciprocalPower m) := by
  rw [reciprocalPower_eq_invert, reciprocalPower_eq_invert]
  exact Matrix.act_respects_equivalent _ (power_equivalent same m)

/-- An affine input has reciprocal power with unit numerator, including inputs at the pole. -/
public theorem reciprocalPower_affine (z : Data.Gaussian.Basic.Canonical) (m : Nat) :
    (affine z).reciprocalPower m = ⟨1, z ^ m⟩ := by
  change mk ((1 : Data.Gaussian.Basic.Canonical) ^ m) (z ^ m) = _
  rw [one_pow]

/-- A zero affine parameter maps to infinity for every positive exponent. -/
public theorem reciprocalPower_zero {m : Nat} (positive : 0 < m) :
    (affine (0 : Data.Gaussian.Basic.Canonical)).reciprocalPower m = omega := by
  cases m with
  | zero => exact (Nat.not_lt_zero _ positive).elim
  | succ m =>
    rw [reciprocalPower_affine, pow_succ, Data.Gaussian.Basic.mul_zero]
    rfl

/-- At a nonzero parameter the homogeneous result represents its ordinary inverse power. -/
public theorem reciprocalPower_equivalent_affine {z : Data.Gaussian.Basic.Canonical} (hz : z ≠ 0) (m : Nat) :
    ((affine z).reciprocalPower m).Equivalent (affine (z ^ m)⁻¹) := by
  rw [reciprocalPower_affine]
  change (1 : Data.Gaussian.Basic.Canonical) * 1 = (z ^ m)⁻¹ * z ^ m
  rw [Data.Gaussian.Basic.one_mul, Data.Gaussian.Basic.Canonical.inv_mul_cancel _
    (Data.Gaussian.Power.pow_ne_zero_direct _ hz m)]

end Purelib.Geometry.Projective.Line.Proj
