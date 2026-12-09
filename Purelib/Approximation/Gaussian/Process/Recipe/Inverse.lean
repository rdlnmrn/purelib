module
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Process.Recipe.Basic
public import Purelib.Approximation.Gaussian.Process.Recipe.Cursor
public import Purelib.Geometry.Projective.Homography.Norm
public import Purelib.Geometry.Projective.Line.Matrix
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Gaussian.Constants
public import Purelib.Data.Gaussian.Power
import Init.Prelude
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic

open Purelib

open Purelib.Approximation.Gaussian.Process.Recipe

open Purelib.Approximation.Gaussian.Process

open Purelib.Data.Gaussian

open Purelib.Data.Rat

section
@[expose] public section

/-! Numerical entry into the separated inverse chart on a gamma-normalized residual. -/

namespace Purelib.Approximation.Gaussian.Process.Recipe.Inverse

/-- Enter the scaled inverse chart at the original cursor index using its paid denominator floor. -/
def inverseCursor (cursor : Approximation.Gaussian.Process.Recipe.Cursor) (lowerSq : Fraction.Rational)
    (count : Nat) : Approximation.Gaussian.Process.Recipe.Cursor :=
  let scale := Power.natPow Data.Gaussian.Basic.Canonical.gamma (count + 1)
  let floor := Norm.Basic.normSq scale * lowerSq
  let coefficient := Geometry.Projective.Homography.affineBallCoefficient
    (Geometry.Projective.Line.Matrix.invert scale) floor
  ⟨.inverse cursor.recipe scale coefficient floor⁻¹, cursor.index⟩

end Purelib.Approximation.Gaussian.Process.Recipe.Inverse

end
