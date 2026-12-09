module

public import Purelib.Approximation.Gaussian.Process.Homography.Affine
public import Purelib.Data.Gaussian.Power.Gamma

/-! The affine inversion matrix for a residual with retained unary padding. -/

public section
namespace Purelib.Approximation.Gaussian.Process.Gamma.Inverse

open Purelib.Data.Gaussian
open Purelib.Geometry.Projective.Line

/-- Invert the product of the residual and all gamma factors already represented by the emitted prefix. -/
@[expose] def normalizedChart (residual : Process) (base : residual.State)
    (certificate : Enclosure.Ball.Apart (residual.ball base)) (count : Nat) :
    Process.Homography.DenominatorFloor residual base
      (Matrix.invert (Power.natPow Basic.Canonical.gamma (count + 1))) :=
  .ofApartInversion residual base _ (Power.natPow_ne_zero_direct _ (by decide) _) certificate

end Purelib.Approximation.Gaussian.Process.Gamma.Inverse
