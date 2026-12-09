module

public import Purelib.Approximation.Gaussian.Affine
public import Purelib.Data.Gaussian.Cast

/-! # Affine rows with exact integral coefficients -/

namespace Purelib.Approximation.Gaussian.Affine.Integral

open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Data.Gaussian.Cast (integralGaussian)

/-- Evaluate the two integral coefficients in constant-then-slope order. -/
@[expose] public def affine (a b : Int) (tau : CoherentNamed) : CoherentNamed :=
  row (integralGaussian a) (integralGaussian b) tau

end Purelib.Approximation.Gaussian.Affine.Integral
