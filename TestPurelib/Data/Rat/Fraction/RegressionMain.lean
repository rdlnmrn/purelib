module

public import TestPurelib.Data.Nat.GCD
public import TestPurelib.Data.Rat.Fraction.Regression
public import TestPurelib.Data.Gaussian.Regression
public import TestPurelib.Polynomial.Dense.Gaussian.Regression
public import TestPurelib.Polynomial.Evaluation.Gaussian.NewtonResidual
import Init.Prelude
import Init.System.IO
import Init.System.IOError

open TestPurelib.Data
open TestPurelib.Data.Nat

open TestPurelib.Polynomial

@[expose] public section

/-- Execute the scalar gcd and four compiled fraction-family regression predicates and fail if any returns false. -/
def main : IO Unit :=
  if GCD.compiledRegressionPassed &&
      Rat.Fraction.Regression.compiledRegressionPassed &&
      Gaussian.Regression.compiledGaussianRegressionPassed &&
      Dense.Gaussian.Regression.compiledPolynomialRegressionPassed &&
      Evaluation.Gaussian.NewtonResidual.compiledResidualRegressionPassed then
    pure ()
  else
    throw (IO.userError "compiled fraction-family regression failed")
