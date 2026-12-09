module

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Nat.Positive
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Power.Gaussian
public import Purelib.Polynomial.Power.Gaussian.Squarefree
import Purelib.RootIsolation.FTA.Squarefree.Basic
public import Purelib.RootIsolation.FTA.Squarefree.Build
import Purelib.RootIsolation.FTA.Squarefree.Input

/-! Certified root-box isolation for the power family `Z^d - w`. -/

public section

open Purelib.Data
open Purelib
open Purelib.Polynomial
open Purelib.RootIsolation

namespace Purelib.RootIsolation.Power.Isolation

open Purelib.Data.Gaussian

/-! ## Exact higher-degree chamber frames -/

/-- The complete Paper-I finite isolation input at one nonzero parameter. -/
@[expose] def isolationInput
    {parameter : Gaussian.Basic.Canonical} (parameterNonzero : parameter ≠ 0)
    (degree : Data.Nat.Positive.RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value) :
    RootIsolation.FTA.Squarefree.Input (Purelib.Polynomial.Power.Gaussian.rootPolynomial parameter degree) where
  squarefree := Power.Gaussian.Squarefree.squarefree parameterNonzero degree
  degreeAtLeastTwo := by
    rw [Purelib.Polynomial.Power.Gaussian.rootPolynomial_degree]
    exact degreeAtLeastTwo

/-- The independently computed degree-many box result at one exact rational
parameter. -/
@[expose] def isolationResult
    {parameter : Gaussian.Basic.Canonical} (parameterNonzero : parameter ≠ 0)
    (degree : Data.Nat.Positive.RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value) :
    FTA.Squarefree.AdapterResult (Purelib.Polynomial.Power.Gaussian.rootPolynomial parameter degree) :=
  FTA.Squarefree.Build.Box.prove
    (isolationInput parameterNonzero degree degreeAtLeastTwo)

end Purelib.RootIsolation.Power.Isolation

end
