module

import Purelib.Curves.Superelliptic.Charts.Branch.Progressive.Terminal
import Purelib.Polynomial.Power.Gaussian
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Data.Gaussian.Norm.Basic
meta import Purelib.System.IO
meta import Purelib.Curves.Superelliptic.Charts.Branch.Progressive.Terminal
meta import Purelib.Polynomial.Power.Gaussian
meta import Purelib.Approximation.Gaussian.Geometric.Equivalence
meta import Purelib.Approximation.Gaussian.Equivalence.Sampling
meta import Purelib.Data.Gaussian.Norm.Basic

/-! # Finite named-point comparison through an original linear terminal -/

namespace TestPurelib.Curves.Superelliptic.Infinity.TerminalFinite

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Comparison Equivalent)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (Progressive)

/-- The original degree-one polynomial with zero root. -/
private def polynomial : CoefficientPolynomial := Power.Gaussian.rootPolynomial 0 ⟨1, by decide⟩

/-- The same polynomial has degree one. -/
private theorem degree : polynomial.natDegree = 1 := Power.Gaussian.rootPolynomial_degree 0 ⟨1, by decide⟩

/-- The original executable linear-root data for that polynomial. -/
private def data : Dense.Gaussian.Roots.Linear.RootData polynomial := Dense.Gaussian.Roots.Linear.rootData degree

/-- A fixed exact input and its original retained two-sheet terminal. -/
private def source : GeometricApproximation := GeometricApproximation.exact 0

/-- The actual finite terminal constructed once from that input. -/
private def terminal : Progressive.Terminal data data.point 2 source :=
  Progressive.Terminal.ofInput data data.point 2 source

/-- The original named point channels. -/
private def x := terminal.image.1

/-- The original named y channel. -/
private def y := terminal.image.2

/-- The original canonical sampler for the x channel. -/
private def xInput := GeometricApproximation.ofNamed x.name

/-- The original canonical sampler for the y channel. -/
private def yInput := GeometricApproximation.ofNamed y.name

/-- Pay the comparison of the actual input with the same named point's sampler. -/
private def inputComparison :
    Comparison source.toApproximation yInput.toApproximation 1 4
      (Progressive.Terminal.inputTolerance data 2 yInput 1) := by
  let sampled := (Equivalent.toNamed_sampling source.toApproximation).symm
  let same := sampled.withSamples source.toApproximation yInput.toApproximation
    (fun _ => rfl) (GeometricApproximation.ofNamed_sample y.name)
  exact same.compare 1 4 _ (Progressive.Terminal.inputTolerance_positive data 2 yInput 1 (by decide))

/-- Request both actual named-channel comparisons from the original point equation. -/
private def channels := Progressive.Terminal.compare_of_named_equation
  source xInput yInput terminal data.root x y (GeometricApproximation.ofNamed_sample x.name)
  (GeometricApproximation.ofNamed_sample y.name) (terminal.image_equation data.root)
  1 (by decide) inputComparison 2 3 5 7

/-- Execute both returned payments and check independent later observations. -/
private def check : IO Unit := do
  let xPayment := channels.1
  let yPayment := channels.2
  unless 2 ≤ xPayment.leftIndex ∧ 3 ≤ xPayment.rightIndex ∧
      5 ≤ yPayment.leftIndex ∧ 7 ≤ yPayment.rightIndex do
    throw (IO.userError "finite terminal comparison lost a requested start")
  let xLeft := (Name.Sampling.approximation terminal.image.1.name).sample (xPayment.leftIndex + 1)
  let xRight := (Name.Sampling.approximation x.name).sample (xPayment.rightIndex + 2)
  let yLeft := (Name.Sampling.approximation terminal.image.2.name).sample (yPayment.leftIndex + 2)
  let yRight := (Name.Sampling.approximation y.name).sample (yPayment.rightIndex + 1)
  unless normSq (xLeft - xRight) < (1 : Rational) ∧ normSq (yLeft - yRight) < (1 : Rational) do
    throw (IO.userError "finite terminal comparison failed a later channel reading")

#eval check

end TestPurelib.Curves.Superelliptic.Infinity.TerminalFinite
