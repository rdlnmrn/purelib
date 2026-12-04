module

public import Purelib.Curves.Hyperelliptic.Basic
public import Purelib.Polynomial.Dense.Bivariate.Derivative
public import Purelib.Polynomial.Dense.Gaussian.LinearFactor.Power
public import Purelib.Polynomial.Dense.Gaussian.Squarefree.Decision
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.GCD
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Detect a transverse node at a supplied affine point of a finite family -/

public section

namespace Purelib.Curves.Hyperelliptic.Preparation.Nodal

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticDegreeShape)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.LinearFactor (RootPower)
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic (SquarefreeCertificate)

set_option genInjectivity false in
/-- An affine ordinary node in an exact specialized hyperelliptic polynomial.

The displayed root has order two on the retained power scan. Its cofactor
is squarefree and has nonzero value at that root. The degree shape gives
the genus index of a smooth fibre with that same degree.
-/
structure Node (polynomial : CoefficientPolynomial) (genus : Nat) (point : Canonical) where
  /-- The degree of the specialized polynomial has the requested shape. -/
  degreeShape : HyperellipticDegreeShape polynomial genus
  /-- The original finite factor scan at the displayed node. -/
  power : RootPower polynomial point
  /-- The maximal factor order has the required value two. -/
  order_eq : power.order = 2
  /-- The actual remaining quotient is squarefree. -/
  cofactorSquarefree : SquarefreeCertificate power.quotient

constructive_injectivity Node

/-- The same retained polynomial factors through the square and its original cofactor at any query. -/
theorem Node.eval {polynomial : CoefficientPolynomial} {genus : Nat} {point : Canonical}
    (node : Node polynomial genus point) (base : Canonical) :
    polynomial.eval base = (base - point) ^ 2 * node.power.quotient.eval base :=
  (node.power.eval base).trans
    (congrArg (fun order => (base - point) ^ order * node.power.quotient.eval base) node.order_eq)

/-- The parameter derivative at the requested affine point of the original family. -/
@[expose] def smoothingDerivative (family : GaussianBivariate) (parameter point : Canonical) : Canonical :=
  Bivariate.Basic.eval (Bivariate.Derivative.inner family) point parameter

/-- The smoothing derivative reads the univariate derivative of the same fixed-point family section. -/
theorem smoothingDerivative_eq (family : GaussianBivariate) (parameter point : Canonical) :
    smoothingDerivative family parameter point =
      (Purelib.Polynomial.Dense.Derivative.derivative (Bivariate.Specialization.atOuter point family)).eval parameter :=
  Bivariate.Derivative.eval_inner family point parameter

set_option genInjectivity false in
/-- The finite diagnostic outcome at the original parameter and affine point.

A wrong degree or multiplicity retains the failed exact condition. A
non-squarefree cofactor retains its computed common divisor and both
cofactors. The remaining cases retain the actual nodal data and distinguish
whether its original parameter derivative vanishes.
-/
inductive Outcome (family : GaussianBivariate) (parameter point : Canonical) (genus : Nat)
    (polynomial : CoefficientPolynomial) where
  /-- The specialization is the zero polynomial. -/
  | zero (proof : polynomial.isZero = true)
  /-- The actual degree meets neither of the requested parity shapes. -/
  | wrongDegree (odd : polynomial.natDegree ≠ 2 * genus + 1)
      (even : polynomial.natDegree ≠ 2 * genus + 2)
  /-- The actual maximal power has an order different from two. -/
  | wrongOrder (shape : HyperellipticDegreeShape polynomial genus)
      (power : RootPower polynomial point) (proof : power.order ≠ 2)
  /-- The same power scan leaves a quotient with a nonconstant common divisor with its derivative. -/
  | nonSquarefreeCofactor (shape : HyperellipticDegreeShape polynomial genus)
      (power : RootPower polynomial point) (order_eq : power.order = 2)
      (common : Coprime.Decision.NonconstantCommonDivisor power.quotient (GCD.derivative power.quotient))
  /-- The parameter derivative vanishes at the otherwise ordinary node. -/
  | nontransverse (node : Node polynomial genus point)
      (proof : smoothingDerivative family parameter point = 0)
  /-- The original parameter derivative is nonzero at the ordinary node. -/
  | transverse (node : Node polynomial genus point)
      (derivative : { value : Canonical // value = smoothingDerivative family parameter point ∧ value ≠ 0 })

constructive_injectivity Outcome

/-- The computation retains its original specialized polynomial in every outcome. -/
@[expose] def Inspection (family : GaussianBivariate) (parameter point : Canonical) (genus : Nat) : Type :=
  (polynomial : { value : CoefficientPolynomial // value = Bivariate.Specialization.atInner parameter family }) ×
    Outcome family parameter point genus polynomial.val

/-- Check the original affine root order and cofactor, then read the parameter derivative at that root. -/
@[expose] def inspectShape (family : GaussianBivariate) (parameter point : Canonical) (genus : Nat)
    (polynomial : CoefficientPolynomial) (nonzero : polynomial.isZero = false)
    (shape : HyperellipticDegreeShape polynomial genus) : Outcome family parameter point genus polynomial := by
  let power := RootPower.ofNonzero polynomial point nonzero
  if double : power.order = 2 then
    have cofactorNonzero : power.quotient.isZero = false := by
      cases value : power.quotient.isZero with
      | false => rfl
      | true => exact (power.quotient_nonzero (DensePolynomial.eval_eq_zero_of_isZero value point)).elim
    match Squarefree.Decision.squarefreeOutcome power.quotient cofactorNonzero with
    | .commonDivisor common => exact .nonSquarefreeCofactor shape power double common
    | .coprime squarefree =>
      let node : Node polynomial genus point := ⟨shape, power, double, squarefree⟩
      let value := smoothingDerivative family parameter point
      if valueZero : value = 0 then
        exact .nontransverse node valueZero
      else
        exact .transverse node ⟨value, rfl, valueZero⟩
  else
    exact .wrongOrder shape power double

/-- Inspect a displayed affine point of a finite coefficient family at the requested genus.

The original parameter specialization runs once. The degree and maximal
power checks precede cofactor squarefreeness and the exact parameter
derivative test. Each branch concerns that same specialized polynomial.
-/
@[expose] def inspect (family : GaussianBivariate) (parameter point : Canonical) (genus : Nat) :
    Inspection family parameter point genus := by
  let polynomial := Bivariate.Specialization.atInner parameter family
  let retained := (⟨polynomial, rfl⟩ : { value : CoefficientPolynomial //
    value = Bivariate.Specialization.atInner parameter family })
  refine ⟨retained, ?_⟩
  match zero : polynomial.isZero with
  | true => exact .zero zero
  | false =>
    if odd : polynomial.natDegree = 2 * genus + 1 then
      exact inspectShape family parameter point genus polynomial zero (.odd odd)
    else if even : polynomial.natDegree = 2 * genus + 2 then
      exact inspectShape family parameter point genus polynomial zero (.even even)
    else
      exact .wrongDegree odd even

end Purelib.Curves.Hyperelliptic.Preparation.Nodal

end
