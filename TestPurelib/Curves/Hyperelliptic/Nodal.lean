module

-- Reduce the original finite inspection, including the private case classifiers.
import Purelib.Curves.Hyperelliptic.Preparation.Nodal
import Purelib.Curves.Hyperelliptic.Preparation.Fibre
-- Reduce the fixed-input endpoint checks through their original preparation.
import Purelib.Curves.Hyperelliptic.Preparation.Path
import Purelib.Curves.Hyperelliptic.Preparation.Path.Exact
meta import Purelib.Curves.Hyperelliptic.Preparation.Path.Exact
import Purelib.Curves.Hyperelliptic.Preparation.Nodal.Parameter.Fibre
meta import Purelib.Curves.Hyperelliptic.Preparation.Nodal.Parameter.Fibre
import Purelib.Data.Rat.Interval.Basic
-- Reduce the closed derivative-resultant witness, including its private coefficient scan.
import Purelib.Polynomial.Dense.Bivariate.Derivative
import Purelib.Polynomial.Dense.Bivariate.Resultant.Squarefree
import Purelib.LinearAlgebra.PolynomialMatrix.Inverse.Scaled.Compute
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Evaluation

namespace TestPurelib.Curves.Hyperelliptic.Nodal

open Purelib.Approximation.Gaussian.Provenance
open Purelib.Curves.Hyperelliptic.Preparation
open Purelib.RootIsolation
open Purelib.Curves.Hyperelliptic.Preparation.Nodal
open Purelib.Data.Rat
open Purelib.RootIsolation.Residual.Multiplicity (Factor)
open Purelib.RootIsolation.Residual.Multiplicity.Clearance (IntervalRoot)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Positive (PositiveEntry)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)

/-- A genus-one odd-degree family with a transverse ordinary node at the origin. -/
private def cubic : GaussianBivariate :=
  ⟨[⟨[1]⟩, ⟨[-1]⟩, ⟨[]⟩, ⟨[-1, 0]⟩]⟩

/-- A genus-one even-degree family with a transverse ordinary node at the origin. -/
private def quartic : GaussianBivariate :=
  ⟨[⟨[1]⟩, ⟨[-3]⟩, ⟨[2]⟩, ⟨[]⟩, ⟨[-1, 0]⟩]⟩

/-- Read the degree parity and both numerical factors of an accepted node. -/
private def nodeReadings (family : GaussianBivariate) : Option (Bool × Nat × Canonical × Canonical) :=
  match (inspect family 0 0 1).2 with
  | .transverse node derivative =>
    let even := match node.degreeShape with
      | .odd _ => false
      | .even _ => true
    some (even, node.power.order, node.power.quotient.eval 0, derivative.val)
  | _ => none

/-- The cubic retains its order, cofactor value and nonzero smoothing derivative. -/
example : nodeReadings cubic = some (false, 2, -1, -1) := by decide +kernel

/-- The quartic retains the even degree case and its actual cofactor value. -/
example : nodeReadings quartic = some (true, 2, 2, -1) := by decide +kernel

/-- A displayed triple root is diagnosed by its original computed power. -/
example : (match (inspect (⟨[⟨[1]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[-1, 0]⟩]⟩ : GaussianBivariate) 0 0 1).2 with
  | .wrongOrder _ power _ => power.order
  | _ => 0) = 3 := by decide +kernel

/-- A second double root is detected by the same retained Euclidean cofactor check. -/
example : (match (inspect (⟨[⟨[1]⟩, ⟨[-2]⟩, ⟨[1]⟩, ⟨[]⟩, ⟨[-1, 0]⟩]⟩ : GaussianBivariate) 0 0 1).2 with
  | .nonSquarefreeCofactor _ _ _ common => common.divisor.natDegree
  | _ => 0) = 1 := by decide +kernel

/-- The same ordinary nodal fibre with a quadratic parameter has zero smoothing derivative. -/
example : (match (inspect (⟨[⟨[1]⟩, ⟨[-1]⟩, ⟨[]⟩, ⟨[-1, 0, 0]⟩]⟩ : GaussianBivariate) 0 0 1).2 with
  | .nontransverse .. => true
  | _ => false) = true := by decide +kernel

/-- The original even genus-zero coefficient table has fibre x squared minus one. -/
private def regularQuadratic : GaussianBivariate := ⟨[⟨[1]⟩, ⟨[]⟩, ⟨[-1]⟩]⟩

/-- The original derivative resultant is nonzero despite the zero head of its Sylvester matrix. -/
private theorem quadraticResultant :
    (Resultant.derivativeResultant regularQuadratic 2).eval (0 : Canonical) = -4 := by decide +kernel

/-- The old fixed-head scaled inverse has scalar zero on the same original evaluated matrix. -/
example : (Inverse.Scaled.Compute.scaledScalar 3
    (Resultant.sylvester regularQuadratic (Derivative.outer regularQuadratic) 2 1)).eval (0 : Canonical) = 0 := by
  decide +kernel

/-- The pointwise regular constructor retains the original even fibre on the exact pivot witness. -/
private def regularCurve :
    {curve : HyperellipticCurve 0 // curve.polynomial = Specialization.atInner 0 regularQuadratic} :=
  HyperellipticCurve.ofRegularSpecialization regularQuadratic (Or.inr (by decide +kernel)) 0
    (by decide +kernel) (fun zero => (by decide +kernel : (-4 : Canonical) ≠ 0) (quadraticResultant.symm.trans zero))

/-- The curve reads the original specialization at x equal to zero. -/
example : regularCurve.val.polynomial.eval (0 : Canonical) = -1 :=
  (congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval 0) regularCurve.property).trans
    (by decide +kernel)

/-- The actual curve polynomial retains degree two through specialization. -/
private theorem regularDegree : regularCurve.val.polynomial.natDegree = 2 :=
  (congrArg (fun polynomial : CoefficientPolynomial => polynomial.natDegree) regularCurve.property).trans
    (by decide +kernel)

/-- The returned fixed-genus certificate records the even degree case. -/
example : (match regularCurve.val.degreeShape with | .odd _ => false | .even _ => true) = true := by
  cases regularCurve.val.degreeShape with
  | odd degree => exact ((by decide +kernel : (1 : Nat) ≠ 2) (degree.symm.trans regularDegree)).elim
  | even _ => rfl

/-- The closed unit interval retains both affine endpoint parameters. -/
private def unitInterval : Interval.Bounds := ⟨0, 1, by decide +kernel⟩

/-- The affine family x squared minus the parameter has zero derivative resultant at the starting fibre. -/
example : (match (Path.prepare (⟨[⟨[1]⟩, ⟨[]⟩, ⟨[-1, 0]⟩]⟩ : GaussianBivariate)
    0 1 unitInterval).check with
  | .resultantZero endpoint _ _ => some endpoint
  | _ => none) = some 0 := by decide +kernel

/-- A zero leading coefficient at the original final parameter reports an exact degree obstruction. -/
example : (match (Path.prepare (⟨[⟨[-1, 1]⟩, ⟨[]⟩, ⟨[1]⟩]⟩ : GaussianBivariate)
    0 1 unitInterval).check with
  | .leadingZero endpoint _ _ => some endpoint
  | _ => none) = some 1 := by decide +kernel

/-- The two endpoints are regular for the original affine family with fibre x squared minus the parameter. -/
private def interiorLeg : Interval.Bounds := ⟨-1, 1, by decide +kernel⟩

/-- Read the exact real parameter of the selected original linear factor. -/
private def linearRoot {entry : PositiveEntry} {factor : Factor entry} (root : IntervalRoot interiorLeg factor) :
    Option Fraction.Rational :=
  match root with
  | .linear (data := linear) _ => some linear.point.re
  | .higher .. => none

/-- The exact coefficient-first checker finds the singular fibre strictly inside the leg. -/
private def checkInteriorSingularity : IO Unit :=
  let family : GaussianBivariate := ⟨[⟨[1]⟩, ⟨[]⟩, ⟨[-1, 0]⟩]⟩
  match (Path.inspectExact family 0 1 interiorLeg).2 with
  | .inr (.resultant _ (.factor _ _ _ _ witness _)) =>
    if linearRoot witness = some 0 then pure ()
    else throw (IO.userError "the retained interior root must be the exact parameter zero")
  | _ => throw (IO.userError "the exact path checker must reject the interior singularity")

#eval checkInteriorSingularity

/-- The original interior algebraic parameter gives the exact transverse node and its scalar cofactor. -/
private def checkAlgebraicNode (family : GaussianBivariate) {entry : PositiveEntry} {factor : Factor entry}
    {interval : Interval.Bounds} (root : IntervalRoot interval factor) : IO Unit := by
  cases root with
  | @higher degree prepared index parameter placement =>
    exact
      match placement with
      | .endpoint .. => throw (IO.userError "the retained algebraic parameter must be strictly interior")
      | .interior .. =>
        let input : FTA.Squarefree.Input entry.part.polynomial := ⟨entry.part.squarefree, degree⟩
        let source := Algebraic.Sidecar.ofRoot (PolynomialRoot.Sidecar.ofIsolated parameter input.toPositive)
        match (Parameter.inspectFibre family 0 source).result with
        | .scalar _ _ _ (.node global localInspection) =>
          match localInspection.2 with
          | .transverse .. =>
            if global.linear.val.point = 0 ∧ global.node.power.quotient.eval 0 = 1 then pure ()
            else throw (IO.userError "the original fibre must retain the node zero and cofactor one")
          | _ => throw (IO.userError "the original parameter derivative must be apart from zero")
        | _ => throw (IO.userError "the original scalar fibre must have a linear derivative gcd")
  | linear _ => exact throw (IO.userError "the retained interior parameter must have a nonlinear owner")

/-- The original nonlinear parameter factor has a named algebraic root inside the interval. -/
private def checkAlgebraicInteriorSingularity : IO Unit :=
  let interval : Interval.Bounds := ⟨1, 2, by decide +kernel⟩
  let family : GaussianBivariate := ⟨[⟨[1]⟩, ⟨[]⟩, ⟨[-1, 0, 2]⟩]⟩
  match (Path.inspectExact family 0 1 interval).2 with
  | .inr (.resultant _ (.factor _ _ _ _ witness _)) => checkAlgebraicNode family witness
  | _ => throw (IO.userError "the exact path checker must retain the algebraic interior root")

#eval checkAlgebraicInteriorSingularity

end TestPurelib.Curves.Hyperelliptic.Nodal
