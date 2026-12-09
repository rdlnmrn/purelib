module

public import Purelib.RootIsolation.Power.MeshCoords
import Purelib.Approximation.Gaussian.Geometric.Power
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! Named images of the original whole-face point queries retain their
original base and inverse-output programs. Curve comparisons use the
original residual allowance at its unchanged stages. -/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Approximation.Gaussian
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}

namespace QueryAt

variable {position : FaceIndex coordinates} {outer inner : Fraction.Rational}
  {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}

/-- Name both original stored geometric programs without preparing another coordinate. -/
def image (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit) :
    CoherentNamed × CoherentNamed :=
  (CoherentNamed.ofApproximation query.input.toApproximation,
    CoherentNamed.ofApproximation query.geometric.toApproximation)

/-- The paired image names the saved input and geometric output programs directly. -/
theorem image_eq (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit) :
    query.image =
      (CoherentNamed.ofApproximation query.input.toApproximation,
        CoherentNamed.ofApproximation query.geometric.toApproximation) := by
  rfl

/-- A supplied power of the saved output agrees with Horner evaluation at the saved input.

One synchronized polynomial program is retained for this comparison.
Its sample law and the original query residual keep both original stages.
-/
def power_equation
    (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit)
    (power : GeometricApproximation)
    (powerLaw : ∀ stage, power.sample stage = query.geometric.sample stage ^ degree.value) :
    NamedEquivalent power.toApproximation.toNamed
      (Evaluation.Horner.polynomialEval polynomial query.image.1).name := by
  let radicand := Evaluation.Geometric.polynomialEval polynomial query.input
  have residual : ∀ stage, Data.Gaussian.Norm.Basic.normSq
      (power.sample stage - radicand.sample stage) ≤
      quarterRadius 1 stage := by
    intro stage
    rewrite [powerLaw stage, Evaluation.Geometric.polynomialEval_sample]
    exact query.power_residual stage
  have compared := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (power.equivalent_of_residual radicand 1 (by decide) residual)
  exact compared.trans
    (Evaluation.Geometric.polynomialEval_equivalent polynomial query.image.1 query.input
      (NamedEquivalent.refl query.input.toApproximation.toNamed)).symm

/-- Both original channels satisfy the named power-curve equation.

The original inverse output supplies one synchronized power cache. Its
operational named-power comparison and the original residual prove the
complete named equation; no isolated root or exact output is substituted.
-/
def image_equation (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit) :
    NamedEquivalent (Name.Coherent.Power.positivePower query.image.2 (degree.value - 1)).name
      (Evaluation.Horner.polynomialEval polynomial query.image.1).name := by
  let output := query.geometric
  let power := output.power degree.value
  have positive := Name.Coherent.Power.positivePower_equivalent_namedPower query.image.2 (degree.value - 1)
  rewrite [Nat.sub_add_cancel (Nat.succ_le_of_lt degree.positive)] at positive
  exact positive.trans
    ((output.power_equivalent_namedPower_of_samples degree.value power
      (output.power_sample degree.value)).symm.trans
        (query.power_equation power (output.power_sample degree.value)))

end QueryAt

namespace FaceQuery

variable {index : Fin mesh.triangles.length} {outer inner : Fraction.Rational}
  {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}

/-- Read the named pair of the same stored original point query without decoding again. -/
def image (query : FaceQuery budget mesh coordinates index outer inner outerUnit innerUnit) :
    CoherentNamed × CoherentNamed := query.get.image

/-- The face-query image names its decoded input and geometric output programs directly. -/
theorem image_eq (query : FaceQuery budget mesh coordinates index outer inner outerUnit innerUnit) :
    query.image =
      (CoherentNamed.ofApproximation query.get.input.toApproximation,
        CoherentNamed.ofApproximation query.get.geometric.toApproximation) := by
  rfl

/-- The same saved decoded point query satisfies the original named power-curve equation. -/
def image_equation (query : FaceQuery budget mesh coordinates index outer inner outerUnit innerUnit) :
    NamedEquivalent (Name.Coherent.Power.positivePower query.image.2 (degree.value - 1)).name
      (Evaluation.Horner.polynomialEval polynomial query.image.1).name := query.get.image_equation

end FaceQuery

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

end
