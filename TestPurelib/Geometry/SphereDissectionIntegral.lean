module

import Purelib.Geometry.Plane.PolynomialForm
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection.Boundary
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary.Logarithm
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Integration.Polynomial.Gaussian.Segment.Rational
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Loop
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Vector.Dependent
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Tactic.Ring

import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral
import Purelib.Integration.CertifiedProgram

/-!
# Original sphere source caches and finite coefficient regressions

The reusable sphere construction supplies the retained maps, families,
programs and period comparisons. These clients check their original initial
caches and independently read nonzero finite moments and source samples.
-/

namespace TestPurelib.Geometry.SphereDissectionIntegral

open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (sumNamed)

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Segment.Basic (PolynomialSegment)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Curves.Hyperelliptic.Periods
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Logarithm

open Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral

/-- The same original triangle cache pays genuine density residuals at its retained selected index. -/
example (index : Quadrant) {request : Purelib.Integration.CertifiedProgram.Request}
    (prepared : Purelib.Integration.CertifiedProgram.Program.Prepared (trianglePrograms.get index) request)
    (point : Canonical) (inside : Purelib.Geometry.Rational.Box.unit.Contains point) :
    (density.eval (Point.environment ((triangleMaps.get index).eval ⟨point.re, point.im⟩)) *
        (triangleExpressions.get index).determinant.eval (Point.environment ⟨point.re, point.im⟩) -
      (PolynomialForm.exterior (Triangle.Integral.coefficients
        (triangleExpressions.get index) prepared.index)).eval
        (Point.environment ⟨point.re, point.im⟩)) ^ 2 < request.target :=
  (triangle_integrates index).prepared_residual prepared point inside

/-- The same original cap cache pays genuine density residuals without selecting another stage or program. -/
example (index : Quadrant) {request : Purelib.Integration.CertifiedProgram.Request}
    (prepared : Purelib.Integration.CertifiedProgram.Program.Prepared (capPrograms.get index) request)
    (point : Canonical) (inside : Purelib.Geometry.Rational.Box.unit.Contains point) :
    (density.eval (Point.environment ((capMaps.get index).eval ⟨point.re, point.im⟩)) *
        (capExpressions.get index).determinant.eval (Point.environment ⟨point.re, point.im⟩) -
      (PolynomialForm.exterior (Cap.Polynomial.coefficients (2 * prepared.index))).eval
        (Point.environment ⟨point.re, point.im⟩)) ^ 2 < request.target :=
  (cap_integrates index).prepared_residual prepared point inside

/-- The original eight-face source sum is the proved two-period output of the same actual original source banks. -/
example : Equivalence.NamedEquivalent
    (sumNamed fun face : Fin 8 => CoherentNamed.add
      (trianglePrograms.get (Cells.quadrant face)).output (capPrograms.get (Cells.quadrant face)).output).name
    (CoherentNamed.add (RefinementProgram.outputSum realPeriodPrograms)
      (RefinementProgram.outputSum realPeriodPrograms)).name := sphere_two_periods

/-- The actual adopted triangle program retains the same supplied initial source model. -/
example (index : Quadrant) :
    (trianglePrograms.get index).stage 0 = (triangleFamilies.get index 0).cachedModel := by
  rewrite [trianglePrograms_get, Triangle.Integral.programOfFamily,
    PolynomialBoundary.Family.program_stage]
  rfl

/-- The actual adopted cap program retains the same supplied initial source model. -/
example (index : Quadrant) : (capPrograms.get index).stage 0 = (capFamily 0).cachedModel := by
  rewrite (config := {transparency := .default})
    [capPrograms_get, Cap.Integral.programOfFamily, PolynomialBoundary.Family.program_stage]
  rfl

/-- The supplied original caches have exactly opposite actual chord source samples. -/
example (index : Quadrant) (stage : Nat) :
    (triangleBoundary index stage).rightSource.integralSample + (capBoundary stage).topSource.integralSample = 0 :=
  Dissection.Boundary.chord_samples_cancel (triangleMaps_get index) (triangleExpressions.get index) stage
    (triangleBoundary index stage) (capBoundary stage)

/-- The original cap's two actual collapsed sources have zero samples. -/
example (stage : Nat) : (capBoundary stage).bottomSource.integralSample = 0 ∧
    (capBoundary stage).leftSource.integralSample = 0 := Cap.Boundary.collapsed_samples stage (capBoundary stage)

/-- Original coefficient Green and actual chord cancellation identify the finite sewn interior moment. -/
example (index : Quadrant) (stage : Nat) :
    (⟨Triangle.Integral.moment (triangleExpressions.get index) stage, 0⟩ : Canonical) +
      ⟨Cap.Integral.moment stage, 0⟩ = (capBoundary stage).rightSource.integralSample :=
  Dissection.Boundary.moment_eq_outer (triangleMaps_get index) (triangleExpressions.get index) stage
    (triangleBoundary index stage) (capBoundary stage)

/-- The actual descending cap chord reads its retained finite factor at the reversed original parameter. -/
example (stage : Nat) (parameter : Rational) :
    Evaluation.eval (capBoundary stage).topSource.polynomial ⟨parameter, 0⟩ =
      (⟨(Purelib.Polynomial.Multivariate.Sparse.Geometric.sum Cap.Polynomial.chordParameter (2 * stage)).eval
        (Point.environment (⟨1 - parameter, 1⟩ : Point Rational)), 0⟩ : Canonical) :=
  Cap.Boundary.top_eval stage (capBoundary stage) parameter

/-- The true doubled-depth cap model has a nonzero finite interior moment. -/
theorem cap_moment_one : Cap.Integral.moment 1 = (4 / 15 : Rational) := by decide

/-- The original outer coefficient table has its exact finite integral before invoking any period law. -/
theorem outer_sample_one : (capBoundary 1).rightSource.integralSample = (⟨22 / 15, 0⟩ : Canonical) := by
  change (PolynomialSegment.ofRationalInterval (capBoundary 1).right ⟨0, 0⟩ ⟨1, 0⟩).integralSample = _
  rewrite [PolynomialSegment.ofRationalInterval_sample]
  change Purelib.Polynomial.Ascending.Rational.Integral.definiteIntegral
    ⟨[7 / 4, 0, -1, 0, 1 / 4]⟩ ⟨0, 0⟩ ⟨1, 0⟩ = _
  decide

/-- The actual first triangle map has a nonzero moment derived from the retained sewn sources. -/
theorem triangle_moment_one : Triangle.Integral.moment (triangleExpressions.get 0) 1 = (6 / 5 : Rational) := by
  have sewn := Dissection.Boundary.moment_eq_outer (triangleMaps_get 0) (triangleExpressions.get 0) 1
    (triangleBoundary 0 1) (capBoundary 1)
  rewrite [cap_moment_one, outer_sample_one] at sewn
  have finish (value : Rational)
      (balance : (⟨value, 0⟩ : Canonical) + ⟨4 / 15, 0⟩ = ⟨22 / 15, 0⟩) : value = 6 / 5 := by
    have real := congrArg Purelib.Data.Gaussian.Basic.re balance
    change value + (4 / 15 : Rational) = 22 / 15 at real
    calc
      _ = (value + 4 / 15) - 4 / 15 := by ring1
      _ = 22 / 15 - 4 / 15 := congrArg (fun entry : Rational => entry - 4 / 15) real
      _ = _ := by decide
  exact finish _ sewn

end TestPurelib.Geometry.SphereDissectionIntegral
