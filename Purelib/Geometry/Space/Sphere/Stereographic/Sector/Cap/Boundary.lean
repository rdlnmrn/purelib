module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Integral
import Purelib.Integration.Polynomial.Gaussian.Cell.Bounds
import Purelib.Integration.Polynomial.Gaussian.Partition.Source
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-!
# Actual collapsed, outer and chord sources of the original cap models

The supplied four-side boundary cache retains the same doubled-depth cap
coefficient bank. Its collapsed sides have zero samples. The outer source
reads the retained angular factor, and its descending chord source reads
the same retained chord factor at the actual reversed parameter.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Integration.Polynomial.Gaussian
open Purelib.RationalFunctions.Curve.RationalCurve

/-- The supplied original four-side cache indexed by the actual doubled-depth cap model. -/
abbrev Model (stage : Nat) :=
  PolynomialBoundary Box.unit (Polynomial.coefficients (2 * stage) 0) (Polynomial.coefficients (2 * stage) 1)

/-- The actual initial-time source has zero coefficient for every original parameter. -/
theorem bottom_eval (stage : Nat) (boundary : Model stage) (parameter : Rational) :
    Evaluation.eval boundary.bottomSource.polynomial ⟨parameter, 0⟩ = 0 := by
  rewrite [boundary.bottomSource_eval]
  change (⟨(Polynomial.coefficients (2 * stage) 0).eval
    (Point.environment ⟨0 + parameter * (1 - 0), 0⟩), 0⟩ : Canonical) = 0
  rewrite [Polynomial.scale_initial]
  rfl

/-- The actual descending collapsed source has zero coefficient on its whole original interval. -/
theorem left_eval (stage : Nat) (boundary : Model stage) (parameter : Rational) :
    Evaluation.eval boundary.leftSource.polynomial ⟨parameter, 0⟩ = 0 := by
  rewrite [boundary.leftSource_eval]
  change (⟨(Polynomial.coefficients (2 * stage) 1).eval
    (Point.environment ⟨0, 1 + parameter * (0 - 1)⟩), 0⟩ : Canonical) = 0
  rewrite [Polynomial.time_zero]
  rfl

/-- The original outward arc source reads the same retained finite angular factor. -/
theorem right_eval (stage : Nat) (boundary : Model stage) (parameter : Rational) :
    Evaluation.eval boundary.rightSource.polynomial ⟨parameter, 0⟩ =
      (⟨(Sparse.Geometric.sum Polynomial.angularParameter (2 * stage)).eval
        (Point.environment (⟨1, parameter⟩ : Point Rational)), 0⟩ : Canonical) := by
  rewrite [boundary.rightSource_eval]
  change (⟨(Polynomial.coefficients (2 * stage) 1).eval
    (Point.environment ⟨1, 0 + parameter * (1 - 0)⟩), 0⟩ : Canonical) = _
  have parameter_eq : (0 : Rational) + parameter * (1 - 0) = parameter := by ring1
  rewrite [parameter_eq, Polynomial.time_outer]
  rfl

/-- The original descending chord source reads its actual reversed coordinate and retained chord factor. -/
theorem top_eval (stage : Nat) (boundary : Model stage) (parameter : Rational) :
    Evaluation.eval boundary.topSource.polynomial ⟨parameter, 0⟩ =
      (⟨(Sparse.Geometric.sum Polynomial.chordParameter (2 * stage)).eval
        (Point.environment (⟨1 - parameter, 1⟩ : Point Rational)), 0⟩ : Canonical) := by
  rewrite [boundary.topSource_eval]
  change (⟨(Polynomial.coefficients (2 * stage) 0).eval
    (Point.environment ⟨1 + parameter * (0 - 1), 1⟩), 0⟩ : Canonical) = _
  have parameter_eq : (1 : Rational) + parameter * (0 - 1) = 1 - parameter := by ring1
  rewrite [parameter_eq, Polynomial.coefficients_eval_first]
  change (⟨(1 : Rational) * _, 0⟩ : Canonical) = _
  rewrite [Purelib.Data.Rat.Fraction.Field.one_mul]
  rfl

/-- The same original initial and collapsed source cells both have zero actual integral samples. -/
theorem collapsed_samples (stage : Nat) (boundary : Model stage) :
    boundary.bottomSource.integralSample = 0 ∧ boundary.leftSource.integralSample = 0 :=
  ⟨boundary.bottomSource.model.integralSample_eq_zero_of_coefficient
      (fun parameter _ _ => bottom_eval stage boundary parameter),
    boundary.leftSource.model.integralSample_eq_zero_of_coefficient
      (fun parameter _ _ => left_eval stage boundary parameter)⟩

/-- The original four-source sample reduces to its actual outer arc and descending chord occurrences. -/
theorem source_sample (stage : Nat) (boundary : Model stage) :
    Partition.Source.sourceSample boundary.source =
      boundary.rightSource.integralSample + boundary.topSource.integralSample := by
  have zero := collapsed_samples stage boundary
  dsimp only [PolynomialBoundary.source, Partition.Source.sourceSample]
  rewrite [zero.1, zero.2]
  ring1

/-- The genuine original cap moment equals the outer and chord samples of the same supplied boundary cache. -/
theorem moment_eq_sources (stage : Nat) (boundary : Model stage) :
    (⟨Integral.moment stage, 0⟩ : Canonical) =
      boundary.rightSource.integralSample + boundary.topSource.integralSample :=
  (boundary.source_sample.trans boundary.green).symm.trans (source_sample stage boundary)

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary
