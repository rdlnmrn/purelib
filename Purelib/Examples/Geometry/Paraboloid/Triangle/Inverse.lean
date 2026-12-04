module

public import Purelib.Examples.Geometry.Paraboloid.Triangle.Normal
public import Purelib.Geometry.Rational.Box.CoordinateMap.NegativeScale.Boundary
import Purelib.Data.Fin.Cases
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-! # The actual certified inverse readings of an original paraboloid cell -/

namespace Purelib.Examples.Geometry.Paraboloid.Triangle

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Geometry.Surfaces.Implicit.GaussMap
open GaussMap.Census (Named)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open PolynomialSystem (evaluate)
open PolynomialSystem.Contraction (Attempt step)

/-- The original projective normal over the interior source point at horizontal coordinates one quarter. -/
@[expose] public def interiorRay : Point Rational := ⟨-(1 / 2), -(1 / 2)⟩

/-- The actual three original conditions over the selected normal ray of the trimmed graph. -/
public def interiorEquations : NormalEquations equation interiorRay := NormalEquations.build equation interiorRay

/-- The original local source box lies over an interior square of the actual trimmed graph. -/
@[expose] public def interiorBox : Box :=
  ⟨fun axis => if axis.val = 2 then ⟨1 / 16, 3 / 16, by decide +kernel⟩
    else ⟨7 / 32, 9 / 32, by decide +kernel⟩⟩

/-- The fixed rational correction solves the two transverse ray conditions after every actual step. -/
@[expose] public def interiorCorrection : Matrix3 Rational :=
  ⟨0, 0, 1, -(1 / 2), 0, -(1 / 4), 0, -(1 / 2), -(1 / 4)⟩

private def seed : {point : Vector3 Rational // interiorBox.Contains (Implicit.spatialCoordinate point)} := by
  refine ⟨⟨1 / 4, 1 / 4, 1 / 8⟩, ?_⟩
  intro index
  rcases Purelib.Data.Fin.Cases.three index with rfl | rfl | rfl <;> decide +kernel

/-- Submit the checked original correction on the genuine interior graph cell. -/
public def interiorAttempt : Attempt interiorEquations.rows interiorBox :=
  Attempt.build interiorEquations.rows interiorBox interiorCorrection seed

/-- The original correction check retains a typed obstruction if it cannot certify the original name. -/
public def checkInterior : NamedCheck (system := interiorEquations) interiorAttempt :=
  NamedCheck.check interiorAttempt

/-- The actual submitted original attempt uses the stated inverse approximation. -/
public theorem interiorAttempt_correction : interiorAttempt.correction = interiorCorrection :=
  Attempt.build_correction _ _ _ _

/-- Exact transverse inverse of the original paraboloid's projective normal. -/
@[expose] public def inverseParameter (query : Point Rational) : Point Rational :=
  ⟨(1 / 2) * -query.x, (1 / 2) * -query.y⟩

/-- Read the original equation and the two cleared projective residuals with their exact graph coefficients. -/
public theorem normalEvaluate_eq {query : Point Rational} (system : NormalEquations equation query)
    (point : Vector3 Rational) :
    evaluate system.rows point =
      ⟨point.s - (point.t * point.t + point.r * point.r), -2 * point.t - query.x, -2 * point.r - query.y⟩ := by
  let env := Implicit.spatialCoordinate point
  let first := DerivativeRanges.ofEquation equation interiorBox
  have gradient := equation_gradient first env
  rw [PolynomialJet.gradient_original] at gradient
  have x := congrArg Vector3.t gradient
  have y := congrArg Vector3.r gradient
  have z := congrArg Vector3.s gradient
  change (equation.coordinateDerivative 0).eval env = -2 * point.t at x
  change (equation.coordinateDerivative 1).eval env = -2 * point.r at y
  change (equation.coordinateDerivative 2).eval env = 1 at z
  rw [PolynomialSystem.evaluate_eq]
  apply Vector3.ext
  · rw [system.surface_eq, equation_eval]
    rfl
  · rw [system.first_eq, Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_constant, system.pivot_eq]
    change (equation.coordinateDerivative 0).eval env - query.x * (equation.coordinateDerivative 2).eval env = _
    rw [x, z, Fraction.Field.mul_one_direct]
  · rw [system.second_eq, Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_constant, system.pivot_eq]
    change (equation.coordinateDerivative 1).eval env - query.y * (equation.coordinateDerivative 2).eval env = _
    rw [y, z, Fraction.Field.mul_one_direct]

/-- The actual correction step reads the exact two graph parameters, independent of the preceding height. -/
public theorem step_projects {query : Point Rational} (system : NormalEquations equation query)
    (point : Vector3 Rational) :
    let lifted := step system.rows interiorCorrection point
    ⟨lifted.t, lifted.r⟩ = inverseParameter query := by
  rw [PolynomialSystem.Contraction.step_eq, normalEvaluate_eq system]
  let p := (1 / 2 : Rational)
  have unit : (2 : Rational) * p = 1 := by decide +kernel
  apply Point.ext
  · change point.t - ((point.s - (point.t * point.t + point.r * point.r)) * 0 +
      (-2 * point.t - query.x) * -p + (-2 * point.r - query.y) * 0) = p * -query.x
    calc
      _ = point.t - (point.t * (2 * p) + query.x * p) := by ring1
      _ = _ := by rw [unit]; ring1
  · change point.r - ((point.s - (point.t * point.t + point.r * point.r)) * 0 +
      (-2 * point.t - query.x) * 0 + (-2 * point.r - query.y) * -p) = p * -query.y
    calc
      _ = point.r - (point.r * (2 * p) + query.y * p) := by ring1
      _ = _ := by rw [unit]; ring1

/-- The retained interior correction projects exactly after one original step. -/
private theorem retainedStep_projects {name : NamedPreimage interiorEquations interiorBox}
    (sameAttempt : name.attempt = interiorAttempt) {query : Point Rational}
    (system : NormalEquations equation query) (point : Vector3 Rational) :
    let lifted := step system.rows name.attempt.correction point
    ⟨lifted.t, lifted.r⟩ = inverseParameter query := by
  have correction := (congrArg Attempt.correction sameAttempt).trans interiorAttempt_correction
  rw [correction]
  exact step_projects system point

/-- Every actual positive correction projects to the two exact physical graph parameters. -/
public theorem continuedIterate_projects {name : NamedPreimage interiorEquations interiorBox}
    (sameAttempt : name.attempt = interiorAttempt) (sheet : name.Continuation) {query : Point Rational}
    (member : sheet.target.Contains ⟨query.x, query.y⟩) (depth : Nat) :
    let mapped := sheet.certify member
    let current := (mapped.iterate name.attempt.seed (depth + 1)).val
    ⟨current.t, current.r⟩ = inverseParameter query := by
  let mapped := sheet.certify member
  let previous := (mapped.iterate name.attempt.seed depth).val
  let projection := fun point : Vector3 Rational => (⟨point.t, point.r⟩ : Point Rational)
  exact (congrArg projection (mapped.iterate_next name.attempt.seed depth)).trans
    (retainedStep_projects sameAttempt (sheet.equations query) previous)

/-- The actual continued census inverse uses the exact physical graph coordinates at every rational request. -/
public theorem continuedRead_projects {name : NamedPreimage interiorEquations interiorBox}
    (sameAttempt : name.attempt = interiorAttempt) (sheet : name.Continuation) {query : Point Rational}
    (member : sheet.target.Contains ⟨query.x, query.y⟩) (request : Rational) :
    let original := (sheet.read member request).val
    ⟨original.t, original.r⟩ = inverseParameter query := by
  let mapped := sheet.certify member
  let previous := (mapped.iterate name.attempt.seed (mapped.requestDepth request)).val
  let projection := fun point : Vector3 Rational => (⟨point.t, point.r⟩ : Point Rational)
  exact (congrArg projection (sheet.read_step member request)).trans
    (retainedStep_projects sameAttempt (sheet.equations query) previous)

end Purelib.Examples.Geometry.Paraboloid.Triangle
