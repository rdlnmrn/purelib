module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection.Polynomial

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Boundary
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary
public import Purelib.Integration.CertifiedProgram.Comparison
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Actual finite sources on the triangle and cap dissection

The same triangle and cap models have opposite oriented chord sources.
Their actual retained coefficient factors identify those samples before
reading their remaining outer boundary. Original geometric maps and source
caches remain the supplied owners.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection.Boundary

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

variable {map : RationalMap} {index : Quadrant}

/-- The same original triangle chord and reversed cap chord have equal actual finite reciprocal parameters. -/
theorem chord_parameter (index : Quadrant) (parameter : Rational) :
    Primitive.Polynomial.parameter.eval (Point.environment (Triangle.Radial.chord index parameter)) =
      Cap.Polynomial.chordParameter.eval (Point.environment (⟨1 - parameter, 1⟩ : Point Rational)) := by
  rewrite [Primitive.Polynomial.parameter_eval, radiusSquared_eval, Triangle.Radial.chord,
    Triangle.parameterize_readback, Quadrant.rotate_radius, Cap.Polynomial.chord_parameter]
  have two : (2 : Rational) ≠ 0 := by decide
  apply Fraction.Field.mul_right_cancel_of_ne two
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ two]
  ring1

/-- The original directed axis displacement has determinant one with every point of its original chord. -/
private theorem chord_determinant (index : Quadrant) (parameter : Rational) :
    (Triangle.Radial.chord index parameter).x *
        (Point.Vector.displacement (Quadrant.axis index) (Quadrant.axis (Quadrant.next index))).y -
      (Triangle.Radial.chord index parameter).y *
        (Point.Vector.displacement (Quadrant.axis index) (Quadrant.axis (Quadrant.next index))).x = 1 := by
  rewrite [Triangle.Radial.chord, Triangle.parameterize_readback, Quadrant.next_axis]
  have indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices index with rfl | rfl | rfl | rfl <;>
    dsimp only [Quadrant.axis, Point.Vector.displacement, Quadrant.rotate_zero, Quadrant.rotate_one,
      Quadrant.rotate_two, Quadrant.rotate_three] <;> ring1

/-- Actual triangle and reversed cap chord coefficients read equal retained finite factors.

The equality holds at every rational parameter, including both endpoints.
-/
theorem chord_coefficients (same : map = Triangle.Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (stage : Nat) (parameter : Rational) :
    (Triangle.Integral.coefficients expressions stage 1).eval
        (Point.environment (⟨1, parameter⟩ : Point Rational)) =
      (Cap.Polynomial.coefficients (2 * stage) 0).eval
        (Point.environment (⟨1 - parameter, 1⟩ : Point Rational)) := by
  rewrite [Triangle.Boundary.time_coefficient same, Triangle.Radial.parameterize_one]
  have tangent : Point.Vector.scale 1
      (Point.Vector.displacement (Quadrant.axis index) (Quadrant.axis (Quadrant.next index))) =
      Point.Vector.displacement (Quadrant.axis index) (Quadrant.axis (Quadrant.next index)) := by
    apply Point.ext <;> dsimp only [Point.Vector.scale] <;> ring1
  rewrite [tangent, Primitive.Polynomial.value_readback, chord_determinant,
    Fraction.Field.mul_one_direct, Cap.Polynomial.coefficients_eval_first]
  change _ = (1 : Rational) * _
  rewrite [Fraction.Field.one_mul]
  exact Sparse.Geometric.sum_eval_congr Primitive.Polynomial.parameter Cap.Polynomial.chordParameter
    _ _ (chord_parameter index parameter) (2 * stage)

/-- The actual original increasing triangle chord and descending cap chord source samples cancel. -/
theorem chord_samples_cancel (same : map = Triangle.Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (stage : Nat)
    (triangle : Triangle.Boundary.Model expressions stage) (cap : Cap.Boundary.Model stage) :
    triangle.rightSource.integralSample + cap.topSource.integralSample = 0 := by
  apply triangle.right_top_samples_cancel cap
  intro parameter _ _
  change (1 - 0 : Rational) * (Triangle.Integral.coefficients expressions stage 1).eval
      (Point.environment ⟨1, 0 + parameter * (1 - 0)⟩) +
    (0 - 1 : Rational) * (Cap.Polynomial.coefficients (2 * stage) 0).eval
      (Point.environment ⟨1 + parameter * (0 - 1), 1⟩) = 0
  have forward : (0 : Rational) + parameter * (1 - 0) = parameter := by ring1
  have reversed : (1 : Rational) + parameter * (0 - 1) = 1 - parameter := by ring1
  rewrite [forward, reversed, chord_coefficients same expressions stage parameter]
  ring1

/-- The two genuine original interior moments sum to the same retained outer cap source sample.

Original coefficient Green and the actual canceled chord samples establish
this equality. No outer period or Euler value defines either interior moment.
-/
theorem moment_eq_outer (same : map = Triangle.Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (stage : Nat)
    (triangle : Triangle.Boundary.Model expressions stage) (cap : Cap.Boundary.Model stage) :
    (⟨Triangle.Integral.moment expressions stage, 0⟩ : Canonical) + ⟨Cap.Integral.moment stage, 0⟩ =
      cap.rightSource.integralSample := by
  have original :=
    Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection.Polynomial.moments_eq_outer
      same expressions (2 * stage)
    (Triangle.Integral.coefficients expressions stage) (Cap.Polynomial.coefficients (2 * stage))
    rfl rfl triangle cap
  change (⟨Triangle.Integral.moment expressions stage, 0⟩ : Canonical) +
    ⟨Cap.Integral.moment stage, 0⟩ =
      Purelib.Polynomial.Ascending.Rational.Integral.definiteIntegral cap.right ⟨0, 0⟩ ⟨1, 0⟩ at original
  apply original.trans
  change Purelib.Polynomial.Ascending.Rational.Integral.definiteIntegral cap.right ⟨0, 0⟩ ⟨1, 0⟩ =
    (Purelib.Integration.Polynomial.Gaussian.Segment.Basic.PolynomialSegment.ofRationalInterval
      cap.right ⟨0, 0⟩ ⟨1, 0⟩).integralSample
  exact (Purelib.Integration.Polynomial.Gaussian.Segment.Basic.PolynomialSegment.ofRationalInterval_sample
    cap.right ⟨0, 0⟩ ⟨1, 0⟩).symm

/-- The two actual density programs built from supplied cache families sample their same retained outer source.

Each program consumes its supplied original family through the common
compiler. Geometric coherence comes from the respective original map and
derivative bank; the sample equality follows by actual source cancellation.
-/
theorem programOfFamily_samples_eq_outer {boundaries : Boundaries} {capMap : RationalMap}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (triangle_eq : map = Triangle.Radial.Map.ofQuadrant index)
    (cap_eq : capMap = Cap.Map.ofPrepared prepared)
    (triangleExpressions : RationalMap.Expressions map) (capExpressions : RationalMap.Expressions capMap)
    (triangle : Triangle.Integral.ModelFamily triangleExpressions) (cap : Cap.Integral.ModelFamily)
    (stage : Nat) :
    (Triangle.Integral.programOfFamily triangle_eq triangleExpressions triangle).approximation.sample stage +
      (Cap.Integral.programOfFamily prepared cap_eq capExpressions cap).approximation.sample stage =
        (cap stage).rightSource.integralSample := by
  rewrite [Triangle.Integral.programOfFamily_sample, Cap.Integral.programOfFamily_sample,
    ← (triangle stage).source_sample, ← (cap stage).source_sample,
    Triangle.Boundary.source_sample triangle_eq triangleExpressions stage (triangle stage),
    Cap.Boundary.source_sample stage (cap stage)]
  have cancel := chord_samples_cancel triangle_eq triangleExpressions stage (triangle stage) (cap stage)
  calc
    _ = (cap stage).rightSource.integralSample +
        ((triangle stage).rightSource.integralSample + (cap stage).topSource.integralSample) := by ring1
    _ = (cap stage).rightSource.integralSample := by rewrite [cancel]; ring1

/-- The actual paired programs' geometric sum reads the same original retained outer source.

The geometric views load the original supplied program caches at the same
stage. Their source readback follows from the genuine chord cancellation.
-/
theorem programOfFamily_geometric_sample_eq_outer {boundaries : Boundaries} {capMap : RationalMap}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (triangle_eq : map = Triangle.Radial.Map.ofQuadrant index)
    (cap_eq : capMap = Cap.Map.ofPrepared prepared)
    (triangleExpressions : RationalMap.Expressions map) (capExpressions : RationalMap.Expressions capMap)
    (triangle : Triangle.Integral.ModelFamily triangleExpressions) (cap : Cap.Integral.ModelFamily)
    (stage : Nat) :
    ((Triangle.Integral.programOfFamily triangle_eq triangleExpressions triangle).geometric.add
      (Cap.Integral.programOfFamily prepared cap_eq capExpressions cap).geometric).sample stage =
        (cap stage).rightSource.integralSample :=
  programOfFamily_samples_eq_outer prepared triangle_eq cap_eq triangleExpressions capExpressions triangle cap stage

/-- Any geometric source with the same outer samples realizes the sum of the original two program outputs.

The supplied target remains its original geometric stream. Both actual
input programs are adopted with their original family-constructor equations;
the comparison reads those retained programs without rebuilding them.
-/
def programOfFamily_output_equivalent {boundaries : Boundaries} {capMap : RationalMap}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (triangle_eq : map = Triangle.Radial.Map.ofQuadrant index)
    (cap_eq : capMap = Cap.Map.ofPrepared prepared)
    (triangleExpressions : RationalMap.Expressions map) (capExpressions : RationalMap.Expressions capMap)
    (triangle : Triangle.Integral.ModelFamily triangleExpressions) (cap : Cap.Integral.ModelFamily)
    (triangleProgram capProgram : CachedProgram)
    (triangleProgram_eq : triangleProgram = Triangle.Integral.programOfFamily triangle_eq triangleExpressions triangle)
    (capProgram_eq : capProgram = Cap.Integral.programOfFamily prepared cap_eq capExpressions cap)
    (outer : GeometricApproximation)
    (samples : ∀ stage, outer.sample stage = (cap stage).rightSource.integralSample) :
    Equivalence.NamedEquivalent
      (CoherentNamed.add triangleProgram.output capProgram.output).name
      (CoherentNamed.ofApproximation outer.toApproximation).name :=
  CertifiedProgram.Program.add_output_equivalent_of_samples_eq triangleProgram capProgram outer (by
    intro stage
    rewrite [triangleProgram_eq, capProgram_eq]
    exact (samples stage).trans
      (programOfFamily_samples_eq_outer prepared triangle_eq cap_eq triangleExpressions capExpressions
        triangle cap stage).symm)

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection.Boundary
