module

import Purelib.Geometry.Plane.PolynomialForm.Pullback
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Integral
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Map
import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial
import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Homotopy
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rational.Box.Polynomial.Green
import Purelib.Geometry.Rational.Box.Polynomial.Source
import Purelib.Integration.Polynomial.Gaussian.Cell.Bounds
import Purelib.Integration.Polynomial.Gaussian.Segment.Basic
import Purelib.Integration.Polynomial.Gaussian.Partition.Source
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Integration.Program.Gaussian.Rational
import Purelib.RationalFunctions.Ascending.Rational.Evaluation
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Actual original triangle sources on radial and chord boundaries

Every supplied original four-side cache retains its exact pulled model
coefficients. The original radial sides and collapsed center have zero
actual source samples. The remaining original source is the same directed
axis chord, with its genuine model coefficient and original endpoints.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Boundary

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Polynomial
open Purelib.Integration.Polynomial.Gaussian

variable {map : RationalMap} {index : Quadrant}

/-- The original four-side boundary cache indexed by the same actual pulled triangle model. -/
abbrev Model (expressions : RationalMap.Expressions map) (stage : Nat) :=
  PolynomialBoundary Box.unit
    (Integral.coefficients expressions stage 0) (Integral.coefficients expressions stage 1)

/-- The same stored first-direction bank contracts the model with its actual original chord point. -/
theorem scale_coefficient (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (stage : Nat) (point : Point Rational) :
    (Integral.coefficients expressions stage 0).eval (Point.environment point) =
      PolynomialForm.value (Primitive.Polynomial.coefficients (2 * stage))
        (Radial.parameterize index point.x point.y) (Radial.chord index point.y) := by
  cases same
  have tangent := Radial.Map.scale_partial index point
  have first := congrArg Point.x tangent
  have second := congrArg Point.y tangent
  dsimp only at first second
  have actual := PolynomialForm.Pullback.coefficients_eval
    (Radial.Map.unit_denominators index) expressions (Primitive.Polynomial.coefficients (2 * stage)) point 0
  change _ = _ at actual
  rewrite [expressions.first_eq, expressions.first_eq, Point.environment_zero, Point.environment_one,
    Radial.Map.eval, first, second] at actual
  exact actual

/-- Every actual radial-direction model coefficient vanishes, including the original center. -/
theorem scale_zero (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (stage : Nat) (point : Point Rational) :
    (Integral.coefficients expressions stage 0).eval (Point.environment point) = 0 := by
  rewrite [scale_coefficient same, Primitive.Polynomial.value_readback]
  dsimp only [Radial.parameterize]
  rewrite [Primitive.Homotopy.contract_readback]
  ring1

/-- The same stored second-direction bank contracts the model with its genuine scaled chord displacement. -/
theorem time_coefficient (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (stage : Nat) (point : Point Rational) :
    (Integral.coefficients expressions stage 1).eval (Point.environment point) =
      PolynomialForm.value (Primitive.Polynomial.coefficients (2 * stage))
        (Radial.parameterize index point.x point.y)
        (Point.Vector.scale point.x (Point.Vector.displacement
          (Quadrant.axis index) (Quadrant.axis (Quadrant.next index)))) := by
  cases same
  have tangent := Radial.Map.time_partial index point
  have first := congrArg Point.x tangent
  have second := congrArg Point.y tangent
  dsimp only at first second
  have actual := PolynomialForm.Pullback.coefficients_eval
    (Radial.Map.unit_denominators index) expressions (Primitive.Polynomial.coefficients (2 * stage)) point 1
  change _ = _ at actual
  rewrite [expressions.first_eq, expressions.first_eq, Point.environment_zero, Point.environment_one,
    Radial.Map.eval, first, second] at actual
  exact actual

/-- The actual collapsed-side coefficient is zero for every original chord-time parameter. -/
theorem time_zero (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (stage : Nat) (time : Rational) :
    (Integral.coefficients expressions stage 1).eval (Point.environment ⟨0, time⟩) = 0 := by
  rewrite [time_coefficient same]
  dsimp only [PolynomialForm.value, Point.Vector.scale]
  ring1

/-- The same original bottom source has zero coefficient on its actual outward radial occurrence. -/
theorem bottom_eval (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (stage : Nat) (boundary : Model expressions stage)
    (parameter : Rational) :
    Ascending.Gaussian.Evaluation.eval boundary.bottomSource.polynomial ⟨parameter, 0⟩ = 0 := by
  rewrite [boundary.bottomSource_eval]
  change (⟨(Integral.coefficients expressions stage 0).eval (Point.environment
    ⟨0 + parameter * (1 - 0), 0⟩), 0⟩ : Canonical) = 0
  rewrite [scale_zero same]
  rfl

/-- The same original top source has zero coefficient on its actual returning radial occurrence. -/
theorem top_eval (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (stage : Nat) (boundary : Model expressions stage)
    (parameter : Rational) : Ascending.Gaussian.Evaluation.eval boundary.topSource.polynomial ⟨parameter, 0⟩ = 0 := by
  rewrite [boundary.topSource_eval]
  change (⟨(Integral.coefficients expressions stage 0).eval (Point.environment
    ⟨1 + parameter * (0 - 1), 1⟩), 0⟩ : Canonical) = 0
  rewrite [scale_zero same]
  rfl

/-- The same original left source has zero coefficient along the collapsed center occurrence. -/
theorem left_eval (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (stage : Nat) (boundary : Model expressions stage)
    (parameter : Rational) : Ascending.Gaussian.Evaluation.eval boundary.leftSource.polynomial ⟨parameter, 0⟩ = 0 := by
  rewrite [boundary.leftSource_eval]
  change (⟨(Integral.coefficients expressions stage 1).eval (Point.environment
    ⟨0, 1 + parameter * (0 - 1)⟩), 0⟩ : Canonical) = 0
  rewrite [time_zero same]
  rfl

/-- The actual retained right source reads the same original directed chord and its genuine model coefficient. -/
theorem right_eval (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (stage : Nat) (boundary : Model expressions stage)
    (parameter : Rational) :
    Ascending.Gaussian.Evaluation.eval boundary.rightSource.polynomial ⟨parameter, 0⟩ =
      (⟨PolynomialForm.value (Primitive.Polynomial.coefficients (2 * stage))
        (Radial.chord index parameter) (Point.Vector.displacement
          (Quadrant.axis index) (Quadrant.axis (Quadrant.next index))), 0⟩ : Canonical) := by
  rewrite [boundary.rightSource_eval]
  change (⟨(Integral.coefficients expressions stage 1).eval (Point.environment
    ⟨1, 0 + parameter * (1 - 0)⟩), 0⟩ : Canonical) = _
  have parameter_eq : (0 : Rational) + parameter * (1 - 0) = parameter := by ring1
  rewrite [parameter_eq, time_coefficient same, Radial.parameterize_one]
  have tangent : Point.Vector.scale 1 (Point.Vector.displacement
      (Quadrant.axis index) (Quadrant.axis (Quadrant.next index))) =
      Point.Vector.displacement (Quadrant.axis index) (Quadrant.axis (Quadrant.next index)) := by
    apply Point.ext <;> dsimp only [Point.Vector.scale] <;> ring1
  rewrite [tangent]
  rfl

/-- Each original radial or collapsed source has zero actual finite integral sample. -/
theorem radial_samples (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (stage : Nat) (boundary : Model expressions stage) :
    boundary.bottomSource.integralSample = 0 ∧ boundary.topSource.integralSample = 0 ∧
      boundary.leftSource.integralSample = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact boundary.bottomSource.model.integralSample_eq_zero_of_coefficient
      (fun parameter _ _ => bottom_eval same expressions stage boundary parameter)
  · exact boundary.topSource.model.integralSample_eq_zero_of_coefficient
      (fun parameter _ _ => top_eval same expressions stage boundary parameter)
  · exact boundary.leftSource.model.integralSample_eq_zero_of_coefficient
      (fun parameter _ _ => left_eval same expressions stage boundary parameter)

/-- The original four-source chain reduces to its same retained chord source before evaluation of any period. -/
theorem source_sample (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (stage : Nat) (boundary : Model expressions stage) :
    Partition.Source.sourceSample boundary.source = boundary.rightSource.integralSample := by
  have zero := radial_samples same expressions stage boundary
  dsimp only [PolynomialBoundary.source, Partition.Source.sourceSample]
  rewrite [zero.1, zero.2.1, zero.2.2]
  ring1

/-- The actual original interior model moment equals the same supplied cache's directed chord source sample. -/
theorem moment_eq_chord (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (stage : Nat) (boundary : Model expressions stage) :
    (⟨Integral.moment expressions stage, 0⟩ : Canonical) = boundary.rightSource.integralSample :=
  (boundary.source_sample.trans boundary.green).symm.trans (source_sample same expressions stage boundary)

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Boundary

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Boundary.Source

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Ascending.Rational.Evaluation (scalarEval)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- The exact curvature-primitive kernel along an original directed axis chord.

Its denominator is the primitive's nonsingular sphere denominator after
cancelling the actual common factor two. This coefficient is distinct
from the chord's turning coefficient.
-/
def kernel : RationalPolynomial := ⟨⟨[1]⟩, ⟨[1, -1, 1]⟩⟩

/-- The original kernel constructor retains its complete finite tables. -/
private theorem kernel_value : kernel = ⟨⟨[1]⟩, ⟨[1, -1, 1]⟩⟩ := rfl

/-- The same kernel retains its actual ascending numerator and denominator tables. -/
theorem kernel_original : kernel = ⟨⟨[1]⟩, ⟨[1, -1, 1]⟩⟩ := kernel_value

/-- The original numerator table reads one at every actual real parameter. -/
private theorem numerator_value (time : Rational) : scalarEval time kernel.numerator = 1 := by
  change 1 + time * 0 = (1 : Rational)
  ring1

/-- The original denominator table has its actual quadratic scalar reading. -/
private theorem denominator_value (time : Rational) :
    scalarEval time kernel.denominator = 1 - time + time * time := by
  change 1 + time * (-1 + time * (1 + time * 0)) = (1 : Rational) - time + time * time
  ring1

/-- The same original quadratic denominator has a global three-quarter floor. -/
private theorem denominator_lower (time : Rational) : (3 / 4 : Rational) ≤ 1 - time + time * time := by
  apply (Fraction.Order.Field.div_le_iff_pos (by decide : (0 : Rational) < 4)).mpr
  apply Arithmetic.le_of_sub_nonneg_direct
  exact (Arithmetic.sq_nonneg_direct (2 * time - 1)).trans_eq (by ring1)

/-- The original chord kernel is nonsingular on the whole real parameter line. -/
private theorem denominator_positive (time : Rational) : (0 : Rational) < 1 - time + time * time := by
  have positive := Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Arithmetic.sub_nonneg_direct (denominator_lower time)) (by decide : (0 : Rational) < 3 / 4)
  exact positive.trans_eq (by ring1)

/-- Genuine whole-unit bounds retain the original kernel's positive denominator and squared numerator. -/
theorem rationalBounds : RefinementProgram.RationalBounds kernel (3 / 4) 1 1 := by
  refine ⟨by decide, by decide, ?_⟩
  intro time lower upper
  rewrite [denominator_value, numerator_value]
  refine ⟨denominator_lower time, ?_, by decide⟩
  apply Arithmetic.le_of_sub_nonneg_direct
  exact (Arithmetic.mul_nonneg_direct lower (Arithmetic.sub_nonneg_direct upper)).trans_eq (by ring1)

/-- Construct the whole-unit chord source once from its exact original scalar kernel and bounds. -/
def program : RefinementProgram := RefinementProgram.ofRational kernel (3 / 4) 1 1 rationalBounds

/-- The original programme constructor preserves its complete rational factory value. -/
private theorem program_value : program = RefinementProgram.ofRational kernel (3 / 4) 1 1 rationalBounds := rfl

/-- The retained chord source is the complete original rational-program factory value. -/
theorem program_original : program = RefinementProgram.ofRational kernel (3 / 4) 1 1 rationalBounds := program_value

/-- The retained kernel reads its actual scalar primitive coefficient at every real parameter. -/
theorem kernel_eval (time : Rational) :
    kernel.eval (⟨time, 0⟩ : Canonical) = ⟨1 / (1 - time + time * time), 0⟩ := by
  have nonzero : scalarEval time kernel.denominator ≠ 0 := by
    rewrite [denominator_value]
    exact (denominator_positive time).ne'
  rewrite [RationalPolynomial.eval_scalar kernel time nonzero, numerator_value, denominator_value]
  rfl

/-- The same whole-unit programme admits the actual chord primitive kernel. -/
theorem admitted : program.Admits (fun time => (⟨1 / (1 - time + time * time), 0⟩ : Canonical)) := by
  apply (RefinementProgram.ofRational_admits kernel (3 / 4) 1 1 rationalBounds).congr
  intro time _ _
  exact kernel_eval time

/-- Inverse rotation reads the genuine directed chord displacement in its original quadrant. -/
private theorem unrotate_tangent (index : Quadrant) :
    Quadrant.unrotate index (Point.Vector.displacement (Quadrant.axis index)
      (Quadrant.axis (Quadrant.next index))) = ⟨-1, 1⟩ := by
  dsimp only [Point.Vector.displacement]
  rewrite [Quadrant.unrotate_sub, Quadrant.next_axis]
  dsimp only [Quadrant.axis]
  rewrite [Quadrant.unrotate_rotate, Quadrant.unrotate_rotate]
  apply Point.ext <;> ring1

/-- The actual chord and its retained axis displacement have determinant one. -/
private theorem chord_determinant (index : Quadrant) (time : Rational) :
    (Radial.chord index time).x * (Point.Vector.displacement (Quadrant.axis index)
        (Quadrant.axis (Quadrant.next index))).y -
      (Radial.chord index time).y * (Point.Vector.displacement (Quadrant.axis index)
        (Quadrant.axis (Quadrant.next index))).x = 1 := by
  have original := Quadrant.unrotate_determinant index (Radial.chord index time)
    (Point.Vector.displacement (Quadrant.axis index) (Quadrant.axis (Quadrant.next index)))
  rewrite [unrotate_tangent, Radial.chord, Triangle.parameterize_readback,
    Quadrant.unrotate_rotate] at original
  rewrite [Radial.chord, Triangle.parameterize_readback]
  calc
    _ = (1 - time) * 1 - time * (-1) := original.symm
    _ = 1 := by ring1

/-- The primitive denominator on the actual chord is twice its retained scalar kernel denominator. -/
private theorem chord_denominator (index : Quadrant) (time : Rational) :
    1 + (Radial.chord index time).x * (Radial.chord index time).x +
      (Radial.chord index time).y * (Radial.chord index time).y = 2 * (1 - time + time * time) := by
  have radius := Quadrant.rotate_radius index (⟨1 - time, time⟩ : Point Rational)
  rewrite [Radial.chord, Triangle.parameterize_readback]
  calc
    _ = 1 + ((Quadrant.rotate index ⟨1 - time, time⟩).x *
        (Quadrant.rotate index ⟨1 - time, time⟩).x +
        (Quadrant.rotate index ⟨1 - time, time⟩).y *
        (Quadrant.rotate index ⟨1 - time, time⟩).y) := by ring1
    _ = _ := by rewrite [radius]; ring1

/-- The original curvature primitive on every directed axis chord is the retained source kernel.

This is an all-parameter coefficient identity from the actual quadrant
rotation, original axis displacement and nonsingular primitive denominator.
It does not identify a turning programme or assign an integral value.
-/
theorem primitive_value (index : Quadrant) (time : Rational) :
    Primitive.value (Radial.chord index time) (Point.Vector.displacement
      (Quadrant.axis index) (Quadrant.axis (Quadrant.next index))) = 1 / (1 - time + time * time) := by
  rewrite [Primitive.Homotopy.value_transgression, Primitive.Homotopy.increment, denominator_eval]
  change (2 / (1 + (Radial.chord index time).x * (Radial.chord index time).x +
      (Radial.chord index time).y * (Radial.chord index time).y)) * _ = _
  rewrite [chord_denominator, chord_determinant, Fraction.Field.mul_one_direct]
  have nonzero := (denominator_positive time).ne'
  have doubled := Fraction.Field.mul_ne_zero_direct (by decide : (2 : Rational) ≠ 0) nonzero
  apply Fraction.Field.mul_right_cancel_of_ne doubled
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ doubled]
  calc
    (2 : Rational) = 2 * ((1 / (1 - time + time * time)) * (1 - time + time * time)) := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
      ring1
    _ = _ := by ring1

/-- The same single chord programme admits every original quadrant's actual primitive contraction. -/
theorem primitive_admitted (index : Quadrant) : program.Admits (fun time =>
    (⟨Primitive.value (Radial.chord index time) (Point.Vector.displacement
      (Quadrant.axis index) (Quadrant.axis (Quadrant.next index))), 0⟩ : Canonical)) := by
  apply admitted.congr
  intro time _ _
  rewrite [primitive_value]
  rfl

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Boundary.Source
