module

public import Purelib.Geometry.Rational.Box.Polynomial.Rational
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Integration.CertifiedProgram.Comparison
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Integration.Polynomial.Gaussian.Segment.Basic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Tactic.Ring

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Data.Rat.Fraction.Order.Field

open Purelib.Data.Rat.Geometric.QuarterRadius

/-!
# Rational Green boundaries from actual finite source admissions

Finite polynomial FTC compares each original oriented boundary cell with
its independent rational source program. The actual coefficient residuals
pay their ordered sum, deriving operational Stokes for the same retained
Green family and original integration program.
-/

public section

namespace Purelib.Geometry.Rational.Box

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.Data renaming Vector → VectorData
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Segment.Basic (PolynomialSegment)
open Purelib.Integration.Program
open Purelib.Integration
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Riemann.Periods

/-- Read the same original horizontal coefficient along the increasing bottom side, with its true displacement. -/
@[expose] def bottomCoefficient (box : Box) (horizontal : RationalFunction 2) (time : Rational) : Canonical :=
  ⟨(box.xUpper - box.xLower) * horizontal.eval (fun component =>
    if component.val = 0 then box.xLower + time * (box.xUpper - box.xLower) else box.yLower), 0⟩

/-- Read the same original vertical coefficient along the increasing right side, with its true displacement. -/
@[expose] def rightCoefficient (box : Box) (vertical : RationalFunction 2) (time : Rational) : Canonical :=
  ⟨(box.yUpper - box.yLower) * vertical.eval (fun component =>
    if component.val = 0 then box.xUpper else box.yLower + time * (box.yUpper - box.yLower)), 0⟩

/-- Read the original horizontal coefficient along the descending top side, retaining its negative displacement. -/
@[expose] def topCoefficient (box : Box) (horizontal : RationalFunction 2) (time : Rational) : Canonical :=
  ⟨(box.xLower - box.xUpper) * horizontal.eval (fun component =>
    if component.val = 0 then box.xUpper + time * (box.xLower - box.xUpper) else box.yUpper), 0⟩

/-- Read the original vertical coefficient along the descending left side, retaining its negative displacement. -/
@[expose] def leftCoefficient (box : Box) (vertical : RationalFunction 2) (time : Rational) : Canonical :=
  ⟨(box.yLower - box.yUpper) * vertical.eval (fun component =>
    if component.val = 0 then box.xLower else box.yUpper + time * (box.yLower - box.yUpper)), 0⟩

namespace PolynomialBoundary.Family

variable {box : Box} {horizontal vertical : Nat → Sparse Rational 2}

/-- Retain the four actual independent source occurrences in the positive original boundary order. -/
@[expose] def sidePrograms (programs : VectorData RefinementProgram 4) : List RefinementProgram :=
  [programs.get 0, programs.get 1, programs.get 2, programs.get 3]

/-- Read the finite sample-comparison payment from the true side lengths and original program allowances. -/
@[expose] def sideComparisonScale (box : Box) (horizontalScale verticalScale : Rational)
    (programs : VectorData RefinementProgram 4) : Rational :=
  16 * (2 * ((box.xUpper - box.xLower) ^ 2 * horizontalScale +
      (box.yUpper - box.yLower) ^ 2 * verticalScale) +
    (programs.get 0).errorScale + (programs.get 1).errorScale +
      (programs.get 2).errorScale + (programs.get 3).errorScale)

/-- Nonnegative coefficient payments and the actual retained program scales make their side payment nonnegative. -/
theorem sideComparisonScale_nonnegative (box : Box) {horizontalScale verticalScale : Rational}
    (horizontalNonnegative : 0 ≤ horizontalScale) (verticalNonnegative : 0 ≤ verticalScale)
    (programs : VectorData RefinementProgram 4) :
    0 ≤ sideComparisonScale box horizontalScale verticalScale programs := by
  have zeroSum : (0 : Rational) ≤ 0 + 0 := by decide
  have addNonnegative {left right : Rational} (leftNonnegative : 0 ≤ left)
      (rightNonnegative : 0 ≤ right) : 0 ≤ left + right :=
    zeroSum.trans (Arithmetic.add_le_add_direct (first := 0) (second := left)
      (third := 0) (fourth := right) leftNonnegative rightNonnegative)
  have coefficientsNonnegative :
      0 ≤ 2 * ((box.xUpper - box.xLower) ^ 2 * horizontalScale +
        (box.yUpper - box.yLower) ^ 2 * verticalScale) :=
    Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
      (addNonnegative
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct (box.xUpper - box.xLower)) horizontalNonnegative)
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct (box.yUpper - box.yLower)) verticalNonnegative))
  change 0 ≤ (16 : Rational) * (2 * ((box.xUpper - box.xLower) ^ 2 * horizontalScale +
    (box.yUpper - box.yLower) ^ 2 * verticalScale) +
    (programs.get 0).errorScale + (programs.get 1).errorScale +
    (programs.get 2).errorScale + (programs.get 3).errorScale)
  exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 16)
    (addNonnegative
      (addNonnegative
        (addNonnegative
          (addNonnegative coefficientsNonnegative (programs.get 0).errorScale_nonneg)
          (programs.get 1).errorScale_nonneg)
        (programs.get 2).errorScale_nonneg)
      (programs.get 3).errorScale_nonneg)

/-- The true scalar displacement multiplies the same genuine squared coefficient residual exactly once. -/
private theorem displaced_residual_le (displacement polynomial value scale : Rational) (stage : Nat)
    (residual : (value - polynomial) ^ 2 ≤ quarterRadius scale stage) :
    Norm.Basic.normSq ((⟨displacement, 0⟩ : Canonical) * ⟨polynomial, 0⟩ -
      ⟨displacement * value, 0⟩) ≤ quarterRadius (displacement ^ 2 * scale) stage := by
  change ((displacement * polynomial - 0 * 0) - displacement * value) ^ 2 +
    (displacement * 0 + 0 * polynomial - 0) ^ 2 ≤ _
  calc
    _ = displacement ^ 2 * (value - polynomial) ^ 2 := by ring1
    _ ≤ displacement ^ 2 * quarterRadius scale stage :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct residual (Arithmetic.sq_nonneg_direct displacement)
    _ = _ := by rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; ring1

/-- Finite FTC compares one original side cell with its admitted source using actual coefficient readbacks. -/
private theorem side_sample_le (program : RefinementProgram) (coefficient : Rational → Canonical)
    (admitted : program.Admits coefficient) (side : PolynomialSegment) (displacement scale : Rational)
    (stage : Nat) (polynomial value : Rational → Rational)
    (direction : side.model.displacement = ⟨displacement, 0⟩)
    (reading : ∀ time, Evaluation.eval side.polynomial ⟨time, 0⟩ = ⟨polynomial time, 0⟩)
    (physical : ∀ time, coefficient time = ⟨displacement * value time, 0⟩)
    (residual : ∀ time, 0 ≤ time → time ≤ 1 → (value time - polynomial time) ^ 2 ≤ quarterRadius scale stage) :
    Norm.Basic.normSq (side.integralSample - (program.model stage).integralSample) ≤
      quarterRadius (4 * (displacement ^ 2 * scale + program.errorScale)) stage := by
  have paid := admitted.polynomial_sample_le side.model (displacement ^ 2 * scale) stage (by
    intro time lower upper
    change Norm.Basic.normSq (side.model.displacement * Evaluation.eval side.polynomial ⟨time, 0⟩ -
      coefficient time) ≤ _
    rewrite [direction, reading time, physical time]
    exact displaced_residual_le displacement (polynomial time) (value time) scale stage (residual time lower upper))
  rewrite [PolynomialSegment.model_integralSample] at paid
  exact paid

/-- The original real endpoints have the same actual real displacement and zero imaginary displacement. -/
private theorem real_displacement (first last : Rational) :
    ((⟨last, 0⟩ : Canonical) - ⟨first, 0⟩) = ⟨last - first, 0⟩ := by
  apply Data.Gaussian.Basic.ext
  · rfl
  · change (0 : Rational) - 0 = 0
    ring1

/-- The actual four original side-cell samples give the same retained boundary integral. -/
private theorem integral_sources {first second : Sparse Rational 2} (boundary : PolynomialBoundary box first second) :
    boundary.integral = boundary.bottomSource.integralSample + boundary.rightSource.integralSample +
      boundary.topSource.integralSample + boundary.leftSource.integralSample := by
  rewrite [← boundary.source_sample]
  dsimp only [PolynomialBoundary.source, Partition.Source.sourceSample]
  ring1

/-- The actual bottom side keeps its original direction in the independent finite source comparison. -/
private theorem bottom_sample_le {first second : Sparse Rational 2}
    (boundary : PolynomialBoundary box first second) (form : RationalFunction 2) (scale : Rational)
    (program : RefinementProgram) (bottom : program.Admits (bottomCoefficient box form)) (stage : Nat)
    (uniform : ∀ point : Canonical, box.Contains point →
      (form.eval (fun component => if component.val = 0 then point.re else point.im) -
        first.eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius scale stage) :
    Norm.Basic.normSq (boundary.bottomSource.integralSample - (program.model stage).integralSample) ≤
      quarterRadius (4 * ((box.xUpper - box.xLower) ^ 2 * scale + program.errorScale)) stage := by
  exact side_sample_le program (bottomCoefficient box form) bottom boundary.bottomSource
    (box.xUpper - box.xLower) scale stage
    (fun time => first.eval (fun component =>
      if component.val = 0 then box.xLower + time * (box.xUpper - box.xLower) else box.yLower))
    (fun time => form.eval (fun component =>
      if component.val = 0 then box.xLower + time * (box.xUpper - box.xLower) else box.yLower))
    (real_displacement box.xLower box.xUpper)
    (fun time => boundary.bottomSource_eval time) (fun _ => rfl) (by
      intro time lower upper
      have position := coordinate_between ⟨Basic.le_refl box.xLower, box.x_valid⟩
        ⟨box.x_valid, Basic.le_refl box.xUpper⟩ ⟨lower, upper⟩
      exact uniform ⟨box.xLower + time * (box.xUpper - box.xLower), box.yLower⟩
        ⟨position.1, position.2, Basic.le_refl _, box.y_valid⟩)

/-- The actual right side keeps its original direction in the independent finite source comparison. -/
private theorem right_sample_le {first second : Sparse Rational 2}
    (boundary : PolynomialBoundary box first second) (form : RationalFunction 2) (scale : Rational)
    (program : RefinementProgram) (right : program.Admits (rightCoefficient box form)) (stage : Nat)
    (uniform : ∀ point : Canonical, box.Contains point →
      (form.eval (fun component => if component.val = 0 then point.re else point.im) -
        second.eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius scale stage) :
    Norm.Basic.normSq (boundary.rightSource.integralSample - (program.model stage).integralSample) ≤
      quarterRadius (4 * ((box.yUpper - box.yLower) ^ 2 * scale + program.errorScale)) stage := by
  exact side_sample_le program (rightCoefficient box form) right boundary.rightSource
    (box.yUpper - box.yLower) scale stage
    (fun time => second.eval (fun component =>
      if component.val = 0 then box.xUpper else box.yLower + time * (box.yUpper - box.yLower)))
    (fun time => form.eval (fun component =>
      if component.val = 0 then box.xUpper else box.yLower + time * (box.yUpper - box.yLower)))
    (real_displacement box.yLower box.yUpper)
    (fun time => boundary.rightSource_eval time) (fun _ => rfl) (by
      intro time lower upper
      have position := coordinate_between ⟨Basic.le_refl box.yLower, box.y_valid⟩
        ⟨box.y_valid, Basic.le_refl box.yUpper⟩ ⟨lower, upper⟩
      exact uniform ⟨box.xUpper, box.yLower + time * (box.yUpper - box.yLower)⟩
        ⟨box.x_valid, Basic.le_refl _, position.1, position.2⟩)

/-- The actual top side keeps its original direction in the independent finite source comparison. -/
private theorem top_sample_le {first second : Sparse Rational 2}
    (boundary : PolynomialBoundary box first second) (form : RationalFunction 2) (scale : Rational)
    (program : RefinementProgram) (top : program.Admits (topCoefficient box form)) (stage : Nat)
    (uniform : ∀ point : Canonical, box.Contains point →
      (form.eval (fun component => if component.val = 0 then point.re else point.im) -
        first.eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius scale stage) :
    Norm.Basic.normSq (boundary.topSource.integralSample - (program.model stage).integralSample) ≤
      quarterRadius (4 * ((box.xLower - box.xUpper) ^ 2 * scale + program.errorScale)) stage := by
  exact side_sample_le program (topCoefficient box form) top boundary.topSource
    (box.xLower - box.xUpper) scale stage
    (fun time => first.eval (fun component =>
      if component.val = 0 then box.xUpper + time * (box.xLower - box.xUpper) else box.yUpper))
    (fun time => form.eval (fun component =>
      if component.val = 0 then box.xUpper + time * (box.xLower - box.xUpper) else box.yUpper))
    (real_displacement box.xUpper box.xLower)
    (fun time => boundary.topSource_eval time) (fun _ => rfl) (by
      intro time lower upper
      have position := coordinate_between ⟨box.x_valid, Basic.le_refl box.xUpper⟩
        ⟨Basic.le_refl box.xLower, box.x_valid⟩ ⟨lower, upper⟩
      exact uniform ⟨box.xUpper + time * (box.xLower - box.xUpper), box.yUpper⟩
        ⟨position.1, position.2, box.y_valid, Basic.le_refl _⟩)

/-- The actual left side keeps its original direction in the independent finite source comparison. -/
private theorem left_sample_le {first second : Sparse Rational 2}
    (boundary : PolynomialBoundary box first second) (form : RationalFunction 2) (scale : Rational)
    (program : RefinementProgram) (left : program.Admits (leftCoefficient box form)) (stage : Nat)
    (uniform : ∀ point : Canonical, box.Contains point →
      (form.eval (fun component => if component.val = 0 then point.re else point.im) -
        second.eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius scale stage) :
    Norm.Basic.normSq (boundary.leftSource.integralSample - (program.model stage).integralSample) ≤
      quarterRadius (4 * ((box.yLower - box.yUpper) ^ 2 * scale + program.errorScale)) stage := by
  exact side_sample_le program (leftCoefficient box form) left boundary.leftSource
    (box.yLower - box.yUpper) scale stage
    (fun time => second.eval (fun component =>
      if component.val = 0 then box.xLower else box.yUpper + time * (box.yLower - box.yUpper)))
    (fun time => form.eval (fun component =>
      if component.val = 0 then box.xLower else box.yUpper + time * (box.yLower - box.yUpper)))
    (real_displacement box.yUpper box.yLower)
    (fun time => boundary.leftSource_eval time) (fun _ => rfl) (by
      intro time lower upper
      have position := coordinate_between ⟨box.y_valid, Basic.le_refl box.yUpper⟩
        ⟨Basic.le_refl box.yLower, box.y_valid⟩ ⟨lower, upper⟩
      exact uniform ⟨box.xLower, box.yUpper + time * (box.yLower - box.yUpper)⟩
        ⟨Basic.le_refl _, box.x_valid, position.1, position.2⟩)

/-- Genuine whole-box coefficient residuals pay the four independently retained rational source samples.

The actual original polynomial side cells use their own cached restrictions.
Their increasing bottom/right and descending top/left displacements are
retained. Both model error and each source's genuine allowance contribute
to the final ordered sample bound, independently of any density assignment.
-/
theorem side_sample_error_le (family : Family (box := box) horizontal vertical)
    (forms : VectorData (RationalFunction 2) 2) (horizontalScale verticalScale : Rational)
    (horizontalError : ∀ stage (point : Canonical), box.Contains point →
      ((forms.get 0).eval (fun component => if component.val = 0 then point.re else point.im) -
        (horizontal stage).eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius horizontalScale stage)
    (verticalError : ∀ stage (point : Canonical), box.Contains point →
      ((forms.get 1).eval (fun component => if component.val = 0 then point.re else point.im) -
        (vertical stage).eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius verticalScale stage)
    (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (bottomCoefficient box (forms.get 0)))
    (right : (programs.get 1).Admits (rightCoefficient box (forms.get 1)))
    (top : (programs.get 2).Admits (topCoefficient box (forms.get 0)))
    (left : (programs.get 3).Admits (leftCoefficient box (forms.get 1))) (stage : Nat) :
    Norm.Basic.normSq ((family stage).integral -
      (RefinementProgram.geometricSum (sidePrograms programs)).sample stage) ≤
        quarterRadius (sideComparisonScale box horizontalScale verticalScale programs) stage := by
  let boundary := family stage
  have bottomPaid := bottom_sample_le boundary (forms.get 0) horizontalScale (programs.get 0) bottom stage
    (horizontalError stage)
  have rightPaid := right_sample_le boundary (forms.get 1) verticalScale (programs.get 1) right stage
    (verticalError stage)
  have topPaid := top_sample_le boundary (forms.get 0) horizontalScale (programs.get 2) top stage
    (horizontalError stage)
  have leftPaid := left_sample_le boundary (forms.get 1) verticalScale (programs.get 3) left stage
    (verticalError stage)
  rewrite [show (box.xLower - box.xUpper) ^ 2 = (box.xUpper - box.xLower) ^ 2 by ring1] at topPaid
  rewrite [show (box.yLower - box.yUpper) ^ 2 = (box.yUpper - box.yLower) ^ 2 by ring1] at leftPaid
  let first := boundary.bottomSource.integralSample - ((programs.get 0).model stage).integralSample
  let second := boundary.rightSource.integralSample - ((programs.get 1).model stage).integralSample
  let third := boundary.topSource.integralSample - ((programs.get 2).model stage).integralSample
  let fourth := boundary.leftSource.integralSample - ((programs.get 3).model stage).integralSample
  have firstPair := (Norm.Bounds.normSq_add_le_two first second).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct bottomPaid rightPaid) (by decide))
  have secondPair := (Norm.Bounds.normSq_add_le_two third fourth).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct topPaid leftPaid) (by decide))
  rewrite [RefinementProgram.geometricSum_sample]
  change Norm.Basic.normSq (boundary.integral -
    (((programs.get 0).model stage).integralSample + (((programs.get 1).model stage).integralSample +
      (((programs.get 2).model stage).integralSample + (((programs.get 3).model stage).integralSample + 0))))) ≤ _
  rewrite [integral_sources]
  calc
    _ = Norm.Basic.normSq ((first + second) + (third + fourth)) := by
      apply congrArg Norm.Basic.normSq
      dsimp only [first, second, third, fourth]
      ring1
    _ ≤ 2 * (Norm.Basic.normSq (first + second) + Norm.Basic.normSq (third + fourth)) :=
      Norm.Bounds.normSq_add_le_two _ _
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct firstPair secondPair) (by decide)
    _ = _ := by
      rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
        quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      dsimp only [sideComparisonScale]
      ring1

variable {forms : VectorData (RationalFunction 2) 2} {data : VectorData (VectorData Rational 5) 2}
variable {parameters numerators : VectorData (Sparse Rational 2) 2}
variable {parameter_eq : ∀ direction, parameters.get direction =
  Reciprocal.parameter (forms.get direction) ((data.get direction).get 1)}
variable {numerator_eq : ∀ direction, numerators.get direction =
  Reciprocal.scaledNumerator (forms.get direction) ((data.get direction).get 1)}

/-- Genuine raw coefficient bounds derive the boundary source payment for the same original reciprocal models. -/
theorem reciprocal_side_sample_error_le (family : Family (box := box) horizontal vertical)
    (bounds : ReciprocalBounds box forms data)
    (models : ReciprocalModels forms data parameters numerators parameter_eq numerator_eq horizontal vertical)
    (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (bottomCoefficient box (forms.get 0)))
    (right : (programs.get 1).Admits (rightCoefficient box (forms.get 1)))
    (top : (programs.get 2).Admits (topCoefficient box (forms.get 0)))
    (left : (programs.get 3).Admits (leftCoefficient box (forms.get 1))) (stage : Nat) :
    Norm.Basic.normSq ((family stage).integral -
      (RefinementProgram.geometricSum (sidePrograms programs)).sample stage) ≤
        quarterRadius (sideComparisonScale box (Reciprocal.valueScale (data.get 0))
          (Reciprocal.valueScale (data.get 1)) programs) stage :=
  side_sample_error_le family forms _ _ (Reciprocal.box_value_error_le bounds.1 models.1)
    (Reciprocal.box_value_error_le bounds.2 models.2) programs bottom right top left stage

set_option genInjectivity false in
/-- Retain the actual area output, ordered side output and their derived operational comparison.

Both cache equations refer to the original integration program and original
four-side program bank. The structure introduces no additional integration meaning.
-/
structure SourceComparison (program : CachedProgram) (programs : VectorData RefinementProgram 4) where
  /-- The retained area program output observation. -/
  area : CoherentNamed
  /-- The retained ordered four-side boundary output observation. -/
  sides : CoherentNamed
  /-- Read the operational comparison at the two supplied output caches. -/
  comparison : Equivalence.NamedEquivalent area.name sides.name
  /-- The supplied area cache belongs to the same original integration program. -/
  area_eq : area = program.output
  /-- The supplied boundary cache folds the same original four program occurrences in their original order. -/
  sides_eq : sides = RefinementProgram.outputSum (sidePrograms programs)

namespace SourceComparison

/-- Adopt the supplied actual area and boundary outputs without folding either source again. -/
@[expose] def ofOutputs {program : CachedProgram} {programs : VectorData RefinementProgram 4}
    (area sides : CoherentNamed) (area_eq : area = program.output)
    (sides_eq : sides = RefinementProgram.outputSum (sidePrograms programs))
    (comparison : Equivalence.NamedEquivalent area.name sides.name) : SourceComparison program programs :=
  ⟨area, sides, comparison, area_eq, sides_eq⟩

/-- The original output adopter returns both supplied actual observations unchanged. -/
theorem ofOutputs_outputs {program : CachedProgram} {programs : VectorData RefinementProgram 4}
    (area sides : CoherentNamed) (area_eq : area = program.output)
    (sides_eq : sides = RefinementProgram.outputSum (sidePrograms programs))
    (comparison : Equivalence.NamedEquivalent area.name sides.name) :
    (ofOutputs area sides area_eq sides_eq comparison).area = area ∧
      (ofOutputs area sides area_eq sides_eq comparison).sides = sides := ⟨rfl, rfl⟩

end SourceComparison

/-- Derive operational Stokes while retaining both supplied original output caches.

The actual integration meaning, raw coefficient bounds, model-cache equations
and whole-cell source admissions pay the finite comparison. No boundary balance,
period, winding or desired output equality is supplied. Derived geometric
observations may be formed; the actual area and whole boundary outputs are adopted.
-/
def reciprocal_source_comparison (family : Family (box := box) horizontal vertical)
    (bounds : ReciprocalBounds box forms data)
    (models : ReciprocalModels forms data parameters numerators parameter_eq numerator_eq horizontal vertical)
    {integrand : Canonical → Rational} {scale : Rational} {program : CachedProgram}
    (integrates : Integrates family integrand scale program) (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (bottomCoefficient box (forms.get 0)))
    (right : (programs.get 1).Admits (rightCoefficient box (forms.get 1)))
    (top : (programs.get 2).Admits (topCoefficient box (forms.get 0)))
    (left : (programs.get 3).Admits (leftCoefficient box (forms.get 1)))
    (area sides : CoherentNamed) (area_eq : area = program.output)
    (sides_eq : sides = RefinementProgram.outputSum (sidePrograms programs)) : SourceComparison program programs := by
  let geometric := RefinementProgram.geometricSum (sidePrograms programs)
  have comparison := Comparison.geometricNamed_equivalent_of_samples_close program.geometric geometric
    (sideComparisonScale box (Reciprocal.valueScale (data.get 0)) (Reciprocal.valueScale (data.get 1)) programs)
    (sideComparisonScale_nonnegative box (Reciprocal.valueScale_nonnegative bounds.1)
      (Reciprocal.valueScale_nonnegative bounds.2) programs) (by
        intro stage
        change Norm.Basic.normSq (program.approximation.sample stage - _) ≤ _
        rewrite [integrates.sample stage]
        exact reciprocal_side_sample_error_le family bounds models programs bottom right top left stage)
  have area_name : area.name = (PeriodMatrix.geometricNamed program.geometric).name :=
    congrArg (fun output : CoherentNamed => output.name) area_eq
  let area_link : Equivalence.NamedEquivalent area.name (PeriodMatrix.geometricNamed program.geometric).name :=
    Eq.ndrec (motive := fun endpoint => Equivalence.NamedEquivalent area.name endpoint)
      (Equivalence.NamedEquivalent.refl area.name) area_name
  let side_link := RefinementProgram.outputSum_equivalent_geometricSum_ofOutputs
    (sidePrograms programs) sides geometric sides_eq rfl
  exact SourceComparison.ofOutputs area sides area_eq sides_eq (area_link.trans (comparison.trans side_link.symm))

/-- Derive local Stokes while adopting actual head observations and both whole output and geometric folds.

The same original reciprocal models and independent whole-side admissions
supply the finite sample estimate. The supplied area and boundary geometric
views remain actual observations. Only unavailable proper tails are formed
by the original head-cache adopter; no program output or full fold is
reconstructed. The original source-comparison constructor remains unchanged.
-/
def reciprocal_source_comparison_ofObservations (family : Family (box := box) horizontal vertical)
    (bounds : ReciprocalBounds box forms data)
    (models : ReciprocalModels forms data parameters numerators parameter_eq numerator_eq horizontal vertical)
    {integrand : Canonical → Rational} {scale : Rational} {program : CachedProgram}
    (integrates : Integrates family integrand scale program) (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (bottomCoefficient box (forms.get 0)))
    (right : (programs.get 1).Admits (rightCoefficient box (forms.get 1)))
    (top : (programs.get 2).Admits (topCoefficient box (forms.get 0)))
    (left : (programs.get 3).Admits (leftCoefficient box (forms.get 1)))
    (heads : VectorData CoherentNamed 4) (head_original : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_eq : area = program.output)
    (sides_eq : sides = RefinementProgram.outputSum (sidePrograms programs))
    (areaGeometric sideGeometric : Geometric.GeometricApproximation)
    (areaGeometric_eq : areaGeometric = program.geometric)
    (sideGeometric_eq : sideGeometric = RefinementProgram.geometricSum (sidePrograms programs)) :
    SourceComparison program programs := by
  let comparison := Comparison.geometricNamed_equivalent_of_samples_close areaGeometric sideGeometric
    (sideComparisonScale box (Reciprocal.valueScale (data.get 0)) (Reciprocal.valueScale (data.get 1)) programs)
    (sideComparisonScale_nonnegative box (Reciprocal.valueScale_nonnegative bounds.1)
      (Reciprocal.valueScale_nonnegative bounds.2) programs) (by
        intro stage
        rewrite [areaGeometric_eq, sideGeometric_eq]
        change Norm.Basic.normSq (program.approximation.sample stage - _) ≤ _
        rewrite [integrates.sample stage]
        exact reciprocal_side_sample_error_le family bounds models programs bottom right top left stage)
  have area_name : area.name = (PeriodMatrix.geometricNamed areaGeometric).name := by
    rewrite [area_eq, areaGeometric_eq]
    rfl
  let area_link : Equivalence.NamedEquivalent area.name (PeriodMatrix.geometricNamed areaGeometric).name :=
    Eq.ndrec (motive := fun endpoint => Equivalence.NamedEquivalent area.name endpoint)
      (Equivalence.NamedEquivalent.refl area.name) area_name
  let side_link := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations programs.get heads.get
    head_original [0, 1, 2, 3] sides sideGeometric sides_eq sideGeometric_eq
  exact SourceComparison.ofOutputs area sides area_eq sides_eq (area_link.trans (comparison.trans side_link.symm))

/-- The observed reciprocal source adopter retains both supplied whole outputs literally. -/
theorem reciprocal_source_comparison_ofObservations_outputs (family : Family (box := box) horizontal vertical)
    (bounds : ReciprocalBounds box forms data)
    (models : ReciprocalModels forms data parameters numerators parameter_eq numerator_eq horizontal vertical)
    {integrand : Canonical → Rational} {scale : Rational} {program : CachedProgram}
    (integrates : Integrates family integrand scale program) (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (bottomCoefficient box (forms.get 0)))
    (right : (programs.get 1).Admits (rightCoefficient box (forms.get 1)))
    (top : (programs.get 2).Admits (topCoefficient box (forms.get 0)))
    (left : (programs.get 3).Admits (leftCoefficient box (forms.get 1)))
    (heads : VectorData CoherentNamed 4) (head_original : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_eq : area = program.output)
    (sides_eq : sides = RefinementProgram.outputSum (sidePrograms programs))
    (areaGeometric sideGeometric : Geometric.GeometricApproximation)
    (areaGeometric_eq : areaGeometric = program.geometric)
    (sideGeometric_eq : sideGeometric = RefinementProgram.geometricSum (sidePrograms programs)) :
    (reciprocal_source_comparison_ofObservations family bounds models integrates programs bottom right top left
      heads head_original area sides area_eq sides_eq
      areaGeometric sideGeometric areaGeometric_eq sideGeometric_eq).area = area ∧
    (reciprocal_source_comparison_ofObservations family bounds models integrates programs bottom right top left
      heads head_original area sides area_eq sides_eq
      areaGeometric sideGeometric areaGeometric_eq sideGeometric_eq).sides = sides := by
  exact ⟨Eq.trans rfl rfl, Eq.trans rfl rfl⟩

/-- Changing only the proved integrand reading retains the exact original source-comparison cache.

Both interpretations concern the same original polynomial family and actual
program. The numerical comparison uses its original samples and coefficient
allowances; the integrand and residual scale occur only in correctness
proofs. Neither original form, output, stage or program is rebuilt.
-/
theorem reciprocal_source_comparison_eq (family : Family (box := box) horizontal vertical)
    (bounds : ReciprocalBounds box forms data)
    (models : ReciprocalModels forms data parameters numerators parameter_eq numerator_eq horizontal vertical)
    {first last : Canonical → Rational} {firstScale lastScale : Rational} {program : CachedProgram}
    (firstMeaning : Integrates family first firstScale program) (lastMeaning : Integrates family last lastScale program)
    (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (bottomCoefficient box (forms.get 0)))
    (right : (programs.get 1).Admits (rightCoefficient box (forms.get 1)))
    (top : (programs.get 2).Admits (topCoefficient box (forms.get 0)))
    (left : (programs.get 3).Admits (leftCoefficient box (forms.get 1)))
    (area sides : CoherentNamed) (area_eq : area = program.output)
    (sides_eq : sides = RefinementProgram.outputSum (sidePrograms programs)) :
    reciprocal_source_comparison family bounds models firstMeaning programs bottom right top left
      area sides area_eq sides_eq =
    reciprocal_source_comparison family bounds models lastMeaning programs bottom right top left
      area sides area_eq sides_eq := by
  exact Eq.trans (Eq.refl _) (Eq.refl _)

/-- Changing only the proved integrand meaning preserves the entire observed source-comparison value.

Both genuine readings concern the same original polynomial family and
cached programme. Every side admission, saved head, whole output and
geometric fold stays identical. The finite comparison uses the original
samples and allowances; the integrand and its residual scale occur only
in correctness proofs, with no replay of any observation or controller.
-/
theorem reciprocal_source_comparison_ofObservations_eq (family : Family (box := box) horizontal vertical)
    (bounds : ReciprocalBounds box forms data)
    (models : ReciprocalModels forms data parameters numerators parameter_eq numerator_eq horizontal vertical)
    {first last : Canonical → Rational} {firstScale lastScale : Rational} {program : CachedProgram}
    (firstMeaning : Integrates family first firstScale program) (lastMeaning : Integrates family last lastScale program)
    (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (bottomCoefficient box (forms.get 0)))
    (right : (programs.get 1).Admits (rightCoefficient box (forms.get 1)))
    (top : (programs.get 2).Admits (topCoefficient box (forms.get 0)))
    (left : (programs.get 3).Admits (leftCoefficient box (forms.get 1)))
    (heads : VectorData CoherentNamed 4) (headOriginal : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_eq : area = program.output)
    (sides_eq : sides = RefinementProgram.outputSum (sidePrograms programs))
    (areaGeometric sideGeometric : Geometric.GeometricApproximation)
    (areaGeometricOriginal : areaGeometric = program.geometric)
    (sideGeometricOriginal : sideGeometric = RefinementProgram.geometricSum (sidePrograms programs)) :
    reciprocal_source_comparison_ofObservations family bounds models firstMeaning programs bottom right top left
      heads headOriginal area sides area_eq sides_eq
      areaGeometric sideGeometric areaGeometricOriginal sideGeometricOriginal =
    reciprocal_source_comparison_ofObservations family bounds models lastMeaning programs bottom right top left
      heads headOriginal area sides area_eq sides_eq
      areaGeometric sideGeometric areaGeometricOriginal sideGeometricOriginal := by
  rfl

end PolynomialBoundary.Family

end Purelib.Geometry.Rational.Box

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.SourceComparison

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data renaming Vector → VectorData
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive

/-- Pay a requested comparison with four independently supplied target sources on the same retained filling.

Every local comparison is paid at the true ordered occurrence budget.
The original Green source certificate retains the actual area and boundary
outputs; both canonical sampling-view folds and all target caches are
supplied. Finite Cauchy and original Stokes derive the whole requested bound
without identifying independent local stages or assuming a global balance.
-/
def compare_targets_ofObservations {program : CachedProgram} {programs : VectorData RefinementProgram 4}
    (retained : SourceComparison program programs)
    (area sides : CoherentNamed) (areaOriginal : retained.area = area) (sidesOriginal : retained.sides = sides)
    (heads targets : Fin 4 → CoherentNamed)
    (headsOriginal : ∀ side, heads side = (programs.get side).output)
    (views targetViews : Fin 4 → GeometricApproximation)
    (viewsOriginal : ∀ side, views side = GeometricApproximation.ofNamed (heads side).name)
    (targetViewsOriginal : ∀ side, targetViews side = GeometricApproximation.ofNamed (targets side).name)
    (word : List (Fin 4)) (inventory : word = [0, 1, 2, 3])
    (target : CoherentNamed) (geometric targetGeometric : GeometricApproximation)
    (geometricOriginal : geometric = Sum.geometricList (word.map views))
    (targetGeometricOriginal : targetGeometric = Sum.geometricList (word.map targetViews))
    (targetOriginal : target = Sum.sumList (word.map targets))
    (epsilon : Rational) (positive : 0 < epsilon)
    (comparisons : ∀ side, Equivalence.Comparison (Name.Sampling.approximation (heads side).name)
      (Name.Sampling.approximation (targets side).name) 0 0 (Sum.occurrenceTarget (epsilon / 4) word))
    (leftStart rightStart : Nat) :
    Equivalence.Comparison (Name.Sampling.approximation sides.name)
      (Name.Sampling.approximation target.name) 0 rightStart (epsilon / 4) ×
    Equivalence.Comparison (Name.Sampling.approximation area.name)
      (Name.Sampling.approximation target.name) leftStart rightStart epsilon := by
  have original : sides = Sum.sumList (word.map heads) := by
    apply (sidesOriginal.symm.trans retained.sides_eq).trans
    rewrite [RefinementProgram.outputSum_eq_sumList]
    apply congrArg Sum.sumList
    cases inventory
    change [(programs.get 0).output, (programs.get 1).output,
      (programs.get 2).output, (programs.get 3).output] = [heads 0, heads 1, heads 2, heads 3]
    rewrite [headsOriginal 0, headsOriginal 1, headsOriginal 2, headsOriginal 3]
    rfl
  have portionPositive : 0 < epsilon / 4 := Fraction.Order.Field.div_pos_direct positive (by decide)
  let compared := Sum.comparison_geometric_ofObservations heads targets views targetViews
    viewsOriginal targetViewsOriginal word sides target geometric targetGeometric
    original geometricOriginal targetGeometricOriginal targetOriginal
    (epsilon / 4) portionPositive comparisons 0 rightStart
  let stokes := Eq.ndrec (motive := fun actualArea =>
    Equivalence.NamedEquivalent actualArea.name sides.name)
    (Eq.ndrec (motive := fun actualSides =>
      Equivalence.NamedEquivalent retained.area.name actualSides.name)
      retained.comparison sidesOriginal) areaOriginal
  let before := stokes.compare leftStart compared.leftIndex (epsilon / 4) portionPositive
  have budget : 2 * (epsilon / 4 + epsilon / 4) = epsilon := by
    calc
      _ = (epsilon / 4) * 4 := by ring1
      _ = epsilon := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  let complete := Eq.ndrec (motive := fun bound =>
    Equivalence.Comparison (Name.Sampling.approximation area.name)
      (Name.Sampling.approximation target.name) leftStart rightStart bound)
    (before.trans compared) budget
  exact ⟨compared, complete⟩

/-- The requested filling constructor preserves the entire original two-comparison branch. -/
theorem compare_targets_ofObservations_original {program : CachedProgram} {programs : VectorData RefinementProgram 4}
    (retained : SourceComparison program programs)
    (area sides : CoherentNamed) (areaOriginal : retained.area = area) (sidesOriginal : retained.sides = sides)
    (heads targets : Fin 4 → CoherentNamed)
    (headsOriginal : ∀ side, heads side = (programs.get side).output)
    (views targetViews : Fin 4 → GeometricApproximation)
    (viewsOriginal : ∀ side, views side = GeometricApproximation.ofNamed (heads side).name)
    (targetViewsOriginal : ∀ side, targetViews side = GeometricApproximation.ofNamed (targets side).name)
    (word : List (Fin 4)) (inventory : word = [0, 1, 2, 3])
    (target : CoherentNamed) (geometric targetGeometric : GeometricApproximation)
    (geometricOriginal : geometric = Sum.geometricList (word.map views))
    (targetGeometricOriginal : targetGeometric = Sum.geometricList (word.map targetViews))
    (targetOriginal : target = Sum.sumList (word.map targets))
    (epsilon : Rational) (positive : 0 < epsilon)
    (comparisons : ∀ side, Equivalence.Comparison (Name.Sampling.approximation (heads side).name)
      (Name.Sampling.approximation (targets side).name) 0 0 (Sum.occurrenceTarget (epsilon / 4) word))
    (leftStart rightStart : Nat) :
    compare_targets_ofObservations
      retained area sides areaOriginal sidesOriginal
      heads targets headsOriginal views targetViews
      viewsOriginal targetViewsOriginal word inventory target
      geometric targetGeometric geometricOriginal targetGeometricOriginal targetOriginal
      epsilon positive comparisons leftStart rightStart =
    (show Equivalence.Comparison (Name.Sampling.approximation sides.name)
      (Name.Sampling.approximation target.name) 0 rightStart (epsilon / 4) ×
    Equivalence.Comparison (Name.Sampling.approximation area.name)
      (Name.Sampling.approximation target.name) leftStart rightStart epsilon from by
    have original : sides = Sum.sumList (word.map heads) := by
      apply (sidesOriginal.symm.trans retained.sides_eq).trans
      rewrite [RefinementProgram.outputSum_eq_sumList]
      apply congrArg Sum.sumList
      cases inventory
      change [(programs.get 0).output, (programs.get 1).output,
        (programs.get 2).output, (programs.get 3).output] = [heads 0, heads 1, heads 2, heads 3]
      rewrite [headsOriginal 0, headsOriginal 1, headsOriginal 2, headsOriginal 3]
      rfl
    have portionPositive : 0 < epsilon / 4 := Fraction.Order.Field.div_pos_direct positive (by decide)
    let compared := Sum.comparison_geometric_ofObservations heads targets views targetViews
      viewsOriginal targetViewsOriginal word sides target geometric targetGeometric
      original geometricOriginal targetGeometricOriginal targetOriginal
      (epsilon / 4) portionPositive comparisons 0 rightStart
    let stokes := Eq.ndrec (motive := fun actualArea =>
      Equivalence.NamedEquivalent actualArea.name sides.name)
      (Eq.ndrec (motive := fun actualSides =>
        Equivalence.NamedEquivalent retained.area.name actualSides.name)
        retained.comparison sidesOriginal) areaOriginal
    let before := stokes.compare leftStart compared.leftIndex (epsilon / 4) portionPositive
    have budget : 2 * (epsilon / 4 + epsilon / 4) = epsilon := by
      calc
        _ = (epsilon / 4) * 4 := by ring1
        _ = epsilon := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
    let complete := Eq.ndrec (motive := fun bound =>
      Equivalence.Comparison (Name.Sampling.approximation area.name)
        (Name.Sampling.approximation target.name) leftStart rightStart bound)
      (before.trans compared) budget
    exact ⟨compared, complete⟩) := by
  rfl

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.SourceComparison

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Riemann.Periods

variable {box : Box} {horizontal vertical : Nat → Sparse Rational 2}

/-- Actual polynomial coefficient errors derive local Green source agreement on the same supplied observation caches.

The two residuals concern the original horizontal and vertical tables at
every admitted box point and retained stage. Their true signed side lengths
and independent programme admissions pay the existing finite sample bound.
Heads, whole outputs, geometric folds and the actual area programme are
retained; no reciprocal model, integral balance or output comparison is input.
-/
def source_comparison_ofObservations (family : Family (box := box) horizontal vertical)
    (forms : VectorData (RationalFunction 2) 2) (horizontalScale verticalScale : Rational)
    (horizontalNonnegative : 0 ≤ horizontalScale) (verticalNonnegative : 0 ≤ verticalScale)
    (horizontalError : ∀ stage (point : Canonical), box.Contains point →
      ((forms.get 0).eval (fun component => if component.val = 0 then point.re else point.im) -
        (horizontal stage).eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius horizontalScale stage)
    (verticalError : ∀ stage (point : Canonical), box.Contains point →
      ((forms.get 1).eval (fun component => if component.val = 0 then point.re else point.im) -
        (vertical stage).eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius verticalScale stage)
    {integrand : Canonical → Rational} {scale : Rational} {program : CachedProgram}
    (integrates : Integrates family integrand scale program) (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (bottomCoefficient box (forms.get 0)))
    (right : (programs.get 1).Admits (rightCoefficient box (forms.get 1)))
    (top : (programs.get 2).Admits (topCoefficient box (forms.get 0)))
    (left : (programs.get 3).Admits (leftCoefficient box (forms.get 1)))
    (heads : VectorData CoherentNamed 4) (head_original : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_eq : area = program.output)
    (sides_eq : sides = RefinementProgram.outputSum (sidePrograms programs))
    (areaGeometric sideGeometric : GeometricApproximation)
    (areaGeometric_eq : areaGeometric = program.geometric)
    (sideGeometric_eq : sideGeometric = RefinementProgram.geometricSum (sidePrograms programs)) :
    SourceComparison program programs := by
  let comparison := Comparison.geometricNamed_equivalent_of_samples_close areaGeometric sideGeometric
    (sideComparisonScale box horizontalScale verticalScale programs)
    (sideComparisonScale_nonnegative box horizontalNonnegative verticalNonnegative programs) (by
      intro stage
      rewrite [areaGeometric_eq, sideGeometric_eq]
      change Norm.Basic.normSq (program.approximation.sample stage - _) ≤ _
      rewrite [integrates.sample stage]
      exact side_sample_error_le family forms horizontalScale verticalScale horizontalError verticalError
        programs bottom right top left stage)
  have area_name : area.name = (PeriodMatrix.geometricNamed areaGeometric).name := by
    rewrite [area_eq, areaGeometric_eq]
    rfl
  let area_link : Equivalence.NamedEquivalent area.name (PeriodMatrix.geometricNamed areaGeometric).name :=
    Eq.ndrec (motive := fun endpoint => Equivalence.NamedEquivalent area.name endpoint)
      (Equivalence.NamedEquivalent.refl area.name) area_name
  let side_link := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations programs.get heads.get
    head_original [0, 1, 2, 3] sides sideGeometric sides_eq sideGeometric_eq
  exact SourceComparison.ofOutputs area sides area_eq sides_eq (area_link.trans (comparison.trans side_link.symm))

section Reciprocal

variable {forms : VectorData (RationalFunction 2) 2} {data : VectorData (VectorData Rational 5) 2}
    {parameters numerators : VectorData (Sparse Rational 2) 2}
    {parameter_eq : ∀ direction, parameters.get direction =
      Reciprocal.parameter (forms.get direction) ((data.get direction).get 1)}
    {numerator_eq : ∀ direction, numerators.get direction =
      Reciprocal.scaledNumerator (forms.get direction) ((data.get direction).get 1)}

/-- The original reciprocal observed factory is the complete same generic coefficient-model comparison.

The original executable constructor remains unchanged. Its retained raw
bounds derive precisely the two model residuals and nonnegative payments;
proof irrelevance identifies the complete returned controller and both
original observations, with no execution or cache reconstruction.
-/
theorem reciprocal_source_comparison_ofObservations_model (family : Family (box := box) horizontal vertical)
    (bounds : ReciprocalBounds box forms data)
    (models : ReciprocalModels forms data parameters numerators parameter_eq numerator_eq horizontal vertical)
    {integrand : Canonical → Rational} {scale : Rational} {program : CachedProgram}
    (integrates : Integrates family integrand scale program) (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (bottomCoefficient box (forms.get 0)))
    (right : (programs.get 1).Admits (rightCoefficient box (forms.get 1)))
    (top : (programs.get 2).Admits (topCoefficient box (forms.get 0)))
    (left : (programs.get 3).Admits (leftCoefficient box (forms.get 1)))
    (heads : VectorData CoherentNamed 4) (head_original : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_eq : area = program.output)
    (sides_eq : sides = RefinementProgram.outputSum (sidePrograms programs))
    (areaGeometric sideGeometric : GeometricApproximation)
    (areaGeometric_eq : areaGeometric = program.geometric)
    (sideGeometric_eq : sideGeometric = RefinementProgram.geometricSum (sidePrograms programs)) :
    reciprocal_source_comparison_ofObservations family bounds models integrates programs bottom right top left
      heads head_original area sides area_eq sides_eq areaGeometric sideGeometric areaGeometric_eq sideGeometric_eq =
    source_comparison_ofObservations family forms
      (Reciprocal.valueScale (data.get 0)) (Reciprocal.valueScale (data.get 1))
      (Reciprocal.valueScale_nonnegative bounds.1) (Reciprocal.valueScale_nonnegative bounds.2)
      (Reciprocal.box_value_error_le bounds.1 models.1) (Reciprocal.box_value_error_le bounds.2 models.2)
      integrates programs bottom right top left heads head_original area sides area_eq sides_eq
      areaGeometric sideGeometric areaGeometric_eq sideGeometric_eq := by
  rfl

end Reciprocal

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Riemann.Periods

variable {box : Box} {horizontal vertical : Nat → Sparse Rational 2}

/-- Genuine finite Green samples compare supplied original whole heads through their saved geometric controllers.

The original Integrates certificate, whole-box coefficient errors and four
actual programme admissions derive the Stokes sample estimate. Only that
missing geometric comparison is constructed. Both supplied output-to-own-
geometric factors and the original area/boundary objects remain unchanged;
no desired area-to-boundary or period relation is supplied.
-/
def source_comparison_ofComparisons (family : Family (box := box) horizontal vertical)
    (forms : VectorData (RationalFunction 2) 2) (horizontalScale verticalScale : Rational)
    (horizontalNonnegative : 0 ≤ horizontalScale) (verticalNonnegative : 0 ≤ verticalScale)
    (horizontalError : ∀ stage (point : Canonical), box.Contains point →
      ((forms.get 0).eval (fun component => if component.val = 0 then point.re else point.im) -
        (horizontal stage).eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius horizontalScale stage)
    (verticalError : ∀ stage (point : Canonical), box.Contains point →
      ((forms.get 1).eval (fun component => if component.val = 0 then point.re else point.im) -
        (vertical stage).eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius verticalScale stage)
    {integrand : Canonical → Rational} {scale : Rational} {program : CachedProgram}
    (integrates : Integrates family integrand scale program) (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (bottomCoefficient box (forms.get 0)))
    (right : (programs.get 1).Admits (rightCoefficient box (forms.get 1)))
    (top : (programs.get 2).Admits (topCoefficient box (forms.get 0)))
    (left : (programs.get 3).Admits (leftCoefficient box (forms.get 1)))
    (heads : VectorData CoherentNamed 4) (_head_original : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_eq : area = program.output)
    (sides_eq : sides = RefinementProgram.outputSum (sidePrograms programs))
    (areaGeometric sideGeometric : GeometricApproximation)
    (areaGeometric_eq : areaGeometric = program.geometric)
    (sideGeometric_eq : sideGeometric = RefinementProgram.geometricSum (sidePrograms programs))
    (areaComparison : Equivalence.NamedEquivalent area.name (PeriodMatrix.geometricNamed areaGeometric).name)
    (sideComparison : Equivalence.NamedEquivalent sides.name (PeriodMatrix.geometricNamed sideGeometric).name) :
    SourceComparison program programs := by
  let comparison := Comparison.geometricNamed_equivalent_of_samples_close areaGeometric sideGeometric
    (sideComparisonScale box horizontalScale verticalScale programs)
    (sideComparisonScale_nonnegative box horizontalNonnegative verticalNonnegative programs) (by
      intro stage
      rewrite [areaGeometric_eq, sideGeometric_eq]
      change Norm.Basic.normSq (program.approximation.sample stage - _) ≤ _
      rewrite [integrates.sample stage]
      exact side_sample_error_le family forms horizontalScale verticalScale horizontalError verticalError
        programs bottom right top left stage)
  exact SourceComparison.ofOutputs area sides area_eq sides_eq
    (areaComparison.trans (comparison.trans sideComparison.symm))

/-- The complete source comparison retains the exact saved area, genuine sample and reversed-boundary factors. -/
theorem source_comparison_ofComparisons_factory (family : Family (box := box) horizontal vertical)
    (forms : VectorData (RationalFunction 2) 2) (horizontalScale verticalScale : Rational)
    (horizontalNonnegative : 0 ≤ horizontalScale) (verticalNonnegative : 0 ≤ verticalScale)
    (horizontalError : ∀ stage (point : Canonical), box.Contains point →
      ((forms.get 0).eval (fun component => if component.val = 0 then point.re else point.im) -
        (horizontal stage).eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius horizontalScale stage)
    (verticalError : ∀ stage (point : Canonical), box.Contains point →
      ((forms.get 1).eval (fun component => if component.val = 0 then point.re else point.im) -
        (vertical stage).eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius verticalScale stage)
    {integrand : Canonical → Rational} {scale : Rational} {program : CachedProgram}
    (integrates : Integrates family integrand scale program) (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (bottomCoefficient box (forms.get 0)))
    (right : (programs.get 1).Admits (rightCoefficient box (forms.get 1)))
    (top : (programs.get 2).Admits (topCoefficient box (forms.get 0)))
    (left : (programs.get 3).Admits (leftCoefficient box (forms.get 1)))
    (heads : VectorData CoherentNamed 4) (_head_original : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_eq : area = program.output)
    (sides_eq : sides = RefinementProgram.outputSum (sidePrograms programs))
    (areaGeometric sideGeometric : GeometricApproximation)
    (areaGeometric_eq : areaGeometric = program.geometric)
    (sideGeometric_eq : sideGeometric = RefinementProgram.geometricSum (sidePrograms programs))
    (areaComparison : Equivalence.NamedEquivalent area.name (PeriodMatrix.geometricNamed areaGeometric).name)
    (sideComparison : Equivalence.NamedEquivalent sides.name (PeriodMatrix.geometricNamed sideGeometric).name) :
    source_comparison_ofComparisons family forms horizontalScale verticalScale
      horizontalNonnegative verticalNonnegative horizontalError verticalError integrates programs
      bottom right top left heads _head_original area sides area_eq sides_eq areaGeometric sideGeometric
      areaGeometric_eq sideGeometric_eq areaComparison sideComparison =
    let comparison := Comparison.geometricNamed_equivalent_of_samples_close areaGeometric sideGeometric
      (sideComparisonScale box horizontalScale verticalScale programs)
      (sideComparisonScale_nonnegative box horizontalNonnegative verticalNonnegative programs) (by
        intro stage
        rewrite [areaGeometric_eq, sideGeometric_eq]
        change Norm.Basic.normSq (program.approximation.sample stage - _) ≤ _
        rewrite [integrates.sample stage]
        exact side_sample_error_le family forms horizontalScale verticalScale horizontalError verticalError
          programs bottom right top left stage)
    SourceComparison.ofOutputs area sides area_eq sides_eq
      (areaComparison.trans (comparison.trans sideComparison.symm)) := by rfl

/-- Both complete original whole output objects are retained literally by the supplied-factor constructor. -/
theorem source_comparison_ofComparisons_outputs (family : Family (box := box) horizontal vertical)
    (forms : VectorData (RationalFunction 2) 2) (horizontalScale verticalScale : Rational)
    (horizontalNonnegative : 0 ≤ horizontalScale) (verticalNonnegative : 0 ≤ verticalScale)
    (horizontalError : ∀ stage (point : Canonical), box.Contains point →
      ((forms.get 0).eval (fun component => if component.val = 0 then point.re else point.im) -
        (horizontal stage).eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius horizontalScale stage)
    (verticalError : ∀ stage (point : Canonical), box.Contains point →
      ((forms.get 1).eval (fun component => if component.val = 0 then point.re else point.im) -
        (vertical stage).eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius verticalScale stage)
    {integrand : Canonical → Rational} {scale : Rational} {program : CachedProgram}
    (integrates : Integrates family integrand scale program) (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (bottomCoefficient box (forms.get 0)))
    (right : (programs.get 1).Admits (rightCoefficient box (forms.get 1)))
    (top : (programs.get 2).Admits (topCoefficient box (forms.get 0)))
    (left : (programs.get 3).Admits (leftCoefficient box (forms.get 1)))
    (heads : VectorData CoherentNamed 4) (_head_original : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_eq : area = program.output)
    (sides_eq : sides = RefinementProgram.outputSum (sidePrograms programs))
    (areaGeometric sideGeometric : GeometricApproximation)
    (areaGeometric_eq : areaGeometric = program.geometric)
    (sideGeometric_eq : sideGeometric = RefinementProgram.geometricSum (sidePrograms programs))
    (areaComparison : Equivalence.NamedEquivalent area.name (PeriodMatrix.geometricNamed areaGeometric).name)
    (sideComparison : Equivalence.NamedEquivalent sides.name (PeriodMatrix.geometricNamed sideGeometric).name) :
    (source_comparison_ofComparisons family forms horizontalScale verticalScale
      horizontalNonnegative verticalNonnegative horizontalError verticalError integrates programs
      bottom right top left heads _head_original area sides area_eq sides_eq areaGeometric sideGeometric
      areaGeometric_eq sideGeometric_eq areaComparison sideComparison).area = area ∧
    (source_comparison_ofComparisons family forms horizontalScale verticalScale
      horizontalNonnegative verticalNonnegative horizontalError verticalError integrates programs
      bottom right top left heads _head_original area sides area_eq sides_eq areaGeometric sideGeometric
      areaGeometric_eq sideGeometric_eq areaComparison sideComparison).sides = sides := by
  exact ⟨rfl, rfl⟩

/-- The legacy observed constructor is the complete same factory with its exact original two factor expressions.

The original constructor body and factor-construction order remain literal.
Kernel agreement retains the complete output tuple and comparison function,
including its area, sample and reversed-boundary request composition.
-/
theorem source_comparison_ofObservations_ofComparisons (family : Family (box := box) horizontal vertical)
    (forms : VectorData (RationalFunction 2) 2) (horizontalScale verticalScale : Rational)
    (horizontalNonnegative : 0 ≤ horizontalScale) (verticalNonnegative : 0 ≤ verticalScale)
    (horizontalError : ∀ stage (point : Canonical), box.Contains point →
      ((forms.get 0).eval (fun component => if component.val = 0 then point.re else point.im) -
        (horizontal stage).eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius horizontalScale stage)
    (verticalError : ∀ stage (point : Canonical), box.Contains point →
      ((forms.get 1).eval (fun component => if component.val = 0 then point.re else point.im) -
        (vertical stage).eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius verticalScale stage)
    {integrand : Canonical → Rational} {scale : Rational} {program : CachedProgram}
    (integrates : Integrates family integrand scale program) (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (bottomCoefficient box (forms.get 0)))
    (right : (programs.get 1).Admits (rightCoefficient box (forms.get 1)))
    (top : (programs.get 2).Admits (topCoefficient box (forms.get 0)))
    (left : (programs.get 3).Admits (leftCoefficient box (forms.get 1)))
    (heads : VectorData CoherentNamed 4) (head_original : ∀ side, heads.get side = (programs.get side).output)
    (area sides : CoherentNamed) (area_eq : area = program.output)
    (sides_eq : sides = RefinementProgram.outputSum (sidePrograms programs))
    (areaGeometric sideGeometric : GeometricApproximation)
    (areaGeometric_eq : areaGeometric = program.geometric)
    (sideGeometric_eq : sideGeometric = RefinementProgram.geometricSum (sidePrograms programs)) :
    source_comparison_ofObservations family forms horizontalScale verticalScale
      horizontalNonnegative verticalNonnegative
      horizontalError verticalError integrates programs bottom right top left heads head_original
      area sides area_eq sides_eq areaGeometric sideGeometric areaGeometric_eq sideGeometric_eq =
    source_comparison_ofComparisons family forms horizontalScale verticalScale
      horizontalNonnegative verticalNonnegative
      horizontalError verticalError integrates programs bottom right top left heads head_original
      area sides area_eq sides_eq areaGeometric sideGeometric areaGeometric_eq sideGeometric_eq
      (Eq.ndrec (motive := fun endpoint => Equivalence.NamedEquivalent area.name endpoint)
          (Equivalence.NamedEquivalent.refl area.name) (by
            rewrite [area_eq, areaGeometric_eq]
            rfl))
      (RefinementProgram.outputSum_equivalent_geometricSum_ofObservations programs.get heads.get
          head_original [0, 1, 2, 3] sides sideGeometric sides_eq sideGeometric_eq) := by rfl

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family

end

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.SourceComparison

open Purelib.Integration
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Riemann.Periods

/-- One scalar image retains the new comparison and both derived payment factors over the original heads. -/
abbrev ScalarImage {program : CachedProgram} {programs : VectorData RefinementProgram 4}
    (original : SourceComparison program programs) (coefficient : CoherentNamed)
    (targetProgram : CachedProgram) (targetPrograms : VectorData RefinementProgram 4) :=
  (retained : SourceComparison targetProgram targetPrograms) ×
    NamedEquivalent retained.area.name (CoherentNamed.mul coefficient original.area).name ×
    NamedEquivalent retained.sides.name (CoherentNamed.mul coefficient original.sides).name

/-- Scalar programme views transport one original area comparison and all four ordered side observations.

The original comparison, numerical programmes, complete observations and
whole folds remain supplied owners. Existing family residual and scalar
source operations derive the new comparison. A saved whole comparison is
adopted first; no area/side balance, observer or source engine is supplied
or reconstructed.
-/
def prepareScalarImage {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    {family : Family (box := box) horizontal vertical} {integrand : Canonical → Rational} {scale : Rational}
    {program : CachedProgram} {programs : VectorData RefinementProgram 4}
    (meaning : Integrates family integrand scale program) (original : SourceComparison program programs)
    (multiplier : Rational) (nonzero : multiplier ≠ 0)
    (factor : Canonical) (factorOriginal : factor = ⟨multiplier, 0⟩)
    (coefficient : CoherentNamed) (coefficientOriginal : coefficient = CoherentNamed.Coherence.exact factor)
    (targetProgram : CachedProgram) (targetOriginal : targetProgram = program.scale factor)
    (targetPrograms : VectorData RefinementProgram 4)
    (targetsOriginal : ∀ side, targetPrograms.get side = (programs.get side).scale factor)
    (observations : ∀ side, (programs.get side).Observation)
    (targetObservations : ∀ side, (targetPrograms.get side).Observation)
    (whole : Sum.ObservedFold (fun side => (observations side).output)
      (fun side => (observations side).geometric) [0, 1, 2, 3])
    (targetWhole : Sum.ObservedFold (fun side => (targetObservations side).output)
      (fun side => (targetObservations side).geometric) [0, 1, 2, 3])
    (view targetView : GeometricApproximation)
    (viewOriginal : view = program.geometric) (targetViewOriginal : targetView = targetProgram.geometric)
    (compared : NamedEquivalent original.area.name (PeriodMatrix.geometricNamed view).name)
    (targetArea : CoherentNamed) (targetAreaOriginal : targetArea = targetProgram.output)
    (targetCompared : NamedEquivalent targetArea.name (PeriodMatrix.geometricNamed targetView).name)
    (cached : Option (ScalarImage original coefficient targetProgram targetPrograms)) :
    ScalarImage original coefficient targetProgram targetPrograms :=
  match cached with
  | some retained => retained
  | none => by
    have targetMeaning : Integrates (family.scale multiplier nonzero) (fun point => multiplier * integrand point)
        (multiplier * multiplier * scale) targetProgram := by
      rewrite [targetOriginal, factorOriginal]
      exact meaning.scale multiplier nonzero
    let exact := GeometricApproximation.exact factor
    let product := exact.mul view
    let middle := (meaning.scale multiplier nonzero).geometric_equivalent targetMeaning product targetView (by
      intro stage
      change factor * view.sample stage = _
      rewrite [factorOriginal, viewOriginal]
      exact (CachedProgram.scale_sample (⟨multiplier, 0⟩ : Canonical) program stage).symm) (by
        intro stage
        rewrite [targetViewOriginal]
        rfl)
    let coefficientCompared := Eq.ndrec
      (motive := fun actual : CoherentNamed => NamedEquivalent actual.name (PeriodMatrix.geometricNamed exact).name)
      (Geometric.Coherent.Comparison.geometricExact_equivalent_exact factor).symm coefficientOriginal.symm
    let multiplied := PeriodMatrix.ScaledInverseCertificate.coherentMul_equivalent_geometricMul
      coefficient original.area exact view coefficientCompared compared
    let areaMeaning := targetCompared.trans (middle.symm.trans multiplied.symm)
    let sides := fun side =>
      let actual := (Program.Comparison.scaleProgram_output_equivalent_ofComparisons factor
        (programs.get side) (targetPrograms.get side) (targetsOriginal side)
        (observations side).output (targetObservations side).output
        (observations side).geometric (targetObservations side).geometric
        (observations side).geometric_original (targetObservations side).geometric_original
        (observations side).comparison (targetObservations side).comparison).symm
      Eq.ndrec (motive := fun retained : CoherentNamed => NamedEquivalent (targetObservations side).output.name
        (CoherentNamed.mul retained (observations side).output).name) actual coefficientOriginal.symm
    have before : whole.1 = original.sides :=
      (RefinementProgram.observedFold_output (fun side => programs.get side) observations
        ([0, 1, 2, 3] : List (Fin 4)) whole).trans original.sides_eq.symm
    have after : targetWhole.1 = RefinementProgram.outputSum (sidePrograms targetPrograms) :=
      RefinementProgram.observedFold_output (fun side => targetPrograms.get side) targetObservations
        ([0, 1, 2, 3] : List (Fin 4)) targetWhole
    let wholeMeaning := Sum.scaled_ofObservations (fun side => (observations side).output)
      (fun side => (targetObservations side).output) coefficient sides [0, 1, 2, 3] whole.1 targetWhole.1
      whole.2.2.property.1 targetWhole.2.2.property.1
    let oldMeaning := Product.Congruence.coherentMul_respects coefficient coefficient original.area original.sides
      (NamedEquivalent.refl _) original.comparison
    have sidesMeaning : NamedEquivalent targetWhole.1.name (CoherentNamed.mul coefficient original.sides).name :=
      Eq.mp (congrArg (fun head : CoherentNamed => NamedEquivalent targetWhole.1.name
        (CoherentNamed.mul coefficient head).name) before) wholeMeaning
    let target := ofOutputs targetArea targetWhole.1 targetAreaOriginal after
      (areaMeaning.trans (oldMeaning.trans sidesMeaning.symm))
    exact ⟨target, areaMeaning, sidesMeaning⟩

/-- A supplied complete scaled area/four-side comparison is adopted before any factors or folds are read. -/
theorem prepareScalarImage_saved {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    {family : Family (box := box) horizontal vertical} {integrand : Canonical → Rational} {scale : Rational}
    {program : CachedProgram} {programs : VectorData RefinementProgram 4}
    (meaning : Integrates family integrand scale program) (original : SourceComparison program programs)
    (multiplier : Rational) (nonzero : multiplier ≠ 0)
    (factor : Canonical) (factorOriginal : factor = ⟨multiplier, 0⟩)
    (coefficient : CoherentNamed) (coefficientOriginal : coefficient = CoherentNamed.Coherence.exact factor)
    (targetProgram : CachedProgram) (targetOriginal : targetProgram = program.scale factor)
    (targetPrograms : VectorData RefinementProgram 4)
    (targetsOriginal : ∀ side, targetPrograms.get side = (programs.get side).scale factor)
    (observations : ∀ side, (programs.get side).Observation)
    (targetObservations : ∀ side, (targetPrograms.get side).Observation)
    (whole : Sum.ObservedFold (fun side => (observations side).output)
      (fun side => (observations side).geometric) [0, 1, 2, 3])
    (targetWhole : Sum.ObservedFold (fun side => (targetObservations side).output)
      (fun side => (targetObservations side).geometric) [0, 1, 2, 3])
    (view targetView : GeometricApproximation)
    (viewOriginal : view = program.geometric) (targetViewOriginal : targetView = targetProgram.geometric)
    (compared : NamedEquivalent original.area.name (PeriodMatrix.geometricNamed view).name)
    (targetArea : CoherentNamed) (targetAreaOriginal : targetArea = targetProgram.output)
    (targetCompared : NamedEquivalent targetArea.name (PeriodMatrix.geometricNamed targetView).name)
    (retained : ScalarImage original coefficient targetProgram targetPrograms) :
    prepareScalarImage meaning original multiplier nonzero factor factorOriginal coefficient coefficientOriginal
      targetProgram targetOriginal targetPrograms targetsOriginal observations targetObservations whole targetWhole
      view targetView viewOriginal targetViewOriginal compared targetArea targetAreaOriginal targetCompared
      (some retained) = retained := by rfl

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.SourceComparison

end
