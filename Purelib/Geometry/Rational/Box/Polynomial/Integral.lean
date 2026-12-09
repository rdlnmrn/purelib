module

public import Purelib.Geometry.Rational.Box.Polynomial.Program
import Purelib.Integration.Program.Gaussian.Cached.Basic
public import Purelib.Integration.Program.Gaussian.Cached.Scale
import Purelib.Polynomial.Multivariate.Rational.Integral.Bounds
public import Purelib.Polynomial.Multivariate.Rational.Integral.Subdivision
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Riemann.Periods.PeriodMatrix
public import Purelib.Integration.CertifiedProgram.Comparison
import Purelib.Integration.Program.Comparison
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Whole-box integral meaning of retained polynomial source families

The certificate relates an original scalar integrand to the actual curls
of one supplied boundary family and the samples of one supplied cached
program. Both owners remain indices. Whole-box residuals control comparison
with any original polynomial moment and with another such family for the
same integrand. The original program's selected cache pays positive requests;
no completed integral or boundary-value assignment is introduced.
-/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration
open Purelib.Approximation.Rational
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Program
open Purelib.Riemann.Periods

variable {box : Box} {horizontal vertical : Nat → Sparse Rational 2}

/-- Genuine whole-box density residuals bound the difference of the same actual differentiated polynomial models.

Both models are compared with the original integrand at the same point.
Finite squared addition and the original geometric request order derive
the earlier-index payment; no model coherence is supplied.
-/
theorem curl_difference_le (integrand : Canonical → Rational) (scale : Rational) (nonnegative : 0 ≤ scale)
    (residual : ∀ depth (point : Canonical), box.Contains point →
      (integrand point -
        (Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))).eval
          (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
        quarterRadius scale depth)
    {earlier later : Nat} (ordered : earlier ≤ later) (point : Canonical) (inside : box.Contains point) :
    ((Sparse.sub (Sparse.derivative 0 (vertical later)) (Sparse.derivative 1 (horizontal later))).eval
        (fun component => if component.val = 0 then point.re else point.im) -
      (Sparse.sub (Sparse.derivative 0 (vertical earlier)) (Sparse.derivative 1 (horizontal earlier))).eval
        (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
      quarterRadius (4 * scale) earlier := by
  let center := integrand point
  let first := (Sparse.sub (Sparse.derivative 0 (vertical earlier))
    (Sparse.derivative 1 (horizontal earlier))).eval
      (fun component => if component.val = 0 then point.re else point.im)
  let second := (Sparse.sub (Sparse.derivative 0 (vertical later))
    (Sparse.derivative 1 (horizontal later))).eval
      (fun component => if component.val = 0 then point.re else point.im)
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (residual earlier point inside) (residual later point inside))
    (by decide : (0 : Rational) ≤ 2)
  have laterPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (quarterRadius scale earlier))
      (quarterRadius_antitone nonnegative ordered)) (by decide : (0 : Rational) ≤ 2)
  change (second - first) ^ 2 ≤ _
  calc
    _ = ((center - first) + (second - center)) ^ 2 := by ring1
    _ ≤ 2 * ((center - first) ^ 2 + (second - center) ^ 2) := Bounds.Square.add_sq_le_two _ _
    _ = 2 * ((center - first) ^ 2 + (center - second) ^ 2) := by ring1
    _ ≤ 2 * (quarterRadius scale earlier + quarterRadius scale later) := paid
    _ ≤ 2 * (quarterRadius scale earlier + quarterRadius scale earlier) := laterPaid
    _ = _ := by simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow]; ring1

/-- Whole-box density residuals derive coherence of the same supplied original Green boundary family.

The actual polynomial curl difference is integrated over the original box
using its finite coefficient moment bound. Both original boundary caches
are retained; coherence is a conclusion with the displayed area payment.
-/
theorem coherent_of_residual (family : Family (box := box) horizontal vertical)
    (integrand : Canonical → Rational) (scale : Rational) (nonnegative : 0 ≤ scale)
    (residual : ∀ depth (point : Canonical), box.Contains point →
      (integrand point -
        (Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))).eval
          (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
        quarterRadius scale depth) :
    Coherent family (16 * scale * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2) := by
  intro earlier later ordered
  let first := Sparse.sub (Sparse.derivative 0 (vertical earlier)) (Sparse.derivative 1 (horizontal earlier))
  let second := Sparse.sub (Sparse.derivative 0 (vertical later)) (Sparse.derivative 1 (horizontal later))
  have paid := Sparse.rectangleIntegral_sq_le_four box (Sparse.sub second first)
    (quarterRadius (4 * scale) earlier) (by
      intro abscissa ordinate left right bottom top
      rewrite [Sparse.eval_sub]
      exact curl_difference_le integrand scale nonnegative residual ordered
        ⟨abscissa, ordinate⟩ ⟨left, right, bottom, top⟩)
  rewrite [Sparse.rectangleIntegral_sub] at paid
  rewrite [(family later).green, (family earlier).green]
  change (Sparse.rectangleIntegral box second - Sparse.rectangleIntegral box first) ^ 2 +
    (0 - 0 : Rational) ^ 2 ≤ _
  calc
    _ = (Sparse.rectangleIntegral box second - Sparse.rectangleIntegral box first) ^ 2 := by ring1
    _ ≤ _ := paid
    _ = _ := by simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow]; ring1

/-- The supplied original family and program integrate a scalar coefficient through actual whole-box polynomial models.

This proof-only certificate adds the integrand/residual invariant absent
from program coherence. The family, box, integrand, scale and cached program
are original indices; no coefficient table, source cache or program is copied.
The scale comparison makes the same program's prepared requests pay the
genuine integrand residual as well as its original source allowance.
-/
structure Integrates (family : Family (box := box) horizontal vertical)
    (integrand : Canonical → Rational) (scale : Rational) (program : CachedProgram) : Prop where
  /-- The actual integrand residual scale is nonnegative. -/
  nonnegative : 0 ≤ scale
  /-- The same original program error scale pays the integrand residual. -/
  scale_le : scale ≤ program.errorScale
  /-- Each original program sample is the same supplied boundary family's actual integral. -/
  sample : ∀ depth, program.approximation.sample depth = (family depth).integral
  /-- At every original box point, the same differentiated coefficient bank approximates the integrand. -/
  residual : ∀ depth (point : Canonical), box.Contains point →
    (integrand point -
      (Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))).eval
        (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
      quarterRadius scale depth

namespace Integrates

variable {family : Family (box := box) horizontal vertical}
    {integrand : Canonical → Rational} {scale : Rational} {program : CachedProgram}

/-- Adopt a supplied program using its erased original family-construction equality and genuine residual proof. -/
theorem ofProgram (family : Family (box := box) horizontal vertical)
    (integrand : Canonical → Rational) (scale : Rational) (nonnegative : 0 ≤ scale)
    (errorScale : Rational) (errorNonnegative : 0 ≤ errorScale) (coherent : Coherent family errorScale)
    (paid : scale ≤ errorScale) (program : CachedProgram)
    (same : program = Family.program family errorScale errorNonnegative coherent)
    (residual : ∀ depth (point : Canonical), box.Contains point →
      (integrand point -
        (Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))).eval
          (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
        quarterRadius scale depth) :
    Integrates family integrand scale program := by
  refine ⟨nonnegative, ?_, ?_, residual⟩
  · cases same
    exact paid
  · intro depth
    cases same
    exact program_sample family errorScale errorNonnegative coherent depth

/-- The same original source sample is the actual Green moment of its original differentiated coefficients. -/
theorem sample_moment (integrates : Integrates family integrand scale program) (depth : Nat) :
    program.approximation.sample depth =
      (⟨Sparse.rectangleIntegral box
        (Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))), 0⟩ : Canonical) :=
  (integrates.sample depth).trans (family depth).green

/-- A genuine whole-box residual of any original polynomial controls its moment against the same original source sample.

The finite coefficient integral bound is applied to the actual difference
of the two original polynomial tables. Its whole-box estimate is derived
from their residuals around the same integrand; no integral estimate or
change-of-variable identity is supplied as a premise.
-/
theorem polynomial_error_le (integrates : Integrates family integrand scale program)
    (depth : Nat) (polynomial : Sparse Rational 2) (bound : Rational)
    (residual : ∀ point : Canonical, box.Contains point →
      (integrand point - polynomial.eval
        (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤ bound) :
    Norm.Basic.normSq (program.approximation.sample depth -
      (⟨Sparse.rectangleIntegral box polynomial, 0⟩ : Canonical)) ≤
        8 * (quarterRadius scale depth + bound) *
          ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 := by
  let model := Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))
  have paid := Sparse.rectangleIntegral_sq_le_four box (Sparse.sub model polynomial)
    (2 * (quarterRadius scale depth + bound)) (by
      intro abscissa ordinate left right bottom top
      let point : Canonical := ⟨abscissa, ordinate⟩
      have inside : box.Contains point := ⟨left, right, bottom, top⟩
      have first := integrates.residual depth point inside
      have second := residual point inside
      have summed := Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct first second) (by decide : (0 : Rational) ≤ 2)
      rewrite [Sparse.eval_sub]
      calc
        _ = ((integrand point - polynomial.eval
            (fun component => if component.val = 0 then abscissa else ordinate)) -
          (integrand point - model.eval
            (fun component => if component.val = 0 then abscissa else ordinate))) ^ 2 := by ring1
        _ ≤ 2 * ((integrand point - polynomial.eval
            (fun component => if component.val = 0 then abscissa else ordinate)) ^ 2 +
          (-(integrand point - model.eval
            (fun component => if component.val = 0 then abscissa else ordinate))) ^ 2) :=
          Bounds.Square.add_sq_le_two _ _
        _ = 2 * ((integrand point - model.eval
            (fun component => if component.val = 0 then abscissa else ordinate)) ^ 2 +
          (integrand point - polynomial.eval
            (fun component => if component.val = 0 then abscissa else ordinate)) ^ 2) := by ring1
        _ ≤ _ := summed)
  rewrite [Sparse.rectangleIntegral_sub] at paid
  rewrite [integrates.sample_moment]
  change (Sparse.rectangleIntegral box model - Sparse.rectangleIntegral box polynomial) ^ 2 + (0 - 0 : Rational) ^ 2 ≤ _
  calc
    _ = (Sparse.rectangleIntegral box model - Sparse.rectangleIntegral box polynomial) ^ 2 := by ring1
    _ ≤ _ := paid
    _ = _ := by ring1

/-- Two supplied original families for the same integrand have paid same-stage moment differences.

The bound preserves both supplied programs and their separate residual
scales. It establishes independence of the polynomial model family under
the actual whole-box interpretation, without identifying the input owners.
-/
theorem sample_difference_le {otherHorizontal otherVertical : Nat → Sparse Rational 2}
    {otherFamily : Family (box := box) otherHorizontal otherVertical}
    {otherScale : Rational} {otherProgram : CachedProgram}
    (integrates : Integrates family integrand scale program)
    (other : Integrates otherFamily integrand otherScale otherProgram) (depth : Nat) :
    Norm.Basic.normSq (program.approximation.sample depth - otherProgram.approximation.sample depth) ≤
      quarterRadius
        (8 * (scale + otherScale) * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2) depth := by
  have paid := integrates.polynomial_error_le depth
    (Sparse.sub (Sparse.derivative 0 (otherVertical depth)) (Sparse.derivative 1 (otherHorizontal depth)))
    (quarterRadius otherScale depth) (other.residual depth)
  rewrite [other.sample_moment]
  calc
    _ ≤ _ := paid
    _ = _ := by simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow]; ring1

/-- Supplied geometric views of two original families for the same integrand are operationally equivalent.

Both original programs, families and views remain inputs. Their actual
sample laws and proved whole-box residuals derive the comparison. The
operational constructor uses the original same-sample error payment rather
than a chosen integral value or an assumed family-independence identity.
-/
def geometric_equivalent {otherHorizontal otherVertical : Nat → Sparse Rational 2}
    {otherFamily : Family (box := box) otherHorizontal otherVertical}
    {otherScale : Rational} {otherProgram : CachedProgram}
    (integrates : Integrates family integrand scale program)
    (other : Integrates otherFamily integrand otherScale otherProgram)
    (first second : GeometricApproximation)
    (firstSamples : ∀ depth, first.sample depth = program.approximation.sample depth)
    (secondSamples : ∀ depth, second.sample depth = otherProgram.approximation.sample depth) :
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed first).name (PeriodMatrix.geometricNamed second).name :=
  Comparison.geometricNamed_equivalent_of_samples_close first second
    (8 * (scale + otherScale) * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2)
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide)
        (by
          have sum := Arithmetic.add_le_add_direct integrates.nonnegative other.nonnegative
          rewrite [Fraction.Field.zero_add] at sum
          exact sum))
      (Arithmetic.sq_nonneg_direct _)) (by
        intro depth
        rewrite [firstSamples depth, secondSamples depth]
        exact integrates.sample_difference_le other depth)

/-- A genuine zero integrand bounds the original Green samples with their actual box-area payment.

The same whole-box residual is compared with the original zero polynomial.
Its exact coefficient moment is zero, so no assigned integral or output
value is used. The bound applies to every retained finite program stage.
-/
theorem zero_sample_le (integrates : Integrates family (fun _ => 0) scale program) (depth : Nat) :
    Norm.Basic.normSq (program.approximation.sample depth - 0) ≤
      quarterRadius
        (8 * scale * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2) depth := by
  have paid := integrates.polynomial_error_le depth Sparse.zero 0 (by
    intro point _inside
    change ((0 : Rational) - 0) ^ 2 ≤ 0
    decide)
  change Norm.Basic.normSq (program.approximation.sample depth - 0) ≤
    8 * (quarterRadius scale depth + 0) *
      ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 at paid
  calc
    _ ≤ _ := paid
    _ = _ := by simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow]; ring1

/-- Genuine zero-integrand residuals identify the supplied original output and geometric observation with zero.

Both observations are actual retained caches with their original program
readbacks. Finite polynomial moment estimates derive their operational
comparison. No program, output, geometric view or exact integral is built
or supplied as the desired relation.
-/
def zero_output_equivalent_ofObservations
    (integrates : Integrates family (fun _ => 0) scale program)
    (output : CoherentNamed) (geometric : GeometricApproximation)
    (output_original : output = program.output) (geometric_original : geometric = program.geometric) :
    Equivalence.NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name := by
  have same : output = PeriodMatrix.geometricNamed geometric := by
    rewrite [output_original, geometric_original]
    rfl
  let reading : Equivalence.NamedEquivalent output.name (PeriodMatrix.geometricNamed geometric).name :=
    Eq.ndrec (motive := fun value : CoherentNamed => Equivalence.NamedEquivalent output.name value.name)
      (Equivalence.NamedEquivalent.refl output.name) same
  have geometricSamples (depth : Nat) : geometric.sample depth = program.approximation.sample depth := by
    rewrite [geometric_original]
    rfl
  let comparison := Comparison.geometricNamed_equivalent_of_samples_close geometric
    (GeometricApproximation.exact 0)
    (8 * scale * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2)
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide) integrates.nonnegative) (Arithmetic.sq_nonneg_direct _)) (by
        intro depth
        change Norm.Basic.normSq (geometric.sample depth - 0) ≤ _
        rewrite [geometricSamples depth]
        exact integrates.zero_sample_le depth)
  exact reading.trans (comparison.trans (Geometric.Coherent.Comparison.geometricExact_equivalent_exact 0))

/-- The original selected program cache is the same differentiated Green moment at its retained requested index. -/
theorem prepared_sample_moment (integrates : Integrates family integrand scale program)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request) :
    prepared.cache.sample =
      (⟨Sparse.rectangleIntegral box
        (Sparse.sub (Sparse.derivative 0 (vertical prepared.index))
          (Sparse.derivative 1 (horizontal prepared.index))), 0⟩ : Canonical) := by
  rewrite [prepared.cache_eq]
  exact integrates.sample_moment prepared.index

/-- Every actual point in the original box has integrand residual below the same original positive prepared request.

The retained index and radius are those of the supplied original prepared
program cache. Its existing scale, request and payment laws pay the genuine
coefficient residual without selecting another stage or cache.
-/
theorem prepared_residual (integrates : Integrates family integrand scale program)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
    (point : Canonical) (inside : box.Contains point) :
    (integrand point -
      (Sparse.sub (Sparse.derivative 0 (vertical prepared.index))
        (Sparse.derivative 1 (horizontal prepared.index))).eval
          (fun component => if component.val = 0 then point.re else point.im)) ^ 2 < request.target := by
  have paid := quarterRadius_scale_mono integrates.scale_le prepared.index
  rewrite [← prepared.radiusSq_eq] at paid
  exact (integrates.residual prepared.index point inside).trans_lt (paid.trans_lt prepared.radiusSq_accurate)

/-- Three genuine integral families derive the parent-versus-child sample estimate across an actual vertical cut.

The children keep independent coefficient models, programmes and residual
scales. Their actual domains restrict the parent's retained curl model;
its exact polynomial moment partitions at the supplied cut. No source,
integral value or output-additivity equation is an input.
-/
theorem vertical_sample_difference_le
    (cut : Rational) (inside : box.xLower ≤ cut ∧ cut ≤ box.xUpper)
    {leftHorizontal leftVertical rightHorizontal rightVertical : Nat → Sparse Rational 2}
    {leftFamily : Family (box := box.verticalLeft cut inside) leftHorizontal leftVertical}
    {rightFamily : Family (box := box.verticalRight cut inside) rightHorizontal rightVertical}
    {leftScale rightScale : Rational} {leftProgram rightProgram : CachedProgram}
    (integrates : Integrates family integrand scale program)
    (left : Integrates leftFamily integrand leftScale leftProgram)
    (right : Integrates rightFamily integrand rightScale rightProgram) (depth : Nat) :
    Norm.Basic.normSq (program.approximation.sample depth -
      (leftProgram.approximation.sample depth + rightProgram.approximation.sample depth)) ≤
        quarterRadius
          (16 * ((scale + leftScale) *
              ((cut - box.xLower) * (box.yUpper - box.yLower)) ^ 2 +
            (scale + rightScale) *
              ((box.xUpper - cut) * (box.yUpper - box.yLower)) ^ 2)) depth := by
  let model := Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))
  have leftBound := left.polynomial_error_le depth model (quarterRadius scale depth)
    (fun point member => integrates.residual depth point ((box.verticalLeft_refines cut inside).contains member))
  have rightBound := right.polynomial_error_le depth model (quarterRadius scale depth)
    (fun point member => integrates.residual depth point ((box.verticalRight_refines cut inside).contains member))
  let leftModel := Sparse.sub (Sparse.derivative 0 (leftVertical depth))
    (Sparse.derivative 1 (leftHorizontal depth))
  let rightModel := Sparse.sub (Sparse.derivative 0 (rightVertical depth))
    (Sparse.derivative 1 (rightHorizontal depth))
  rewrite [left.sample_moment] at leftBound
  rewrite [right.sample_moment] at rightBound
  change (Sparse.rectangleIntegral (box.verticalLeft cut inside) leftModel -
      Sparse.rectangleIntegral (box.verticalLeft cut inside) model) ^ 2 + (0 - 0 : Rational) ^ 2 ≤ _ at leftBound
  change (Sparse.rectangleIntegral (box.verticalRight cut inside) rightModel -
      Sparse.rectangleIntegral (box.verticalRight cut inside) model) ^ 2 + (0 - 0 : Rational) ^ 2 ≤ _ at rightBound
  rewrite [integrates.sample_moment, left.sample_moment, right.sample_moment]
  change (Sparse.rectangleIntegral box model -
      (Sparse.rectangleIntegral (box.verticalLeft cut inside) leftModel +
        Sparse.rectangleIntegral (box.verticalRight cut inside) rightModel)) ^ 2 + (0 - (0 + 0) : Rational) ^ 2 ≤ _
  have partition := Sparse.rectangleIntegral_vertical box cut inside model
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct leftBound rightBound) (by decide : (0 : Rational) ≤ 2)
  calc
    _ = ((Sparse.rectangleIntegral (box.verticalLeft cut inside) leftModel -
          Sparse.rectangleIntegral (box.verticalLeft cut inside) model) +
        (Sparse.rectangleIntegral (box.verticalRight cut inside) rightModel -
          Sparse.rectangleIntegral (box.verticalRight cut inside) model)) ^ 2 := by
      rewrite [partition]
      ring1
    _ ≤ 2 * ((Sparse.rectangleIntegral (box.verticalLeft cut inside) leftModel -
          Sparse.rectangleIntegral (box.verticalLeft cut inside) model) ^ 2 +
        (Sparse.rectangleIntegral (box.verticalRight cut inside) rightModel -
          Sparse.rectangleIntegral (box.verticalRight cut inside) model) ^ 2) := Bounds.Square.add_sq_le_two _ _
    _ = 2 * (((Sparse.rectangleIntegral (box.verticalLeft cut inside) leftModel -
          Sparse.rectangleIntegral (box.verticalLeft cut inside) model) ^ 2 + (0 - 0 : Rational) ^ 2) +
        ((Sparse.rectangleIntegral (box.verticalRight cut inside) rightModel -
          Sparse.rectangleIntegral (box.verticalRight cut inside) model) ^ 2 + (0 - 0 : Rational) ^ 2)) := by ring1
    _ ≤ _ := paid
    _ = _ := by
      change 2 * (8 * (quarterRadius leftScale depth +
          quarterRadius scale depth) * ((cut - box.xLower) * (box.yUpper - box.yLower)) ^ 2 +
        8 * (quarterRadius rightScale depth + quarterRadius scale depth) *
          ((box.xUpper - cut) * (box.yUpper - box.yLower)) ^ 2) = _
      simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow]
      ring1

/-- Supplied parent and child geometric observations compare across their genuine vertical box cut.

The same three integral families provide the quantitative payment. All
four geometric views are retained arguments; the joined view reads the
actual sum of the two child views at each depth. No programme, preparation,
head or output controller is reconstructed.
-/
def vertical_geometric_equivalent
    (cut : Rational) (inside : box.xLower ≤ cut ∧ cut ≤ box.xUpper)
    {leftHorizontal leftVertical rightHorizontal rightVertical : Nat → Sparse Rational 2}
    {leftFamily : Family (box := box.verticalLeft cut inside) leftHorizontal leftVertical}
    {rightFamily : Family (box := box.verticalRight cut inside) rightHorizontal rightVertical}
    {leftScale rightScale : Rational} {leftProgram rightProgram : CachedProgram}
    (integrates : Integrates family integrand scale program)
    (left : Integrates leftFamily integrand leftScale leftProgram)
    (right : Integrates rightFamily integrand rightScale rightProgram)
    (whole leftView rightView joined : GeometricApproximation)
    (wholeSamples : ∀ depth, whole.sample depth = program.approximation.sample depth)
    (leftSamples : ∀ depth, leftView.sample depth = leftProgram.approximation.sample depth)
    (rightSamples : ∀ depth, rightView.sample depth = rightProgram.approximation.sample depth)
    (joinedSamples : ∀ depth, joined.sample depth = leftView.sample depth + rightView.sample depth) :
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed whole).name
      (PeriodMatrix.geometricNamed joined).name :=
  Comparison.geometricNamed_equivalent_of_samples_close whole joined
    (16 * ((scale + leftScale) * ((cut - box.xLower) * (box.yUpper - box.yLower)) ^ 2 +
      (scale + rightScale) * ((box.xUpper - cut) * (box.yUpper - box.yLower)) ^ 2))
    (Arithmetic.mul_nonneg_direct (by decide) (by
      have leftNonnegative := Arithmetic.add_le_add_direct integrates.nonnegative left.nonnegative
      have rightNonnegative := Arithmetic.add_le_add_direct integrates.nonnegative right.nonnegative
      rewrite [Fraction.Field.zero_add] at leftNonnegative rightNonnegative
      have sum := Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct leftNonnegative
          (Arithmetic.sq_nonneg_direct ((cut - box.xLower) * (box.yUpper - box.yLower))))
        (Arithmetic.mul_nonneg_direct rightNonnegative
          (Arithmetic.sq_nonneg_direct ((box.xUpper - cut) * (box.yUpper - box.yLower))))
      rewrite [Fraction.Field.zero_add] at sum
      exact sum)) (by
        intro depth
        rewrite [wholeSamples depth, joinedSamples depth, leftSamples depth, rightSamples depth]
        exact integrates.vertical_sample_difference_le cut inside left right depth)
/-- Three genuine integral families derive the parent-versus-child sample estimate across an actual horizontal cut.

The children keep independent coefficient models, programmes and residual
scales. Their actual domains restrict the parent's retained curl model;
its exact polynomial moment partitions at the supplied cut. No source,
integral value or output-additivity equation is an input.
-/
theorem horizontal_sample_difference_le
    (cut : Rational) (inside : box.yLower ≤ cut ∧ cut ≤ box.yUpper)
    {leftHorizontal leftVertical rightHorizontal rightVertical : Nat → Sparse Rational 2}
    {leftFamily : Family (box := box.horizontalLower cut inside) leftHorizontal leftVertical}
    {rightFamily : Family (box := box.horizontalUpper cut inside) rightHorizontal rightVertical}
    {leftScale rightScale : Rational} {leftProgram rightProgram : CachedProgram}
    (integrates : Integrates family integrand scale program)
    (left : Integrates leftFamily integrand leftScale leftProgram)
    (right : Integrates rightFamily integrand rightScale rightProgram) (depth : Nat) :
    Norm.Basic.normSq (program.approximation.sample depth -
      (leftProgram.approximation.sample depth + rightProgram.approximation.sample depth)) ≤
        quarterRadius
          (16 * ((scale + leftScale) *
              ((box.xUpper - box.xLower) * (cut - box.yLower)) ^ 2 +
            (scale + rightScale) *
              ((box.xUpper - box.xLower) * (box.yUpper - cut)) ^ 2)) depth := by
  let model := Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))
  have leftBound := left.polynomial_error_le depth model (quarterRadius scale depth)
    (fun point member => integrates.residual depth point ((box.horizontalLower_refines cut inside).contains member))
  have rightBound := right.polynomial_error_le depth model (quarterRadius scale depth)
    (fun point member => integrates.residual depth point ((box.horizontalUpper_refines cut inside).contains member))
  let leftModel := Sparse.sub (Sparse.derivative 0 (leftVertical depth))
    (Sparse.derivative 1 (leftHorizontal depth))
  let rightModel := Sparse.sub (Sparse.derivative 0 (rightVertical depth))
    (Sparse.derivative 1 (rightHorizontal depth))
  rewrite [left.sample_moment] at leftBound
  rewrite [right.sample_moment] at rightBound
  change (Sparse.rectangleIntegral (box.horizontalLower cut inside) leftModel -
      Sparse.rectangleIntegral (box.horizontalLower cut inside) model) ^ 2 + (0 - 0 : Rational) ^ 2 ≤ _ at leftBound
  change (Sparse.rectangleIntegral (box.horizontalUpper cut inside) rightModel -
      Sparse.rectangleIntegral (box.horizontalUpper cut inside) model) ^ 2 + (0 - 0 : Rational) ^ 2 ≤ _ at rightBound
  rewrite [integrates.sample_moment, left.sample_moment, right.sample_moment]
  change (Sparse.rectangleIntegral box model -
      (Sparse.rectangleIntegral (box.horizontalLower cut inside) leftModel +
        Sparse.rectangleIntegral (box.horizontalUpper cut inside) rightModel)) ^ 2 + (0 - (0 + 0) : Rational) ^ 2 ≤ _
  have partition := Sparse.rectangleIntegral_horizontal box cut inside model
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct leftBound rightBound) (by decide : (0 : Rational) ≤ 2)
  calc
    _ = ((Sparse.rectangleIntegral (box.horizontalLower cut inside) leftModel -
          Sparse.rectangleIntegral (box.horizontalLower cut inside) model) +
        (Sparse.rectangleIntegral (box.horizontalUpper cut inside) rightModel -
          Sparse.rectangleIntegral (box.horizontalUpper cut inside) model)) ^ 2 := by
      rewrite [partition]
      ring1
    _ ≤ 2 * ((Sparse.rectangleIntegral (box.horizontalLower cut inside) leftModel -
          Sparse.rectangleIntegral (box.horizontalLower cut inside) model) ^ 2 +
        (Sparse.rectangleIntegral (box.horizontalUpper cut inside) rightModel -
          Sparse.rectangleIntegral (box.horizontalUpper cut inside) model) ^ 2) := Bounds.Square.add_sq_le_two _ _
    _ = 2 * (((Sparse.rectangleIntegral (box.horizontalLower cut inside) leftModel -
          Sparse.rectangleIntegral (box.horizontalLower cut inside) model) ^ 2 + (0 - 0 : Rational) ^ 2) +
        ((Sparse.rectangleIntegral (box.horizontalUpper cut inside) rightModel -
          Sparse.rectangleIntegral (box.horizontalUpper cut inside) model) ^ 2 + (0 - 0 : Rational) ^ 2)) := by ring1
    _ ≤ _ := paid
    _ = _ := by
      change 2 * (8 * (quarterRadius leftScale depth +
          quarterRadius scale depth) * ((box.xUpper - box.xLower) * (cut - box.yLower)) ^ 2 +
        8 * (quarterRadius rightScale depth + quarterRadius scale depth) *
          ((box.xUpper - box.xLower) * (box.yUpper - cut)) ^ 2) = _
      simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow]
      ring1

/-- Supplied parent and child geometric observations compare across their genuine horizontal box cut.

The same three integral families provide the quantitative payment. All
four geometric views are retained arguments; the joined view reads the
actual sum of the two child views at each depth. No programme, preparation,
head or output controller is reconstructed.
-/
def horizontal_geometric_equivalent
    (cut : Rational) (inside : box.yLower ≤ cut ∧ cut ≤ box.yUpper)
    {leftHorizontal leftVertical rightHorizontal rightVertical : Nat → Sparse Rational 2}
    {leftFamily : Family (box := box.horizontalLower cut inside) leftHorizontal leftVertical}
    {rightFamily : Family (box := box.horizontalUpper cut inside) rightHorizontal rightVertical}
    {leftScale rightScale : Rational} {leftProgram rightProgram : CachedProgram}
    (integrates : Integrates family integrand scale program)
    (left : Integrates leftFamily integrand leftScale leftProgram)
    (right : Integrates rightFamily integrand rightScale rightProgram)
    (whole leftView rightView joined : GeometricApproximation)
    (wholeSamples : ∀ depth, whole.sample depth = program.approximation.sample depth)
    (leftSamples : ∀ depth, leftView.sample depth = leftProgram.approximation.sample depth)
    (rightSamples : ∀ depth, rightView.sample depth = rightProgram.approximation.sample depth)
    (joinedSamples : ∀ depth, joined.sample depth = leftView.sample depth + rightView.sample depth) :
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed whole).name
      (PeriodMatrix.geometricNamed joined).name :=
  Comparison.geometricNamed_equivalent_of_samples_close whole joined
    (16 * ((scale + leftScale) * ((box.xUpper - box.xLower) * (cut - box.yLower)) ^ 2 +
      (scale + rightScale) * ((box.xUpper - box.xLower) * (box.yUpper - cut)) ^ 2))
    (Arithmetic.mul_nonneg_direct (by decide) (by
      have leftNonnegative := Arithmetic.add_le_add_direct integrates.nonnegative left.nonnegative
      have rightNonnegative := Arithmetic.add_le_add_direct integrates.nonnegative right.nonnegative
      rewrite [Fraction.Field.zero_add] at leftNonnegative rightNonnegative
      have sum := Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct leftNonnegative
          (Arithmetic.sq_nonneg_direct ((box.xUpper - box.xLower) * (cut - box.yLower))))
        (Arithmetic.mul_nonneg_direct rightNonnegative
          (Arithmetic.sq_nonneg_direct ((box.xUpper - box.xLower) * (box.yUpper - cut))))
      rewrite [Fraction.Field.zero_add] at sum
      exact sum)) (by
        intro depth
        rewrite [wholeSamples depth, joinedSamples depth, leftSamples depth, rightSamples depth]
        exact integrates.horizontal_sample_difference_le cut inside left right depth)

/-- A child family's moment error against the parent's actual curl model is paid on its own retained domain. -/
private theorem restricted_moment_error_le
    {child : Box} (refines : child.Refines box)
    {childHorizontal childVertical : Nat → Sparse Rational 2}
    {childFamily : Family (box := child) childHorizontal childVertical}
    {childScale : Rational} {childProgram : CachedProgram}
    (integrates : Integrates family integrand scale program)
    (actual : Integrates childFamily integrand childScale childProgram) (depth : Nat) :
    (Sparse.rectangleIntegral child
        (Sparse.sub (Sparse.derivative 0 (childVertical depth)) (Sparse.derivative 1 (childHorizontal depth))) -
      Sparse.rectangleIntegral child
        (Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth)))) ^ 2 ≤
      8 * (quarterRadius childScale depth + quarterRadius scale depth) *
        ((child.xUpper - child.xLower) * (child.yUpper - child.yLower)) ^ 2 := by
  have paid := actual.polynomial_error_le depth
    (Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth)))
    (quarterRadius scale depth)
    (fun point member => integrates.residual depth point (refines.contains member))
  rewrite [actual.sample_moment] at paid
  change (_ - _) ^ 2 + (0 - 0 : Rational) ^ 2 ≤ _ at paid
  exact (show (_ - _) ^ 2 = (_ - _) ^ 2 + (0 - 0 : Rational) ^ 2 by ring1).trans_le paid

/-- The exact geometric residual scale of four independently retained integral families.

Each term uses its own child box area and residual scale together with
the original parent scale. The ordered four-term budget is the finite
squared-sum payment; it introduces no programme, source or observation.
-/
@[expose] def quartersScale (scale : Rational) (childScale : Fin 4 → Rational) (quarters : Fin 4 → Box) : Rational :=
  32 * ((scale + childScale 0) *
      (((quarters 0).xUpper - (quarters 0).xLower) * ((quarters 0).yUpper - (quarters 0).yLower)) ^ 2 +
    (scale + childScale 1) *
      (((quarters 1).xUpper - (quarters 1).xLower) * ((quarters 1).yUpper - (quarters 1).yLower)) ^ 2 +
    (scale + childScale 2) *
      (((quarters 2).xUpper - (quarters 2).xLower) * ((quarters 2).yUpper - (quarters 2).yLower)) ^ 2 +
    (scale + childScale 3) *
      (((quarters 3).xUpper - (quarters 3).xLower) * ((quarters 3).yUpper - (quarters 3).yLower)) ^ 2)

/-- Nonnegative original residual scales make their exact four-child budget nonnegative. -/
private theorem quartersScale_nonnegative {scale : Rational} {childScale : Fin 4 → Rational}
    (quarters : Fin 4 → Box) (parent : 0 ≤ scale) (children : ∀ index, 0 ≤ childScale index) :
    0 ≤ quartersScale scale childScale quarters := by
  have term (index : Fin 4) : 0 ≤ (scale + childScale index) *
      (((quarters index).xUpper - (quarters index).xLower) *
        ((quarters index).yUpper - (quarters index).yLower)) ^ 2 := by
    have nonnegative := Arithmetic.add_le_add_direct parent (children index)
    rewrite [Fraction.Field.zero_add] at nonnegative
    exact Arithmetic.mul_nonneg_direct nonnegative (Arithmetic.sq_nonneg_direct _)
  have sum := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (term 0) (term 1)) (term 2)) (term 3)
  rewrite [Fraction.Field.zero_add, Fraction.Field.zero_add, Fraction.Field.zero_add] at sum
  exact Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 32) (by decide)) sum

/-- Four independent genuine integral families compare with their parent across two actual coordinate cuts.

The supplied boxes retain the original lower-left, lower-right, upper-left
and upper-right occurrences. Each family keeps its own coefficient model,
programme and scale. Exact polynomial moment subdivision and actual domain
restriction derive the complete finite-sample discrepancy; no common model
or assumed integral additivity is required.
-/
theorem quarters_sample_difference_le
    (xCut yCut : Rational)
    (xInside : box.xLower ≤ xCut ∧ xCut ≤ box.xUpper)
    (yInside : box.yLower ≤ yCut ∧ yCut ≤ box.yUpper)
    (quarters : Fin 4 → Box)
    (firstBox : quarters 0 = (box.verticalLeft xCut xInside).horizontalLower yCut yInside)
    (secondBox : quarters 1 = (box.verticalRight xCut xInside).horizontalLower yCut yInside)
    (thirdBox : quarters 2 = (box.verticalLeft xCut xInside).horizontalUpper yCut yInside)
    (fourthBox : quarters 3 = (box.verticalRight xCut xInside).horizontalUpper yCut yInside)
    {childHorizontal childVertical : Fin 4 → Nat → Sparse Rational 2}
    {childFamily : ∀ index, Family (box := quarters index) (childHorizontal index) (childVertical index)}
    {childScale : Fin 4 → Rational} {childProgram : Fin 4 → CachedProgram}
    (integrates : Integrates family integrand scale program)
    (children : ∀ index, Integrates (childFamily index) integrand (childScale index) (childProgram index))
    (depth : Nat) :
    Norm.Basic.normSq (program.approximation.sample depth -
      ((childProgram 0).approximation.sample depth + (childProgram 1).approximation.sample depth +
        (childProgram 2).approximation.sample depth + (childProgram 3).approximation.sample depth)) ≤
      quarterRadius
        (quartersScale scale childScale quarters) depth := by
  have firstRefines : (quarters 0).Refines box := by
    rewrite [firstBox]
    exact ((box.verticalLeft xCut xInside).horizontalLower_refines yCut yInside).trans
      (box.verticalLeft_refines xCut xInside)
  have secondRefines : (quarters 1).Refines box := by
    rewrite [secondBox]
    exact ((box.verticalRight xCut xInside).horizontalLower_refines yCut yInside).trans
      (box.verticalRight_refines xCut xInside)
  have thirdRefines : (quarters 2).Refines box := by
    rewrite [thirdBox]
    exact ((box.verticalLeft xCut xInside).horizontalUpper_refines yCut yInside).trans
      (box.verticalLeft_refines xCut xInside)
  have fourthRefines : (quarters 3).Refines box := by
    rewrite [fourthBox]
    exact ((box.verticalRight xCut xInside).horizontalUpper_refines yCut yInside).trans
      (box.verticalRight_refines xCut xInside)
  let model := Sparse.sub (Sparse.derivative 0 (vertical depth)) (Sparse.derivative 1 (horizontal depth))
  let childModel (index : Fin 4) := Sparse.sub (Sparse.derivative 0 (childVertical index depth))
    (Sparse.derivative 1 (childHorizontal index depth))
  let difference (index : Fin 4) := Sparse.rectangleIntegral (quarters index) (childModel index) -
    Sparse.rectangleIntegral (quarters index) model
  have firstBound := restricted_moment_error_le firstRefines integrates (children 0) depth
  have secondBound := restricted_moment_error_le secondRefines integrates (children 1) depth
  have thirdBound := restricted_moment_error_le thirdRefines integrates (children 2) depth
  have fourthBound := restricted_moment_error_le fourthRefines integrates (children 3) depth
  have partition := Sparse.rectangleIntegral_quarters box xCut yCut xInside yInside model
  rewrite [← firstBox, ← secondBox, ← thirdBox, ← fourthBox] at partition
  have firstPair := Bounds.Square.add_sq_le_two (difference 0) (difference 1)
  have secondPair := Bounds.Square.add_sq_le_two (difference 2) (difference 3)
  have four := (Bounds.Square.add_sq_le_two (difference 0 + difference 1)
    (difference 2 + difference 3)).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct firstPair secondPair)
      (by decide : (0 : Rational) ≤ 2))
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct firstBound secondBound)
      (Arithmetic.add_le_add_direct thirdBound fourthBound)) (by decide : (0 : Rational) ≤ 4)
  rewrite [integrates.sample_moment, (children 0).sample_moment, (children 1).sample_moment,
    (children 2).sample_moment, (children 3).sample_moment]
  change (Sparse.rectangleIntegral box model -
      (Sparse.rectangleIntegral (quarters 0) (childModel 0) +
        Sparse.rectangleIntegral (quarters 1) (childModel 1) +
        Sparse.rectangleIntegral (quarters 2) (childModel 2) +
        Sparse.rectangleIntegral (quarters 3) (childModel 3))) ^ 2 + (0 - (0 + 0 + 0 + 0) : Rational) ^ 2 ≤ _
  calc
    _ = ((difference 0 + difference 1) + (difference 2 + difference 3)) ^ 2 := by
      rewrite [partition]
      dsimp only [difference]
      ring1
    _ ≤ _ := four
    _ = 4 * (((difference 0) ^ 2 + (difference 1) ^ 2) +
      ((difference 2) ^ 2 + (difference 3) ^ 2)) := by ring1
    _ ≤ _ := paid
    _ = _ := by
      dsimp only [quartersScale]
      simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow]
      ring1

/-- Retained parent and four-child geometric views compare over their actual coordinate-cut partition.

Every family, programme, residual scale and child domain remains original.
The supplied joined view reads the ordered sum of the four retained child
views. The finite-sample estimate derives the operational comparison with
its original positive-request stopping procedure.
-/
def quarters_geometric_equivalent
    (xCut yCut : Rational)
    (xInside : box.xLower ≤ xCut ∧ xCut ≤ box.xUpper)
    (yInside : box.yLower ≤ yCut ∧ yCut ≤ box.yUpper)
    (quarters : Fin 4 → Box)
    (firstBox : quarters 0 = (box.verticalLeft xCut xInside).horizontalLower yCut yInside)
    (secondBox : quarters 1 = (box.verticalRight xCut xInside).horizontalLower yCut yInside)
    (thirdBox : quarters 2 = (box.verticalLeft xCut xInside).horizontalUpper yCut yInside)
    (fourthBox : quarters 3 = (box.verticalRight xCut xInside).horizontalUpper yCut yInside)
    {childHorizontal childVertical : Fin 4 → Nat → Sparse Rational 2}
    {childFamily : ∀ index, Family (box := quarters index) (childHorizontal index) (childVertical index)}
    {childScale : Fin 4 → Rational} {childProgram : Fin 4 → CachedProgram}
    (integrates : Integrates family integrand scale program)
    (children : ∀ index, Integrates (childFamily index) integrand (childScale index) (childProgram index))
    (whole joined : GeometricApproximation) (childViews : Fin 4 → GeometricApproximation)
    (wholeSamples : ∀ depth, whole.sample depth = program.approximation.sample depth)
    (childSamples : ∀ index depth, (childViews index).sample depth = (childProgram index).approximation.sample depth)
    (joinedSamples : ∀ depth, joined.sample depth = (childViews 0).sample depth + (childViews 1).sample depth +
      (childViews 2).sample depth + (childViews 3).sample depth) :
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed whole).name
      (PeriodMatrix.geometricNamed joined).name :=
  Comparison.geometricNamed_equivalent_of_samples_close whole joined
    (quartersScale scale childScale quarters)
    (quartersScale_nonnegative quarters integrates.nonnegative (fun index => (children index).nonnegative)) (by
        intro depth
        rewrite [wholeSamples depth, joinedSamples depth, childSamples 0 depth, childSamples 1 depth,
          childSamples 2 depth, childSamples 3 depth]
        exact integrates.quarters_sample_difference_le xCut yCut xInside yInside quarters
          firstBox secondBox thirdBox fourthBox children depth)

end Integrates

section Scalar

open Purelib.Polynomial

/-- Scale every same original four-side cache by a nonzero rational at its retained depth. -/
@[expose] def scale (original : Family (box := box) horizontal vertical) (factor : Rational) (nonzero : factor ≠ 0) :
    Family (box := box) (fun depth => Sparse.mul (Sparse.constant factor) (horizontal depth))
      (fun depth => Sparse.mul (Sparse.constant factor) (vertical depth)) :=
  fun depth => (original depth).scale factor nonzero

/-- Every scaled family occurrence retains all four exact scaled original side tables. -/
theorem scale_original (original : Family (box := box) horizontal vertical) (factor : Rational)
    (nonzero : factor ≠ 0) (depth : Nat) :
    ((original.scale factor nonzero) depth).bottom =
        Ascending.Rational.Basic.scale factor (original depth).bottom ∧
      ((original.scale factor nonzero) depth).right =
        Ascending.Rational.Basic.scale factor (original depth).right ∧
      ((original.scale factor nonzero) depth).top =
        Ascending.Rational.Basic.scale factor (original depth).top ∧
      ((original.scale factor nonzero) depth).left =
        Ascending.Rational.Basic.scale factor (original depth).left := ⟨rfl, rfl, rfl, rfl⟩

namespace Integrates

variable {family : Family (box := box) horizontal vertical}
    {integrand : Canonical → Rational} {curlScale : Rational} {program : CachedProgram}

/-- A nonzero real scalar transports the same actual programme samples and polynomial residual by its squared norm.

The family keeps its original four side tables under exact scalar scaling.
The programme is the existing CachedProgram.scale view of the same retained
stages, so no producer, moment, request or source observation is replayed.
Both its error allowance and the integrand residual acquire factor squared;
negative factors therefore preserve the original sign and payment separately.
-/
theorem scale (original : Integrates family integrand curlScale program) (factor : Rational) (nonzero : factor ≠ 0) :
    Integrates (family.scale factor nonzero) (fun point => factor * integrand point)
      (factor * factor * curlScale) (program.scale (⟨factor, 0⟩ : Canonical)) := by
  have squared : 0 ≤ factor * factor := by
    have square := Arithmetic.sq_nonneg_direct factor
    have identity : factor ^ 2 = factor * factor := by ring1
    exact identity ▸ square
  have norm : Canonical.normSq (⟨factor, 0⟩ : Canonical) = factor * factor := by
    change factor * factor + 0 * 0 = factor * factor
    ring1
  refine ⟨Arithmetic.mul_nonneg_direct squared original.nonnegative, ?_, ?_, ?_⟩
  · change factor * factor * curlScale ≤ Canonical.normSq (⟨factor, 0⟩ : Canonical) * program.errorScale
    rewrite [norm]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct original.scale_le squared
  · intro depth
    have saved := CachedProgram.scale_sample
      (⟨factor, 0⟩ : Canonical) program depth
    exact saved.trans ((congrArg (fun value => (⟨factor, 0⟩ : Canonical) * value) (original.sample depth)).trans
      ((family depth).scale_integral factor nonzero).symm)
  · intro depth point inside
    let environment := fun component : Fin 2 => if component.val = 0 then point.re else point.im
    have curl : (Sparse.sub
        (Sparse.derivative 0 (Sparse.mul (Sparse.constant factor) (vertical depth)))
        (Sparse.derivative 1 (Sparse.mul (Sparse.constant factor) (horizontal depth)))).eval environment =
        factor * (Sparse.sub (Sparse.derivative 0 (vertical depth))
          (Sparse.derivative 1 (horizontal depth))).eval environment := by
      rewrite [Sparse.eval_sub, Sparse.eval_partial_mul, Sparse.eval_partial_mul,
        Sparse.eval_partial_constant, Sparse.eval_partial_constant, Sparse.eval_constant, Sparse.eval_sub]
      ring1
    change (factor * integrand point - _) ^ 2 ≤ _
    rewrite [curl]
    have difference (first last : Rational) : (factor * first - factor * last) ^ 2 =
        (factor * factor) * (first - last) ^ 2 := by ring1
    rewrite [difference]
    have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct (original.residual depth point inside) squared
    have distribute (power : Rational) : factor * factor * (curlScale * power) =
        (factor * factor * curlScale) * power := by ring1
    exact paid.trans_eq (by
      rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      exact distribute _)

/-- Two independently retained programmes over one box and integrand compare their original output observations.

The supplied families, programmes, output heads and geometric views remain
independent. Their actual sample and residual laws supply the comparison;
no integral value or desired relation is assumed.
-/
def output_equivalent_ofObservations {otherHorizontal otherVertical : Nat → Sparse Rational 2}
    {otherFamily : Family (box := box) otherHorizontal otherVertical}
    {otherScale : Rational} {otherProgram : CachedProgram}
    (integrates : Integrates family integrand curlScale program)
    (other : Integrates otherFamily integrand otherScale otherProgram)
    (first second : CoherentNamed) (firstView secondView : GeometricApproximation)
    (firstOriginal : first = program.output) (secondOriginal : second = otherProgram.output)
    (firstViewOriginal : firstView = program.geometric) (secondViewOriginal : secondView = otherProgram.geometric)
    (firstCompared : Equivalence.NamedEquivalent first.name firstView.toApproximation.toNamed)
    (secondCompared : Equivalence.NamedEquivalent second.name secondView.toApproximation.toNamed)
    (_firstComparedOriginal : firstCompared =
      program.output_equivalent_geometric_ofObservations first firstView firstOriginal firstViewOriginal)
    (_secondComparedOriginal : secondCompared =
      otherProgram.output_equivalent_geometric_ofObservations second secondView secondOriginal secondViewOriginal) :
    Equivalence.NamedEquivalent first.name second.name := by
  have firstSamples (depth : Nat) : firstView.sample depth = program.approximation.sample depth := by
    rewrite [firstViewOriginal]
    rfl
  have secondSamples (depth : Nat) : secondView.sample depth = otherProgram.approximation.sample depth := by
    rewrite [secondViewOriginal]
    rfl
  exact firstCompared.trans
    ((integrates.geometric_equivalent other firstView secondView firstSamples secondSamples).trans secondCompared.symm)

end Integrates

end Scalar

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family
