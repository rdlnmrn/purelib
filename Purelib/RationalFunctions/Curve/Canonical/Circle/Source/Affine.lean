module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Quadratic
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Gaussian.Admission.Conjugate
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Matrix.Operational.Named
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.Integration.Program.Gaussian.Scale
import Purelib.Integration.Partition.Affine
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Tactic.Ring

/-!
# Original circle sources on arbitrary signed affine segments

The actual kernel pullback has positive denominator floor one and a genuine
finite ceiling depending on the supplied endpoint. Original affine-source
caches and reciprocal programs construct its admission for either sign and
for the zero-width segment, before any integral comparison is made.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Source

open Purelib.Approximation.Matrix.Operational

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Polynomial.Ascending.Rational

/-- The actual signed affine kernel pullback has genuine whole-cell quotient bounds at any rational endpoint. -/
theorem affine_bounds (endpoint : Rational) :
    RefinementProgram.RationalBounds (kernel.pullback (RationalPolynomial.affine 0 endpoint))
      1 (1 + endpoint ^ 2) (4 * endpoint ^ 2) := by
  refine ⟨by decide, Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct endpoint), ?_⟩
  intro time lower upper
  rewrite [RationalPolynomial.pullback_affine_denominator_eval, RationalPolynomial.pullback_affine_numerator_eval]
  have denominator : Evaluation.scalarEval (0 + endpoint * time) kernel.denominator =
      1 + (0 + endpoint * time) ^ 2 := by
    change 1 + (0 + endpoint * time) * (0 + (0 + endpoint * time) * (1 + (0 + endpoint * time) * 0)) = _
    ring1
  have numerator : Evaluation.scalarEval (0 + endpoint * time) kernel.numerator = 2 := by
    change 2 + (0 + endpoint * time) * 0 = 2
    ring1
  rewrite [denominator, numerator]
  have timeSquare := Arithmetic.pow_le_pow_direct lower upper 2
  rewrite [one_pow] at timeSquare
  have bounded : (0 + endpoint * time) ^ 2 ≤ endpoint ^ 2 :=
    (show (0 + endpoint * time) ^ 2 = endpoint ^ 2 * time ^ 2 by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct timeSquare (Arithmetic.sq_nonneg_direct endpoint)).trans_eq
        (Fraction.Field.mul_one_direct _))
  refine ⟨(show (1 : Rational) = 1 + 0 by decide).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl 1) (Arithmetic.sq_nonneg_direct _)),
    Arithmetic.add_le_add_direct (Basic.le_refl 1) bounded, ?_⟩
  exact (show (endpoint * 2) ^ 2 = 4 * endpoint ^ 2 by ring1).trans_le (Basic.le_refl _)

/-- Construct the original affine parameter, pulled quotient and source once at the signed endpoint. -/
def affine (endpoint : Rational) :
    RefinementProgram.AffineSource kernel (⟨0, endpoint⟩ : Partition.Interval)
      1 (1 + endpoint ^ 2) (4 * endpoint ^ 2) :=
  RefinementProgram.AffineSource.ofInterval kernel ⟨0, endpoint⟩ 1 (1 + endpoint ^ 2) (4 * endpoint ^ 2) (by
    change RefinementProgram.RationalBounds (kernel.pullback (RationalPolynomial.affine 0 (endpoint - 0))) _ _ _
    rewrite [show endpoint - 0 = endpoint by ring1]
    exact affine_bounds endpoint)

/-- The retained original signed affine source admits its genuine kernel coefficient throughout the unit cell. -/
theorem affine_admits (endpoint : Rational)
    (source : RefinementProgram.AffineSource kernel (⟨0, endpoint⟩ : Partition.Interval)
      1 (1 + endpoint ^ 2) (4 * endpoint ^ 2)) :
    source.program.Admits (fun time =>
      (⟨endpoint, 0⟩ : Canonical) * kernel.eval (Cast.Path.ofCoordinate (endpoint * time))) := by
  apply (source.admits (fun _ _ _ => kernel_defined _)).congr
  intro time _ _
  change (⟨endpoint - 0, 0⟩ : Canonical) * kernel.eval ⟨0 + (endpoint - 0) * time, 0⟩ = _
  rewrite [show endpoint - 0 = endpoint by ring1, Fraction.Field.zero_add]
  rfl

/-- The same supplied scaled program admits the genuine imaginary signed circle coefficient.

Scaling retains its own actual model cells and norm-one allowance payment;
constructor provenance identifies that supplied program without rebuilding it.
-/
theorem affine_imaginary_admits (endpoint : Rational)
    (source : RefinementProgram.AffineSource kernel (⟨0, endpoint⟩ : Partition.Interval)
      1 (1 + endpoint ^ 2) (4 * endpoint ^ 2))
    (scaled : RefinementProgram) (scaled_eq : scaled = source.program.scale (⟨0, 1⟩ : Canonical)) :
    scaled.Admits (fun time => (⟨0, endpoint *
      (kernel.eval (Cast.Path.ofCoordinate (endpoint * time))).re⟩ : Canonical)) := by
  have actual := (affine_admits endpoint source).scale (⟨0, 1⟩ : Canonical)
  rewrite [← scaled_eq] at actual
  apply actual.congr
  intro time _ _
  rewrite [kernel_eval]
  apply Gaussian.Basic.ext <;>
    dsimp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, RationalEmbedding.PolynomialEmbedding.coordinate]
  · ring1
  · ring1

/-- Every original signed affine circle interval has an explicit genuine denominator ceiling and numerator budget.

The bound uses the actual initial coordinate and signed width. It applies
to both orientations and the collapsed interval, with denominator floor one
at every original unit-cell point.
-/
theorem interval_bounds (first last : Rational) :
    RefinementProgram.RationalBounds (kernel.pullback
      (RationalPolynomial.affine first (last - first)))
        1 (1 + 2 * (first ^ 2 + (last - first) ^ 2)) (4 * (last - first) ^ 2) := by
  refine ⟨by decide, Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _), ?_⟩
  intro time lower upper
  rewrite [RationalPolynomial.pullback_affine_denominator_eval, RationalPolynomial.pullback_affine_numerator_eval]
  have denominator : Evaluation.scalarEval (first + (last - first) * time) kernel.denominator =
      1 + (first + (last - first) * time) ^ 2 := by
    change 1 + (first + (last - first) * time) *
      (0 + (first + (last - first) * time) * (1 + (first + (last - first) * time) * 0)) = _
    ring1
  have numerator : Evaluation.scalarEval (first + (last - first) * time) kernel.numerator = 2 := by
    change 2 + (first + (last - first) * time) * 0 = 2
    ring1
  rewrite [denominator, numerator]
  have timeSquare := Arithmetic.pow_le_pow_direct lower upper 2
  rewrite [one_pow] at timeSquare
  have widthSquare : ((last - first) * time) ^ 2 ≤ (last - first) ^ 2 :=
    (show ((last - first) * time) ^ 2 = (last - first) ^ 2 * time ^ 2 by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct timeSquare (Arithmetic.sq_nonneg_direct _)).trans_eq (by ring1))
  have pointSquare : (first + (last - first) * time) ^ 2 ≤ 2 * (first ^ 2 + (last - first) ^ 2) :=
    (Bounds.Square.add_sq_le_two _ _).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (Basic.le_refl _) widthSquare) (by decide))
  exact ⟨(show (1 : Rational) = 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct _)),
    Arithmetic.add_le_add_direct (Basic.le_refl _) pointSquare,
    (show ((last - first) * 2) ^ 2 = 4 * (last - first) ^ 2 by ring1).le⟩

/-- Construct the original parameter, quotient pullback and reciprocal program once for a signed circle interval. -/
def interval (first last : Rational) :
    RefinementProgram.AffineSource kernel (⟨first, last⟩ : Partition.Interval)
      1 (1 + 2 * (first ^ 2 + (last - first) ^ 2)) (4 * (last - first) ^ 2) :=
  RefinementProgram.AffineSource.ofInterval kernel ⟨first, last⟩
    1 (1 + 2 * (first ^ 2 + (last - first) ^ 2)) (4 * (last - first) ^ 2) (interval_bounds first last)

/-- A nonzero original circle base admits the same actual signed kernel source on its retained preparation.

The original source program, affine expression and bounds are unchanged.
The actual base-circle differential pullback supplies both domains and its
angular coefficient throughout a genuine enclosing rational interval.
Signed or coincident source endpoints require no inverse or replacement
program and retain their own original preparation.
-/
theorem interval_admits_base (base : Canonical) (baseNonzero : base ≠ 0)
    (first last lower upper numeratorBound : Rational)
    (source : RefinementProgram.AffineSource kernel (⟨first, last⟩ : Partition.Interval)
      lower upper numeratorBound)
    (prepared : Prepared (circle base) first last) :
    source.program.Admits (prepared.turningCoefficient 1) := by
  let interval : Interval.Bounds := ⟨min first last, max first last,
    (Basic.min_le_left first last).trans (Basic.le_max_left first last)⟩
  have initial : interval.Contains first := ⟨Basic.min_le_left first last, Basic.le_max_left first last⟩
  have terminal : interval.Contains last := ⟨Basic.min_le_right first last, Basic.le_max_right first last⟩
  exact (pullback base baseNonzero prepared interval).affineSource_admitted ⟨first, last⟩ initial terminal
    prepared lower upper numeratorBound source

/-- The actual affine source admits the original circle preparation's genuine normalized angular coefficient.

The supplied original curve differential remains in that same preparation.
Its exact quotient-rule turning law identifies the source integrand; the
source program and every original model cell are retained unchanged.
-/
theorem interval_admits (first last lower upper numeratorBound : Rational)
    (source : RefinementProgram.AffineSource kernel (⟨first, last⟩ : Partition.Interval)
      lower upper numeratorBound)
    (prepared : Prepared (circle 1) first last) :
    source.program.Admits (prepared.turningCoefficient 1) :=
  interval_admits_base 1 (by decide) first last lower upper numeratorBound source prepared

/-- Restricting the whole signed circle coefficient gives the same actual physical circle preparation coefficient.

The original preparation keeps the two signed physical endpoint indices and
its genuine differential. The equality follows from the actual circle
quotient-rule tangent and scalar affine composition, including zero width.
-/
theorem affine_restriction_coefficient (endpoint first last time : Rational)
    (prepared : Prepared (circle 1) (endpoint * first) (endpoint * last)) :
    ((⟨endpoint, 0⟩ : Canonical) *
        kernel.eval (Cast.Path.ofCoordinate (endpoint * (first + (last - first) * time)))) *
          (⟨last - first, 0⟩ : Canonical) = prepared.turningCoefficient 1 time := by
  have point : endpoint * (first + (last - first) * time) =
      endpoint * first + (endpoint * last - endpoint * first) * time := by ring1
  have physical := turning_pullback 1 (by decide) prepared.differential
    (endpoint * first + (endpoint * last - endpoint * first) * time)
  rewrite [kernel_eval, point]
  change ((⟨endpoint, 0⟩ : Canonical) * (⟨2 / (1 + _ ^ 2), 0⟩ : Canonical)) *
      (⟨last - first, 0⟩ : Canonical) = (⟨(endpoint * last - endpoint * first) * _, 0⟩ : Canonical)
  dsimp only [Prepared.position, Prepared.tangent]
  rewrite [physical]
  apply Gaussian.Basic.ext <;>
    dsimp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- The actual retained half-scaled kernel source admits its scalar ratio coefficient.

The original affine source supplies genuine denominator bounds and its
admitted pullback. Global kernel evaluation and the actual scale equation
identify the supplied program without constructing a circle preparation,
program, output or observation. Both orientations and zero width are allowed.
-/
theorem interval_half_admits_ofSource (first last lower upper numeratorBound : Rational)
    (source : RefinementProgram.AffineSource kernel (⟨first, last⟩ : Partition.Interval)
      lower upper numeratorBound)
    (scaled : RefinementProgram)
    (scaled_original : scaled = source.program.scale (⟨1 / 2, 0⟩ : Canonical)) :
    scaled.Admits (fun time =>
      (⟨(last - first) / (1 + (first + (last - first) * time) ^ 2), 0⟩ : Canonical)) := by
  have actual := (source.admits (fun _ _ _ => kernel_defined _)).scale (⟨1 / 2, 0⟩ : Canonical)
  rewrite [← scaled_original] at actual
  apply actual.congr
  intro time _ _
  change (⟨1 / 2, 0⟩ : Canonical) * ((⟨last - first, 0⟩ : Canonical) *
    kernel.eval (Cast.Path.ofCoordinate (first + (last - first) * time))) = _
  rewrite [kernel_eval]
  apply Gaussian.Basic.ext
  · change (1 / 2) * ((last - first) * (2 / (1 + (first + (last - first) * time) ^ 2)) - 0 * 0) -
      0 * ((last - first) * 0 + 0 * _) = _
    calc
      _ = ((1 / 2 : Rational) * 2) * ((last - first) /
          (1 + (first + (last - first) * time) ^ 2)) := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = _ := by rewrite [show (1 / 2 : Rational) * 2 = 1 by decide, Fraction.Field.one_mul]; rfl
  · change (1 / 2) * ((last - first) * 0 + 0 * _) + 0 * _ = 0
    ring1

/-- Adopt an actual supplied half-scaled interval program as the genuine scalar ratio kernel.

The same original interval source and circle preparation supply their true
angular admission. The retained scaled program keeps its actual cells and
allowances, with the original scale equation identifying them. No output,
integral, period or geometric count relation is supplied.
-/
theorem interval_half_admits (first last lower upper numeratorBound : Rational)
    (source : RefinementProgram.AffineSource kernel (⟨first, last⟩ : Partition.Interval)
      lower upper numeratorBound)
    (prepared : Prepared (circle 1) first last)
    (scaled : RefinementProgram)
    (scaled_original : scaled = source.program.scale (⟨1 / 2, 0⟩ : Canonical)) :
    scaled.Admits (fun time =>
      (⟨(last - first) / (1 + (first + (last - first) * time) ^ 2), 0⟩ : Canonical)) := by
  have actual := (interval_admits first last lower upper numeratorBound source prepared).scale
    (⟨1 / 2, 0⟩ : Canonical)
  rewrite [← scaled_original] at actual
  apply actual.congr
  intro time _ _
  have physical := turning_pullback 1 (by decide) prepared.differential (first + (last - first) * time)
  dsimp only [Prepared.turningCoefficient,
    Prepared.position, Prepared.tangent]
  rewrite [physical]
  apply Gaussian.Basic.ext
  · change (1 / 2) * ((last - first) * (2 / (1 + (first + (last - first) * time) ^ 2))) - 0 * 0 = _
    calc
      _ = ((1 / 2 : Rational) * 2) * ((last - first) /
          (1 + (first + (last - first) * time) ^ 2)) := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = _ := by rewrite [show (1 / 2 : Rational) * 2 = 1 by decide, Fraction.Field.one_mul]; rfl
  · change (1 / 2) * 0 + 0 * _ = 0
    ring1

section ImaginaryIntervals

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Original complex-source observations compare directly to a genuine retained signed circle-kernel interval.

The actual AffineSource constructor and globally defined circle kernel
supply the target admission internally. The original imaginary coefficient
chain, map endpoints and C1 bounds compare both sources through one common
reference primitive. All supplied streams, target head and completed
controller remain retained; no angular target or output is constructed.
-/
def interval_imaginary_outputs_ofObservations {source reference : RefinementProgram}
    {coefficient : Rational → Canonical} (sourceAdmitted : source.Admits coefficient)
    (referenceAdmitted : reference.Admits (fun time => kernel.eval (Cast.Path.ofCoordinate time)))
    (map tangent : Rational → Rational) (first last : Rational)
    (initial : map 0 = first) (terminal : map 1 = last)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1)
    (tangentBound displacementBound remainderBound : Rational)
    (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound)
    (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
    (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4)
    (chain : ∀ time, 0 ≤ time → time ≤ 1 → (⟨(coefficient time).im, 0⟩ : Canonical) =
      kernel.eval (Cast.Path.ofCoordinate (map time)) * (⟨tangent time, 0⟩ : Canonical))
    (lower upper numeratorBound : Rational)
    (target : RefinementProgram.AffineSource kernel ⟨first, last⟩ lower upper numeratorBound)
    (sourceGeometric targetGeometric projected : GeometricApproximation) (targetOutput : CoherentNamed)
    (sourceOriginal : sourceGeometric = source.geometric)
    (targetOriginal : targetGeometric = target.program.geometric)
    (projectionOriginal : projected = (GeometricApproximation.exact Constants.inverseTwoI).mul
      (sourceGeometric.sub sourceGeometric.conj)) (targetOutputOriginal : targetOutput = target.program.output)
    (targetComparison : Equivalence.NamedEquivalent targetOutput.name
      (Named.geometricNamed targetGeometric).name)
    (targetComparisonOriginal : targetComparison = Program.Comparison.output_equivalent_geometric_ofObservations
      target.program targetOutput targetGeometric targetOutputOriginal targetOriginal) :
    Equivalence.NamedEquivalent (Named.geometricNamed projected).name targetOutput.name := by
  let linear (time : Rational) := first + (last - first) * time
  have firstInside := inside 0 (by decide) (by decide)
  have lastInside := inside 1 (by decide) (by decide)
  rewrite [initial] at firstInside
  rewrite [terminal] at lastInside
  have linearInside (time : Rational) (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
      0 ≤ linear time ∧ linear time ≤ 1 := by
    have original := Geometry.Rational.Box.coordinate_between
      (lower := 0) (upper := 1) (first := first) (last := last) firstInside lastInside ⟨timeLower, timeUpper⟩
    exact Eq.mp (congrArg (fun value : Rational => 0 ≤ value ∧ value ≤ 1)
      (show first + time * (last - first) = linear time by dsimp only [linear]; ring1)) original
  have linearInitial : map 0 = linear 0 := initial.trans (by dsimp only [linear]; ring1)
  have linearTerminal : map 1 = linear 1 := terminal.trans (by dsimp only [linear]; ring1)
  have linearDisplacement (x y : Rational) (_ : 0 ≤ x) (_ : x ≤ 1) (_ : 0 ≤ y) (_ : y ≤ 1) :
      (linear x - linear y) ^ 2 ≤ (last - first) ^ 2 * (x - y) ^ 2 := by
    exact (show (linear x - linear y) ^ 2 = (last - first) ^ 2 * (x - y) ^ 2 by
      dsimp only [linear]; ring1).trans_le (Basic.le_refl _)
  have linearRemainder (x y : Rational) (_ : 0 ≤ x) (_ : x ≤ 1) (_ : 0 ≤ y) (_ : y ≤ 1) :
      (linear x - linear y - (last - first) * (x - y)) ^ 2 ≤ 0 * (x - y) ^ 4 := by
    exact (show (linear x - linear y - (last - first) * (x - y)) ^ 2 = 0 * (x - y) ^ 4 by
      dsimp only [linear]; ring1).trans_le (Basic.le_refl _)
  have tangentNonnegative := (Arithmetic.sq_nonneg_direct _).trans (tangent_le 0 (by decide) (by decide))
  have remainderNonnegative : 0 ≤ remainderBound := by
    have original := remainder 1 0 (by decide) (by decide) (by decide) (by decide)
    rewrite [show (1 - 0 : Rational) ^ 4 = 1 by decide, Fraction.Field.mul_one_direct] at original
    exact (Arithmetic.sq_nonneg_direct _).trans original
  have targetAdmitted : target.program.Admits (fun time =>
      (⟨last - first, 0⟩ : Canonical) * kernel.eval (Cast.Path.ofCoordinate (linear time))) :=
    target.admits (fun _ _ _ => kernel_defined _)
  have targetChain (time : Rational) (_ : 0 ≤ time) (_ : time ≤ 1) :
      (⟨last - first, 0⟩ : Canonical) * kernel.eval (Cast.Path.ofCoordinate (linear time)) =
        kernel.eval (Cast.Path.ofCoordinate (linear time)) * (⟨last - first, 0⟩ : Canonical) :=
    Gaussian.Basic.mul_comm _ _
  exact RefinementProgram.Admits.imaginary_pair_outputs_ofObservations
    (source := source) (target := target.program) (reference := reference) (first := coefficient)
    (second := fun time => (⟨last - first, 0⟩ : Canonical) * kernel.eval (Cast.Path.ofCoordinate (linear time)))
    (referenceCoefficient := fun time => kernel.eval (Cast.Path.ofCoordinate time))
    sourceAdmitted targetAdmitted map tangent linear (fun _ => last - first)
    linearInitial linearTerminal inside linearInside tangentBound displacementBound remainderBound
    ((last - first) ^ 2) ((last - first) ^ 2) 0 tangentNonnegative remainderNonnegative
    (Arithmetic.sq_nonneg_direct _) (by decide) tangent_le (fun _ _ _ => Basic.le_refl _)
    displacement linearDisplacement remainder linearRemainder chain
    targetChain referenceAdmitted
    sourceGeometric targetGeometric projected targetOutput sourceOriginal targetOriginal projectionOriginal
    targetOutputOriginal targetComparison targetComparisonOriginal

end ImaginaryIntervals

/-- The original positive-parameter circle kernel has genuine signed affine-interval quotient bounds. -/
theorem quadratic_interval_bounds {parameter : Rational} (positive : 0 < parameter) (first last : Rational) :
    RefinementProgram.RationalBounds ((quadraticKernel parameter).pullback
      (RationalPolynomial.affine first (last - first)))
      1 (1 + 2 * parameter * (first ^ 2 + (last - first) ^ 2)) (4 * (last - first) ^ 2) := by
  refine ⟨by decide, Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _), ?_⟩
  intro time lower upper
  rewrite [RationalPolynomial.pullback_affine_denominator_eval, RationalPolynomial.pullback_affine_numerator_eval]
  have denominator : Evaluation.scalarEval (first + (last - first) * time)
      (quadraticKernel parameter).denominator = 1 + parameter * (first + (last - first) * time) ^ 2 := by
    change 1 + (first + (last - first) * time) *
      (0 + (first + (last - first) * time) * (parameter + (first + (last - first) * time) * 0)) = _
    ring1
  have numerator : Evaluation.scalarEval (first + (last - first) * time)
      (quadraticKernel parameter).numerator = 2 := by
    change 2 + (first + (last - first) * time) * 0 = 2
    ring1
  rewrite [denominator, numerator]
  have timeSquare := Arithmetic.pow_le_pow_direct lower upper 2
  rewrite [one_pow] at timeSquare
  have widthSquare : ((last - first) * time) ^ 2 ≤ (last - first) ^ 2 :=
    (show ((last - first) * time) ^ 2 = (last - first) ^ 2 * time ^ 2 by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct timeSquare (Arithmetic.sq_nonneg_direct _)).trans_eq (by ring1))
  have pointSquare : (first + (last - first) * time) ^ 2 ≤ 2 * (first ^ 2 + (last - first) ^ 2) :=
    (Bounds.Square.add_sq_le_two _ _).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (Basic.le_refl _) widthSquare) (by decide))
  refine ⟨(show (1 : Rational) = 1 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl 1)
      (Arithmetic.mul_nonneg_direct positive.le (Arithmetic.sq_nonneg_direct _))), ?_, ?_⟩
  · exact (Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct pointSquare positive.le)).trans_eq (by ring1)
  · exact (show ((last - first) * 2) ^ 2 = 4 * (last - first) ^ 2 by ring1).le

/-- Construct the same original affine-source owner on an arbitrary positive quadratic kernel.

The original signed interval, pulled coefficient tables and reciprocal
programme are retained once. The true denominator floor and finite ceiling
are derived from the actual kernel; no period or source value is assigned.
-/
def quadraticInterval (parameter : Rational) (positive : 0 < parameter) (first last : Rational) :
    RefinementProgram.AffineSource (quadraticKernel parameter) (⟨first, last⟩ : Partition.Interval)
      1 (1 + 2 * parameter * (first ^ 2 + (last - first) ^ 2)) (4 * (last - first) ^ 2) :=
  RefinementProgram.AffineSource.ofInterval (quadraticKernel parameter) ⟨first, last⟩
    1 (1 + 2 * parameter * (first ^ 2 + (last - first) ^ 2)) (4 * (last - first) ^ 2)
    (quadratic_interval_bounds positive first last)

/-- A supplied signed affine source admits the genuine same-parameter quadratic-circle coefficient. -/
theorem quadratic_interval_admits {parameter : Rational} (positive : 0 < parameter)
    (first last lower upper numeratorBound : Rational)
    (source : RefinementProgram.AffineSource (quadraticKernel parameter) (⟨first, last⟩ : Partition.Interval)
      lower upper numeratorBound) (prepared : Prepared (quadratic parameter) first last) :
    source.program.Admits (prepared.turningCoefficient parameter) := by
  let interval : Interval.Bounds := ⟨min first last, max first last,
    (Basic.min_le_left first last).trans (Basic.le_max_left first last)⟩
  exact (quadratic_pullback positive prepared interval).affineSource_admitted ⟨first, last⟩
    ⟨Basic.min_le_left first last, Basic.le_max_left first last⟩
    ⟨Basic.min_le_right first last, Basic.le_max_right first last⟩ prepared lower upper numeratorBound source

/-- Scaling the retained interval programme by one half gives the actual slope-kernel coefficient. -/
theorem quadratic_interval_half_admits {parameter : Rational} (positive : 0 < parameter)
    (first last lower upper numeratorBound : Rational)
    (source : RefinementProgram.AffineSource (quadraticKernel parameter) (⟨first, last⟩ : Partition.Interval)
      lower upper numeratorBound) (scaled : RefinementProgram)
    (scaled_original : scaled = source.program.scale (⟨1 / 2, 0⟩ : Canonical)) :
    scaled.Admits (fun time => (⟨(last - first) /
      (1 + parameter * (first + (last - first) * time) ^ 2), 0⟩ : Canonical)) := by
  have actual := (source.admits (fun _ _ _ => quadraticKernel_defined positive _)).scale (⟨1 / 2, 0⟩ : Canonical)
  rewrite [← scaled_original] at actual
  apply actual.congr
  intro time _ _
  change (⟨1 / 2, 0⟩ : Canonical) * ((⟨last - first, 0⟩ : Canonical) *
    (quadraticKernel parameter).eval (Cast.Path.ofCoordinate (first + (last - first) * time))) = _
  rewrite [quadraticKernel_eval positive]
  apply Gaussian.Basic.ext
  · change (1 / 2 : Rational) * ((last - first) * (2 / _) - 0 * 0) - 0 * _ = _
    calc
      _ = ((1 / 2 : Rational) * 2) * ((last - first) /
          (1 + parameter * (first + (last - first) * time) ^ 2)) := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = _ := by rewrite [show (1 / 2 : Rational) * 2 = 1 by decide, Fraction.Field.one_mul]; rfl
  · change (1 / 2 : Rational) * ((last - first) * 0 + 0 * _) + 0 * _ = 0
    ring1

/-- At parameter one the complete new signed affine source is the original interval factory value. -/
theorem quadraticInterval_one (positive : (0 : Rational) < 1) (first last : Rational) :
    HEq (quadraticInterval 1 positive first last) (interval first last) := by
  have factory (left right : Rational) (same : left = right)
      (firstBounds : RefinementProgram.RationalBounds
        (kernel.pullback (RationalPolynomial.affine first (last - first))) 1 left (4 * (last - first) ^ 2))
      (lastBounds : RefinementProgram.RationalBounds
        (kernel.pullback (RationalPolynomial.affine first (last - first))) 1 right (4 * (last - first) ^ 2)) :
      HEq (RefinementProgram.AffineSource.ofInterval kernel ⟨first, last⟩ 1 left
        (4 * (last - first) ^ 2) firstBounds)
        (RefinementProgram.AffineSource.ofInterval kernel ⟨first, last⟩ 1 right
          (4 * (last - first) ^ 2) lastBounds) := by
    cases same
    exact HEq.rfl
  exact factory _ _ (by ring1) (quadratic_interval_bounds positive first last) (interval_bounds first last)

end Purelib.RationalFunctions.Curve.Canonical.Circle.Source
