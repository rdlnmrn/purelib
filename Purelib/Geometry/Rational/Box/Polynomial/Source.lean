module

public import Purelib.Geometry.Rational.Box.Polynomial.Green
public import Purelib.Integration.Polynomial.Gaussian.Segment.Rational
import Purelib.Integration.Polynomial.Gaussian.Partition.Source
import Purelib.Integration.Polynomial.Gaussian.Cell.Bounds
import Purelib.Integration.Polynomial.Gaussian.Segment.Basic
public import Purelib.CCL.Progressive.IntegrationPrograms
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-!
# Original polynomial Green boundaries as admitted finite sources

Each same cached side table supplies an actual original polynomial source
segment. Its original endpoints keep the positive boundary order, including
descending top and left coordinates. Whole-cell readbacks identify the
actual coefficient with that same side's original plane point. The existing
partition programs therefore sample the actual original Green boundary.
-/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Segment.Basic (PolynomialSegment)
open Purelib.CCL.Progressive

variable {box : Box} {horizontal vertical : Sparse Rational 2}

/-- The actual original lower-side table supplies the original increasing-abscissa source segment. -/
@[expose] def bottomSource (boundary : PolynomialBoundary box horizontal vertical) : PolynomialSegment :=
  PolynomialSegment.ofRationalInterval boundary.bottom ⟨box.xLower, 0⟩ ⟨box.xUpper, 0⟩

/-- The actual original right-side table supplies the original increasing-ordinate source segment. -/
@[expose] def rightSource (boundary : PolynomialBoundary box horizontal vertical) : PolynomialSegment :=
  PolynomialSegment.ofRationalInterval boundary.right ⟨box.yLower, 0⟩ ⟨box.yUpper, 0⟩

/-- The actual original upper-side table supplies the original descending-abscissa source segment. -/
@[expose] def topSource (boundary : PolynomialBoundary box horizontal vertical) : PolynomialSegment :=
  PolynomialSegment.ofRationalInterval boundary.top ⟨box.xUpper, 0⟩ ⟨box.xLower, 0⟩

/-- The actual original left-side table supplies the original descending-ordinate source segment. -/
@[expose] def leftSource (boundary : PolynomialBoundary box horizontal vertical) : PolynomialSegment :=
  PolynomialSegment.ofRationalInterval boundary.left ⟨box.yUpper, 0⟩ ⟨box.yLower, 0⟩

/-- Each lower-source coefficient reads the original horizontal component at its actual lower-side point. -/
theorem bottomSource_eval (boundary : PolynomialBoundary box horizontal vertical) (parameter : Rational) :
    Evaluation.eval boundary.bottomSource.polynomial ⟨parameter, 0⟩ =
      ⟨horizontal.eval (fun component =>
        if component.val = 0 then box.xLower + parameter * (box.xUpper - box.xLower) else box.yLower), 0⟩ := by
  dsimp only [bottomSource]
  rewrite [PolynomialSegment.ofRationalInterval_eval_real]
  exact boundary.bottom_eval _

/-- Every actual right-source coefficient reads the original vertical component at its same affine right-side point. -/
theorem rightSource_eval (boundary : PolynomialBoundary box horizontal vertical) (parameter : Rational) :
    Evaluation.eval boundary.rightSource.polynomial ⟨parameter, 0⟩ =
      ⟨vertical.eval (fun component =>
        if component.val = 0 then box.xUpper else box.yLower + parameter * (box.yUpper - box.yLower)), 0⟩ := by
  dsimp only [rightSource]
  rewrite [PolynomialSegment.ofRationalInterval_eval_real]
  exact boundary.right_eval _

/-- Every actual upper-source coefficient reads the original horizontal component at its same descending side point. -/
theorem topSource_eval (boundary : PolynomialBoundary box horizontal vertical) (parameter : Rational) :
    Evaluation.eval boundary.topSource.polynomial ⟨parameter, 0⟩ =
      ⟨horizontal.eval (fun component =>
        if component.val = 0 then box.xUpper + parameter * (box.xLower - box.xUpper) else box.yUpper), 0⟩ := by
  dsimp only [topSource]
  rewrite [PolynomialSegment.ofRationalInterval_eval_real]
  exact boundary.top_eval _

/-- Every actual left-source coefficient reads the original vertical component at its same descending side point. -/
theorem leftSource_eval (boundary : PolynomialBoundary box horizontal vertical) (parameter : Rational) :
    Evaluation.eval boundary.leftSource.polynomial ⟨parameter, 0⟩ =
      ⟨vertical.eval (fun component =>
        if component.val = 0 then box.xLower else box.yUpper + parameter * (box.yLower - box.yUpper)), 0⟩ := by
  dsimp only [leftSource]
  rewrite [PolynomialSegment.ofRationalInterval_eval_real]
  exact boundary.left_eval _

/-- Retain the four actual original side source occurrences in their original positive boundary order. -/
@[expose] def source (boundary : PolynomialBoundary box horizontal vertical) : Partition.Source.PolynomialPath :=
  [boundary.bottomSource, boundary.rightSource, boundary.topSource, boundary.leftSource]

/-- The actual original source sum equals the same retained original four-side integral, including both reversals. -/
theorem source_sample (boundary : PolynomialBoundary box horizontal vertical) :
    Partition.Source.sourceSample boundary.source = boundary.integral := by
  dsimp only [source, Partition.Source.sourceSample, bottomSource, rightSource, topSource, leftSource]
  rewrite [PolynomialSegment.ofRationalInterval_sample, PolynomialSegment.ofRationalInterval_sample,
    PolynomialSegment.ofRationalInterval_sample, PolynomialSegment.ofRationalInterval_sample]
  dsimp only [integral]
  ring1

/-- Compile a supplied original partition policy against those same actual cached side sources. -/
@[expose] def program (boundary : PolynomialBoundary box horizontal vertical)
    (policy : IntegrationPrograms.PartitionPolicy boundary.source) :=
  let original := boundary.source
  IntegrationPrograms.polynomialProgram original policy

/-- Every actual stage of the original source program samples the same original oriented Green boundary integral. -/
theorem program_sample (boundary : PolynomialBoundary box horizontal vertical)
    (policy : IntegrationPrograms.PartitionPolicy boundary.source) (stage : Nat) :
    (boundary.program policy).approximation.sample stage = boundary.integral :=
  (IntegrationPrograms.polynomialProgram_sample boundary.source policy stage).trans boundary.source_sample

/-- The same actual finite source program samples the exact original polynomial curl moment on its retained box.

The original source's actual coefficient tables and ordered side intervals
supply its samples. Original coefficient Green, rather than a winding or
Euler assignment, identifies that sample with the displayed curl moment.
-/
theorem program_green (boundary : PolynomialBoundary box horizontal vertical)
    (policy : IntegrationPrograms.PartitionPolicy boundary.source) (stage : Nat) :
    (boundary.program policy).approximation.sample stage =
      (⟨Sparse.rectangleIntegral box
        (Sparse.sub (Sparse.derivative 0 vertical) (Sparse.derivative 1 horizontal)), 0⟩ : Canonical) :=
  (boundary.program_sample policy stage).trans boundary.green

section Sewing

variable {otherBox : Box} {otherHorizontal otherVertical : Sparse Rational 2}

/-- Opposite genuine displaced coefficients cancel the two retained right/top source samples.

Both original box and coefficient owners remain in the supplied boundary
caches. Their actual increasing right and descending top parameters give
the signed displacements in the scalar premise. The conclusion follows
from finite coefficient integration on those same original source cells.
-/
theorem right_top_samples_cancel (first : PolynomialBoundary box horizontal vertical)
    (second : PolynomialBoundary otherBox otherHorizontal otherVertical)
    (opposite : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      (box.yUpper - box.yLower) * vertical.eval (fun component =>
        if component.val = 0 then box.xUpper else box.yLower + parameter * (box.yUpper - box.yLower)) +
      (otherBox.xLower - otherBox.xUpper) * otherHorizontal.eval (fun component =>
        if component.val = 0 then otherBox.xUpper + parameter * (otherBox.xLower - otherBox.xUpper)
        else otherBox.yUpper) = 0) :
    first.rightSource.integralSample + second.topSource.integralSample = 0 := by
  apply first.rightSource.model.integralSample_add_eq_zero_of_displaced_coefficient second.topSource.model
  intro parameter lower upper
  change ((⟨box.yUpper, 0⟩ : Canonical) - ⟨box.yLower, 0⟩) *
      Evaluation.eval first.rightSource.polynomial ⟨parameter, 0⟩ +
    ((⟨otherBox.xLower, 0⟩ : Canonical) - ⟨otherBox.xUpper, 0⟩) *
      Evaluation.eval second.topSource.polynomial ⟨parameter, 0⟩ = 0
  rewrite [first.rightSource_eval, second.topSource_eval]
  have actual := opposite parameter lower upper
  apply Gaussian.Basic.ext
  · change (box.yUpper - box.yLower) * _ - (0 - 0 : Rational) * 0 +
      ((otherBox.xLower - otherBox.xUpper) * _ - (0 - 0 : Rational) * 0) = 0
    calc
      _ = (box.yUpper - box.yLower) * vertical.eval (fun component =>
          if component.val = 0 then box.xUpper else box.yLower + parameter * (box.yUpper - box.yLower)) +
        (otherBox.xLower - otherBox.xUpper) * otherHorizontal.eval (fun component =>
          if component.val = 0 then otherBox.xUpper + parameter * (otherBox.xLower - otherBox.xUpper)
          else otherBox.yUpper) := by ring1
      _ = 0 := actual
  · change (box.yUpper - box.yLower) * 0 + (0 - 0 : Rational) * _ +
      ((otherBox.xLower - otherBox.xUpper) * 0 + (0 - 0 : Rational) * _) = 0
    ring1

/-- Cancel a matched original right/top pair before reading the other six oriented source contributions.

The actual remaining occurrences follow the boundary obtained by crossing
from the first bottom to the second left, bottom and right, then back to
the first top and left. This is an exact sum law; geometric endpoint and
map seam identification are separate conditions on the original patches.
-/
theorem integral_add_of_right_top (first : PolynomialBoundary box horizontal vertical)
    (second : PolynomialBoundary otherBox otherHorizontal otherVertical)
    (opposite : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      (box.yUpper - box.yLower) * vertical.eval (fun component =>
        if component.val = 0 then box.xUpper else box.yLower + parameter * (box.yUpper - box.yLower)) +
      (otherBox.xLower - otherBox.xUpper) * otherHorizontal.eval (fun component =>
        if component.val = 0 then otherBox.xUpper + parameter * (otherBox.xLower - otherBox.xUpper)
        else otherBox.yUpper) = 0) :
    first.integral + second.integral =
      first.bottomSource.integralSample + second.leftSource.integralSample + second.bottomSource.integralSample +
        second.rightSource.integralSample + first.topSource.integralSample + first.leftSource.integralSample := by
  have cancel := first.right_top_samples_cancel second opposite
  rewrite [← first.source_sample, ← second.source_sample]
  dsimp only [source, Partition.Source.sourceSample]
  calc
    _ = (first.rightSource.integralSample + second.topSource.integralSample) +
      (first.bottomSource.integralSample + second.leftSource.integralSample + second.bottomSource.integralSample +
        second.rightSource.integralSample + first.topSource.integralSample + first.leftSource.integralSample) := by
          ring1
    _ = _ := by rewrite [cancel, Gaussian.Basic.zero_add]; rfl

end Sewing

end Purelib.Geometry.Rational.Box.PolynomialBoundary
