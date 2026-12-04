module

import Purelib.Geometry.Rational.Box.Polynomial.Source
import Purelib.Geometry.Rational.Box.Polynomial.Green
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.CCL.Progressive.IntegrationPrograms
import Purelib.Data.Rat.Fraction.Field

/-!
# Cancellation of actual retained polynomial boundary programs

Two original boundary caches have a nonzero matched right/top pair.
Their original retained source lists feed separate finite programs. The
derived coefficient cancellation reads their actual sum at every stage.
-/

namespace TestPurelib.Integration.PolynomialBoundarySewing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.CCL.Progressive

/-- Retain the original common closed parameter box. -/
private def box : Box := ⟨0, 1, 0, 1, by decide, by decide⟩

/-- Cache the original four side tables of the exact form `y dx + x dy`. -/
private def first := PolynomialBoundary.ofPolynomials box (Sparse.atom 1) (Sparse.atom 0)

/-- Cache the distinct original side tables of the form `y dx + 2x dy`. -/
private def second := PolynomialBoundary.ofPolynomials box (Sparse.atom 1)
  (Sparse.mul (Sparse.constant (2 : Rational)) (Sparse.atom 0))

/-- The original first source list is materialized before its refinement program. -/
private def firstSources := first.source

/-- The original second source list is retained separately from the first. -/
private def secondSources := second.source

/-- Every stage consumes the same retained first source list. -/
private def firstProgram := IntegrationPrograms.polynomialProgram firstSources (.uniform 0 1)

/-- Every stage consumes the same independently retained second source list. -/
private def secondProgram := IntegrationPrograms.polynomialProgram secondSources (.uniform 0 1)

/-- Actual original increasing-right and descending-top coefficients cancel on the whole unit parameter interval. -/
private theorem opposite (parameter : Rational) (_lower : 0 ≤ parameter) (_upper : parameter ≤ 1) :
    (box.yUpper - box.yLower) * (Sparse.atom (arity := 2) 0).eval (fun component =>
      if component.val = 0 then box.xUpper else box.yLower + parameter * (box.yUpper - box.yLower)) +
    (box.xLower - box.xUpper) * (Sparse.atom (arity := 2) 1).eval (fun component =>
      if component.val = 0 then box.xUpper + parameter * (box.xLower - box.xUpper) else box.yUpper) = 0 := by
  rewrite [Sparse.eval_atom, Sparse.eval_atom]
  change (1 - 0 : Rational) * 1 + (0 - 1) * 1 = 0
  decide

/-- The paired source samples are genuinely nonzero, with the actual retained opposite signs. -/
theorem nonzero_seam : first.rightSource.integralSample = 1 ∧ second.topSource.integralSample = -1 := by
  decide

/-- Whole-cell coefficient agreement derives cancellation of those same original source samples. -/
theorem original_seam_cancels : first.rightSource.integralSample + second.topSource.integralSample = 0 :=
  first.right_top_samples_cancel second opposite

/-- Both original finite programs have the derived sewn value at every stage using the same source caches. -/
theorem original_program_sum (stage : Nat) :
    (firstProgram.approximation.sample stage + secondProgram.approximation.sample stage) = (1 : Canonical) := by
  have firstSample := (IntegrationPrograms.polynomialProgram_sample firstSources (.uniform 0 1) stage).trans
    first.source_sample
  have secondSample := (IntegrationPrograms.polynomialProgram_sample secondSources (.uniform 0 1) stage).trans
    second.source_sample
  change firstProgram.approximation.sample stage = first.integral at firstSample
  change secondProgram.approximation.sample stage = second.integral at secondSample
  rewrite [firstSample, secondSample, first.integral_add_of_right_top second opposite]
  decide

end TestPurelib.Integration.PolynomialBoundarySewing
