module
import Purelib.Approximation.Gaussian.Process.Coherence.Homography
import Purelib.Approximation.Gaussian.Logarithm.Chart.Reduction
import Purelib.Approximation.Gaussian.Enclosure.Ball.Basic
import Purelib.Approximation.Gaussian.Logarithm.Chart.Safety
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field

open Purelib.Approximation.Gaussian.Enclosure.Ball

open Purelib.Approximation.Gaussian.Logarithm.Chart

section
section

/-!
# Decidable finite safety for anchored complex-log charts

For a rational chart factor and one displayed rational input ball, this module
computes conservative numerator and denominator balls for

`factor * z - 1` and `factor * z + 1`.

The denominator ball must pass the existing square-root-free centre-separation
test.  Dividing the two finite balls by that certificate must then pass an
indexed weighted norm bound strictly below `1/9`.  The weight increases along
the intended refinement schedule: its centre coefficient approaches one while
the shrinking enclosure error is still paid explicitly.  These exact rational
checks imply the target-side fields of `SafeOverlapExtension` after rebasing
the target process to the tested state.

Failure is deliberately only failure of this sufficient finite test.  It is
not evidence that no logarithm chart exists.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.ChartSafety

/-- The exact unit ball passes the executable safety test immediately. -/
theorem exactOne_certificate : Safety.Certificate 1
  (point 1) 0 := by
  decide

/-- A nontrivial exact point strictly inside the unit-factor local chart also passes immediately. The reduced argument
is `1/5`, not zero. -/
theorem exactThreeHalves_certificate :
    Safety.Certificate 1 (point (3 / 2)) 0 := by
  decide

/-- At the Cayley pole the single-source observation emits a genuine representative of infinity. -/
example :
    let input := Purelib.Approximation.Gaussian.Name.Basic.Named.exact (-1)
    (Reduction.projectiveReduced input 1 (by decide) input.state).witness.Equivalent
      Purelib.Geometry.Projective.Line.Proj.omega := by decide

open Purelib
open Purelib.Approximation.Gaussian
open Purelib.Geometry.Projective.Homography.Cayley.Basic (reducedMatrix)

/-- At the original point three, the scaled Cayley denominator has exact quadrance sixteen. -/
private def atThree : Process.Homography.DenominatorFloor (Process.exact 3) () (reducedMatrix 1) where
  lowerSq := 16
  positive := by decide
  lower := by
    intro z hz
    change z = 3 at hz
    subst z
    decide

/-- An affine Cayley request keeps the original source and reads its exact half at the refined state. -/
example :
    let s := Process.Based.BasedState.initial (Process.exact 3) ()
    let next := atThree.affine.refine s 1 (by decide)
    (atThree.affine.witness next).val = 1 / 2 ∧ (atThree.affine.ball next).radiusSq = 0 := by
  constructor
  · change Geometry.Projective.Homography.Basic.homographic (reducedMatrix 1) 3 = _
    rw [Geometry.Projective.Homography.Cayley.Basic.reducedMatrix_homographic]
    decide +kernel
  · exact mul_zero atThree.coefficient

/-- The affine output of the exact source retains zero semantic allowance at the same original state. -/
example : (atThree.coherent (Process.Coherence.Basic.Coherent.exact 3)).allowance
    (Process.Based.BasedState.initial (Process.exact 3) ()) = 0 := mul_zero atThree.coefficient

/-- The production chart issues a single scaled request to its original process. -/
example (input : Name.Basic.Named) (factor : Purelib.Data.Gaussian.Basic.Canonical)
    (apart : Process.Apart.Possible.PossibleApart (Reduction.denominator input factor).process)
    (target : Purelib.Data.Rat.Fraction.Rational) (positive : 0 < target) :
    let floor := Reduction.denominatorFloor input factor apart
    let reduced := Reduction.reduced input factor apart
    (reduced.process.refine reduced.state target positive).source =
      input.process.refine input.state (target / floor.coefficient)
        (Purelib.Data.Rat.Fraction.Order.Field.div_pos_direct positive floor.coefficient_pos) := rfl

end TestPurelib.Approximation.Gaussian.Logarithm.ChartSafety

end
