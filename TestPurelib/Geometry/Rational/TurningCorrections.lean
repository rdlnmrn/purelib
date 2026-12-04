module

import Purelib.Geometry.Rational.Plane.Turn.Path.Branch
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Prepare
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Order.Basic

/-!
# Gaussian branch-correction regressions

Parameter one exercises canonical products with and without a cut crossing,
distinct integer lifts on the same ray, and transport of a negative initial
branch along an original nonvanishing polynomial path. The correction uses
target minus source throughout.
-/

namespace TestPurelib.Geometry.Rational.TurningCorrections

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Events

/-- The original Gaussian positive parameter. -/
private theorem positive : (0 : Rational) < 1 := by decide

/-- The included Gaussian positive imaginary ray. -/
private def quarter : Direction (1 : Rational) := Direction.ofPair ⟨0, 1⟩ (by
  intro zero
  exact (by decide : (1 : Rational) ≠ 0) (congrArg Pair.im zero))

/-- The retained actual product of two canonical quarter turns. -/
private def quarterProduct := Lifted.compose (Lifted.positiveTurn positive quarter)
  (Lifted.positiveTurn positive quarter)

/-- The canonical two-quarter product has zero correction at its original negative-real endpoint. -/
theorem quarter_product_zero :
    (Lifted.ProductCorrection.ofProduct (Lifted.positiveTurn positive quarter) (Lifted.positiveTurn positive quarter)
      quarterProduct (Lifted.positiveTurn positive quarterProduct.direction) rfl rfl).value = 0 := by decide

/-- The retained actual product of two canonical half turns. -/
private def halfProduct := Lifted.compose (Lifted.halfTurn positive) (Lifted.halfTurn positive)

/-- The canonical product branch at the included ray lies one full turn before the actual two-half-turn product. -/
theorem half_product_negative_one :
    (Lifted.ProductCorrection.ofProduct (Lifted.halfTurn positive) (Lifted.halfTurn positive) halfProduct
      (Lifted.positiveTurn positive halfProduct.direction) rfl rfl).value = -1 := by decide

/-- Equal projected rays with signed windings minus seven and five retain correction twelve. -/
private def twelve := Lifted.Correction.ofDirections
  (Lifted.integerTurns positive (-7)) (Lifted.integerTurns positive 5) rfl

/-- The computed correction distinguishes several complete turns at the same original ray. -/
theorem same_ray_twelve : twelve.value = 12 := by decide

/-- Reversing the same original branch comparison negates its retained integer. -/
theorem reversed_twelve : twelve.reverse.value = -12 := by decide

/-- Signed inversion of both branch lifts also negates their correction. -/
theorem inverse_twelve : twelve.inverse.value = -12 := by decide

/-- The original polynomial path crosses the positive-real cut inside the strict right half-plane. -/
private def edge : PolynomialEdge := ⟨⟨[1]⟩, ⟨[2, -1]⟩, 0, 1⟩

/-- The original parameter interval retained by the scanner. -/
private def interval : Interval.Bounds := ⟨0, 1, by decide⟩

/-- Adopt the original scanner certificate and materialize the Gaussian traversal once. -/
private def comparison : Path.Winding.Comparison edge (1 : Rational) :=
  Path.Winding.Comparison.ofResolution positive rfl rfl
    (.cell ((Prepare.cauchyEventResolution? edge.realPart edge.imagPart interval).get (by decide)))

/-- An original initial branch with negative signed winding at the cached source ray. -/
private def initial : Lifted (1 : Rational) := ⟨positive, comparison.traversal.initial.direction, -3⟩

/-- The actual finite-path branch adopts the same original traversal and endpoint normalization caches. -/
private def branch := Path.Branch.ofComparison comparison initial rfl

/-- The actual cut crossing increments the negative initial branch to winding minus two. -/
theorem final_negative_two : branch.final.winding = -2 := by decide

/-- Selecting the canonical terminal branch retains correction two from the actual path transport. -/
theorem terminal_correction_two :
    (branch.correction (Lifted.positiveTurn positive comparison.traversal.terminal.direction) rfl).value = 2 :=
  by decide

/-- Selecting the actual transported branch gives a proved zero correction. -/
theorem actual_terminal_zero : (branch.correction branch.final branch.terminal_eq).value = 0 :=
  (branch.correction_zero_iff branch.final branch.terminal_eq).mpr rfl

/-- The original open raw-index reading retains its endpoint phases and the branch's actual winding change. -/
theorem original_raw_agreement :
    edge.doubledWinding = Path.Winding.quarterPhase edge edge.stop - Path.Winding.quarterPhase edge edge.start +
      4 * (branch.final.winding - initial.winding) := Path.Branch.raw_eq comparison branch

/-- The same retained original whole-path certificate excludes zero at every original parameter. -/
theorem original_nonzero (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    edge.realPart.eval time ≠ 0 ∨ edge.imagPart.eval time ≠ 0 := comparison.eval_ne_zero inside

end TestPurelib.Geometry.Rational.TurningCorrections
