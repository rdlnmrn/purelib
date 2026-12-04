module

public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Approximation.Rational.Geometric.Quarter
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Finite-tail coherence from original adjacent sample bounds

The same retained samples and their derived adjacent quarter-radius bounds
determine all finite later comparisons. A fourfold allowance pays the
original two-term norm inequality, without a completed limit or a new
observation owner.
-/

public section

namespace Purelib.Approximation.Gaussian.Geometric.GeometricApproximation

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Approximation.Rational.Geometric

/-- Advancing a fourfold allowance once gives the same original adjacent allowance. -/
private theorem four_scale_step (scale : Rational) (index : Nat) :
    quarterRadius (4 * scale) (index + 1) = quarterRadius scale index := by
  rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
  calc
    _ = scale * (4 * (1 / 4 : Rational) ^ (index + 1)) := by ring1
    _ = _ := congrArg (scale * ·) (Quarter.four_mul_quarterPower_succ index)

/-- A finite number of original adjacent comparisons pays the fourfold allowance at its original first stage. -/
private theorem finite_tail (sample : Nat → Canonical) (scale : Rational) (nonnegative : 0 ≤ scale)
    (adjacent : ∀ index, Gaussian.Norm.Basic.normSq (sample (index + 1) - sample index) ≤
      quarterRadius scale index) : ∀ count earlier,
    Gaussian.Norm.Basic.normSq (sample (earlier + count) - sample earlier) ≤
      quarterRadius (4 * scale) earlier
  | 0, earlier => by
      rewrite [Nat.add_zero, Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero]
      exact quarterRadius_nonneg (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) nonnegative) _
  | count + 1, earlier => by
      have tail := finite_tail sample scale nonnegative adjacent count (earlier + 1)
      have index : earlier + (count + 1) = (earlier + 1) + count := by omega0
      have bound := Gaussian.Norm.Bounds.normSq_sub_le_via
        (sample (earlier + (count + 1))) (sample (earlier + 1)) (sample earlier)
      have rest : Gaussian.Norm.Basic.normSq (sample (earlier + (count + 1)) - sample (earlier + 1)) ≤
          quarterRadius (4 * scale) (earlier + 1) := index.symm ▸ tail
      apply (bound.trans (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Fraction.Order.Arithmetic.add_le_add_direct rest (adjacent earlier)) (by decide))).trans_eq
      rewrite [four_scale_step, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      ring1

/-- The original adjacent bounds derive every ordered finite later comparison with a fourfold geometric scale. -/
theorem later_close_of_adjacent (sample : Nat → Canonical) (scale : Rational) (nonnegative : 0 ≤ scale)
    (adjacent : ∀ index, Gaussian.Norm.Basic.normSq (sample (index + 1) - sample index) ≤
      quarterRadius scale index) {earlier later : Nat} (ordered : earlier ≤ later) :
    Gaussian.Norm.Basic.normSq (sample later - sample earlier) ≤ quarterRadius (4 * scale) earlier := by
  have index : later = earlier + (later - earlier) := by omega0
  rewrite [index]
  exact finite_tail sample scale nonnegative adjacent _ _

/-- Adopt the same original sample function and derive its finite-tail geometric coherence from adjacent bounds.

The sample function, actual adjacent comparisons and actual center bound
are retained inputs. Only the fourfold error scale and its all-later proof
are constructed. No sample, source stage or observation is rebuilt.
-/
def ofAdjacent (sample : Nat → Canonical) (scale : Rational) (nonnegative : 0 ≤ scale)
    (adjacent : ∀ index, Gaussian.Norm.Basic.normSq (sample (index + 1) - sample index) ≤
      quarterRadius scale index)
    (centerBound : Rational) (centerNonnegative : 0 ≤ centerBound)
    (bounded : ∀ index, Gaussian.Norm.Basic.normSq (sample index) ≤ centerBound) : GeometricApproximation where
  sample := sample
  errorScale := 4 * scale
  errorScale_nonneg := Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) nonnegative
  later_close := later_close_of_adjacent sample scale nonnegative adjacent
  centerBound := centerBound
  centerBound_nonneg := centerNonnegative
  sample_bounded := bounded

/-- The geometric adopter preserves the exact supplied original sample function at every finite stage. -/
theorem ofAdjacent_sample (sample : Nat → Canonical) (scale : Rational) (nonnegative : 0 ≤ scale)
    (adjacent : ∀ index, Gaussian.Norm.Basic.normSq (sample (index + 1) - sample index) ≤
      quarterRadius scale index)
    (centerBound : Rational) (centerNonnegative : 0 ≤ centerBound)
    (bounded : ∀ index, Gaussian.Norm.Basic.normSq (sample index) ≤ centerBound) (index : Nat) :
    (ofAdjacent sample scale nonnegative adjacent centerBound centerNonnegative bounded).sample index =
      sample index := by
  exact Eq.trans (show _ = sample index from rfl) (Eq.refl _)

/-- The same original sample adopter uses exactly the derived fourfold movement scale. -/
theorem ofAdjacent_errorScale (sample : Nat → Canonical) (scale : Rational) (nonnegative : 0 ≤ scale)
    (adjacent : ∀ index, Gaussian.Norm.Basic.normSq (sample (index + 1) - sample index) ≤
      quarterRadius scale index)
    (centerBound : Rational) (centerNonnegative : 0 ≤ centerBound)
    (bounded : ∀ index, Gaussian.Norm.Basic.normSq (sample index) ≤ centerBound) :
    (ofAdjacent sample scale nonnegative adjacent centerBound centerNonnegative bounded).errorScale = 4 * scale := by
  exact Eq.trans (show _ = 4 * scale from rfl) (Eq.refl _)

/-- The same sample adopter retains the actual original center bound. -/
theorem ofAdjacent_centerBound (sample : Nat → Canonical) (scale : Rational) (nonnegative : 0 ≤ scale)
    (adjacent : ∀ index, Gaussian.Norm.Basic.normSq (sample (index + 1) - sample index) ≤
      quarterRadius scale index)
    (centerBound : Rational) (centerNonnegative : 0 ≤ centerBound)
    (bounded : ∀ index, Gaussian.Norm.Basic.normSq (sample index) ≤ centerBound) :
    (ofAdjacent sample scale nonnegative adjacent centerBound centerNonnegative bounded).centerBound = centerBound := by
  exact Eq.trans (show _ = centerBound from rfl) (Eq.refl _)

end Purelib.Approximation.Gaussian.Geometric.GeometricApproximation
