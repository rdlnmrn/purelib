module

public import Purelib.Approximation.Gaussian.Process.Sampling
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Rational.Geometric.Search.Order

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Geometric indices of sampled process states -/

namespace Purelib.Approximation.Gaussian.Process.Sampling

open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Fraction (Rational)

/-- Read the index of an attained geometric state by the single last request.

Each original transition chooses its first adequate index at a fixed
scale. Decreasing requests preserve the attained index from the original
start. The process and its sequence of state transitions remain unchanged.
-/
public theorem stateAt_index (process : Process) (indexOf : process.State → Nat)
    (scale : Rational) (nonnegative : 0 ≤ scale) (request : Nat → Rational)
    (positive : ∀ index, 0 < request index) (decreasing : ∀ index, request (index + 1) ≤ request index)
    (refineIndex : ∀ state index,
      indexOf (process.refine state (refinementTarget index) (refinementTarget_pos index)) =
        Search.firstQuarterBelow scale (indexOf state) (request index))
    (start : process.State) (index : Nat) :
    indexOf (stateAt process start index) =
      Search.firstQuarterBelow scale (indexOf start) (request index) := by
  induction index with
  | zero => exact refineIndex start 0
  | succ index previous =>
    rw [stateAt_succ, refineIndex, previous]
    exact Search.firstQuarterBelow_continue scale nonnegative (indexOf start)
      (positive (index + 1)) (decreasing index)

/-- The next original sampling request is no larger than the preceding request. -/
public theorem refinementTarget_succ_le (index : Nat) :
    refinementTarget (index + 1) ≤ refinementTarget index :=
  quarterRadius_antitone (by decide +kernel) (Nat.le_succ index)

end Purelib.Approximation.Gaussian.Process.Sampling
