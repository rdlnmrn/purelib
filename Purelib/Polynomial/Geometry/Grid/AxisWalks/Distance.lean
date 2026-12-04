module

public import Purelib.Polynomial.Geometry.Grid.AxisWalks
public import Purelib.Data.Rat.Interval.Bounds
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Tactic.Ring

/-! # Quantitative scalar observations along an ordered finite walk -/

namespace Purelib.Polynomial.Geometry.Grid.AxisWalks.IncreasingWalk

open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_of_nonnegative)
open Fraction (Rational)
open Fraction.Order

variable {Carrier : Type} {key : Carrier → Rational}
  {intervals : List (ClearGrid.Interval key)} {domain : Interval.Bounds}

/-- A common rate telescopes through the actual adjacent intervals, with one error allowance per retained step.

The coordinate readings use the original closed domain. The bound uses
the exact number of edges traversed by the supplied walk.
-/
public theorem observation_distance (observation : (time : Rational) → domain.Contains time → Rational)
    (rate error : Rational)
    (paid : ∀ interval ∈ intervals,
      ∀ (lower : domain.Contains (key interval.lower)) (upper : domain.Contains (key interval.upper)),
        Fraction.abs (observation (key interval.lower) lower - observation (key interval.upper) upper) ≤
          (key interval.upper - key interval.lower) * rate + error) :
    {start finish : Rational} → (walk : IncreasingWalk intervals start finish) →
      (startInside : domain.Contains start) → (finishInside : domain.Contains finish) →
        Fraction.abs (observation start startInside - observation finish finishInside) ≤
          (finish - start) * rate + (walk.edges.length : Rational) * error
  | _, _, .nil time, startInside, finishInside => by
    have zero : observation time startInside - observation time finishInside = 0 := sub_self _
    rw [zero, abs_of_nonnegative (Basic.le_refl (0 : Rational)), sub_self]
    change (0 : Rational) ≤ 0 * rate + 0 * error
    rw [zero_mul, zero_mul, add_zero]
  | _, finish, .cons interval member tail, startInside, finishInside => by
    have middleInside : domain.Contains (key interval.upper) :=
      ⟨startInside.1.trans interval.ordered.le, tail.ordered.trans finishInside.2⟩
    let startRead := observation (key interval.lower) startInside
    let middleRead := observation (key interval.upper) middleInside
    let finishRead := observation finish finishInside
    have split : startRead - finishRead = (startRead - middleRead) + (middleRead - finishRead) := by ring1
    change Fraction.abs (startRead - finishRead) ≤
      (finish - key interval.lower) * rate + ((tail.edges.length + 1 : Nat) : Rational) * error
    rw [split]
    calc
      _ ≤ Fraction.abs (startRead - middleRead) + Fraction.abs (middleRead - finishRead) :=
        abs_add_le_direct _ _
      _ ≤ ((key interval.upper - key interval.lower) * rate + error) +
          ((finish - key interval.upper) * rate + (tail.edges.length : Rational) * error) :=
        Arithmetic.add_le_add_direct (paid interval member startInside middleInside)
          (observation_distance observation rate error paid tail middleInside finishInside)
      _ = _ := by
        rw [Fraction.Cast.natCast_add_direct]
        ring1

/-- A common lower rate for each retained edge is a lower rate for the complete observation walk. -/
public theorem observation_sub_ge (observation : (time : Rational) → domain.Contains time → Rational)
    (rate : Rational)
    (paid : ∀ interval ∈ intervals,
      ∀ (lower : domain.Contains (key interval.lower)) (upper : domain.Contains (key interval.upper)),
        (key interval.upper - key interval.lower) * rate ≤
          observation (key interval.upper) upper - observation (key interval.lower) lower) :
    {start finish : Rational} → IncreasingWalk intervals start finish →
      (startInside : domain.Contains start) → (finishInside : domain.Contains finish) →
        (finish - start) * rate ≤ observation finish finishInside - observation start startInside
  | _, _, .nil _, _, _ => by rw [sub_self, sub_self, zero_mul]
  | _, finish, .cons interval member tail, startInside, finishInside => by
    have middleInside : domain.Contains (key interval.upper) :=
      ⟨startInside.1.trans interval.ordered.le, tail.ordered.trans finishInside.2⟩
    let startRead := observation (key interval.lower) startInside
    let middleRead := observation (key interval.upper) middleInside
    let finishRead := observation finish finishInside
    calc
      _ = (key interval.upper - key interval.lower) * rate + (finish - key interval.upper) * rate := by ring1
      _ ≤ (middleRead - startRead) + (finishRead - middleRead) :=
        Arithmetic.add_le_add_direct (paid interval member startInside middleInside)
          (observation_sub_ge observation rate paid tail middleInside finishInside)
      _ = _ := by ring1

end Purelib.Polynomial.Geometry.Grid.AxisWalks.IncreasingWalk
