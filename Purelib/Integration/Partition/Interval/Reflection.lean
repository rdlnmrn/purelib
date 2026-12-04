module

public import Purelib.Integration.Partition.Interval.Chain
public import Purelib.Integration.Partition.Interval.Bisection
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Reflected original interval occurrences

Reflection reverses both original endpoints. Reversing the retained
occurrence order derives the corresponding actual endpoint chain. Enclosing
bounds and physical parameter membership transport by scalar subtraction.
-/

public section

namespace Purelib.Integration.Partition.Interval

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List

/-- Reflect both original interval endpoints about the supplied sum coordinate, reversing their order. -/
@[expose] def reflection (center : Rational) (interval : Interval) : Interval :=
  ⟨center - interval.finish, center - interval.start⟩

/-- Two reflections recover the exact original interval and its two endpoint readings. -/
theorem reflection_reflection (center : Rational) (interval : Interval) :
    reflection center (reflection center interval) = interval := by
  cases interval with
  | mk start finish =>
      apply congrArg₂ Interval.mk <;> dsimp only [reflection] <;> ring1

/-- Actual original enclosing bounds give the reflected interval its reversed enclosing bounds. -/
theorem Within.reflection {interval : Interval} {lower upper : Rational}
    (within : interval.Within lower upper) (center : Rational) :
    (reflection center interval).Within (center - upper) (center - lower) :=
  ⟨Arithmetic.sub_le_sub_left_direct within.2.2 center,
    Arithmetic.sub_le_sub_left_direct within.2.1 center,
    Arithmetic.sub_le_sub_left_direct within.1 center⟩

/-- A time in the same actual reflected occurrence maps back into the original interval. -/
theorem reflection_bounds (center : Rational) (interval : Interval) (time : Rational)
    (lower : (reflection center interval).start ≤ time)
    (upper : time ≤ (reflection center interval).finish) :
    interval.start ≤ center - time ∧ center - time ≤ interval.finish := by
  constructor
  · calc
      interval.start = center - (center - interval.start) := by ring1
      _ ≤ center - time := Arithmetic.sub_le_sub_left_direct upper center
  · calc
      center - time ≤ center - (center - interval.finish) :=
        Arithmetic.sub_le_sub_left_direct lower center
      _ = interval.finish := by ring1

/-- Original chained occurrences give the genuine reflected chain in their actual reversed order. -/
theorem Chain.reflection {start finish : Rational} {intervals : List Interval}
    (chain : Chain start finish intervals) (center : Rational) :
    Chain (center - finish) (center - start) (intervals.reverse.map (Interval.reflection center)) := by
  induction chain with
  | nil point => exact .nil _
  | @cons first middle last tail rest retained =>
      rewrite [Reverse.reverse_cons, Map.map_append, List.map_singleton]
      exact retained.append (.cons (.nil _))

end Purelib.Integration.Partition.Interval
