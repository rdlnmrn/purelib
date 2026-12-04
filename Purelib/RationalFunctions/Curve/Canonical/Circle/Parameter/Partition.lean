module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Quadrant
public import Purelib.Integration.Partition.Interval.Chain
public import Purelib.Integration.Partition.Interval.Bisection
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Actual quadrant occurrences of an arbitrary signed circle segment

A finite original stereographic parameter segment crosses at most one of
its finite nonzero axes. Its retained one- or two-occurrence interval word
keeps the original physical endpoints and signed quadrant domains, including
the stationary parameter-zero segment.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Integration

/-- Split the actual signed physical parameter segment only at an original finite quadrant axis.

Every entry is an original quadrant position paired with its original
oriented interval. The zero endpoint retains one actual stationary interval;
negative intervals retain their true descending order.
-/
@[expose] def quadrantIntervals (endpoint : Rational) : List (Quadrant × Partition.Interval) :=
  if 0 ≤ endpoint then
    if endpoint ≤ 1 then [(0, ⟨0, endpoint⟩)] else [(0, ⟨0, 1⟩), (1, ⟨1, endpoint⟩)]
  else
    if -1 ≤ endpoint then [(3, ⟨0, endpoint⟩)] else [(3, ⟨0, -1⟩), (2, ⟨-1, endpoint⟩)]

/-- The same actual interval occurrence word connects zero to its retained original signed endpoint. -/
theorem quadrantIntervals_chain (endpoint : Rational) :
    Partition.Interval.Chain 0 endpoint ((quadrantIntervals endpoint).map Prod.snd) := by
  by_cases nonnegative : 0 ≤ endpoint
  · by_cases bounded : endpoint ≤ 1
    · rewrite [quadrantIntervals, ite_eq_left nonnegative, ite_eq_left bounded]
      exact .cons (.nil endpoint)
    · rewrite [quadrantIntervals, ite_eq_left nonnegative, ite_eq_right bounded]
      exact .cons (.cons (.nil endpoint))
  · by_cases bounded : -1 ≤ endpoint
    · rewrite [quadrantIntervals, ite_eq_right nonnegative, ite_eq_left bounded]
      exact .cons (.nil endpoint)
    · rewrite [quadrantIntervals, ite_eq_right nonnegative, ite_eq_right bounded]
      exact .cons (.cons (.nil endpoint))

/-- Every signed original segment has one or two actual retained quadrant occurrences. -/
theorem quadrantIntervals_length (endpoint : Rational) :
    (quadrantIntervals endpoint).length = 1 ∨ (quadrantIntervals endpoint).length = 2 := by
  by_cases nonnegative : 0 ≤ endpoint
  · by_cases bounded : endpoint ≤ 1
    · rewrite [quadrantIntervals, ite_eq_left nonnegative, ite_eq_left bounded]
      exact .inl rfl
    · rewrite [quadrantIntervals, ite_eq_left nonnegative, ite_eq_right bounded]
      exact .inr rfl
  · by_cases bounded : -1 ≤ endpoint
    · rewrite [quadrantIntervals, ite_eq_right nonnegative, ite_eq_left bounded]
      exact .inl rfl
    · rewrite [quadrantIntervals, ite_eq_right nonnegative, ite_eq_right bounded]
      exact .inr rfl

/-- Every retained original occurrence has both physical endpoints in its same genuine closed quadrant domain. -/
theorem quadrantIntervals_domains (endpoint : Rational) (item : Quadrant × Partition.Interval)
    (included : item ∈ quadrantIntervals endpoint) :
    quadrantDomain item.1 item.2.start ∧ quadrantDomain item.1 item.2.finish := by
  by_cases nonnegative : 0 ≤ endpoint
  · by_cases bounded : endpoint ≤ 1
    · rewrite [quadrantIntervals, ite_eq_left nonnegative, ite_eq_left bounded] at included
      cases included with
      | head => exact ⟨by change quadrantDomain 0 0; decide, nonnegative, bounded⟩
      | tail _ remaining => cases remaining
    · rewrite [quadrantIntervals, ite_eq_left nonnegative, ite_eq_right bounded] at included
      cases included with
      | head => exact ⟨by decide, by decide⟩
      | tail _ remaining =>
          cases remaining with
          | head => exact ⟨by change quadrantDomain 1 1; decide, (Arithmetic.lt_of_not_ge_direct bounded).le⟩
          | tail _ impossible => cases impossible
  · have negative := (Arithmetic.lt_of_not_ge_direct nonnegative).le
    by_cases bounded : -1 ≤ endpoint
    · rewrite [quadrantIntervals, ite_eq_right nonnegative, ite_eq_left bounded] at included
      cases included with
      | head => exact ⟨by change quadrantDomain 3 0; decide, bounded, negative⟩
      | tail _ remaining => cases remaining
    · rewrite [quadrantIntervals, ite_eq_right nonnegative, ite_eq_right bounded] at included
      cases included with
      | head => exact ⟨by decide, by decide⟩
      | tail _ remaining =>
          cases remaining with
          | head => exact ⟨by change quadrantDomain 2 (-1); decide,
              (Arithmetic.lt_of_not_ge_direct bounded).le⟩
          | tail _ impossible => cases impossible

/-- Every point of the actual signed affine occurrence stays in that occurrence's retained original quadrant domain. -/
theorem quadrantIntervals_inside (endpoint : Rational) (item : Quadrant × Partition.Interval)
    (included : item ∈ quadrantIntervals endpoint) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    quadrantDomain item.1 (item.2.start + (item.2.finish - item.2.start) * time) :=
  quadrantDomain_between item.1 item.2.start item.2.finish time
    (quadrantIntervals_domains endpoint item included).1
    (quadrantIntervals_domains endpoint item included).2 lower upper

/-- Normalize one actual physical interval to the whole signed segment's unit parameter.

Endpoint zero retains the actual unit source cell rather than dividing by
its collapsed physical width. For nonzero endpoints, the original physical
endpoints determine both normalized coordinates exactly.
-/
@[expose] def quadrantWindow (endpoint : Rational) (interval : Partition.Interval) : Partition.Interval :=
  if endpoint = 0 then ⟨0, 1⟩ else ⟨interval.start / endpoint, interval.finish / endpoint⟩

/-- Materialize the original unit windows from the same supplied ordered physical occurrence list. -/
@[expose] def quadrantWindows (endpoint : Rational) (items : List (Quadrant × Partition.Interval)) :
    List Partition.Interval := items.map (fun item => quadrantWindow endpoint item.2)

/-- Actual physical occurrence endpoints are the same signed affine images of their normalized window endpoints. -/
theorem quadrantWindow_physical (endpoint : Rational) (item : Quadrant × Partition.Interval)
    (included : item ∈ quadrantIntervals endpoint) :
    endpoint * (quadrantWindow endpoint item.2).start = item.2.start ∧
      endpoint * (quadrantWindow endpoint item.2).finish = item.2.finish := by
  by_cases zero : endpoint = 0
  · cases zero
    change item ∈ [(0, (⟨0, 0⟩ : Partition.Interval))] at included
    cases included with
    | head => constructor <;> change (0 : Rational) * _ = 0 <;> ring1
    | tail _ impossible => cases impossible
  · rewrite [quadrantWindow, ite_eq_right zero]
    constructor
    · change endpoint * (item.2.start / endpoint) = item.2.start
      exact (Fraction.mul_comm _ _).trans (Fraction.Field.div_mul_cancel_of_ne _ _ zero)
    · change endpoint * (item.2.finish / endpoint) = item.2.finish
      exact (Fraction.mul_comm _ _).trans (Fraction.Field.div_mul_cancel_of_ne _ _ zero)

/-- The same original unit windows form a genuine endpoint chain, including a stationary physical segment. -/
theorem quadrantWindows_chain (endpoint : Rational) (items : List (Quadrant × Partition.Interval))
    (original : items = quadrantIntervals endpoint) :
    Partition.Interval.Chain 0 1 (quadrantWindows endpoint items) := by
  rewrite [original]
  by_cases zero : endpoint = 0
  · cases zero
    change Partition.Interval.Chain 0 1 [(⟨0, 1⟩ : Partition.Interval)]
    exact .cons (.nil 1)
  · have self : endpoint / endpoint = 1 := Fraction.Field.mul_inv_cancel endpoint zero
    by_cases nonnegative : 0 ≤ endpoint
    · by_cases bounded : endpoint ≤ 1
      · rewrite [quadrantIntervals, ite_eq_left nonnegative, ite_eq_left bounded]
        change Partition.Interval.Chain 0 1 [quadrantWindow endpoint ⟨0, endpoint⟩]
        rewrite [quadrantWindow, ite_eq_right zero]
        change Partition.Interval.Chain 0 1 [⟨0 / endpoint, endpoint / endpoint⟩]
        rewrite [Fraction.Field.zero_div_direct, self]
        exact .cons (.nil 1)
      · rewrite [quadrantIntervals, ite_eq_left nonnegative, ite_eq_right bounded]
        change Partition.Interval.Chain 0 1
          [quadrantWindow endpoint ⟨0, 1⟩, quadrantWindow endpoint ⟨1, endpoint⟩]
        simp only [-eq_self, -iff_self, quadrantWindow, ite_eq_right zero]
        rewrite [Fraction.Field.zero_div_direct, self]
        exact .cons (.cons (.nil 1))
    · by_cases bounded : -1 ≤ endpoint
      · rewrite [quadrantIntervals, ite_eq_right nonnegative, ite_eq_left bounded]
        change Partition.Interval.Chain 0 1 [quadrantWindow endpoint ⟨0, endpoint⟩]
        rewrite [quadrantWindow, ite_eq_right zero]
        change Partition.Interval.Chain 0 1 [⟨0 / endpoint, endpoint / endpoint⟩]
        rewrite [Fraction.Field.zero_div_direct, self]
        exact .cons (.nil 1)
      · rewrite [quadrantIntervals, ite_eq_right nonnegative, ite_eq_right bounded]
        change Partition.Interval.Chain 0 1
          [quadrantWindow endpoint ⟨0, -1⟩, quadrantWindow endpoint ⟨-1, endpoint⟩]
        simp only [-eq_self, -iff_self, quadrantWindow, ite_eq_right zero]
        rewrite [Fraction.Field.zero_div_direct, self]
        exact .cons (.cons (.nil 1))

/-- Every point and signed span of an actual physical occurrence agrees with its retained unit window.

The equality keeps the whole original endpoint and both actual interval
owners. It includes the zero-width physical case and is derived from their
original endpoint equations, not from any source or integral reading.
-/
theorem quadrantWindow_affine (endpoint : Rational) (item : Quadrant × Partition.Interval)
    (included : item ∈ quadrantIntervals endpoint) (time : Rational) :
    endpoint * ((quadrantWindow endpoint item.2).start +
        ((quadrantWindow endpoint item.2).finish - (quadrantWindow endpoint item.2).start) * time) =
      item.2.start + (item.2.finish - item.2.start) * time ∧
    endpoint * ((quadrantWindow endpoint item.2).finish - (quadrantWindow endpoint item.2).start) =
      item.2.finish - item.2.start := by
  have endpoints := quadrantWindow_physical endpoint item included
  constructor
  · calc
      _ = endpoint * (quadrantWindow endpoint item.2).start +
        (endpoint * (quadrantWindow endpoint item.2).finish -
          endpoint * (quadrantWindow endpoint item.2).start) * time := by ring1
      _ = _ := by rewrite [endpoints.1, endpoints.2]; rfl
  · calc
      _ = endpoint * (quadrantWindow endpoint item.2).finish -
        endpoint * (quadrantWindow endpoint item.2).start := by ring1
      _ = _ := by rewrite [endpoints.1, endpoints.2]; rfl

/-- The actual normalized window of every retained physical quadrant occurrence lies in the whole unit source cell. -/
theorem quadrantWindow_within (endpoint : Rational) (item : Quadrant × Partition.Interval)
    (included : item ∈ quadrantIntervals endpoint) : (quadrantWindow endpoint item.2).Within 0 1 := by
  by_cases zero : endpoint = 0
  · rewrite [quadrantWindow, ite_eq_left zero]
    exact ⟨Basic.le_refl _, by decide, Basic.le_refl _⟩
  · have self : endpoint / endpoint = 1 := Fraction.Field.mul_inv_cancel endpoint zero
    by_cases nonnegative : 0 ≤ endpoint
    · by_cases bounded : endpoint ≤ 1
      · rewrite [quadrantIntervals, ite_eq_left nonnegative, ite_eq_left bounded] at included
        cases included with
        | head =>
            rewrite [quadrantWindow, ite_eq_right zero]
            change 0 ≤ 0 / endpoint ∧ 0 / endpoint ≤ endpoint / endpoint ∧ endpoint / endpoint ≤ 1
            rewrite [Fraction.Field.zero_div_direct, self]
            exact ⟨Basic.le_refl _, by decide, Basic.le_refl _⟩
        | tail _ impossible => cases impossible
      · have cut : 0 ≤ 1 / endpoint ∧ 1 / endpoint ≤ 1 := by
          have original := quadrant_inside 1 endpoint (Arithmetic.lt_of_not_ge_direct bounded).le
          rewrite [quadrantMatrix_one_value] at original
          exact original
        rewrite [quadrantIntervals, ite_eq_left nonnegative, ite_eq_right bounded] at included
        cases included with
        | head =>
            rewrite [quadrantWindow, ite_eq_right zero]
            change 0 ≤ 0 / endpoint ∧ 0 / endpoint ≤ 1 / endpoint ∧ 1 / endpoint ≤ 1
            rewrite [Fraction.Field.zero_div_direct]
            exact ⟨Basic.le_refl _, cut⟩
        | tail _ remaining =>
            cases remaining with
            | head =>
                rewrite [quadrantWindow, ite_eq_right zero]
                change 0 ≤ 1 / endpoint ∧ 1 / endpoint ≤ endpoint / endpoint ∧ endpoint / endpoint ≤ 1
                rewrite [self]
                exact ⟨cut.1, cut.2, Basic.le_refl _⟩
            | tail _ impossible => cases impossible
    · by_cases bounded : -1 ≤ endpoint
      · rewrite [quadrantIntervals, ite_eq_right nonnegative, ite_eq_left bounded] at included
        cases included with
        | head =>
            rewrite [quadrantWindow, ite_eq_right zero]
            change 0 ≤ 0 / endpoint ∧ 0 / endpoint ≤ endpoint / endpoint ∧ endpoint / endpoint ≤ 1
            rewrite [Fraction.Field.zero_div_direct, self]
            exact ⟨Basic.le_refl _, by decide, Basic.le_refl _⟩
        | tail _ impossible => cases impossible
      · have cut : 0 ≤ (-1) / endpoint ∧ (-1) / endpoint ≤ 1 := by
          have original := quadrant_inside 2 endpoint (Arithmetic.lt_of_not_ge_direct bounded).le
          rewrite [quadrantMatrix_two_value] at original
          have same : (-1) / endpoint = 1 / (-endpoint) := by
            change (-1) * Fraction.inv endpoint = 1 * Fraction.inv (-endpoint)
            rewrite [Fraction.Field.inv_neg_direct]
            ring1
          exact same.symm ▸ original
        rewrite [quadrantIntervals, ite_eq_right nonnegative, ite_eq_right bounded] at included
        cases included with
        | head =>
            rewrite [quadrantWindow, ite_eq_right zero]
            change 0 ≤ 0 / endpoint ∧ 0 / endpoint ≤ (-1) / endpoint ∧ (-1) / endpoint ≤ 1
            rewrite [Fraction.Field.zero_div_direct]
            exact ⟨Basic.le_refl _, cut⟩
        | tail _ remaining =>
            cases remaining with
            | head =>
                rewrite [quadrantWindow, ite_eq_right zero]
                change 0 ≤ (-1) / endpoint ∧ (-1) / endpoint ≤ endpoint / endpoint ∧ endpoint / endpoint ≤ 1
                rewrite [self]
                exact ⟨cut.1, cut.2, Basic.le_refl _⟩
            | tail _ impossible => cases impossible

/-- The same materialized normalized occurrence list retains genuine whole-source interval bounds. -/
theorem quadrantWindows_within (endpoint : Rational) (items : List (Quadrant × Partition.Interval))
    (original : items = quadrantIntervals endpoint) (interval : Partition.Interval)
    (included : interval ∈ quadrantWindows endpoint items) : interval.Within 0 1 := by
  obtain ⟨item, member, same⟩ := Purelib.Data.List.Map.mem_map.mp included
  cases same
  exact quadrantWindow_within endpoint item (original ▸ member)

end Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter
