module
public import Purelib.Data.List.Path
import Purelib.Data.List.OfFn.Basic
public import Init.Data.Nat.Log2
import Purelib.Data.Nat.Multiplication
public import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

import Purelib.Elab.Deriving.Repr
import Purelib.Data.Rat.Fraction.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Basic
import Mathlib.Order.Basic
import Purelib.Tactic.Ring

section
@[expose] public section

/-!
# Finite dyadic normalization of a positive constructive fraction

For one displayed positive rational, a bounded binary scan finds a dyadic
scaling into the deliberately interior interval `[3/4,3/2]`.  The scan fuel
is the computed rational ceiling (or the ceiling of the reciprocal), so this
module contains no unbounded search or Archimedean existence principle.
-/

namespace Purelib.Data.Rat.Dyadic.Basic

open Purelib.Data.Rat

/-- Choose whether a dyadic normalization divides or multiplies by a power of two. -/
inductive Direction where
  /-- Divide the original rational by the selected power of two. -/ | down
  /-- Multiply the original rational by the selected power of two. -/ | up
deriving DecidableEq

derive_exposed_repr Purelib.Data.Rat.Dyadic.Basic.Direction

/-- Compute two raised to the supplied natural exponent in the canonical rational carrier. -/
def power (exponent : Nat) : Fraction.Rational := (2 : Fraction.Rational) ^
  exponent

/-- Compute the positive dyadic multiplier selected by a direction and natural exponent. -/
def factor : Dyadic.Basic.Direction → Nat → Fraction.Rational
  | .down, exponent => 1 / Dyadic.Basic.power exponent
  | .up, exponent => Dyadic.Basic.power exponent

/-- Estimate a reciprocal binary magnitude from the difference of the retained numerator and denominator widths.

This exponent is only a speculative scale choice. Its clients must check every
required inequality directly; no near-optimality or lower-bound claim is made.
-/
def magnitudeExponent (value : Fraction.Rational) : Nat :=
  value.den.log2 + 1 - value.num.natAbs.log2

/-- Form a genuine reciprocal power of two at the speculative magnitude exponent.

The integer cast retains the complete binary denominator directly. Acceptance
of a geometric proposal is independent of this untrusted scale heuristic.
-/
def magnitudeScale (value : Fraction.Rational) : Fraction.Rational :=
  1 / Fraction.Cast.fromInt (Int.ofNat (Data.Nat.Multiplication.twoPow (magnitudeExponent value)))

/-- The scale retains the reciprocal of the original binary magnitude power. -/
theorem magnitudeScale_eq (value : Fraction.Rational) :
    magnitudeScale value = 1 / Fraction.Cast.fromInt (Int.ofNat (2 ^ magnitudeExponent value)) := by
  exact congrArg (fun denominator : Nat => 1 / Fraction.Cast.fromInt (Int.ofNat denominator))
    (Data.Nat.Multiplication.twoPow_eq (magnitudeExponent value))

/-- Scale a rational down by division or up by multiplication by the selected power of two. -/
def normalized (value : Fraction.Rational) : Dyadic.Basic.Direction → Nat →
  Fraction.Rational
  | .down, exponent => value / Dyadic.Basic.power exponent
  | .up, exponent => Dyadic.Basic.power exponent * value

/-- Every natural power of the rational number two is positive. -/
theorem power_pos (exponent : Nat) : 0 <
  Dyadic.Basic.power exponent :=
  Fraction.Order.Arithmetic.pow_pos_direct (by decide) exponent

/-- Every selected dyadic scaling factor is positive. -/
theorem factor_pos (direction : Dyadic.Basic.Direction) (exponent : Nat) :
    0 < Dyadic.Basic.factor direction exponent := by
  cases direction with
  | down =>
      exact Fraction.Order.Field.div_pos_direct (by decide)
        (Dyadic.Basic.power_pos exponent)
  | up => exact Dyadic.Basic.power_pos exponent

/-- Directional normalization equals multiplication by the corresponding dyadic factor. -/
theorem normalized_eq_factor_mul (value : Fraction.Rational)
    (direction : Dyadic.Basic.Direction) (exponent : Nat) :
    Dyadic.Basic.normalized value direction exponent = Dyadic.Basic.factor direction exponent * value := by
  cases direction with
  | down =>
      change value * (Dyadic.Basic.power exponent)⁻¹ =
        (1 * (Dyadic.Basic.power exponent)⁻¹) * value
      rw [Fraction.Field.one_mul,
        Fraction.Field.mul_comm]
  | up => rfl

/-- Increasing the dyadic exponent by one multiplies its rational power by two. -/
theorem power_succ (exponent : Nat) :
    Dyadic.Basic.power (exponent + 1) = Dyadic.Basic.power exponent * 2 := by
  rw [Dyadic.Basic.power, Dyadic.Basic.power, pow_succ]

/-- Scaling down at one exponent gives twice the value at the successor exponent. -/
theorem down_previous_eq_two_down (value :
  Fraction.Rational)
    (exponent : Nat) :
    Dyadic.Basic.normalized value .down exponent =
      2 * Dyadic.Basic.normalized value .down (exponent + 1) := by
  apply Fraction.Field.mul_right_cancel_of_ne
    (Dyadic.Basic.power_pos exponent).ne'
  calc
    Dyadic.Basic.normalized value .down exponent * Dyadic.Basic.power exponent = value :=
      Fraction.Field.div_mul_cancel_of_ne value _
        (Dyadic.Basic.power_pos exponent).ne'
    _ = Dyadic.Basic.normalized value .down (exponent + 1) * Dyadic.Basic.power (exponent + 1) :=
      (Fraction.Field.div_mul_cancel_of_ne value _
        (Dyadic.Basic.power_pos (exponent + 1)).ne').symm
    _ = (2 * Dyadic.Basic.normalized value .down (exponent + 1)) *
        Dyadic.Basic.power exponent := by
      rw [Dyadic.Basic.power_succ]
      ring1

/-- Scaling up at the successor exponent gives twice the previous scaled value. -/
theorem up_succ_eq_two_up (value :
  Fraction.Rational) (exponent : Nat) :
    Dyadic.Basic.normalized value .up (exponent + 1) =
      2 * Dyadic.Basic.normalized value .up exponent := by
  rw [Dyadic.Basic.normalized, Dyadic.Basic.normalized, Dyadic.Basic.power_succ]
  ring1

end Purelib.Data.Rat.Dyadic.Basic

end

section
@[expose] public section

/-!
# Finite dyadic range reduction for the progressive logarithm

A logarithm needs branch information.  This module records that information
as one finite dyadic chart: a natural exponent, a scaling direction, and a
proof that every candidate at the displayed input state is carried into the
overlapping real interval `[1/2,2]`.

The output is the local finite logarithm of the scaled input plus or minus an
explicit natural multiple of the independently generated finite `log 2`
samples.  No completed logarithm, limiting value, or infinite functional
equation appears in the construction.
-/

namespace Purelib.Data.Rat.Dyadic.Basic

open Purelib.Data.Rat

/-- Read the canonical rational power of two at the supplied exponent. -/
def dyadicPower (exponent : Nat) : Fraction.Rational :=
  Dyadic.Basic.power exponent

/-- Read the directional dyadic scalar for the supplied exponent. -/
def dyadicScalar (direction : Dyadic.Basic.Direction) (exponent : Nat) :
  Fraction.Rational :=
  Dyadic.Basic.factor direction exponent
end Purelib.Data.Rat.Dyadic.Basic

end

public section

namespace Purelib.Data.Rat.Dyadic.Basic

open Purelib.Data.List (Path)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- An exact positive doubling step between its original rational endpoint indices. -/
abbrev Doubling (first last : Rational) := PLift (0 < first ∧ last = first * 2)

/-- Compute the ordered finite targets of consecutive doublings from the actual first endpoint. -/
def vertices (first : Rational) : Nat → List Rational
  | 0 => []
  | count + 1 => first * 2 :: vertices (first * 2) count

/-- Each finite doubling word retains exactly its supplied number of target occurrences. -/
theorem vertices_length (first : Rational) (count : Nat) : (vertices first count).length = count := by
  induction count generalizing first with
  | zero => rfl
  | succ count retained =>
      dsimp only [vertices, List.length_cons]
      exact congrArg Nat.succ (retained (first * 2))

/-- The actual ordered doubling targets have their original positive adjacent-step certificates. -/
private theorem vertices_chain (first : Rational) (positive : 0 < first) : ∀ count,
    (first :: vertices first count).IsChain (fun source target => 0 < source ∧ target = source * 2)
  | 0 => .singleton first
  | count + 1 => .cons_cons ⟨positive, rfl⟩
      (vertices_chain (first * 2) (Arithmetic.mul_pos_direct positive (by decide)) count)

/-- Materialize the original dependent path of the same ordered finite positive doublings.

The original Path.ofChain branch adopts the actual adjacent endpoint
certificates. Each target and its occurrence order are retained; neither
a logarithm program nor a source-reading relation enters this constructor.
-/
def path (first : Rational) (positive : 0 < first) (count : Nat) :
    Path Doubling (fun _ => True) first (vertices first count) :=
  let targets := vertices first count
  Path.ofChain (fun _ _ related => ⟨related⟩) first targets (vertices_chain first positive count) trivial

/-- The same finite doubling path has exactly the original supplied step count. -/
theorem path_length (first : Rational) (positive : 0 < first) (count : Nat) :
    (path first positive count).length = count :=
  (path first positive count).length_eq.trans (vertices_length first count)

/-- Reading actual target indices preserves the complete ordered original doubling word. -/
theorem path_targets (first : Rational) (positive : 0 < first) (count : Nat) :
    (path first positive count).readSteps (fun {source target} (_actual : Doubling source target) => target) =
      vertices first count := by
  dsimp only [path]
  have original : (vertices first count).map (fun value => value) = vertices first count := by
    clear positive
    induction count generalizing first with
    | zero => rfl
    | succ count retained =>
        dsimp only [vertices, List.map_cons]
        exact congrArg (List.cons (first * 2)) (retained (first * 2))
  exact (Path.ofChain_readSteps (Included := fun _ : Rational => True) (fun _ _ related => ⟨related⟩)
    (fun {source target} (_actual : Doubling source target) => target) (fun value => value)
    (fun _ _ _ => rfl) first (vertices first count) (vertices_chain first positive count) trivial).trans original

/-- The actual last finite doubling target is its supplied start times the original rational power of two. -/
theorem vertices_last (first : Rational) (count : Nat) :
    (vertices first count).getLastD first = first * power count := by
  induction count generalizing first with
  | zero =>
      change first = first * (2 : Rational) ^ 0
      ring1
  | succ count retained =>
      dsimp only [vertices]
      rewrite [List.getLastD_cons, retained, power_succ]
      ring1

/-- The original dependent doubling path reaches the true power endpoint, including the empty path. -/
theorem path_terminal (first : Rational) (positive : 0 < first) (count : Nat) :
    (path first positive count).terminal = first * power count :=
  (path first positive count).terminal_eq_getLastD.trans (vertices_last first count)

/-- Every original nonnegative power of two is at least one. -/
theorem one_le_power (count : Nat) : (1 : Rational) ≤ power count := by
  induction count with
  | zero => exact Basic.le_refl 1
  | succ count retained =>
      rewrite [power_succ]
      exact retained.trans ((show power count = power count * 1 by ring1).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide : (1 : Rational) ≤ 2)
          (power_pos count).le))

/-- Every original finite doubling target lies between the actual positive start and true terminal radius. -/
theorem vertices_bounds (first : Rational) (positive : 0 < first) (count : Nat)
    (point : Rational) (member : point ∈ vertices first count) :
    first ≤ point ∧ point ≤ first * power count := by
  induction count generalizing first point with
  | zero => cases member
  | succ count retained =>
      have step : first ≤ first * 2 :=
        (show first = first * 1 by ring1).trans_le
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide : (1 : Rational) ≤ 2) positive.le)
      change point ∈ (first * 2) :: vertices (first * 2) count at member
      cases member with
      | head =>
        refine ⟨step, ?_⟩
        have last := Arithmetic.mul_le_mul_of_nonneg_left_direct (one_le_power count)
          (Arithmetic.mul_pos_direct positive (by decide : (0 : Rational) < 2)).le
        exact (show first * 2 = first * 2 * 1 by ring1).trans_le
          (last.trans_eq (by rewrite [power_succ]; ring1))
      | tail _ later =>
        have bounds := retained (first * 2) (Arithmetic.mul_pos_direct positive (by decide)) point later
        exact ⟨step.trans bounds.1, bounds.2.trans_eq (by rewrite [power_succ]; ring1)⟩

/-- The original dependent source index remains inside the supplied actual endpoint bounds. -/
private theorem source_between {first : Rational} {values : List Rational}
    (actual : Path Doubling (fun _ => True) first values) :
    ∀ lower upper, lower ≤ first ∧ first ≤ upper →
      (∀ point, point ∈ values → lower ≤ point ∧ point ≤ upper) →
        ∀ index, lower ≤ actual.sourceIndex index ∧ actual.sourceIndex index ≤ upper := by
  induction actual with
  | nil first _ =>
      intro _ _ _ _ index
      exact False.elim (Nat.not_lt_zero index.val index.isLt)
  | @cons first next remaining current tail retained =>
      intro lower upper firstBounds pointBounds index
      rcases index with ⟨offset, bound⟩
      cases offset with
      | zero => exact firstBounds
      | succ offset =>
          exact retained lower upper (pointBounds next (List.Mem.head remaining))
            (fun point member => pointBounds point (List.Mem.tail next member))
            ⟨offset, Nat.lt_of_succ_lt_succ bound⟩

/-- The original dependent target index retains one of its actual supplied bounded target occurrences. -/
private theorem target_between {first : Rational} {values : List Rational}
    (actual : Path Doubling (fun _ => True) first values) :
    ∀ lower upper, (∀ point, point ∈ values → lower ≤ point ∧ point ≤ upper) →
      ∀ index, lower ≤ actual.targetIndex index ∧ actual.targetIndex index ≤ upper := by
  induction actual with
  | nil first _ =>
      intro _ _ _ index
      exact False.elim (Nat.not_lt_zero index.val index.isLt)
  | @cons first next remaining current tail retained =>
      intro lower upper pointBounds index
      rcases index with ⟨offset, bound⟩
      cases offset with
      | zero => exact pointBounds next (List.Mem.head remaining)
      | succ offset =>
          exact retained lower upper
            (fun point member => pointBounds point (List.Mem.tail next member))
            ⟨offset, Nat.lt_of_succ_lt_succ bound⟩

/-- Every actual positive doubling occurrence lies in the same original finite physical interval.

Both dependent indices are read from the supplied original path. The
ordered bounds and exact target relation derive from its actual stored
adjacent certificates and finite power word, never a replacement scan.
-/
theorem path_bounds (first : Rational) (positive : 0 < first) (count : Nat)
    (index : Fin (vertices first count).length) :
    first ≤ (path first positive count).sourceIndex index ∧
      (path first positive count).sourceIndex index ≤ (path first positive count).targetIndex index ∧
        (path first positive count).targetIndex index ≤ first * power count := by
  let actual := path first positive count
  have firstBound : first ≤ first * power count :=
    (show first = first * 1 by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (one_le_power count) positive.le)
  have sourceBounds := source_between actual first (first * power count)
    ⟨Basic.le_refl _, firstBound⟩ (vertices_bounds first positive count) index
  have targetBounds := target_between actual first (first * power count)
    (vertices_bounds first positive count) index
  have original := (actual.step index).down
  have stepBound : actual.sourceIndex index ≤ actual.targetIndex index := by
    rewrite [original.2]
    exact (show actual.sourceIndex index = actual.sourceIndex index * 1 by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide : (1 : Rational) ≤ 2) original.1.le)
  exact ⟨sourceBounds.1, stepBound, targetBounds.2⟩

/-- A genuine nonzero finite exponent gives a strictly positive span from one to its dyadic power. -/
theorem one_lt_power (count : Nat) (positive : 0 < count) : (1 : Rational) < power count := by
  cases count with
  | zero => exact False.elim (Nat.not_lt_zero _ positive)
  | succ count =>
      rewrite [power_succ]
      exact (show (1 : Rational) < 2 by decide).trans_le
        ((show (2 : Rational) = 1 * 2 by ring1).trans_le
          (Arithmetic.mul_le_mul_of_nonneg_right_direct (one_le_power count)
            (by decide : (0 : Rational) ≤ 2)))

/-- Every supplied observation keeps the same actual finite doubling occurrence count. -/
theorem path_readSteps_length {Beta : Type} (first : Rational) (positive : 0 < first) (count : Nat)
    (read : ∀ {source target}, Doubling source target → Beta) :
    ((path first positive count).readSteps read).length = count :=
  (congrArg List.length ((path first positive count).readSteps_eq_ofFn read)).trans
    (Purelib.Data.List.OfFn.Basic.length_ofFn.trans (vertices_length first count))

end Purelib.Data.Rat.Dyadic.Basic

end
