module

public import Purelib.Data.Rat.Interval.Bisection
public import Purelib.Integration.Partition.Interval
public import Purelib.Integration.Partition.Length
import Purelib.Integration.Partition.Interval.Chain
public import Purelib.Integration.Partition.Interval.Reflection
import Purelib.Data.List.Reverse
import Purelib.Data.List.Append
import Purelib.Tactic.Ring
import Purelib.Data.List.Map

/-! # Endpoint chains of the original dyadic rational bisections -/

namespace Purelib.Integration.Partition.Interval

open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Data.Rat.Interval (Bounds)
open Data.Rat.Interval.Bisection (leftHalf rightHalf parts parts_split)

/-- Read the ordered endpoint intervals of the original dyadic bisection parts. -/
@[expose] public def dyadic (span : Bounds) (depth : Nat) : List Interval :=
  (parts depth span).map fun part => ⟨part.lower, part.upper⟩

/-- The next dyadic interval word concatenates the two actual midpoint half words. -/
public theorem dyadic_split (span : Bounds) (depth : Nat) :
    dyadic span (depth + 1) = dyadic (leftHalf span) depth ++ dyadic (rightHalf span) depth := by
  change (parts (depth + 1) span).map _ = _
  rw [parts_split, Map.map_append]
  rfl

/-- The original dyadic intervals form an exact chain from the lower to the upper endpoint. -/
public theorem dyadic_chain (span : Bounds) (depth : Nat) :
    Chain span.lower span.upper (dyadic span depth) := by
  induction depth generalizing span with
  | zero => exact .cons (.nil span.upper)
  | succ depth retained =>
      rw [dyadic_split]
      exact (retained (leftHalf span)).append (retained (rightHalf span))

/-- Every original dyadic interval has ordered endpoints, including stationary intervals. -/
public theorem dyadic_ordered (span : Bounds) (depth : Nat) :
    ∀ interval ∈ dyadic span depth, interval.start ≤ interval.finish := by
  intro interval member
  obtain ⟨part, _, equal⟩ := Map.mem_map.mp member
  exact equal ▸ part.valid

/-- Each actual dyadic interval has the retained width times the requested half power. -/
public theorem dyadic_signedLength (span : Bounds) (depth : Nat) {interval : Interval}
    (member : interval ∈ dyadic span depth) :
    interval.signedLength = span.width * (1 / 2 : Rational) ^ depth := by
  obtain ⟨part, found, equal⟩ := Map.mem_map.mp member
  exact equal ▸ Data.Rat.Interval.Bisection.parts_width depth span found

/-- Both endpoints of each original dyadic interval lie in the retained span. -/
public theorem dyadic_contained (span : Bounds) (depth : Nat) {interval : Interval}
    (member : interval ∈ dyadic span depth) : span.Contains interval.start ∧ span.Contains interval.finish := by
  obtain ⟨part, found, equal⟩ := Map.mem_map.mp member
  have left : part.Contains part.lower := ⟨Fraction.Order.Basic.le_refl _, part.valid⟩
  have right : part.Contains part.upper := ⟨part.valid, Fraction.Order.Basic.le_refl _⟩
  exact equal ▸ ⟨Data.Rat.Interval.Bisection.parts_subset depth span found left,
    Data.Rat.Interval.Bisection.parts_subset depth span found right⟩

/-- Every dyadic span at the same depth has the same number of original intervals. -/
private theorem dyadic_same_length (first last : Bounds) (depth : Nat) :
    (dyadic first depth).length = (dyadic last depth).length := by
  induction depth generalizing first last with
  | zero => rfl
  | succ depth retained =>
    rw [dyadic_split first depth, dyadic_split last depth, Append.length_append, Append.length_append,
      retained (leftHalf first) (leftHalf last), retained (rightHalf first) (rightHalf last)]

/-- An affine map of the original endpoint coordinates carries the same dyadic occurrences to the target span.

The retained order is the original order, and both supplied endpoint
equations identify the exact target span. Degenerate spans are allowed.
-/
public theorem dyadic_affine (source target : Bounds) (depth : Nat) (offset scale : Rational)
    (first : offset + scale * source.lower = target.lower)
    (last : offset + scale * source.upper = target.upper) :
    (dyadic source depth).map (fun cell => ⟨offset + scale * cell.start, offset + scale * cell.finish⟩) =
      dyadic target depth := by
  let image (x : Rational) := offset + scale * x
  have chain := (dyadic_chain source depth).mapEndpoints image
  change Chain (offset + scale * source.lower) (offset + scale * source.upper) _ at chain
  rw [first, last] at chain
  have width : target.width = scale * source.width := by
    change target.upper - target.lower = scale * (source.upper - source.lower)
    rw [← first, ← last]
    ring1
  apply chain.eq_of_uniform_step (step := target.width * (1 / 2 : Rational) ^ depth) (dyadic_chain target depth)
  · rw [Map.length_map]
    exact dyadic_same_length source target depth
  · intro cell member
    obtain ⟨original, found, equal⟩ := Map.mem_map.mp member
    cases equal
    have step := dyadic_signedLength source depth found
    change original.finish - original.start = source.width * (1 / 2 : Rational) ^ depth at step
    change offset + scale * original.finish = (offset + scale * original.start) +
      target.width * (1 / 2 : Rational) ^ depth
    rw [width]
    calc
      _ = (offset + scale * original.start) + scale * (original.finish - original.start) := by ring1
      _ = _ := by rw [step]; ring1
  · intro cell member
    have step := dyadic_signedLength target depth member
    change cell.finish - cell.start = _ at step
    rw [← step]
    ring1

/-- Reflecting and reversing the same dyadic intervals gives exactly the reflected target dyadic span. -/
public theorem dyadic_reflection (source target : Bounds) (depth : Nat) (center : Rational)
    (first : center - source.upper = target.lower) (last : center - source.lower = target.upper) :
    (dyadic source depth).reverse.map (reflection center) = dyadic target depth := by
  have chain := (dyadic_chain source depth).reflection center
  rw [first, last] at chain
  have width : target.width = source.width := by
    change target.upper - target.lower = source.upper - source.lower
    rw [← first, ← last]
    ring1
  apply chain.eq_of_uniform_step (step := target.width * (1 / 2 : Rational) ^ depth) (dyadic_chain target depth)
  · rw [Map.length_map, Reverse.length_reverse]
    exact dyadic_same_length source target depth
  · intro cell member
    obtain ⟨original, found, equal⟩ := Map.mem_map.mp member
    cases equal
    have step := dyadic_signedLength source depth (((Reverse.mem_reverse _).mp found))
    change original.finish - original.start = source.width * (1 / 2 : Rational) ^ depth at step
    change center - original.start = (center - original.finish) + target.width * (1 / 2 : Rational) ^ depth
    rw [width, ← step]
    ring1
  · intro cell member
    have step := dyadic_signedLength target depth member
    change cell.finish - cell.start = _ at step
    rw [← step]
    ring1

end Purelib.Integration.Partition.Interval
