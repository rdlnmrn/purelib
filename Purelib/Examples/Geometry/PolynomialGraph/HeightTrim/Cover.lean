module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Finite dyadic strip covers of the original polynomial height trim -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialPosition)

variable {span : Bounds} {depth : Nat}

/-- Bisect the original ordinate span and share one actual midpoint bracket between both children. -/
public def bisect (saved : Slab span depth) : Slab (leftHalf span) depth × Slab (rightHalf span) depth :=
  have middle := ⟨saved.within.1.trans (lower_le_midpoint span),
    (midpoint_le_upper span).trans saved.within.2⟩
  let overlap := bracket (midpoint span) middle depth
  (⟨⟨saved.within.1, middle.2⟩, saved.lower, overlap, saved.lower_eq, rfl⟩,
    ⟨⟨middle.1, saved.within.2⟩, overlap, saved.upper, rfl, saved.upper_eq⟩)

/-- The retained middle bracket is exactly the same original cached value in both children. -/
public theorem bisect_shared (saved : Slab span depth) :
    saved.bisect.1.upper = saved.bisect.2.lower :=
  (rfl)

/-- One retained ordinate span and its depth-indexed pair of original horizontal brackets. -/
public abbrev Slice (depth : Nat) := Σ span : Bounds, Slab span depth

/-- Retain the ordered dyadic subdivision with original endpoint brackets at every leaf. -/
public def parts : (verticalDepth : Nat) → {span : Bounds} → Slab span depth → List (Slice depth)
  | 0, span, saved => [⟨span, saved⟩]
  | next + 1, _, saved =>
    let halves := saved.bisect
    parts next halves.1 ++ parts next halves.2

/-- The ordered uncertainty boxes project from the same retained original slab subdivision. -/
@[expose] public def enclosures (verticalDepth : Nat) (saved : Slab span depth) : List Box :=
  (saved.parts verticalDepth).map fun entry => entry.2.enclosure

/-- Every original ordinate is contained in one of the actual retained subdivision spans. -/
public theorem parts_cover (verticalDepth : Nat) (saved : Slab span depth) {y : Rational}
    (inside : span.Contains y) : ∃ entry ∈ saved.parts verticalDepth, entry.1.Contains y := by
  induction verticalDepth generalizing span with
  | zero => exact ⟨⟨span, saved⟩, List.mem_cons_self, inside⟩
  | succ previous induction =>
    change ∃ entry ∈ saved.bisect.1.parts previous ++ saved.bisect.2.parts previous, entry.1.Contains y
    rcases inside_half inside with first | last
    · obtain ⟨entry, retained, covered⟩ := induction saved.bisect.1 first
      exact ⟨entry, Membership.mem_append.mpr (.inl retained), covered⟩
    · obtain ⟨entry, retained, covered⟩ := induction saved.bisect.2 last
      exact ⟨entry, Membership.mem_append.mpr (.inr retained), covered⟩

/-- The actual original level curve is covered by the retained rational uncertainty boxes. -/
public theorem level_covered (verticalDepth : Nat) (saved : Slab span depth)
    (point : Canonical) (xNonnegative : 0 ≤ point.re) (inside : span.Contains point.im)
    (meet : fiber point.im point.re = 1 / 2) :
    ∃ box ∈ saved.enclosures verticalDepth, box.Contains point := by
  obtain ⟨entry, retained, covered⟩ := saved.parts_cover verticalDepth inside
  exact ⟨entry.2.enclosure, Map.mem_map.mpr ⟨entry, retained, rfl⟩,
    entry.2.level_enclosed point xNonnegative covered meet⟩

/-- Trimmed points missed by all the retained inner strips are covered by the same uncertainty boxes. -/
public theorem missed_covered (verticalDepth : Nat) (saved : Slab span depth)
    (point : Canonical) (inside : span.Contains point.im)
    (trimmed : Trimmed (polynomialPosition height 2 ⟨point.re, point.im⟩))
    (missed : ¬ ∃ entry ∈ saved.parts verticalDepth, entry.2.inner.Contains point) :
    ∃ box ∈ saved.enclosures verticalDepth, box.Contains point := by
  obtain ⟨entry, retained, covered⟩ := saved.parts_cover verticalDepth inside
  exact ⟨entry.2.enclosure, Map.mem_map.mpr ⟨entry, retained, rfl⟩,
    entry.2.unresolved_enclosed point covered trimmed (fun inner => missed ⟨entry, retained, inner⟩)⟩

/-- Total actual cover content on a within-slab dyadic subdivision, using one upper bound on its leaf width. -/
private theorem enclosures_area_le (verticalDepth : Nat) (saved : Slab span depth) (cap : Rational)
    (bounded : (1 / 2 : Rational) ^ verticalDepth * span.width ≤ cap) :
    ((saved.enclosures verticalDepth).map Box.Content.boxContent).sum ≤ ((1 / 2 : Rational) ^ depth + cap) *
      span.width := by
  induction verticalDepth generalizing span with
  | zero =>
    rw [pow_zero, one_mul] at bounded
    change Box.Content.boxContent saved.enclosure + 0 ≤ _
    rw [add_zero]
    apply saved.enclosure_area.trans
    have plus := Arithmetic.add_le_add_right_direct bounded ((1 / 2 : Rational) ^ depth)
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      ((show (1 / 2 : Rational) ^ depth + span.width = span.width + (1 / 2 : Rational) ^ depth by ring1).trans_le
        (plus.trans_eq (by ring1))) span.width_nonneg
  | succ previous induction =>
    let left := saved.bisect.1
    let right := saved.bisect.2
    have halfBound :
        (1 / 2 : Rational) ^ previous * (span.width / 2) ≤ cap := by
      rw [pow_succ] at bounded
      have halves : span.width / 2 = span.width * (1 / 2) := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        exact congrArg (fun value : Rational => span.width * value) (by decide +kernel)
      rw [halves]
      exact (show (1 / 2 : Rational) ^ previous * (span.width * (1 / 2)) =
        ((1 / 2 : Rational) ^ previous * (1 / 2)) * span.width by ring1).trans_le bounded
    have leftBound := induction left ((leftHalf_width span).symm ▸ halfBound)
    have rightBound := induction right ((rightHalf_width span).symm ▸ halfBound)
    have both :=
      Arithmetic.add_le_add_direct leftBound rightBound
    have widths : (leftHalf span).width + (rightHalf span).width = span.width := by
      change (midpoint span - span.lower) + (span.upper - midpoint span) = span.upper - span.lower
      ring1
    unfold enclosures at leftBound rightBound ⊢
    change (((left.parts previous ++ right.parts previous).map _).map Box.Content.boxContent).sum ≤ _
    rw [Map.map_append, Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc]
    refine both.trans_eq ?_
    have scale := congrArg (fun width => ((1 / 2 : Rational) ^ depth + cap) * width) widths
    exact (show _ = ((1 / 2 : Rational) ^ depth + cap) *
      ((leftHalf span).width + (rightHalf span).width) by ring1).trans scale

/-- Total height-trim uncertainty decays with both horizontal bisection and vertical subdivision. -/
public theorem enclosures_area (verticalDepth : Nat) (saved : Slab span depth) :
    ((saved.enclosures verticalDepth).map Box.Content.boxContent).sum ≤
      ((1 / 2 : Rational) ^ depth + (1 / 2 : Rational) ^ verticalDepth * span.width) * span.width :=
  saved.enclosures_area_le verticalDepth _ le_rfl

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
