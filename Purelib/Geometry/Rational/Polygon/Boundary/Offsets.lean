module

public import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Polygon.Collar.Interpolation
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Chords within the same retained boundary offsets -/

public section

namespace Purelib.Geometry.Rational.Polygon.Boundary

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational.Affine

variable {count : Nat}

/-- Changing a paid positive width at the same original vertex stays clear of every closed boundary edge.

Every intermediate width remains positive and pays the same common
request. The original full-edge clearance applies at query parameter zero;
the affine width identity identifies the whole radial query chord.
-/
theorem offset_width_chord_disjoint {positive : 0 < count} {coordinates : Fin count → Canonical}
    (directions : (vertex : Fin count) →
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : NonneighborBound positive coordinates allowance)
    {firstWidth lastWidth : Fraction.Rational} (firstPositive : 0 < firstWidth) (lastPositive : 0 < lastWidth)
    (firstPaid : firstWidth ≤ Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance)
    (lastPaid : lastWidth ≤ Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance)
    (vertex edge : Fin count) (sourceTime queryTime : Fraction.Rational)
    (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1) (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    (point positive coordinates edge sourceTime ≠
      line (Collar.point (coordinates vertex) (directions vertex).val firstWidth)
        (Collar.point (coordinates vertex) (directions vertex).val lastWidth -
          Collar.point (coordinates vertex) (directions vertex).val firstWidth) queryTime) ∧
    (point positive coordinates edge sourceTime ≠
      line (Collar.point (coordinates vertex) (-(directions vertex).val) firstWidth)
        (Collar.point (coordinates vertex) (-(directions vertex).val) lastWidth -
          Collar.point (coordinates vertex) (-(directions vertex).val) firstWidth) queryTime) := by
  let width := firstWidth + queryTime * (lastWidth - firstWidth)
  have bounds := Box.coordinate_between
    ⟨Basic.min_le_left firstWidth lastWidth, firstPaid⟩
    ⟨Basic.min_le_right firstWidth lastWidth, lastPaid⟩ queryUnit
  have lowerPositive := Basic.lt_min firstPositive lastPositive
  have widthPositive : 0 < width :=
    ⟨Basic.le_trans _ _ _ lowerPositive.1 bounds.1,
      fun reverse => lowerPositive.2 (Basic.le_trans _ _ _ bounds.1 reverse)⟩
  have clear := offset_chord_disjoint directions allowance allowancePositive separated widthPositive
    (fun index => Basic.le_trans _ _ _ bounds.2 (Collar.widthRequest_le_displacement positive coordinates
      (fun index => (directions index).val) allowance index))
    (fun index => Basic.le_trans _ _ _ bounds.2 (Collar.widthRequest_le_edge positive coordinates
      (fun index => (directions index).val) allowance index)) vertex edge sourceTime 0 sourceUnit
        ⟨Basic.le_refl _, by decide⟩
  rewrite [Collar.point_line_width, Collar.point_line_width]
  simpa only [line_zero] using clear

/-- Every bounded subsegment of either paid offset chord misses the same original closed boundary.

Both retained chord parameters remain independent of the original edge
parameter. Affine interpolation keeps the query inside the original unit
chord, so its full-boundary exclusion supplies the subsegment law.
-/
theorem offset_subsegment_disjoint {positive : 0 < count} {coordinates : Fin count → Canonical}
    (directions : (vertex : Fin count) →
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : NonneighborBound positive coordinates allowance)
    {width : Fraction.Rational} (widthPositive : 0 < width)
    (paid : width ≤ Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance)
    (selected edge : Fin count) (first last sourceTime queryTime : Fraction.Rational)
    (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1)
    (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1) (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    let right (time : Fraction.Rational) :=
      line (Collar.point (coordinates selected) (directions selected).val width)
        (Collar.point (coordinates (Successor.cyclicSuccessor positive selected))
          (directions (Successor.cyclicSuccessor positive selected)).val width -
            Collar.point (coordinates selected) (directions selected).val width) time
    let left (time : Fraction.Rational) :=
      line (Collar.point (coordinates selected) (-(directions selected).val) width)
        (Collar.point (coordinates (Successor.cyclicSuccessor positive selected))
          (-(directions (Successor.cyclicSuccessor positive selected)).val) width -
            Collar.point (coordinates selected) (-(directions selected).val) width) time
    (point positive coordinates edge sourceTime ≠ line (right first) (right last - right first) queryTime) ∧
      (point positive coordinates edge sourceTime ≠ line (left first) (left last - left first) queryTime) := by
  have queryBounds := Box.coordinate_between firstUnit lastUnit queryUnit
  have clear := offset_chord_disjoint directions allowance allowancePositive separated widthPositive
    (fun index => Basic.le_trans _ _ _ paid (Collar.widthRequest_le_displacement positive coordinates
      (fun index => (directions index).val) allowance index))
    (fun index => Basic.le_trans _ _ _ paid (Collar.widthRequest_le_edge positive coordinates
      (fun index => (directions index).val) allowance index))
    selected edge sourceTime (first + queryTime * (last - first)) sourceUnit queryBounds
  dsimp only
  rewrite [line_between, line_between]
  exact clear

/-- The chord between opposite offsets of a strict interior edge point misses every other original edge.

Its signed width stays between the two paid endpoint widths. A nonzero
width lies on the corresponding right or left offset chord, whose complete
boundary exclusion is already certified. At zero width, embeddedness of
the original boundary excludes every other edge at that strict parameter.
-/
theorem offset_crossing_disjoint {positive : 0 < count} {coordinates : Fin count → Canonical}
    (embedded : Embedded positive coordinates)
    (directions : (vertex : Fin count) →
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : NonneighborBound positive coordinates allowance)
    {width : Fraction.Rational} (widthPositive : 0 < width)
    (paid : width ≤ Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance)
    (selected edge : Fin count) (different : edge ≠ selected) (parameter : Fraction.Rational)
    (interior : 0 < parameter ∧ parameter < 1) (sourceTime queryTime : Fraction.Rational)
    (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1) (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    let next := Successor.cyclicSuccessor positive selected
    let direction := line (directions selected).val ((directions next).val - (directions selected).val) parameter
    let center := point positive coordinates selected parameter
    point positive coordinates edge sourceTime ≠
      line (Collar.point center direction width)
        (Collar.point center (-direction) width - Collar.point center direction width) queryTime := by
  let next := Successor.cyclicSuccessor positive selected
  let center := point positive coordinates selected parameter
  let direction := line (directions selected).val ((directions next).val - (directions selected).val) parameter
  let signedWidth := width + queryTime * (-width - width)
  have negativeBound : -width ≤ width := Arithmetic.neg_le_self_of_nonnegative widthPositive.1
  have bounds := Box.coordinate_between ⟨negativeBound, Basic.le_refl width⟩
    ⟨Basic.le_refl (-width), negativeBound⟩ queryUnit
  have clear {offset : Fraction.Rational} (offsetPositive : 0 < offset)
      (offsetPaid : offset ≤
        Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance) :=
    offset_chord_disjoint directions allowance allowancePositive separated offsetPositive
      (fun index => Basic.le_trans _ _ _ offsetPaid (Collar.widthRequest_le_displacement positive coordinates
        (fun index => (directions index).val) allowance index))
      (fun index => Basic.le_trans _ _ _ offsetPaid (Collar.widthRequest_le_edge positive coordinates
        (fun index => (directions index).val) allowance index)) selected edge sourceTime parameter sourceUnit
        ⟨interior.1.1, interior.2.1⟩
  dsimp only
  rewrite [Collar.point_neg_direction, Collar.point_line_width]
  change point positive coordinates edge sourceTime ≠ Collar.point center direction signedWidth
  by_cases zero : signedWidth = 0
  · rewrite [zero, Collar.point_zero]
    intro same
    have contact := (embedded edge selected sourceTime parameter sourceUnit ⟨interior.1.1, interior.2.1⟩).mp same
    rcases contact with same | nextContact | previousContact
    · exact different same.1
    · have positiveParameter := interior.1
      rewrite [nextContact.2.2] at positiveParameter
      exact (by decide : ¬((0 : Fraction.Rational) < 0)) positiveParameter
    · have parameterSmall := interior.2
      rewrite [previousContact.2.2] at parameterSmall
      exact (by decide : ¬((1 : Fraction.Rational) < 1)) parameterSmall
  · by_cases positiveWidth : 0 < signedWidth
    · have avoid := (clear positiveWidth (Basic.le_trans _ _ _ bounds.2 paid)).1
      rewrite [Collar.point_line] at avoid
      exact avoid
    · have nonpositive : signedWidth ≤ 0 := by
        rcases Basic.le_total signedWidth 0 with nonpositive | nonnegative
        · exact nonpositive
        · exact (positiveWidth ⟨nonnegative,
            fun reverse => zero (Basic.le_antisymm _ _ reverse nonnegative)⟩).elim
      have negative : signedWidth < 0 :=
        ⟨nonpositive, fun reverse => zero (Basic.le_antisymm _ _ nonpositive reverse)⟩
      have negativePositive : 0 < -signedWidth := by
        have negated := Arithmetic.neg_lt_neg_direct negative
        have zeroNeg : -(0 : Fraction.Rational) = 0 := by decide
        rewrite [zeroNeg] at negated
        exact negated
      have negativePaid : -signedWidth ≤ width := by
        have negated := Arithmetic.neg_le_neg_direct bounds.1
        have doubleNeg : -(-width) = width := by ring1
        rewrite [doubleNeg] at negated
        exact negated
      have avoid := (clear negativePositive (Basic.le_trans _ _ _ negativePaid paid)).2
      rewrite [Collar.point_line_neg, Collar.point_neg_direction] at avoid
      have doubleNeg : -(-signedWidth) = signedWidth := by ring1
      rewrite [doubleNeg] at avoid
      exact avoid

/-- At a rightmost original vertex, one of the opposite positive-width offsets lies to the right of every vertex.

Strict forward projections forbid a horizontal common direction at such a
vertex. The sign of its imaginary coordinate therefore selects an offset
with strictly larger real coordinate. No embedding, width payment or new
direction search is needed for this exterior comparison.
-/
theorem rightmost_offset_exterior {positive : 0 < count} {coordinates : Fin count → Canonical}
    (directions : (vertex : Fin count) →
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)))
    (vertex : Fin count) (maximal : ∀ index, (coordinates index).re ≤ (coordinates vertex).re)
    {width : Fraction.Rational} (widthPositive : 0 < width) :
    (∀ index, (coordinates index).re < (Collar.point (coordinates vertex) (directions vertex).val width).re) ∨
      (∀ index, (coordinates index).re < (Collar.point (coordinates vertex) (-(directions vertex).val) width).re) := by
  have forward :
      0 < Collar.projection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (directions vertex).val ∧
      0 < Collar.projection (coordinates vertex)
        (coordinates (Successor.cyclicSuccessor positive vertex)) (directions vertex).val := by
    constructor
    · simpa only [Collar.projection, Purelib.Data.Gaussian.Basic.sub_re, Purelib.Data.Gaussian.Basic.sub_im]
        using (directions vertex).property.1
    · simpa only [Collar.projection, Purelib.Data.Gaussian.Basic.sub_re, Purelib.Data.Gaussian.Basic.sub_im]
        using (directions vertex).property.2
  have imaginaryNonzero : (directions vertex).val.im ≠ 0 := by
    intro zero
    have incoming : 0 ≤ (coordinates vertex).re -
        (coordinates (Predecessor.cyclicPredecessor positive vertex)).re :=
      Arithmetic.sub_nonneg_direct (maximal _)
    have outgoing : (coordinates (Successor.cyclicSuccessor positive vertex)).re - (coordinates vertex).re ≤ 0 := by
      have bounded := Arithmetic.sub_le_sub_right_direct (maximal (Successor.cyclicSuccessor positive vertex))
        (coordinates vertex).re
      have zero : (coordinates vertex).re - (coordinates vertex).re = 0 := by ring1
      exact bounded.trans_eq zero
    rcases Basic.le_total (directions vertex).val.re 0 with nonpositive | nonnegative
    · have bounded := Arithmetic.mul_le_mul_of_nonneg_left_direct nonpositive incoming
      have incomingReading : Collar.projection (coordinates (Predecessor.cyclicPredecessor positive vertex))
          (coordinates vertex) (directions vertex).val =
          ((coordinates vertex).re - (coordinates (Predecessor.cyclicPredecessor positive vertex)).re) *
            (directions vertex).val.re := by
        rewrite [Collar.projection, zero]
        ring1
      apply forward.1.2
      rewrite [incomingReading]
      exact bounded.trans_eq (by ring1)
    · have bounded := Arithmetic.mul_le_mul_of_nonneg_right_direct outgoing nonnegative
      have outgoingReading : Collar.projection (coordinates vertex)
          (coordinates (Successor.cyclicSuccessor positive vertex)) (directions vertex).val =
          ((coordinates (Successor.cyclicSuccessor positive vertex)).re - (coordinates vertex).re) *
            (directions vertex).val.re := by
        rewrite [Collar.projection, zero]
        ring1
      apply forward.2.2
      rewrite [outgoingReading]
      exact bounded.trans_eq (by ring1)
  have outside (direction : Canonical) (positiveImaginary : 0 < direction.im) :
      ∀ index, (coordinates index).re < (Collar.point (coordinates vertex) direction width).re := by
    have displacement := Arithmetic.mul_pos_direct widthPositive positiveImaginary
    have moved := Arithmetic.add_lt_add_left_direct displacement (coordinates vertex).re
    have read : (coordinates vertex).re + 0 = (coordinates vertex).re := by ring1
    rewrite [read] at moved
    intro index
    rewrite [Collar.point_read]
    exact ⟨Basic.le_trans _ _ _ (maximal index) moved.1,
      fun reverse => moved.2 (Basic.le_trans _ _ _ reverse (maximal index))⟩
  rcases Basic.le_total 0 (directions vertex).val.im with nonnegative | nonpositive
  · exact .inl (outside _ ⟨nonnegative, fun reverse => imaginaryNonzero
      (Basic.le_antisymm _ _ reverse nonnegative)⟩)
  · have negative : (directions vertex).val.im < 0 :=
      ⟨nonpositive, fun reverse => imaginaryNonzero (Basic.le_antisymm _ _ nonpositive reverse)⟩
    have opposite := Arithmetic.neg_lt_neg_direct negative
    have zeroNeg : -(0 : Fraction.Rational) = 0 := by decide
    rewrite [zeroNeg] at opposite
    exact .inr (outside _ (by simpa only [Purelib.Data.Gaussian.Basic.neg_im] using opposite))

end Purelib.Geometry.Rational.Polygon.Boundary
