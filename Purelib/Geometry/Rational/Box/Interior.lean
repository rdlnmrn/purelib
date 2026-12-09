module
public import Purelib.Geometry.Rational.Box.Separation
public import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic

import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

open Purelib.Data.Rat.Fraction.Order

open Purelib

open Purelib.Data.Rat

open Purelib.Geometry

section
@[expose] public section

/-!
# Projective clearance from a strict rational box interior

A displayed rational point strictly inside a rational box has a positive
squared-chordal distance from every affine point outside that box.  The gap
below is deliberately conservative but entirely rational and executable.
It remains positive even when the outside point runs towards projective
infinity, which is exactly what an ordinary affine distance estimate misses.

This is a pointwise finite separation theorem.  It introduces no root,
limit, compactness argument, or completed point.
-/

namespace Purelib.Geometry.Rational.Box.Interior

/-- Minimum of the four displayed coordinate gaps around a strict interior point. -/
def strictCoordinateGap (box : Box) (point :
  Data.Gaussian.Basic.Canonical) : Fraction.Rational :=
  min (point.re - box.xLower)
    (min (box.xUpper - point.re)
      (min (point.im - box.yLower) (box.yUpper - point.im)))

/-- Minimum of the four rational margins from a strictly interior box to its outer box. -/
def strictBoxGap (inner outer : Box) :
  Fraction.Rational :=
  min (inner.xLower - outer.xLower)
    (min (outer.xUpper - inner.xUpper)
      (min (inner.yLower - outer.yLower)
        (outer.yUpper - inner.yUpper)))

/-- Strict containment of boxes gives a positive minimum side gap. -/
theorem strictBoxGap_pos
    {inner outer : Box} (strict : inner.StrictInterior outer) :
    0 < strictBoxGap inner outer := by
  unfold strictBoxGap
  exact Basic.lt_min (Arithmetic.sub_pos_direct strict.left)
    (Basic.lt_min (Arithmetic.sub_pos_direct strict.right)
      (Basic.lt_min (Arithmetic.sub_pos_direct strict.bottom)
        (Arithmetic.sub_pos_direct strict.top)))

/-- A point within the computed coordinate radius of a strictly interior box is already in the outer box. -/
theorem contains_of_within_strictBoxGap
    {inner outer : Box} {point : Data.Gaussian.Basic.Canonical}
    (near :
      inner.xLower - strictBoxGap inner outer < point.re ∧
      point.re < inner.xUpper + strictBoxGap inner outer ∧
      inner.yLower - strictBoxGap inner outer < point.im ∧
      point.im < inner.yUpper + strictBoxGap inner outer) :
    outer.Contains point := by
  let gap := strictBoxGap inner outer
  have gapLeft : gap ≤ inner.xLower - outer.xLower := by
    simpa only [gap, strictBoxGap] using
      (Basic.min_le_left (inner.xLower - outer.xLower)
        (min (outer.xUpper - inner.xUpper)
          (min (inner.yLower - outer.yLower)
            (outer.yUpper - inner.yUpper))))
  have gapRight : gap ≤ outer.xUpper - inner.xUpper := by
    simpa only [gap, strictBoxGap] using
      (Basic.min_le_right (inner.xLower - outer.xLower)
        (min (outer.xUpper - inner.xUpper)
          (min (inner.yLower - outer.yLower)
            (outer.yUpper - inner.yUpper)))).trans (Basic.min_le_left _ _)
  have gapBottom : gap ≤ inner.yLower - outer.yLower := by
    simpa only [gap, strictBoxGap] using
      (Basic.min_le_right (inner.xLower - outer.xLower)
        (min (outer.xUpper - inner.xUpper)
          (min (inner.yLower - outer.yLower)
            (outer.yUpper - inner.yUpper)))).trans
        ((Basic.min_le_right (outer.xUpper - inner.xUpper)
          (min (inner.yLower - outer.yLower)
            (outer.yUpper - inner.yUpper))).trans (Basic.min_le_left _ _))
  have gapTop : gap ≤ outer.yUpper - inner.yUpper := by
    simpa only [gap, strictBoxGap] using
      (Basic.min_le_right (inner.xLower - outer.xLower)
        (min (outer.xUpper - inner.xUpper)
          (min (inner.yLower - outer.yLower)
            (outer.yUpper - inner.yUpper)))).trans
        ((Basic.min_le_right (outer.xUpper - inner.xUpper)
          (min (inner.yLower - outer.yLower)
            (outer.yUpper - inner.yUpper))).trans (Basic.min_le_right _ _))
  have outerLeft : outer.xLower ≤ inner.xLower - gap := by
    have shifted := Arithmetic.sub_le_sub_left_direct gapLeft inner.xLower
    have restore : inner.xLower - (inner.xLower - outer.xLower) = outer.xLower := by ring1
    rewrite [restore] at shifted
    exact shifted
  have outerRight : inner.xUpper + gap ≤ outer.xUpper := by
    have shifted := Arithmetic.add_le_add_right_direct gapRight inner.xUpper
    have restore : (outer.xUpper - inner.xUpper) + inner.xUpper = outer.xUpper := by ring1
    have commute : gap + inner.xUpper = inner.xUpper + gap := by ring1
    rewrite [restore, commute] at shifted
    exact shifted
  have outerBottom : outer.yLower ≤ inner.yLower - gap := by
    have shifted := Arithmetic.sub_le_sub_left_direct gapBottom inner.yLower
    have restore : inner.yLower - (inner.yLower - outer.yLower) = outer.yLower := by ring1
    rewrite [restore] at shifted
    exact shifted
  have outerTop : inner.yUpper + gap ≤ outer.yUpper := by
    have shifted := Arithmetic.add_le_add_right_direct gapTop inner.yUpper
    have restore : (outer.yUpper - inner.yUpper) + inner.yUpper = outer.yUpper := by ring1
    have commute : gap + inner.yUpper = inner.yUpper + gap := by ring1
    rewrite [restore, commute] at shifted
    exact shifted
  exact
    ⟨outerLeft.trans_lt near.1 |>.le,
      near.2.1.trans_le outerRight |>.le,
      outerBottom.trans_lt near.2.2.1 |>.le,
      near.2.2.2.trans_le outerTop |>.le⟩

/-- Strict membership gives a positive minimum gap from the point to the four box sides. -/
theorem strictCoordinateGap_pos
    {box : Box} {point : Data.Gaussian.Basic.Canonical} (strict : box.StrictContains point) :
    0 < strictCoordinateGap box point := by
  unfold strictCoordinateGap
  exact Basic.lt_min (Arithmetic.sub_pos_direct strict.1)
    (Basic.lt_min (Arithmetic.sub_pos_direct strict.2.1)
      (Basic.lt_min (Arithmetic.sub_pos_direct strict.2.2.1)
        (Arithmetic.sub_pos_direct strict.2.2.2)))

/-- Leaving a box costs at least the square of the minimum strict coordinate gap in ordinary Gaussian quadrance. -/
theorem strictCoordinateGap_sq_le_normSq_sub_of_outside
    {box : Box} {point other : Data.Gaussian.Basic.Canonical}
    (strict : box.StrictContains point) (outside : ¬box.Contains other) :
    strictCoordinateGap box point ^ 2 ≤ Data.Gaussian.Norm.Basic.normSq (point -
      other) := by
  let gap := strictCoordinateGap box point
  have gapNonnegative : 0 ≤ gap := (strictCoordinateGap_pos strict).le
  by_cases left : box.xLower ≤ other.re
  · by_cases right : other.re ≤ box.xUpper
    · by_cases bottom : box.yLower ≤ other.im
      · by_cases top : other.im ≤ box.yUpper
        · exact (outside ⟨left, right, bottom, top⟩).elim
        · have above : box.yUpper < other.im := lt_of_not_ge top
          have gapLeEdge : gap ≤ box.yUpper - point.im := by
            exact (Basic.min_le_right _ _).trans
              ((Basic.min_le_right _ _).trans (Basic.min_le_right _ _))
          have edgeLe : box.yUpper - point.im ≤ other.im - point.im :=
            Arithmetic.sub_le_sub_right_direct above.le point.im
          exact Data.Gaussian.Norm.Bounds.sq_le_normSq_sub_of_imaginary_reverse gapNonnegative
            (gapLeEdge.trans edgeLe)
      · have below : other.im < box.yLower := lt_of_not_ge bottom
        have gapLeEdge : gap ≤ point.im - box.yLower := by
          exact (Basic.min_le_right _ _).trans
            ((Basic.min_le_right _ _).trans (Basic.min_le_left _ _))
        have edgeLe : point.im - box.yLower ≤ point.im - other.im :=
          Arithmetic.sub_le_sub_left_direct below.le point.im
        exact Data.Gaussian.Norm.Bounds.sq_le_normSq_sub_of_imaginary_forward gapNonnegative
          (gapLeEdge.trans edgeLe)
    · have rightOf : box.xUpper < other.re := lt_of_not_ge right
      have gapLeEdge : gap ≤ box.xUpper - point.re :=
        (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
      have edgeLe : box.xUpper - point.re ≤ other.re - point.re :=
        Arithmetic.sub_le_sub_right_direct rightOf.le point.re
      exact Data.Gaussian.Norm.Bounds.sq_le_normSq_sub_of_real_reverse gapNonnegative
        (gapLeEdge.trans edgeLe)
  · have leftOf : other.re < box.xLower := lt_of_not_ge left
    have gapLeEdge : gap ≤ point.re - box.xLower := Basic.min_le_left _ _
    have edgeLe : point.re - box.xLower ≤ point.re - other.re :=
      Arithmetic.sub_le_sub_left_direct leftOf.le point.re
    exact Data.Gaussian.Norm.Bounds.sq_le_normSq_sub_of_real_forward gapNonnegative
      (gapLeEdge.trans edgeLe)

/-- A radius fitting strictly between the point and all four box sides is at most the minimum coordinate gap. -/
private theorem radius_le_strictCoordinateGap
    {box : Box} {point : Data.Gaussian.Basic.Canonical} {radius : Fraction.Rational}
    (left : box.xLower + radius < point.re)
    (right : point.re + radius < box.xUpper)
    (bottom : box.yLower + radius < point.im)
    (top : point.im + radius < box.yUpper) :
    radius ≤ strictCoordinateGap box point := by
  have leftGap : radius < point.re - box.xLower := by
    calc
      radius = (box.xLower + radius) + -box.xLower := by ring1
      _ < point.re + -box.xLower :=
        Arithmetic.add_lt_add_right_direct left (-box.xLower)
      _ = point.re - box.xLower := by ring1
  have rightGap : radius < box.xUpper - point.re := by
    calc
      radius = (point.re + radius) + -point.re := by ring1
      _ < box.xUpper + -point.re :=
        Arithmetic.add_lt_add_right_direct right (-point.re)
      _ = box.xUpper - point.re := by ring1
  have bottomGap : radius < point.im - box.yLower := by
    calc
      radius = (box.yLower + radius) + -box.yLower := by ring1
      _ < point.im + -box.yLower :=
        Arithmetic.add_lt_add_right_direct bottom (-box.yLower)
      _ = point.im - box.yLower := by ring1
  have topGap : radius < box.yUpper - point.im := by
    calc
      radius = (point.im + radius) + -point.im := by ring1
      _ < box.yUpper + -point.im :=
        Arithmetic.add_lt_add_right_direct top (-point.im)
      _ = box.yUpper - point.im := by ring1
  unfold strictCoordinateGap
  exact Basic.le_min leftGap.le (Basic.le_min rightGap.le (Basic.le_min bottomGap.le topGap.le))

/-- The uniform four-coordinate strip supplies the same ordinary distance lower bound at every point carrying it. -/
theorem interiorStripRadius_sq_le_normSq_sub_of_outside
    {box : Box} {point other : Data.Gaussian.Basic.Canonical} {radius : Fraction.Rational}
    (positive : 0 < radius)
    (left : box.xLower + radius < point.re)
    (right : point.re + radius < box.xUpper)
    (bottom : box.yLower + radius < point.im)
    (top : point.im + radius < box.yUpper)
    (outside : ¬box.Contains other) :
    radius ^ 2 ≤ Data.Gaussian.Norm.Basic.normSq (point - other) := by
  have strict : box.StrictContains point :=
    ⟨(show box.xLower < box.xLower + radius by
        calc
          box.xLower = box.xLower + 0 := by ring1
          _ < box.xLower + radius :=
            Arithmetic.add_lt_add_left_direct positive
              box.xLower).trans left,
      (show point.re < point.re + radius by
        calc
          point.re = point.re + 0 := by ring1
          _ < point.re + radius :=
            Arithmetic.add_lt_add_left_direct positive
              point.re).trans right,
      (show box.yLower < box.yLower + radius by
        calc
          box.yLower = box.yLower + 0 := by ring1
          _ < box.yLower + radius :=
            Arithmetic.add_lt_add_left_direct positive
              box.yLower).trans bottom,
      (show point.im < point.im + radius by
        calc
          point.im = point.im + 0 := by ring1
          _ < point.im + radius :=
            Arithmetic.add_lt_add_left_direct positive
              point.im).trans top⟩
  have radiusLe := radius_le_strictCoordinateGap left right bottom top
  have squareLe := Arithmetic.pow_le_pow_direct positive.le
    radiusLe 2
  exact squareLe.trans
    (strictCoordinateGap_sq_le_normSq_sub_of_outside strict outside)
end Purelib.Geometry.Rational.Box.Interior

end

section
@[expose] public section

/-!
# Comparing complete CCL profile children with winding-one states

The complete profile refinement is parameterized by an arbitrary finite
pairwise-separated box family.  This module instantiates that interface with
the boxes carried by explicit finite winding-one states.  Every retained
profile child is then compared with the actual numerical states, not with an
unrelated list of boxes.

An owned result records only a displayed Gaussian-rational curve sample in
one state, together with its small polynomial residual and nonzero derivative.
The sample-owner comparison remains pointwise and is never promoted to root
existence.  A separate affine-family scan preserves the stronger semantics
already computed for each profile: either displayed rational factor zeros are
inside the dispatched box, or the complete rational non-pole event cylinder
is outside it.  Neither alternative asserts that a factor zero exists.
-/

namespace Purelib.Geometry.Rational.Box.Interior

/-- Pure rational-box geometry used after the winding comparison. If `inner` stays more than `margin` from every side of
`outer`, and a box lying within `margin` of `sample` is not separated from `inner`, then the displayed sample lies in
`outer`. No limiting point is introduced. -/
theorem contains_sample_of_not_separated_of_protected_margin
    {outer inner nearby : Box}
    {sample : Data.Gaussian.Basic.Canonical}
    {margin : Fraction.Rational}
    (innerLeft : outer.xLower + margin < inner.xLower)
    (innerRight : inner.xUpper < outer.xUpper - margin)
    (innerBottom : outer.yLower + margin < inner.yLower)
    (innerTop : inner.yUpper < outer.yUpper - margin)
    (nearbyLeft : sample.re - margin ≤ nearby.xLower)
    (nearbyRight : nearby.xUpper ≤ sample.re + margin)
    (nearbyBottom : sample.im - margin ≤ nearby.yLower)
    (nearbyTop : nearby.yUpper ≤ sample.im + margin)
    (notSeparated : ¬nearby.Separated inner) :
    outer.Contains sample := by
  have notLeft : ¬nearby.xUpper < inner.xLower :=
    fun separated => notSeparated (Or.inl separated)
  have notRight : ¬inner.xUpper < nearby.xLower :=
    fun separated => notSeparated (Or.inr (Or.inl separated))
  have notBelow : ¬nearby.yUpper < inner.yLower :=
    fun separated => notSeparated (Or.inr (Or.inr (Or.inl separated)))
  have notAbove : ¬inner.yUpper < nearby.yLower :=
    fun separated => notSeparated (Or.inr (Or.inr (Or.inr separated)))
  have leftWithMargin : outer.xLower + margin < sample.re + margin :=
    innerLeft.trans_le ((le_of_not_gt notLeft).trans nearbyRight)
  have rightWithMargin : sample.re - margin < outer.xUpper - margin :=
    nearbyLeft.trans_lt ((le_of_not_gt notRight).trans_lt innerRight)
  have bottomWithMargin : outer.yLower + margin < sample.im + margin :=
    innerBottom.trans_le ((le_of_not_gt notBelow).trans nearbyTop)
  have topWithMargin : sample.im - margin < outer.yUpper - margin :=
    nearbyBottom.trans_lt ((le_of_not_gt notAbove).trans_lt innerTop)
  exact
    ⟨(Arithmetic.lt_of_add_lt_add_right_direct
        leftWithMargin).le,
      (Arithmetic.lt_of_add_lt_add_right_direct (by
        simpa only [sub_eq_add_neg] using rightWithMargin)).le,
      (Arithmetic.lt_of_add_lt_add_right_direct
        bottomWithMargin).le,
      (Arithmetic.lt_of_add_lt_add_right_direct (by
        simpa only [sub_eq_add_neg] using topWithMargin)).le⟩

end Purelib.Geometry.Rational.Box.Interior

end

public section

namespace Purelib.Geometry.Rational.Box.Interior

open Purelib.Data

/-- A candidate within a reference point's strict four-sided strip remains strictly inside the same box.

The weak squared-distance bound uses the whole displayed strip. Strictness
comes from the reference point's four side margins, without another box or
square-root construction.
-/
theorem strictContains_of_margins_of_normSq_sub_le
    {box : Rational.Box} {reference candidate : Gaussian.Basic.Canonical} {strip : Fraction.Rational}
    (nonnegative : 0 ≤ strip)
    (margins : box.xLower + strip < reference.re ∧ reference.re + strip < box.xUpper ∧
      box.yLower + strip < reference.im ∧ reference.im + strip < box.yUpper)
    (near : Gaussian.Norm.Basic.normSq (candidate - reference) ≤ strip ^ 2) :
    box.StrictContains candidate := by
  have coordinates := Gaussian.Norm.Bounds.coordinate_bounds_of_normSq_le nonnegative near
  have realRestore : reference.re + (candidate - reference).re = candidate.re := by
    change reference.re + (candidate.re - reference.re) = candidate.re
    ring1
  have imaginaryRestore : reference.im + (candidate - reference).im = candidate.im := by
    change reference.im + (candidate.im - reference.im) = candidate.im
    ring1
  have lowerSide {lower center delta : Fraction.Rational}
      (margin : lower + strip < center) (bound : -strip ≤ delta) : lower < center + delta := by
    calc
      lower = (lower + strip) + -strip := by ring1
      _ < center + -strip := Order.Arithmetic.add_lt_add_right_direct margin (-strip)
      _ ≤ center + delta := Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) bound
  exact ⟨(lowerSide margins.1 coordinates.1).trans_eq realRestore,
    (realRestore.symm.trans_le
      (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) coordinates.2.1)).trans_lt
        margins.2.1,
    (lowerSide margins.2.2.1 coordinates.2.2.1).trans_eq imaginaryRestore,
    (imaginaryRestore.symm.trans_le
      (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) coordinates.2.2.2)).trans_lt
        margins.2.2.2⟩

/-- A displacement bounded by half the retained strict box gap stays inside the original outer box.

The reference lies in the original inner box, whose four strict side gaps
give one positive rational radius. The same Gaussian squared-distance
bound controls both signed coordinate displacements; no root or limiting
point is needed.
-/
theorem contains_of_normSq_sub_le_halfGap {inner outer : Rational.Box}
    (strict : inner.StrictInterior outer) {point reference : Gaussian.Basic.Canonical}
    (referenceInside : inner.Contains reference)
    (near : Gaussian.Norm.Basic.normSq (point - reference) ≤ (strictBoxGap inner outer / 2) ^ 2) :
    outer.Contains point := by
  let gap := strictBoxGap inner outer
  let radius := gap / 2
  have gapPositive : 0 < gap := strictBoxGap_pos strict
  have radiusPositive : 0 < radius := Fraction.Order.Field.div_pos_direct gapPositive (by decide)
  have radiusSmall : radius < gap := by
    apply (Fraction.Order.Field.div_lt_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
    calc
      gap = gap * 1 := (Fraction.Field.mul_one_direct gap).symm
      _ < gap * 2 := Order.Arithmetic.mul_lt_mul_of_pos_left_direct gapPositive (by decide)
  have coordinates := Gaussian.Norm.Bounds.coordinate_bounds_of_normSq_le radiusPositive.le near
  have realRestore : reference.re + (point - reference).re = point.re := by
    change reference.re + (point.re - reference.re) = point.re
    ring1
  have imaginaryRestore : reference.im + (point - reference).im = point.im := by
    change reference.im + (point.im - reference.im) = point.im
    ring1
  have realLower : inner.xLower - radius ≤ point.re := by
    calc
      inner.xLower - radius = inner.xLower + -radius := by ring1
      _ ≤ reference.re + (point - reference).re :=
        Order.Arithmetic.add_le_add_direct referenceInside.1 coordinates.1
      _ = point.re := realRestore
  have realUpper : point.re ≤ inner.xUpper + radius :=
    realRestore.symm.trans_le
      (Order.Arithmetic.add_le_add_direct referenceInside.2.1 coordinates.2.1)
  have imaginaryLower : inner.yLower - radius ≤ point.im := by
    calc
      inner.yLower - radius = inner.yLower + -radius := by ring1
      _ ≤ reference.im + (point - reference).im :=
        Order.Arithmetic.add_le_add_direct referenceInside.2.2.1 coordinates.2.2.1
      _ = point.im := imaginaryRestore
  have imaginaryUpper : point.im ≤ inner.yUpper + radius :=
    imaginaryRestore.symm.trans_le
      (Order.Arithmetic.add_le_add_direct referenceInside.2.2.2 coordinates.2.2.2)
  exact contains_of_within_strictBoxGap
    ⟨(Order.Arithmetic.sub_lt_sub_left_direct radiusSmall inner.xLower).trans_le realLower,
      realUpper.trans_lt (Order.Arithmetic.add_lt_add_left_direct radiusSmall inner.xUpper),
      (Order.Arithmetic.sub_lt_sub_left_direct radiusSmall inner.yLower).trans_le imaginaryLower,
      imaginaryUpper.trans_lt (Order.Arithmetic.add_lt_add_left_direct radiusSmall inner.yUpper)⟩

end Purelib.Geometry.Rational.Box.Interior

public section

namespace Purelib.Geometry.Rational.Box.Interior

open Purelib.Data

/-- A box containing an interior point refines its surrounding box when its diagonal pays the point's side gap.

The retained point belongs to the inner box and lies strictly inside the
outer box. Its four positive outer gaps bound the squared cost of leaving
the outer box, while the inner diagonal bounds every such displacement.
-/
theorem refines_of_diagonal_lt_gap {inner outer : Rational.Box}
    {point : Gaussian.Basic.Canonical} (inside : inner.Contains point)
    (strict : outer.StrictContains point)
    (small : inner.diagonalSq < strictCoordinateGap outer point ^ 2) : inner.Refines outer := by
  have contained {other : Gaussian.Basic.Canonical} (otherInside : inner.Contains other) :
      outer.Contains other := by
    by_cases belongs : outer.Contains other
    · exact belongs
    · have distance := inner.normSq_sub_le_diagonalSq inside otherInside
      have cost := strictCoordinateGap_sq_le_normSq_sub_of_outside strict belongs
      exact (cost.not_gt (distance.trans_lt small)).elim
  have lower : inner.Contains ⟨inner.xLower, inner.yLower⟩ :=
    ⟨Fraction.Order.Basic.le_refl _, inner.x_valid, Fraction.Order.Basic.le_refl _, inner.y_valid⟩
  have upper : inner.Contains ⟨inner.xUpper, inner.yUpper⟩ :=
    ⟨inner.x_valid, Fraction.Order.Basic.le_refl _, inner.y_valid, Fraction.Order.Basic.le_refl _⟩
  exact ⟨(contained lower).1, (contained upper).2.1,
    (contained lower).2.2.1, (contained upper).2.2.2⟩

/-- A centered square with radius below the original point's side gap is strictly inside the same original box.

The four retained rational side gaps control the exact square endpoints.
The minimum gap is computed from the original point and box; no enlarged
owner, numerical search or limiting point replaces that geometry.
-/
theorem centeredBox_strictInterior {box : Rational.Box} {point : Gaussian.Basic.Canonical}
    {radius : Fraction.Rational} (nonnegative : 0 ≤ radius)
    (small : radius < strictCoordinateGap box point) :
    (Square.Centered.BoxTransport.centeredBox point radius nonnegative).StrictInterior box := by
  have left := small.trans_le (Fraction.Order.Basic.min_le_left _ _)
  have right := small.trans_le
    ((Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _))
  have bottom := small.trans_le
    ((Fraction.Order.Basic.min_le_right _ _).trans
      ((Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _)))
  have top := small.trans_le
    ((Fraction.Order.Basic.min_le_right _ _).trans
      ((Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_right _ _)))
  have lower {coordinate lower : Fraction.Rational} (gap : radius < coordinate - lower) :
      lower < coordinate - radius := by
    have shifted := Order.Arithmetic.sub_lt_sub_left_direct gap coordinate
    have cancel : coordinate - (coordinate - lower) = lower := by ring1
    exact cancel.symm.trans_lt shifted
  have upper {coordinate upper : Fraction.Rational} (gap : radius < upper - coordinate) :
      coordinate + radius < upper := by
    have shifted := Order.Arithmetic.add_lt_add_left_direct gap coordinate
    have cancel : coordinate + (upper - coordinate) = upper := by ring1
    exact shifted.trans_eq cancel
  exact ⟨lower left, upper right, lower bottom, upper top⟩

end Purelib.Geometry.Rational.Box.Interior
