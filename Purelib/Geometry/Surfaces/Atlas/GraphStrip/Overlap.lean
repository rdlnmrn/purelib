module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip
public import Purelib.Data.Rat.Distance.Basic
public import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Rational vertical overlap and its rescaled density -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip

open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Distance
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)

/-- Read the supplied strip's original ordinate fibre at its horizontal coordinate.

The lower ordinate stays fixed. A reversed pair has width zero, so a fibre
read at a coordinate outside an admitted horizontal domain remains a valid
rational interval.
-/
@[expose] public def fibre (strip : GraphStrip) (x : Rational) : Interval :=
  ⟨strip.lowerAt x, max (strip.lowerAt x) (strip.upperAt x), Basic.le_max_left _ _⟩

/-- An ordered fibre retains the original upper ordinate. -/
public theorem fibre_upper (strip : GraphStrip) (x : Rational) (ordered : strip.lowerAt x ≤ strip.upperAt x) :
    (strip.fibre x).upper = strip.upperAt x :=
  Basic.max_eq_right ordered

/-- Positive fibre width forces the original endpoint order. -/
private theorem ordered_of_fibre_pos {strip : GraphStrip} {x : Rational} (positive : 0 < (strip.fibre x).width) :
    strip.lowerAt x ≤ strip.upperAt x := by
  by_cases ordered : strip.lowerAt x ≤ strip.upperAt x
  · exact ordered
  · have reversed := (Basic.le_total (strip.lowerAt x) (strip.upperAt x)).resolve_left ordered
    have zero : (strip.fibre x).width = 0 := by
      change max (strip.lowerAt x) (strip.upperAt x) - strip.lowerAt x = 0
      rw [Basic.max_eq_left reversed]
      ring1
    exact (lt_irrefl (0 : Rational) (zero ▸ positive)).elim

/-- The larger of the two original lower ordinates. -/
@[expose] public def overlapLower (left right : Interval) : Rational :=
  max left.lower right.lower

/-- The nonnegative height of the intersection of the original vertical intervals.

The height vanishes for disjoint fibres and for fibres that meet at one
point. Evaluation uses only the original rational endpoints.
-/
@[expose] public def overlapHeight (left right : Interval) : Rational :=
  max 0 (min left.upper right.upper - overlapLower left right)

/-- The overlap height is always nonnegative. -/
public theorem overlapHeight_nonneg (left right : Interval) : 0 ≤ overlapHeight left right :=
  Basic.le_max_left _ _

/-- An ordered pair of clipped endpoints gives the exact overlap height. -/
private theorem overlapHeight_of_ordered (left right : Interval)
    (ordered : overlapLower left right ≤ min left.upper right.upper) :
    overlapHeight left right = min left.upper right.upper - overlapLower left right :=
  Basic.max_eq_right (Arithmetic.sub_nonneg_direct ordered)

/-- The overlap height is bounded by the widths of both original intervals. -/
public theorem overlapHeight_le_width (left right : Interval) :
    overlapHeight left right ≤ left.width ∧ overlapHeight left right ≤ right.width := by
  exact ⟨Basic.max_le left.width_nonneg
      (Arithmetic.sub_le_sub_direct (Basic.min_le_left _ _) (Basic.le_max_left _ _)),
    Basic.max_le right.width_nonneg
      (Arithmetic.sub_le_sub_direct (Basic.min_le_right _ _) (Basic.le_max_right _ _))⟩

/-- Translating the two left inputs in one direction pays the maximum in that direction. -/
private theorem max_sub_max_le {a b c d radius : Rational}
    (first : a - c ≤ radius) (last : b - d ≤ radius) :
    max a b - max c d ≤ radius := by
  have comparison : max a b ≤ radius + max c d := by
    apply Basic.max_le
    · calc
        a = (a - c) + c := by ring1
        _ ≤ radius + max c d := Arithmetic.add_le_add_direct first (Basic.le_max_left _ _)
    · calc
        b = (b - d) + d := by ring1
        _ ≤ radius + max c d := Arithmetic.add_le_add_direct last (Basic.le_max_right _ _)
  exact (Arithmetic.sub_le_sub_right_direct comparison _).trans_eq (by ring1)

/-- Translating the two left inputs in one direction pays the minimum in that direction. -/
private theorem min_sub_min_le {a b c d radius : Rational}
    (first : a - c ≤ radius) (last : b - d ≤ radius) :
    min a b - min c d ≤ radius := by
  rcases Basic.le_total c d with ordered | ordered
  · rw [Basic.min_eq_left ordered]
    exact (Arithmetic.sub_le_sub_right_direct (Basic.min_le_left a b) c).trans first
  · rw [Basic.min_eq_right ordered]
    exact (Arithmetic.sub_le_sub_right_direct (Basic.min_le_right a b) d).trans last

/-- Simultaneous endpoint bounds pay the separation of the two maxima. -/
private theorem max_separation {a b c d radius : Rational}
    (first : rationalSeparation a c ≤ radius) (last : rationalSeparation b d ≤ radius) :
    rationalSeparation (max a b) (max c d) ≤ radius :=
  Basic.max_le
    (max_sub_max_le ((Basic.le_max_left _ _).trans first) ((Basic.le_max_left _ _).trans last))
    (max_sub_max_le ((Basic.le_max_right _ _).trans first) ((Basic.le_max_right _ _).trans last))

/-- Simultaneous endpoint bounds pay the separation of the two minima. -/
private theorem min_separation {a b c d radius : Rational}
    (first : rationalSeparation a c ≤ radius) (last : rationalSeparation b d ≤ radius) :
    rationalSeparation (min a b) (min c d) ≤ radius :=
  Basic.max_le
    (min_sub_min_le ((Basic.le_max_left _ _).trans first) ((Basic.le_max_left _ _).trans last))
    (min_sub_min_le ((Basic.le_max_right _ _).trans first) ((Basic.le_max_right _ _).trans last))

/-- The common lower ordinate varies by at most the allowance on both original lower ordinates. -/
public theorem overlapLower_separation {left right nextLeft nextRight : Interval} {radius : Rational}
    (leftLower : rationalSeparation left.lower nextLeft.lower ≤ radius)
    (rightLower : rationalSeparation right.lower nextRight.lower ≤ radius) :
    rationalSeparation (overlapLower left right) (overlapLower nextLeft nextRight) ≤ radius :=
  max_separation leftLower rightLower

/-- Lower and upper graph allowances bound the separation of two actual overlap heights.

Taking the positive part preserves the total endpoint allowance when either
fibre has zero height or the identities of the clipped endpoints change.
-/
public theorem overlapHeight_separation {left right nextLeft nextRight : Interval}
    {lowerRadius upperRadius : Rational}
    (leftLower : rationalSeparation left.lower nextLeft.lower ≤ lowerRadius)
    (rightLower : rationalSeparation right.lower nextRight.lower ≤ lowerRadius)
    (leftUpper : rationalSeparation left.upper nextLeft.upper ≤ upperRadius)
    (rightUpper : rationalSeparation right.upper nextRight.upper ≤ upperRadius) :
    rationalSeparation (overlapHeight left right) (overlapHeight nextLeft nextRight) ≤
      lowerRadius + upperRadius := by
  have lower := overlapLower_separation leftLower rightLower
  have upper := min_separation leftUpper rightUpper
  have bound := (rationalSeparation_sub_le _ _ _ _).trans (Arithmetic.add_le_add_direct upper lower)
  have radius := bound.trans_eq (by ring1 : upperRadius + lowerRadius = lowerRadius + upperRadius)
  have zero : rationalSeparation 0 0 ≤ lowerRadius + upperRadius := by
    have same : rationalSeparation 0 0 = 0 := (rationalSeparation_eq_zero_iff 0 0).mpr rfl
    rw [same]
    exact (rationalSeparation_nonneg _ _).trans radius
  exact max_separation zero radius

/-- The point of the common fibre at the given unit-height parameter. -/
@[expose] public def overlapPoint (left right : Rational → Interval) (tag : Canonical) : Canonical :=
  let leftFibre := left tag.re
  let rightFibre := right tag.re
  ⟨tag.re, overlapLower leftFibre rightFibre + tag.im * overlapHeight leftFibre rightFibre⟩

/-- An actual positive-height sample belongs to both original intervals.

The unit-height parameter stays within the exact endpoint ordinates of the
common fibre, including its endpoints.
-/
public theorem overlapPoint_contains {left right : Rational → Interval} {tag : Canonical}
    (unit : 0 ≤ tag.im ∧ tag.im ≤ 1)
    (positive : 0 < overlapHeight (left tag.re) (right tag.re)) :
    (left tag.re).Contains (overlapPoint left right tag).im ∧
      (right tag.re).Contains (overlapPoint left right tag).im := by
  let lower := overlapLower (left tag.re) (right tag.re)
  let upper := min (left tag.re).upper (right tag.re).upper
  let height := overlapHeight (left tag.re) (right tag.re)
  have ordered : lower ≤ upper := by
    by_cases comparison : lower ≤ upper
    · exact comparison
    · have reversed := (Basic.le_total lower upper).resolve_left comparison
      have zero : height = 0 :=
        Basic.max_eq_left ((Arithmetic.sub_le_sub_right_direct reversed lower).trans_eq (by ring1))
      exact (lt_irrefl (0 : Rational) (zero ▸ positive)).elim
  have nonnegative := overlapHeight_nonneg (left tag.re) (right tag.re)
  have offset := Arithmetic.mul_nonneg_direct unit.1 nonnegative
  have upperOffset : tag.im * height ≤ height :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct unit.2 nonnegative).trans_eq (by ring1)
  have low : lower ≤ (overlapPoint left right tag).im := by
    change lower ≤ lower + tag.im * height
    exact (show lower = lower + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) offset)
  have high : (overlapPoint left right tag).im ≤ upper := by
    change lower + tag.im * height ≤ upper
    calc
      _ ≤ lower + height := Arithmetic.add_le_add_direct (Basic.le_refl _) upperOffset
      _ = upper := by
        have read := overlapHeight_of_ordered (left tag.re) (right tag.re) ordered
        change height = upper - lower at read
        rw [read]
        ring1
  exact ⟨⟨(Basic.le_max_left _ _).trans low, high.trans (Basic.min_le_left _ _)⟩,
    ⟨(Basic.le_max_right _ _).trans low, high.trans (Basic.min_le_right _ _)⟩⟩

/-- A common sample of positive height belongs to both original graph strips.

The horizontal certificates are the two original domain memberships. The
positive common height implies that the retained endpoint clipping selects
the original upper ordinates on both sides.
-/
public theorem overlapPoint_mem {left right : GraphStrip} {tag : Canonical}
    (leftInside : left.horizontal.Contains tag.re) (rightInside : right.horizontal.Contains tag.re)
    (unit : 0 ≤ tag.im ∧ tag.im ≤ 1)
    (positive : 0 < overlapHeight (left.fibre tag.re) (right.fibre tag.re)) :
    let point := overlapPoint left.fibre right.fibre tag
    left.Contains ⟨point.re, point.im⟩ ∧ right.Contains ⟨point.re, point.im⟩ := by
  have widths := overlapHeight_le_width (left.fibre tag.re) (right.fibre tag.re)
  have leftOrder := ordered_of_fibre_pos (positive.trans_le widths.1)
  have rightOrder := ordered_of_fibre_pos (positive.trans_le widths.2)
  have contained := overlapPoint_contains unit positive
  have leftBound := contained.1.2.trans_eq (left.fibre_upper tag.re leftOrder)
  have rightBound := contained.2.2.trans_eq (right.fibre_upper tag.re rightOrder)
  exact ⟨⟨leftInside, contained.1.1, leftBound⟩, ⟨rightInside, contained.2.1, rightBound⟩⟩

/-- The density at the common point weighted by the original overlap height.

The unit-height tag selects a point of the vertical overlap. A zero-height
fibre contributes zero, with no density evaluation at its extrapolated
endpoint.
-/
@[expose] public def overlapDensity (left right : Rational → Interval) (density : Canonical → Rational)
    (tag : Canonical) : Rational :=
  let leftFibre := left tag.re
  let rightFibre := right tag.re
  let height := overlapHeight leftFibre rightFibre
  if height = 0 then 0 else height * density ⟨tag.re, overlapLower leftFibre rightFibre + tag.im * height⟩

/-- A positive-height overlap evaluates the density at its actual rescaled point. -/
private theorem overlapDensity_of_pos (left right : Rational → Interval) (density : Canonical → Rational)
    (tag : Canonical) (positive : 0 < overlapHeight (left tag.re) (right tag.re)) :
    overlapDensity left right density tag =
      overlapHeight (left tag.re) (right tag.re) * density (overlapPoint left right tag) := by
  unfold overlapDensity
  rw [ite_eq_right positive.ne']
  rfl

/-- A zero-height overlap contributes exactly zero. -/
private theorem overlapDensity_of_zero (left right : Rational → Interval) (density : Canonical → Rational)
    (tag : Canonical) (zero : overlapHeight (left tag.re) (right tag.re) = 0) :
    overlapDensity left right density tag = 0 := by
  unfold overlapDensity
  rw [ite_eq_left zero]

/-- Bounds on the fixed factors in the two product differences pay their original product separation. -/
private theorem product_separation {a b c d leftBound rightBound : Rational}
    (left : rationalSeparation c 0 ≤ leftBound) (right : rationalSeparation b 0 ≤ rightBound) :
    rationalSeparation (a * b) (c * d) ≤
      rightBound * rationalSeparation a c + leftBound * rationalSeparation b d := by
  have first : rationalSeparation (a * b) (c * b) =
      rationalSeparation b 0 * rationalSeparation a c := by
    rw [show a * b = b * a by ring1, show c * b = b * c by ring1]
    exact rationalSeparation_scale _ _ _
  calc
    _ ≤ rationalSeparation (a * b) (c * b) + rationalSeparation (c * b) (c * d) :=
      rationalSeparation_triangle _ _ _
    _ = rationalSeparation b 0 * rationalSeparation a c +
        rationalSeparation c 0 * rationalSeparation b d := by rw [first, rationalSeparation_scale]
    _ ≤ _ := Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct right (rationalSeparation_nonneg _ _))
      (Arithmetic.mul_le_mul_of_nonneg_right_direct left (rationalSeparation_nonneg _ _))

/-- The actual rescaled ordinate inherits the original graph and unit-parameter allowances.

For horizontally separated input fibres, endpoint variation controls
their clipped lower ordinates and heights. Variation of the unit parameter
is weighted by the second original height.
-/
public theorem overlapPoint_separation {left right : Rational → Interval} {first next : Canonical}
    {lowerRadius upperRadius heightBound : Rational}
    (leftLower : rationalSeparation (left first.re).lower (left next.re).lower ≤ lowerRadius)
    (rightLower : rationalSeparation (right first.re).lower (right next.re).lower ≤ lowerRadius)
    (leftUpper : rationalSeparation (left first.re).upper (left next.re).upper ≤ upperRadius)
    (rightUpper : rationalSeparation (right first.re).upper (right next.re).upper ≤ upperRadius)
    (unit : 0 ≤ first.im ∧ first.im ≤ 1)
    (height : overlapHeight (left next.re) (right next.re) ≤ heightBound) :
    rationalSeparation (overlapPoint left right first).im (overlapPoint left right next).im ≤
      lowerRadius + (lowerRadius + upperRadius) + heightBound * rationalSeparation first.im next.im := by
  have lower := overlapLower_separation leftLower rightLower
  have variation := overlapHeight_separation leftLower rightLower leftUpper rightUpper
  have firstBound : rationalSeparation first.im 0 ≤ 1 :=
    (rationalSeparation_zero_of_nonneg unit.1).trans_le unit.2
  have nextBound : rationalSeparation (overlapHeight (left next.re) (right next.re)) 0 ≤ heightBound :=
    (rationalSeparation_zero_of_nonneg (overlapHeight_nonneg _ _)).trans_le height
  have product := product_separation nextBound firstBound
    (a := overlapHeight (left first.re) (right first.re)) (d := next.im)
  change rationalSeparation (_ + first.im * _) (_ + next.im * _) ≤ _
  rw [show first.im * overlapHeight (left first.re) (right first.re) =
      overlapHeight (left first.re) (right first.re) * first.im by ring1,
    show next.im * overlapHeight (left next.re) (right next.re) =
      overlapHeight (left next.re) (right next.re) * next.im by ring1]
  apply (rationalSeparation_add_le _ _ _ _).trans
  apply (Arithmetic.add_le_add_direct lower product).trans
  rw [show (1 : Rational) * rationalSeparation (overlapHeight (left first.re) (right first.re))
      (overlapHeight (left next.re) (right next.re)) = _ by ring1]
  exact (Arithmetic.add_le_add_direct (Basic.le_refl _)
    (Arithmetic.add_le_add_direct variation (Basic.le_refl _))).trans_eq (by ring1)

/-- The separation of a density contribution from zero is controlled by its height. -/
private theorem weighted_separation_zero {height density bound : Rational}
    (bounded : rationalSeparation density 0 ≤ bound) :
    rationalSeparation (height * density) 0 ≤ bound * rationalSeparation height 0 := by
  rw [rationalSeparation_mul_zero, show bound * rationalSeparation height 0 =
    rationalSeparation height 0 * bound by ring1]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct bounded (rationalSeparation_nonneg _ _)

/-- Endpoint variation and density movement pay the separation of the weighted overlap readings.

The density bounds are required only on actual positive-height samples.
If a fibre disappears, the original height variation pays its lost
contribution. When both fibres persist, the same height bound pays the
variation of the density between their rescaled points.
-/
public theorem overlapDensity_separation {left right : Rational → Interval} {density : Canonical → Rational}
    {first next : Canonical} {heightRadius heightBound densityBound densityRadius : Rational}
    (heightVariation : rationalSeparation (overlapHeight (left first.re) (right first.re))
      (overlapHeight (left next.re) (right next.re)) ≤ heightRadius)
    (height : overlapHeight (left next.re) (right next.re) ≤ heightBound)
    (densityNonnegative : 0 ≤ densityBound) (radiusNonnegative : 0 ≤ densityRadius)
    (firstDensity : 0 < overlapHeight (left first.re) (right first.re) →
      rationalSeparation (density (overlapPoint left right first)) 0 ≤ densityBound)
    (nextDensity : 0 < overlapHeight (left next.re) (right next.re) →
      rationalSeparation (density (overlapPoint left right next)) 0 ≤ densityBound)
    (movement : 0 < overlapHeight (left first.re) (right first.re) →
      0 < overlapHeight (left next.re) (right next.re) →
      rationalSeparation (density (overlapPoint left right first))
        (density (overlapPoint left right next)) ≤ densityRadius) :
    rationalSeparation (overlapDensity left right density first) (overlapDensity left right density next) ≤
      densityBound * heightRadius + heightBound * densityRadius := by
  let firstHeight := overlapHeight (left first.re) (right first.re)
  let nextHeight := overlapHeight (left next.re) (right next.re)
  have heightNonnegative : 0 ≤ heightBound := (overlapHeight_nonneg _ _).trans height
  have radiusBound : densityBound * rationalSeparation firstHeight nextHeight ≤ densityBound * heightRadius :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct heightVariation densityNonnegative
  have heightCost : densityBound * heightRadius ≤ densityBound * heightRadius + heightBound * densityRadius :=
    (show densityBound * heightRadius = densityBound * heightRadius + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _)
        (Arithmetic.mul_nonneg_direct heightNonnegative radiusNonnegative))
  by_cases firstZero : firstHeight = 0
  · rw [overlapDensity_of_zero _ _ _ _ firstZero]
    by_cases nextZero : nextHeight = 0
    · rw [overlapDensity_of_zero _ _ _ _ nextZero]
      have zero : rationalSeparation 0 0 = 0 := (rationalSeparation_eq_zero_iff 0 0).mpr rfl
      rw [zero]
      exact (Arithmetic.mul_nonneg_direct densityNonnegative
        ((rationalSeparation_nonneg _ _).trans heightVariation)).trans heightCost
    · have positive : 0 < nextHeight := ⟨overlapHeight_nonneg _ _, fun reverse =>
        nextZero (Basic.le_antisymm _ _ reverse (overlapHeight_nonneg _ _))⟩
      rw [overlapDensity_of_pos _ _ _ _ positive, rationalSeparation_symm 0]
      have paid := weighted_separation_zero (height := nextHeight) (nextDensity positive)
      have original : rationalSeparation nextHeight 0 = rationalSeparation firstHeight nextHeight :=
        (rationalSeparation_symm _ _).trans (congrArg (fun reading => rationalSeparation reading nextHeight)
          firstZero.symm)
      rw [original] at paid
      exact (paid.trans radiusBound).trans heightCost
  · have firstPositive : 0 < firstHeight := ⟨overlapHeight_nonneg _ _, fun reverse =>
      firstZero (Basic.le_antisymm _ _ reverse (overlapHeight_nonneg _ _))⟩
    rw [overlapDensity_of_pos _ _ _ _ firstPositive]
    by_cases nextZero : nextHeight = 0
    · rw [overlapDensity_of_zero _ _ _ _ nextZero]
      have paid := weighted_separation_zero (height := firstHeight) (firstDensity firstPositive)
      have original : rationalSeparation firstHeight 0 = rationalSeparation firstHeight nextHeight :=
        congrArg (rationalSeparation firstHeight) nextZero.symm
      rw [original] at paid
      exact (paid.trans radiusBound).trans heightCost
    · have nextPositive : 0 < nextHeight := ⟨overlapHeight_nonneg _ _, fun reverse =>
        nextZero (Basic.le_antisymm _ _ reverse (overlapHeight_nonneg _ _))⟩
      rw [overlapDensity_of_pos _ _ _ _ nextPositive]
      have actual : rationalSeparation nextHeight 0 ≤ heightBound :=
        (rationalSeparation_zero_of_nonneg (overlapHeight_nonneg _ _)).trans_le height
      exact (product_separation actual (firstDensity firstPositive)).trans
        (Arithmetic.add_le_add_direct radiusBound
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (movement firstPositive nextPositive) heightNonnegative))

end Purelib.Geometry.Surfaces.Atlas.GraphStrip
