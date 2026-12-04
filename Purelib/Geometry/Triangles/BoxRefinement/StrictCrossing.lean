module

public import Purelib.Geometry.Triangles.BoxRefinement
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Interval.Bisection
public import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Tactic.Ring

/-! # Additional strict crossing witnesses

Candidate checks use the original ordered diagonals. Failure of a candidate
preserves the existing strict decision, including its unresolved parallel case.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement.DiagonalCrossing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)

/-- Check a proposed pair of strict parameters on the original diagonals.

An accepted check supplies its actual common point and exact parameter
readings. Rejection retains the original attempt and intersection decision.
-/
@[expose] def Attempt.strictCandidate {a b c d : Canonical} (work : Attempt a b c d)
    (result : Intersection work) (first second : Rational)
    (firstPositive : 0 < first) (firstBelow : first < 1)
    (secondPositive : 0 < second) (secondBelow : second < 1) : StrictDecision work := by
  let checked := check a b c d first second
  letI := checked.acceptedDecision
  if accepted : checked.Accepted then
    let crossing := checked.value accepted
    exact .crossing crossing.val ⟨by rw [crossing.property.1]; exact firstPositive,
      by rw [crossing.property.1]; exact firstBelow,
      by rw [crossing.property.2]; exact secondPositive,
      by rw [crossing.property.2]; exact secondBelow⟩
  else
    exact work.strictDecision result

/-- Try the common half parameters on the same retained intersection.

This succeeds for coincident segments and equal collapsed points. Other
parallel configurations can still remain unresolved.
-/
@[expose] def Attempt.strictMidpoint {a b c d : Canonical} (work : Attempt a b c d)
    (result : Intersection work) : StrictDecision work :=
  work.strictCandidate result (1 / 2) (1 / 2) (by decide) (by decide) (by decide) (by decide)

/-- Try each original midpoint on the opposite original segment.

The opposite membership decision retains its exact parameter. A midpoint
candidate is checked only when that parameter is strict. Failure of these
finite probes preserves the retained intersection's existing classification.
-/
@[expose] def Attempt.strictMidpointSearch {a b c d : Canonical} (work : Attempt a b c d)
    (result : Intersection work) : StrictDecision work := by
  match work.strictMidpoint result with
  | .crossing value strict => exact .crossing value strict
  | .excluded reject => exact .excluded reject
  | .unresolved _ =>
    let firstMid : Canonical := CoordinateFan.coordinate
      (Affine.affineCombination (1 - (1 / 2 : Rational)) (point a) (1 / 2) (point c))
    let secondMid : Canonical := CoordinateFan.coordinate
      (Affine.affineCombination (1 - (1 / 2 : Rational)) (point b) (1 / 2) (point d))
    let afterSecond : StrictDecision work :=
      match segmentPosition secondMid a c with
      | .inside position =>
        if positive : 0 < position.time then
          if below : position.time < 1 then
            work.strictCandidate result position.time (1 / 2) positive below (by decide) (by decide)
          else work.strictDecision result
        else work.strictDecision result
      | .outside _ => work.strictDecision result
    exact match segmentPosition firstMid b d with
      | .inside position =>
        if positive : 0 < position.time then
          if below : position.time < 1 then
            work.strictCandidate result (1 / 2) position.time (by decide) (by decide) positive below
          else afterSecond
        else afterSecond
      | .outside _ => afterSecond

/-- Retain the bounded parameter pairs found at the four original endpoints. -/
@[expose] def endpointParameters (a b c d : Canonical) : List (Rational × Rational) :=
  [match segmentPosition a b d with
    | .inside p => some (0, p.time)
    | .outside _ => none,
   match segmentPosition c b d with
    | .inside p => some (1, p.time)
    | .outside _ => none,
   match segmentPosition b a c with
    | .inside p => some (p.time, 0)
    | .outside _ => none,
   match segmentPosition d a c with
    | .inside p => some (p.time, 1)
    | .outside _ => none].filterMap id

/-- Try an explicit parameter pair, retaining an already resolved decision. -/
@[expose] def Attempt.probe {a b c d : Canonical} (work : Attempt a b c d)
    (result : Intersection work) (prior : StrictDecision work)
    (first second : Rational) : StrictDecision work :=
  match prior with
  | .crossing value strict => .crossing value strict
  | .excluded reject => .excluded reject
  | .unresolved _ =>
    if firstPositive : 0 < first then
      if firstBelow : first < 1 then
        if secondPositive : 0 < second then
          if secondBelow : second < 1 then
            work.strictCandidate result first second firstPositive firstBelow secondPositive secondBelow
          else prior
        else prior
      else prior
    else prior

/-- Search midpoints and averages of the actual bounded endpoint parameter pairs.

Each proposed pair is independently checked on both original segments. A
failed finite search preserves the original unresolved classification and
therefore does not prove absence of a strict crossing.
-/
@[expose] def Attempt.strictEndpointSearch {a b c d : Canonical} (work : Attempt a b c d)
    (result : Intersection work) : StrictDecision work :=
  let pairs := endpointParameters a b c d
  pairs.foldl (fun decision left =>
    pairs.foldl (fun decision right =>
      work.probe result decision ((left.1 + right.1) / 2) ((left.2 + right.2) / 2)) decision)
    (work.strictMidpointSearch result)

/-- An interior scalar interpolation lies strictly before its increasing final endpoint. -/
theorem scalar_lt_last {first last time : Rational} (ascending : first < last)
    (beforeLast : time < 1) : (1 - time) * first + time * last < last := by
  apply Arithmetic.lt_of_sub_pos_direct
  have positive := Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct beforeLast)
    (Arithmetic.sub_pos_direct ascending)
  have identity : last - ((1 - time) * first + time * last) = (1 - time) * (last - first) := by ring1
  rw [identity]
  exact positive

/-- An interior scalar interpolation lies strictly before its decreasing first endpoint. -/
theorem scalar_lt_first {first last time : Rational} (descending : last < first)
    (afterFirst : 0 < time) : (1 - time) * first + time * last < first := by
  apply Arithmetic.lt_of_sub_pos_direct
  have positive := Arithmetic.mul_pos_direct afterFirst (Arithmetic.sub_pos_direct descending)
  have identity : first - ((1 - time) * first + time * last) = time * (first - last) := by ring1
  rw [identity]
  exact positive

/-- A bounded scalar interpolation stays above a common lower bound for its endpoints. -/
theorem scalar_lower {first last time bound : Rational} (firstBound : bound ≤ first)
    (lastBound : bound ≤ last) (lower : 0 ≤ time) (upper : time ≤ 1) :
    bound ≤ (1 - time) * first + time * last := by
  apply Arithmetic.le_of_sub_nonneg_direct
  have firstPositive := Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct upper)
    (Arithmetic.sub_nonneg_direct firstBound)
  have lastPositive := Arithmetic.mul_nonneg_direct lower (Arithmetic.sub_nonneg_direct lastBound)
  have identity : (1 - time) * first + time * last - bound =
      (1 - time) * (first - bound) + time * (last - bound) := by ring1
  rw [identity]
  exact add_nonneg firstPositive lastPositive

/-- One nonconstant scalar segment lies at or below both endpoints of the other.

The four cases retain both original endpoint orders and allow the other
segment to collapse. Interchanging the two segments is explicit.
-/
abbrev ScalarSeparated (first otherFirst last otherLast : Rational) : Prop :=
  (first < last ∧ last ≤ otherFirst ∧ last ≤ otherLast) ∨
  (last < first ∧ first ≤ otherFirst ∧ first ≤ otherLast) ∨
  (otherFirst < otherLast ∧ otherLast ≤ first ∧ otherLast ≤ last) ∨
  (otherLast < otherFirst ∧ otherFirst ≤ first ∧ otherFirst ≤ last)

/-- A strict scalar upper bound conflicts with another bounded interpolation's lower bound. -/
theorem scalar_no_strict {bound first last time value : Rational}
    (strict : value < bound) (firstBound : bound ≤ first) (lastBound : bound ≤ last)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (same : value = (1 - time) * first + time * last) : False := by
  apply strict.2
  rw [same]
  exact scalar_lower firstBound lastBound lower upper

/-- The separated scalar intervals have no common pair of strict interior parameters. -/
theorem scalar_separated_no_strict {a b c d t u : Rational}
    (separated : ScalarSeparated a b c d) (tPositive : 0 < t) (tBelow : t < 1)
    (uPositive : 0 < u) (uBelow : u < 1) (tLower : 0 ≤ t) (tUpper : t ≤ 1)
    (uLower : 0 ≤ u) (uUpper : u ≤ 1)
    (same : (1 - t) * a + t * c = (1 - u) * b + u * d) : False := by
  rcases separated with ⟨ascending, firstBound, lastBound⟩ |
    ⟨descending, firstBound, lastBound⟩ |
    ⟨ascending, firstBound, lastBound⟩ | ⟨descending, firstBound, lastBound⟩
  · exact scalar_no_strict (scalar_lt_last ascending tBelow) firstBound lastBound uLower uUpper same
  · exact scalar_no_strict (scalar_lt_first descending tPositive) firstBound lastBound uLower uUpper same
  · exact scalar_no_strict (scalar_lt_last ascending uBelow) firstBound lastBound tLower tUpper same.symm
  · exact scalar_no_strict (scalar_lt_first descending uPositive) firstBound lastBound tLower tUpper same.symm

/-- Scalar separation in x excludes every strict crossing of the original diagonals. -/
theorem noStrict_of_x_separated {a b c d : Canonical} (separated : ScalarSeparated a.re b.re c.re d.re) :
    ∀ value : DiagonalCrossing a b c d, ¬ value.Strict := by
  intro value strict
  have same := congrArg (fun p => p.x) (value.first_eq.symm.trans value.second_eq)
  change (1 - value.firstTime) * a.re + value.firstTime * c.re =
    (1 - value.secondTime) * b.re + value.secondTime * d.re at same
  exact scalar_separated_no_strict separated strict.1 strict.2.1 strict.2.2.1 strict.2.2.2
    value.firstLower value.firstUpper value.secondLower value.secondUpper same

/-- Scalar separation in y excludes every strict crossing of the original diagonals. -/
theorem noStrict_of_y_separated {a b c d : Canonical} (separated : ScalarSeparated a.im b.im c.im d.im) :
    ∀ value : DiagonalCrossing a b c d, ¬ value.Strict := by
  intro value strict
  have same := congrArg (fun p => p.y) (value.first_eq.symm.trans value.second_eq)
  change (1 - value.firstTime) * a.im + value.firstTime * c.im =
    (1 - value.secondTime) * b.im + value.secondTime * d.im at same
  exact scalar_separated_no_strict separated strict.1 strict.2.1 strict.2.2.1 strict.2.2.2
    value.firstLower value.firstUpper value.secondLower value.secondUpper same

/-- Reversing a scalar coordinate preserves the original crossing equality. -/
theorem negate_scalar_eq {a b c d t u : Rational}
    (same : (1 - t) * a + t * c = (1 - u) * b + u * d) :
    (1 - t) * (-a) + t * (-c) = (1 - u) * (-b) + u * (-d) := by
  calc
    _ = -((1 - t) * a + t * c) := by ring1
    _ = -((1 - u) * b + u * d) := congrArg Neg.neg same
    _ = _ := by ring1

/-- Separation after reversing x also excludes every original strict crossing. -/
theorem noStrict_of_neg_x_separated {a b c d : Canonical}
    (separated : ScalarSeparated (-a.re) (-b.re) (-c.re) (-d.re)) :
    ∀ value : DiagonalCrossing a b c d, ¬ value.Strict := by
  intro value strict
  have same := congrArg (fun p => p.x) (value.first_eq.symm.trans value.second_eq)
  change (1 - value.firstTime) * a.re + value.firstTime * c.re =
    (1 - value.secondTime) * b.re + value.secondTime * d.re at same
  exact scalar_separated_no_strict separated strict.1 strict.2.1 strict.2.2.1 strict.2.2.2
    value.firstLower value.firstUpper value.secondLower value.secondUpper (negate_scalar_eq same)

/-- Separation after reversing y also excludes every original strict crossing. -/
theorem noStrict_of_neg_y_separated {a b c d : Canonical}
    (separated : ScalarSeparated (-a.im) (-b.im) (-c.im) (-d.im)) :
    ∀ value : DiagonalCrossing a b c d, ¬ value.Strict := by
  intro value strict
  have same := congrArg (fun p => p.y) (value.first_eq.symm.trans value.second_eq)
  change (1 - value.firstTime) * a.im + value.firstTime * c.im =
    (1 - value.secondTime) * b.im + value.secondTime * d.im at same
  exact scalar_separated_no_strict separated strict.1 strict.2.1 strict.2.2.1 strict.2.2.2
    value.firstLower value.firstUpper value.secondLower value.secondUpper (negate_scalar_eq same)

/-- Resolve coordinate-separated endpoint contact on the retained intersection.

Both coordinate axes, their reversals and the original endpoint orders are
checked. Remaining cases retain the earlier finite search result.
-/
@[expose] def Attempt.strictSeparated {a b c d : Canonical} (work : Attempt a b c d)
    (result : Intersection work) : StrictDecision work :=
  if separated : ScalarSeparated a.re b.re c.re d.re then
    .excluded (noStrict_of_x_separated separated)
  else if separated : ScalarSeparated (-a.re) (-b.re) (-c.re) (-d.re) then
    .excluded (noStrict_of_neg_x_separated separated)
  else if separated : ScalarSeparated a.im b.im c.im d.im then
    .excluded (noStrict_of_y_separated separated)
  else if separated : ScalarSeparated (-a.im) (-b.im) (-c.im) (-d.im) then
    .excluded (noStrict_of_neg_y_separated separated)
  else work.strictEndpointSearch result

/-- A nonconstant scalar affine segment has at most one parameter for each reading. -/
theorem scalar_parameter_unique {first last left right : Rational} (distinct : first ≠ last)
    (same : (1 - left) * first + left * last = (1 - right) * first + right * last) : left = right := by
  apply ConvexCombination.parameter_eq_of_interpolation distinct
  calc
    first + left * (last - first) = (1 - left) * first + left * last := by ring1
    _ = (1 - right) * first + right * last := same
    _ = first + right * (last - first) := by ring1

/-- Two positions of one point on the same noncollapsed original segment use the same parameter.

The proof selects a genuinely distinct original coordinate and cancels its
nonzero displacement. No nondegeneracy of any other segment is required.
-/
theorem SegmentPosition.time_unique {query first last : Canonical}
    (left right : SegmentPosition query first last) (distinct : first ≠ last) : left.time = right.time := by
  have same := left.reading.trans right.reading.symm
  if real : first.re = last.re then
    have imaginary : first.im ≠ last.im := by
      intro equal
      apply distinct
      exact Canonical.ext real equal
    have scalar := congrArg (fun p => p.y) same
    change (1 - left.time) * first.im + left.time * last.im =
      (1 - right.time) * first.im + right.time * last.im at scalar
    exact scalar_parameter_unique imaginary scalar
  else
    have scalar := congrArg (fun p => p.x) same
    change (1 - left.time) * first.re + left.time * last.re =
      (1 - right.time) * first.re + right.time * last.re at scalar
    exact scalar_parameter_unique real scalar

set_option genInjectivity false in
/-- Strict membership or its exclusion for one noncollapsed original segment. -/
inductive StrictPosition (query first last : Canonical) where
  /-- The query lies strictly inside the original segment. -/
  | inside (position : SegmentPosition query first last) (positive : 0 < position.time)
      (below : position.time < 1)
  /-- No bounded position of the query has a strictly interior parameter. -/
  | outside (reject : ∀ position : SegmentPosition query first last,
      ¬ (0 < position.time ∧ position.time < 1))

/-- Decide strict membership using the original closed membership and parameter uniqueness. -/
@[expose] def strictPosition (query first last : Canonical) (distinct : first ≠ last) :
    StrictPosition query first last := by
  match segmentPosition query first last with
  | .outside reject => exact .outside (fun position _ => reject position)
  | .inside position =>
    if strict : 0 < position.time ∧ position.time < 1 then
      exact .inside position strict.1 strict.2
    else
      exact .outside (fun other otherStrict => strict (by
        have same := position.time_unique other distinct
        exact ⟨by rw [same]; exact otherStrict.1, by rw [same]; exact otherStrict.2⟩))

/-- Every affine parameter on a collapsed original segment reads its original point. -/
theorem collapsed_reading {first last : Canonical} (same : first = last) (time : Rational) :
    Affine.affineCombination (1 - time) (point first) time (point last) = point first := by
  rw [← same]
  apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1

/-- The original crossing reads as a bounded position of a collapsed first diagonal. -/
@[expose] def firstCollapsedPosition {a b c d : Canonical} (same : a = c)
    (crossing : DiagonalCrossing a b c d) : SegmentPosition a b d :=
  ⟨crossing.secondTime, crossing.secondLower, crossing.secondUpper,
    crossing.second_eq.symm.trans (crossing.first_eq.trans (collapsed_reading same crossing.firstTime))⟩

/-- The original crossing reads as a bounded position of a collapsed second diagonal. -/
@[expose] def secondCollapsedPosition {a b c d : Canonical} (same : b = d)
    (crossing : DiagonalCrossing a b c d) : SegmentPosition b a c :=
  ⟨crossing.firstTime, crossing.firstLower, crossing.firstUpper,
    crossing.first_eq.symm.trans (crossing.second_eq.trans (collapsed_reading same crossing.secondTime))⟩

/-- Completely decide strict crossing when at least one original diagonal is collapsed.

The other segment's bounded membership is checked once. If it is noncollapsed,
parameter uniqueness makes failure of the strict bounds a certificate excluding
every strict crossing. Two collapsed segments use their original point equality.
When neither collapses the prior separation decision is retained.
-/
@[expose] def Attempt.strictCollapsed {a b c d : Canonical} (work : Attempt a b c d)
    (result : Intersection work) : StrictDecision work := by
  if firstSame : a = c then
    if secondSame : b = d then
      if shared : a = b then
        let crossing : DiagonalCrossing a b c d :=
          ⟨a, 1 / 2, 1 / 2, by decide, by decide, by decide, by decide,
            (collapsed_reading firstSame (1 / 2)).symm,
            ((congrArg point shared).trans (collapsed_reading secondSame (1 / 2)).symm)⟩
        exact .crossing crossing ⟨by change (0 : Rational) < 1 / 2; decide,
          by change (1 / 2 : Rational) < 1; decide,
          by change (0 : Rational) < 1 / 2; decide,
          by change (1 / 2 : Rational) < 1; decide⟩
      else
        apply StrictDecision.excluded
        intro value _
        apply firstCollapsed_disjoint firstSame ?_ value
        intro position
        apply shared
        have equal := position.reading.symm.trans (collapsed_reading secondSame position.time)
        apply Canonical.ext
        · exact congrArg Point.x equal
        · exact congrArg Point.y equal
    else
      match strictPosition a b d secondSame with
      | .inside position positive below =>
        let crossing : DiagonalCrossing a b c d :=
          ⟨a, 1 / 2, position.time, by decide, by decide, position.lower, position.upper,
            (collapsed_reading firstSame (1 / 2)).symm, position.reading.symm⟩
        exact .crossing crossing ⟨by change (0 : Rational) < 1 / 2; decide,
          by change (1 / 2 : Rational) < 1; decide, positive, below⟩
      | .outside reject =>
        exact .excluded (fun crossing strict =>
          reject (firstCollapsedPosition firstSame crossing) ⟨strict.2.2.1, strict.2.2.2⟩)
  else if secondSame : b = d then
    match strictPosition b a c firstSame with
    | .inside position positive below =>
      let crossing : DiagonalCrossing a b c d :=
        ⟨b, position.time, 1 / 2, position.lower, position.upper, by decide, by decide,
          position.reading.symm, (collapsed_reading secondSame (1 / 2)).symm⟩
      exact .crossing crossing ⟨positive, below, by change (0 : Rational) < 1 / 2; decide,
        by change (1 / 2 : Rational) < 1; decide⟩
    | .outside reject =>
      exact .excluded (fun crossing strict =>
        reject (secondCollapsedPosition secondSame crossing) ⟨strict.1, strict.2.1⟩)
  else
    exact work.strictSeparated result

/-- A strict decision has either a crossing witness or an exclusion certificate. -/
abbrev StrictDecision.Resolved {a b c d : Canonical} {work : Attempt a b c d} :
    StrictDecision work → Prop
  | .crossing _ _ => True
  | .excluded _ => True
  | .unresolved _ => False

/-- A collapsed first original diagonal never leaves the strict decision unresolved. -/
theorem Attempt.strictCollapsed_first_resolved {a b c d : Canonical} (work : Attempt a b c d)
    (result : Intersection work) (same : a = c) : (work.strictCollapsed result).Resolved := by
  unfold Attempt.strictCollapsed
  split
  next _ =>
    split
    next _ => split <;> trivial
    next _ => split <;> trivial
  next different => exact (different same).elim

/-- A collapsed second original diagonal never leaves the strict decision unresolved. -/
theorem Attempt.strictCollapsed_second_resolved {a b c d : Canonical} (work : Attempt a b c d)
    (result : Intersection work) (same : b = d) : (work.strictCollapsed result).Resolved := by
  unfold Attempt.strictCollapsed
  split
  next _ => split <;> trivial
  next _ => split <;> trivial

set_option genInjectivity false in
/-- A common strict rational coordinate or proof the two original intervals have none. -/
inductive ScalarOverlap (left right : Purelib.Data.Rat.Interval) where
  /-- A rational value strictly inside both open intervals. -/
  | common (value : Rational) (leftInside : left.lower < value ∧ value < left.upper)
      (rightInside : right.lower < value ∧ value < right.upper)
  /-- No rational value lies strictly inside both open intervals. -/
  | separated (reject : ∀ value : Rational,
      left.lower < value ∧ value < left.upper → right.lower < value ∧ value < right.upper → False)

/-- Decide open overlap by the midpoint of the actual intersection endpoints. -/
@[expose] def scalarOverlap (left right : Purelib.Data.Rat.Interval) : ScalarOverlap left right := by
  let lower := max left.lower right.lower
  let upper := min left.upper right.upper
  if proper : lower < upper then
    let bounds : Purelib.Data.Rat.Interval.Bounds := ⟨lower, upper, proper.le⟩
    let value := Bisection.midpoint bounds
    have after : lower < value := Bisection.lower_lt_midpoint bounds proper
    have before : value < upper := Bisection.midpoint_lt_upper bounds proper
    exact .common value
      ⟨(Basic.le_max_left _ _).trans_lt after, before.trans_le (Basic.min_le_left _ _)⟩
      ⟨(Basic.le_max_right _ _).trans_lt after, before.trans_le (Basic.min_le_right _ _)⟩
  else
    exact .separated (fun value first second => proper
      ((Basic.max_lt first.1 second.1).trans (Basic.lt_min first.2 second.2)))

/-- An open coordinate between original endpoints has a strict computed segment parameter. -/
theorem strict_segment_parameter (first last value : Rational)
    (inside : min first last < value ∧ value < max first last) :
    0 < ConvexCombination.segmentParameter first last value ∧
      ConvexCombination.segmentParameter first last value < 1 := by
  unfold ConvexCombination.segmentParameter
  by_cases forward : first ≤ last
  · rw [ite_eq_left forward]
    have lower : first < value := (Basic.min_eq_left forward) ▸ inside.1
    have upper : value < last := (Basic.max_eq_right forward) ▸ inside.2
    have positive : 0 < last - first := Arithmetic.sub_pos_direct (lower.trans upper)
    refine ⟨Field.div_pos_direct (Arithmetic.sub_pos_direct lower) positive, ?_⟩
    apply (Field.div_lt_iff_pos positive).mpr
    rw [Purelib.Data.Rat.Fraction.Field.one_mul]
    exact Arithmetic.sub_lt_sub_right_direct upper first
  · rw [ite_eq_right forward]
    have reverse : last < first := Arithmetic.lt_of_not_ge_direct forward
    have lower : last < value := (Basic.min_eq_right reverse.le) ▸ inside.1
    have upper : value < first := (Basic.max_eq_left reverse.le) ▸ inside.2
    have positive : 0 < first - last := Arithmetic.sub_pos_direct reverse
    refine ⟨Field.div_pos_direct (Arithmetic.sub_pos_direct upper) positive, ?_⟩
    apply (Field.div_lt_iff_pos positive).mpr
    rw [Purelib.Data.Rat.Fraction.Field.one_mul]
    exact Arithmetic.sub_lt_sub_left_direct lower first

/-- An interior scalar interpolation lies strictly above its increasing first endpoint. -/
theorem scalar_gt_first {first last time : Rational} (ascending : first < last)
    (afterFirst : 0 < time) : first < (1 - time) * first + time * last := by
  apply Arithmetic.lt_of_sub_pos_direct
  have positive := Arithmetic.mul_pos_direct afterFirst (Arithmetic.sub_pos_direct ascending)
  have identity : (1 - time) * first + time * last - first = time * (last - first) := by ring1
  rw [identity]
  exact positive

/-- An interior scalar interpolation lies strictly above its decreasing final endpoint. -/
theorem scalar_gt_last {first last time : Rational} (descending : last < first)
    (beforeLast : time < 1) : last < (1 - time) * first + time * last := by
  apply Arithmetic.lt_of_sub_pos_direct
  have positive := Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct beforeLast)
    (Arithmetic.sub_pos_direct descending)
  have identity : (1 - time) * first + time * last - last = (1 - time) * (first - last) := by ring1
  rw [identity]
  exact positive

/-- A strict parameter on a nonconstant scalar segment lies in its open endpoint interval. -/
theorem scalar_strict_inside {first last time : Rational} (distinct : first ≠ last)
    (positive : 0 < time) (below : time < 1) :
    min first last < (1 - time) * first + time * last ∧
      (1 - time) * first + time * last < max first last := by
  by_cases forward : first ≤ last
  · have ascending : first < last := ⟨forward, fun reverse => distinct (Basic.le_antisymm _ _ forward reverse)⟩
    rw [Basic.min_eq_left forward, Basic.max_eq_right forward]
    exact ⟨scalar_gt_first ascending positive, scalar_lt_last ascending below⟩
  · have descending : last < first := Arithmetic.lt_of_not_ge_direct forward
    rw [Basic.min_eq_right descending.le, Basic.max_eq_left descending.le]
    exact ⟨scalar_gt_last descending below, scalar_lt_first descending positive⟩

/-- Two collinear scalar coordinate readings with the same nonconstant projection agree in the other coordinate. -/
theorem collinear_other_eq {ax ay bx byCoord cx cy dx dy t u : Rational}
    (distinct : ax ≠ cx)
    (parallel : (cx - ax) * (dy - byCoord) - (cy - ay) * (dx - bx) = 0)
    (offset : (bx - ax) * (cy - ay) - (byCoord - ay) * (cx - ax) = 0)
    (same : (1 - t) * ax + t * cx = (1 - u) * bx + u * dx) :
    (1 - t) * ay + t * cy = (1 - u) * byCoord + u * dy := by
  have direction : cx - ax ≠ 0 := by
    intro zero
    apply distinct
    calc
      ax = (cx - ax) + ax := by rw [zero]; ring1
      _ = cx := by ring1
  have residual : t * (cx - ax) - u * (dx - bx) - (bx - ax) = 0 := by
    calc
      _ = ((1 - t) * ax + t * cx) - ((1 - u) * bx + u * dx) := by ring1
      _ = 0 := by rw [same]; ring1
  have difference : (((1 - t) * ay + t * cy) - ((1 - u) * byCoord + u * dy)) * (cx - ax) = 0 := by
    calc
      _ = ((bx - ax) * (cy - ay) - (byCoord - ay) * (cx - ax)) +
          (t * (cx - ax) - u * (dx - bx) - (bx - ax)) * (cy - ay) -
          u * ((cx - ax) * (dy - byCoord) - (cy - ay) * (dx - bx)) := by ring1
      _ = 0 := by rw [offset, residual, parallel]; ring1
  apply Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne direction
  calc
    ((1 - t) * ay + t * cy) * (cx - ax) =
        (((1 - t) * ay + t * cy) - ((1 - u) * byCoord + u * dy)) * (cx - ax) +
          ((1 - u) * byCoord + u * dy) * (cx - ax) := by ring1
    _ = ((1 - u) * byCoord + u * dy) * (cx - ax) := by rw [difference]; ring1

/-- Read one selected rational coordinate of an original plane point. -/
@[expose] def selectedCoordinate (vertical : Bool) (value : Point Rational) : Rational :=
  if vertical then value.y else value.x

/-- Read the other rational coordinate of an original plane point. -/
@[expose] def otherCoordinate (vertical : Bool) (value : Point Rational) : Rational :=
  if vertical then value.x else value.y

/-- The selected coordinate of an original affine point is its scalar affine reading. -/
theorem selected_affine (vertical : Bool) (first last : Point Rational) (time : Rational) :
    selectedCoordinate vertical (Affine.affineCombination (1 - time) first time last) =
      (1 - time) * selectedCoordinate vertical first + time * selectedCoordinate vertical last := by
  cases vertical <;> rfl

/-- Classify collinear segments through a selected nonconstant coordinate.

The scalar determinant and offset are the corresponding projections of the
original retained vectors. Both original segment parameters and their common
coordinate are computed from the same interval intersection.
-/
@[expose] def Attempt.strictCollinearCore {a b c d : Canonical} (work : Attempt a b c d)
    (vertical : Bool)
    (parallel : (selectedCoordinate vertical (point c) - selectedCoordinate vertical (point a)) *
      (otherCoordinate vertical (point d) - otherCoordinate vertical (point b)) -
      (otherCoordinate vertical (point c) - otherCoordinate vertical (point a)) *
      (selectedCoordinate vertical (point d) - selectedCoordinate vertical (point b)) = 0)
    (offset : (selectedCoordinate vertical (point b) - selectedCoordinate vertical (point a)) *
      (otherCoordinate vertical (point c) - otherCoordinate vertical (point a)) -
      (otherCoordinate vertical (point b) - otherCoordinate vertical (point a)) *
      (selectedCoordinate vertical (point c) - selectedCoordinate vertical (point a)) = 0)
    (firstDistinct : selectedCoordinate vertical (point a) ≠ selectedCoordinate vertical (point c))
    (secondDistinct : selectedCoordinate vertical (point b) ≠ selectedCoordinate vertical (point d)) :
    StrictDecision work := by
  let ax := selectedCoordinate vertical (point a)
  let bx := selectedCoordinate vertical (point b)
  let cx := selectedCoordinate vertical (point c)
  let dx := selectedCoordinate vertical (point d)
  let left : Purelib.Data.Rat.Interval := ⟨min ax cx, max ax cx,
    (Basic.min_le_left _ _).trans (Basic.le_max_left _ _)⟩
  let right : Purelib.Data.Rat.Interval := ⟨min bx dx, max bx dx,
    (Basic.min_le_left _ _).trans (Basic.le_max_left _ _)⟩
  match scalarOverlap left right with
  | .separated reject =>
    exact .excluded (fun value strict => by
      apply reject (selectedCoordinate vertical (point value.crossing))
      · have reading := congrArg (selectedCoordinate vertical) value.first_eq
        rw [selected_affine] at reading
        change min ax cx < selectedCoordinate vertical (point value.crossing) ∧
          selectedCoordinate vertical (point value.crossing) < max ax cx
        rw [reading]
        exact scalar_strict_inside firstDistinct strict.1 strict.2.1
      · have reading := congrArg (selectedCoordinate vertical) value.second_eq
        rw [selected_affine] at reading
        change min bx dx < selectedCoordinate vertical (point value.crossing) ∧
          selectedCoordinate vertical (point value.crossing) < max bx dx
        rw [reading]
        exact scalar_strict_inside secondDistinct strict.2.2.1 strict.2.2.2)
  | .common coordinate leftInside rightInside =>
    let firstTime := ConvexCombination.segmentParameter ax cx coordinate
    let secondTime := ConvexCombination.segmentParameter bx dx coordinate
    have firstStrict := strict_segment_parameter ax cx coordinate leftInside
    have secondStrict := strict_segment_parameter bx dx coordinate rightInside
    have firstReading := ConvexCombination.segmentParameter_interpolates
      ax cx coordinate ⟨leftInside.1.le, leftInside.2.le⟩
    have secondReading := ConvexCombination.segmentParameter_interpolates
      bx dx coordinate ⟨rightInside.1.le, rightInside.2.le⟩
    have projected : (1 - firstTime) * ax + firstTime * cx =
        (1 - secondTime) * bx + secondTime * dx := by
      calc
        _ = ax + firstTime * (cx - ax) := by ring1
        _ = coordinate := firstReading
        _ = bx + secondTime * (dx - bx) := secondReading.symm
        _ = _ := by ring1
    have transverse := collinear_other_eq firstDistinct parallel offset projected
    let crossingPoint := CoordinateFan.coordinate
      (Affine.affineCombination (1 - firstTime) (point a) firstTime (point c))
    have secondPoint : point crossingPoint =
        Affine.affineCombination (1 - secondTime) (point b) secondTime (point d) := by
      cases vertical with
      | false =>
        apply Point.ext
        · exact projected
        · exact transverse
      | true =>
        apply Point.ext
        · exact transverse
        · exact projected
    let crossing : DiagonalCrossing a b c d :=
      ⟨crossingPoint, firstTime, secondTime, firstStrict.1.le, firstStrict.2.le,
        secondStrict.1.le, secondStrict.2.le, rfl, secondPoint⟩
    exact .crossing crossing ⟨firstStrict.1, firstStrict.2, secondStrict.1, secondStrict.2⟩

/-- The selected-coordinate interval computation always resolves. -/
theorem Attempt.strictCollinearCore_resolved {a b c d : Canonical} (work : Attempt a b c d)
    (vertical : Bool)
    (parallel : (selectedCoordinate vertical (point c) - selectedCoordinate vertical (point a)) *
      (otherCoordinate vertical (point d) - otherCoordinate vertical (point b)) -
      (otherCoordinate vertical (point c) - otherCoordinate vertical (point a)) *
      (selectedCoordinate vertical (point d) - selectedCoordinate vertical (point b)) = 0)
    (offset : (selectedCoordinate vertical (point b) - selectedCoordinate vertical (point a)) *
      (otherCoordinate vertical (point c) - otherCoordinate vertical (point a)) -
      (otherCoordinate vertical (point b) - otherCoordinate vertical (point a)) *
      (selectedCoordinate vertical (point c) - selectedCoordinate vertical (point a)) = 0)
    (firstDistinct : selectedCoordinate vertical (point a) ≠ selectedCoordinate vertical (point c))
    (secondDistinct : selectedCoordinate vertical (point b) ≠ selectedCoordinate vertical (point d)) :
    (work.strictCollinearCore vertical parallel offset firstDistinct secondDistinct).Resolved := by
  unfold Attempt.strictCollinearCore
  dsimp only
  split <;> trivial

/-- Read the two retained determinant equalities in the selected coordinate order. -/
theorem Attempt.selected_determinants {a b c d : Canonical} (work : Attempt a b c d)
    (vertical : Bool) (zero : work.parameters.denominator = 0)
    (offsetZero : positionDeterminant work.parameters.offset work.parameters.firstDirection = 0) :
    ((selectedCoordinate vertical (point c) - selectedCoordinate vertical (point a)) *
      (otherCoordinate vertical (point d) - otherCoordinate vertical (point b)) -
      (otherCoordinate vertical (point c) - otherCoordinate vertical (point a)) *
      (selectedCoordinate vertical (point d) - selectedCoordinate vertical (point b)) = 0) ∧
    ((selectedCoordinate vertical (point b) - selectedCoordinate vertical (point a)) *
      (otherCoordinate vertical (point c) - otherCoordinate vertical (point a)) -
      (otherCoordinate vertical (point b) - otherCoordinate vertical (point a)) *
      (selectedCoordinate vertical (point c) - selectedCoordinate vertical (point a)) = 0) := by
  have first := work.parameters.denominator_eq.symm.trans zero
  rw [work.parameters.vectors_eq.1, work.parameters.vectors_eq.2.1] at first
  dsimp only [displacement, positionDeterminant, point] at first
  have second := offsetZero
  rw [work.parameters.vectors_eq.1, work.parameters.vectors_eq.2.2] at second
  dsimp only [displacement, positionDeterminant, point] at second
  cases vertical with
  | false =>
    change ((c.re - a.re) * (d.im - b.im) - (c.im - a.im) * (d.re - b.re) = 0) ∧
      ((b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re) = 0)
    constructor
    · calc
        _ = (c.re - a.re) * (d.im - b.im) - (d.re - b.re) * (c.im - a.im) := by ring1
        _ = 0 := first
    · calc
        _ = (b.re - a.re) * (c.im - a.im) - (c.re - a.re) * (b.im - a.im) := by ring1
        _ = 0 := second
  | true =>
    change ((c.im - a.im) * (d.re - b.re) - (c.re - a.re) * (d.im - b.im) = 0) ∧
      ((b.im - a.im) * (c.re - a.re) - (b.re - a.re) * (c.im - a.im) = 0)
    constructor
    · calc
        _ = -((c.re - a.re) * (d.im - b.im) - (d.re - b.re) * (c.im - a.im)) := by ring1
        _ = 0 := by rw [first]; ring1
    · calc
        _ = -((b.re - a.re) * (c.im - a.im) - (c.re - a.re) * (b.im - a.im)) := by ring1
        _ = 0 := by rw [second]; ring1

/-- Classify collinear intersections through a selected nonconstant coordinate.

The original retained intersection may already certify disjointness; otherwise
both scalar intervals use their original endpoints and a common strict midpoint.
-/
@[expose] def Attempt.strictCollinear {a b c d : Canonical} (work : Attempt a b c d)
    (result : Intersection work) (vertical : Bool) (zero : work.parameters.denominator = 0)
    (offsetZero : positionDeterminant work.parameters.offset work.parameters.firstDirection = 0)
    (firstDistinct : (if vertical then a.im else a.re) ≠ (if vertical then c.im else c.re))
    (secondDistinct : (if vertical then b.im else b.re) ≠ (if vertical then d.im else d.re)) :
    StrictDecision work :=
  match result with
  | .disjoint reject => .excluded (fun value _ => reject value)
  | _ => work.strictCollinearCore vertical (work.selected_determinants vertical zero offsetZero).1
      (work.selected_determinants vertical zero offsetZero).2 firstDistinct secondDistinct

/-- The selected-coordinate collinear classifier always returns a witness or an exclusion. -/
theorem Attempt.strictCollinear_resolved {a b c d : Canonical} (work : Attempt a b c d)
    (result : Intersection work) (vertical : Bool) (zero : work.parameters.denominator = 0)
    (offsetZero : positionDeterminant work.parameters.offset work.parameters.firstDirection = 0)
    (firstDistinct : (if vertical then a.im else a.re) ≠ (if vertical then c.im else c.re))
    (secondDistinct : (if vertical then b.im else b.re) ≠ (if vertical then d.im else d.re)) :
    (work.strictCollinear result vertical zero offsetZero firstDistinct secondDistinct).Resolved := by
  cases result with
  | disjoint _ => trivial
  | computed _ =>
    exact work.strictCollinearCore_resolved vertical (work.selected_determinants vertical zero offsetZero).1
      (work.selected_determinants vertical zero offsetZero).2 firstDistinct secondDistinct
  | endpoint _ _ _ _ =>
    exact work.strictCollinearCore_resolved vertical (work.selected_determinants vertical zero offsetZero).1
      (work.selected_determinants vertical zero offsetZero).2 firstDistinct secondDistinct
  | unresolved _ _ _ _ _ _ _ =>
    exact work.strictCollinearCore_resolved vertical (work.selected_determinants vertical zero offsetZero).1
      (work.selected_determinants vertical zero offsetZero).2 firstDistinct secondDistinct

/-- Parallel noncollapsed directions have nonconstant readings on the same selected coordinate. -/
theorem Attempt.otherCoordinate_distinct {a b c d : Canonical} (work : Attempt a b c d)
    (vertical : Bool) (zero : work.parameters.denominator = 0)
    (offsetZero : positionDeterminant work.parameters.offset work.parameters.firstDirection = 0)
    (firstDistinct : selectedCoordinate vertical (point a) ≠ selectedCoordinate vertical (point c))
    (secondDistinct : b ≠ d) :
    selectedCoordinate vertical (point b) ≠ selectedCoordinate vertical (point d) := by
  intro equal
  let ax := selectedCoordinate vertical (point a)
  let bx := selectedCoordinate vertical (point b)
  let cx := selectedCoordinate vertical (point c)
  let dx := selectedCoordinate vertical (point d)
  let ay := otherCoordinate vertical (point a)
  let byCoord := otherCoordinate vertical (point b)
  let cy := otherCoordinate vertical (point c)
  let dy := otherCoordinate vertical (point d)
  change bx = dx at equal
  have direction : cx - ax ≠ 0 := by
    intro zeroDirection
    apply firstDistinct
    calc
      ax = (cx - ax) + ax := by rw [zeroDirection]; ring1
      _ = cx := by ring1
  have parallel := (work.selected_determinants vertical zero offsetZero).1
  have productZero : (dy - byCoord) * (cx - ax) = 0 := by
    calc
      _ = ((cx - ax) * (dy - byCoord) - (cy - ay) * (dx - bx)) +
          (cy - ay) * (dx - bx) := by ring1
      _ = 0 := by rw [parallel, ← equal]; ring1
  have difference : dy - byCoord = 0 := by
    apply Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne direction
    calc
      _ = 0 := productZero
      _ = (0 : Rational) * (cx - ax) := by ring1
  have otherEqual : byCoord = dy := by
    calc
      byCoord = (dy - byCoord) + byCoord := by rw [difference]; ring1
      _ = dy := by ring1
  apply secondDistinct
  cases vertical with
  | false => exact Canonical.ext equal otherEqual
  | true => exact Canonical.ext otherEqual equal

/-- Completely decide strict intersection on the same retained attempt and intersection.

Collapsed diagonals use strict point membership. For noncollapsed parallel
segments, a nonzero offset excludes all crossings; otherwise the first
nonconstant original coordinate determines a common nonconstant projection.
The shared interval classifier then returns a strict witness or an exclusion.
-/
@[expose] def Attempt.strictComplete {a b c d : Canonical} (work : Attempt a b c d)
    (result : Intersection work) : {decision : StrictDecision work // decision.Resolved} := by
  match reading : work.strictCollapsed result with
  | .crossing value strict => exact ⟨.crossing value strict, trivial⟩
  | .excluded reject => exact ⟨.excluded reject, trivial⟩
  | .unresolved zero =>
    have firstNoncollapsed : a ≠ c := by
      intro same
      have resolved := work.strictCollapsed_first_resolved result same
      have impossible : (StrictDecision.unresolved zero : StrictDecision work).Resolved := reading ▸ resolved
      exact impossible
    have secondNoncollapsed : b ≠ d := by
      intro same
      have resolved := work.strictCollapsed_second_resolved result same
      have impossible : (StrictDecision.unresolved zero : StrictDecision work).Resolved := reading ▸ resolved
      exact impossible
    if offsetZero : positionDeterminant work.parameters.offset work.parameters.firstDirection = 0 then
      if xDifferent : a.re ≠ c.re then
        have otherDifferent := work.otherCoordinate_distinct false zero offsetZero xDifferent secondNoncollapsed
        exact ⟨work.strictCollinear result false zero offsetZero xDifferent otherDifferent,
          work.strictCollinear_resolved result false zero offsetZero xDifferent otherDifferent⟩
      else
        have xSame : a.re = c.re := Decidable.not_not.mp xDifferent
        have yDifferent : a.im ≠ c.im := by
          intro ySame
          exact firstNoncollapsed (Canonical.ext xSame ySame)
        have otherDifferent := work.otherCoordinate_distinct true zero offsetZero yDifferent secondNoncollapsed
        exact ⟨work.strictCollinear result true zero offsetZero yDifferent otherDifferent,
          work.strictCollinear_resolved result true zero offsetZero yDifferent otherDifferent⟩
    else
      exact ⟨.excluded (fun value _ => offsetZero (by
        have identity := (work.parameters.crossing_numerators value).2
        rw [zero] at identity
        simpa only [mul_zero] using identity)), trivial⟩

end Purelib.Geometry.Triangles.BoxRefinement.DiagonalCrossing
