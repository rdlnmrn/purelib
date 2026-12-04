module

public import Purelib.Geometry.Rational.Polygon.Vertical
public import Purelib.Geometry.Triangles.Crossing.Chain
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Membership
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
import Purelib.Tactic.Ring

/-! # Exact affine coverage of an occupied rational polygon band -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Geometry.Triangles.Crossing
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts (midpoint_bounds)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {edges : List Edge} {span : Interval}

/-- The four endpoint coordinates of the occupied band, in positive boundary order.

At a pinch, two successive coordinates agree. The original affine edges
retain their orientation and their evaluated endpoints in all cases.
-/
def Band.corners (band : Band edges span) : List Canonical :=
  [⟨span.lower, (edgeAt edges band.lower).ordinate span.lower⟩,
   ⟨span.upper, (edgeAt edges band.lower).ordinate span.upper⟩,
   ⟨span.upper, (edgeAt edges band.upper).ordinate span.upper⟩,
   ⟨span.lower, (edgeAt edges band.upper).ordinate span.lower⟩]

/-- Subdivide a nonempty vertical side at the common event ordinates, in ascending order. -/
private def ascendingSide (events : List Canonical) (x low high : Rational) :
    List (Canonical × Canonical) :=
  if proper : low < high then
    let cuts := (events.filter fun point => decide (point.re = x)).map Canonical.im
    let partition := AxisPartition.build low high proper cuts
    partition.intervals.map fun piece => (⟨x, piece.lower⟩, ⟨x, piece.upper⟩)
  else []

/-- The actual boundary segment word of a band after inserting the common seam cuts. -/
def Band.boundary (events : List Canonical) (band : Band edges span) :
    List (Canonical × Canonical) :=
  let leftLow := (edgeAt edges band.lower).ordinate span.lower
  let rightLow := (edgeAt edges band.lower).ordinate span.upper
  let rightHigh := (edgeAt edges band.upper).ordinate span.upper
  let leftHigh := (edgeAt edges band.upper).ordinate span.lower
  (⟨span.lower, leftLow⟩, ⟨span.upper, rightLow⟩) ::
    (ascendingSide events span.upper rightLow rightHigh ++
      (⟨span.upper, rightHigh⟩, ⟨span.lower, leftHigh⟩) ::
        ((ascendingSide events span.lower leftLow leftHigh).reverse.map Prod.swap))

/-- The midpoint between the original affine sides at the retained horizontal midpoint. -/
def Band.center (band : Band edges span) : Canonical :=
  let x := midpoint span
  ⟨x, ((edgeAt edges band.lower).ordinate x + (edgeAt edges band.upper).ordinate x) / 2⟩

/-- The four affine inequalities of the original occupied band. -/
private inductive Gate
  | left | right | lower | upper

/-- Read the exact signed slack of an original band inequality. -/
private def Gate.slack (band : Band edges span) (point : Point Rational) : Gate → Rational
  | .left => point.x - span.lower
  | .right => span.upper - point.x
  | .lower => point.y - (edgeAt edges band.lower).ordinate point.x
  | .upper => (edgeAt edges band.upper).ordinate point.x - point.y

/-- The original strictly interior center in plane coordinates. -/
private def Band.centerPoint (band : Band edges span) : Point Rational :=
  ⟨band.center.re, band.center.im⟩

/-- Every signed slack is strictly positive at the original band center. -/
private theorem Band.center_positive (band : Band edges span) (gate : Gate) :
    0 < gate.slack band band.centerPoint := by
  have range := midpoint_bounds span
  have gap := band.ordered.2.2
  have two : (0 : Rational) < 2 := by decide
  cases gate with
  | left => exact Arithmetic.sub_pos_direct range.1
  | right => exact Arithmetic.sub_pos_direct range.2
  | lower =>
      apply Arithmetic.sub_pos_direct
      apply (Field.lt_div_iff_pos two).mpr
      exact (show (edgeAt edges band.lower).ordinate (midpoint span) * 2 = _ + _ by ring1).trans_lt
        (Arithmetic.add_lt_add_left_direct gap _)
  | upper =>
      apply Arithmetic.sub_pos_direct
      change (_ + _) / 2 < (edgeAt edges band.upper).ordinate (midpoint span)
      apply (Field.div_lt_iff_pos two).mpr
      exact (Arithmetic.add_lt_add_right_direct gap _).trans_eq (by ring1)

/-- Membership in the original band is equivalent to nonnegative slack in its exact affine inequalities. -/
private theorem Band.contains_iff_slack (band : Band edges span) (point : Point Rational) :
    band.Contains point ↔ ∀ gate : Gate, 0 ≤ gate.slack band point := by
  constructor
  · intro member gate
    cases gate with
    | left => exact Arithmetic.sub_nonneg_direct member.1
    | right => exact Arithmetic.sub_nonneg_direct member.2.1
    | lower => exact Arithmetic.sub_nonneg_direct member.2.2.1
    | upper => exact Arithmetic.sub_nonneg_direct member.2.2.2
  · intro member
    exact ⟨Arithmetic.le_of_sub_nonneg_direct (member .left),
      Arithmetic.le_of_sub_nonneg_direct (member .right), Arithmetic.le_of_sub_nonneg_direct (member .lower),
      Arithmetic.le_of_sub_nonneg_direct (member .upper)⟩

/-- Move from the actual first point toward the last using the retained rational affine clock. -/
private def rayPoint (first last : Point Rational) (time : Rational) : Point Rational :=
  ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩

/-- Each signed slack evolves linearly along the exact affine ray. -/
private theorem Gate.slack_ray (gate : Gate) (band : Band edges span) (first last : Point Rational)
    (time : Rational) :
    gate.slack band (rayPoint first last time) =
      gate.slack band first + time * (gate.slack band last - gate.slack band first) := by
  cases gate <;> dsimp only [Gate.slack, rayPoint, Edge.ordinate] <;> ring1

/-- Select a maximal original gate ratio from a nonempty finite list. -/
private theorem max_gate (reading : Gate → Rational) (first : Gate) (tail : List Gate) :
    ∃ best ∈ first :: tail, ∀ gate ∈ first :: tail, reading gate ≤ reading best := by
  induction tail generalizing first with
  | nil =>
      exact ⟨first, List.mem_cons_self, fun gate member =>
        (Membership.mem_singleton.mp member).symm ▸ Basic.le_refl (reading first)⟩
  | cons head rest retained =>
      obtain ⟨best, bestMem, upper⟩ := retained head
      by_cases comparison : reading first ≤ reading best
      · exact ⟨best, List.Mem.tail first bestMem, fun gate member => by
          rcases Membership.mem_cons.mp member with rfl | member
          · exact comparison
          · exact upper gate member⟩
      · exact ⟨first, List.mem_cons_self, fun gate member => by
          rcases Membership.mem_cons.mp member with rfl | member
          · exact Basic.le_refl _
          · exact (upper gate member).trans (le_of_not_ge comparison)⟩

/-- At least one original slack decreases on a ray directed away from the band center. -/
private theorem Band.slack_decreases (band : Band edges span) (point : Point Rational)
    (different : point ≠ band.centerPoint) :
    ∃ gate : Gate, gate.slack band point < gate.slack band band.centerPoint := by
  let center := band.centerPoint
  rcases lt_trichotomy point.x center.x with before | same | after
  · exact ⟨.left, Arithmetic.sub_lt_sub_right_direct before _⟩
  · have differentY : point.y ≠ center.y := fun y => different (Point.ext same y)
    rcases lt_or_gt_of_ne differentY with below | above
    · refine ⟨.lower, ?_⟩
      change point.y - (edgeAt edges band.lower).ordinate point.x <
        center.y - (edgeAt edges band.lower).ordinate center.x
      rewrite [same]
      exact Arithmetic.sub_lt_sub_right_direct below _
    · refine ⟨.upper, ?_⟩
      change (edgeAt edges band.upper).ordinate point.x - point.y <
        (edgeAt edges band.upper).ordinate center.x - center.y
      rewrite [same]
      exact Arithmetic.sub_lt_sub_left_direct above _
  · exact ⟨.right, Arithmetic.sub_lt_sub_left_direct after _⟩

/-- A member of the original band lies on a ray to one of its exact original sides.

The first side struck is chosen by the largest fractional decrease of
the four affine slacks. This keeps the hit in the closed polygonal band,
including where two sides meet at a pinch.
-/
private theorem Band.reaches_side (band : Band edges span) (point : Point Rational)
    (member : band.Contains point) (different : point ≠ band.centerPoint) :
    ∃ hit time, band.Contains hit ∧ 0 ≤ time ∧ time ≤ 1 ∧
      rayPoint band.centerPoint hit time = point ∧ ∃ gate : Gate, gate.slack band hit = 0 := by
  let center := band.centerPoint
  let decrease (gate : Gate) := gate.slack band center - gate.slack band point
  let ratio (gate : Gate) := decrease gate / gate.slack band center
  obtain ⟨active, _, maxOn⟩ := max_gate ratio .left [.right, .lower, .upper]
  have maxAll (gate : Gate) : ratio gate ≤ ratio active := by
    apply maxOn
    cases gate
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
    · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  let time := ratio active
  obtain ⟨declines, positive⟩ := band.slack_decreases point different
  have ratioPos : 0 < ratio declines :=
    Field.div_pos_direct (Arithmetic.sub_pos_direct positive) (band.center_positive declines)
  have timePos : 0 < time := ratioPos.trans_le (maxAll declines)
  have timeMax : time ≤ 1 := (Field.div_le_iff_pos (band.center_positive active)).mpr (by
    rewrite [one_mul]
    have inside := (band.contains_iff_slack point).mp member active
    exact (Arithmetic.sub_le_sub_left_direct inside _).trans_eq (by ring1))
  let far := 1 / time
  let hit := rayPoint center point far
  have inverse : far * time = 1 := Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ timePos.ne'
  have scale (gate : Gate) :
      gate.slack band hit * time = gate.slack band center * time - decrease gate := by
    dsimp only [hit]
    rewrite [gate.slack_ray]
    calc
      _ = gate.slack band center * time - (far * time) * decrease gate := by dsimp only [decrease]; ring1
      _ = _ := by rewrite [inverse]; ring1
  have insideHit : band.Contains hit := (band.contains_iff_slack hit).mpr (fun gate => by
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := time) _ timePos
    rewrite [scale, zero_mul]
    apply Arithmetic.sub_nonneg_direct
    exact ((Field.div_le_iff_pos (band.center_positive gate)).mp (maxAll gate)).trans_eq (by ring1))
  have hitSide : active.slack band hit = 0 := by
    apply Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne timePos.ne'
    rewrite [scale, zero_mul]
    have exactRatio : time * active.slack band center = decrease active :=
      Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (band.center_positive active).ne'
    calc
      _ = time * active.slack band center - decrease active := by ring1
      _ = _ := by rewrite [exactRatio]; ring1
  refine ⟨hit, time, insideHit, timePos.le, timeMax, ?_, active, hitSide⟩
  apply Point.ext
  · change center.x + time * (center.x + far * (point.x - center.x) - center.x) = point.x
    calc
      _ = center.x + (far * time) * (point.x - center.x) := by ring1
      _ = _ := by rewrite [inverse]; ring1
  · change center.y + time * (center.y + far * (point.y - center.y) - center.y) = point.y
    calc
      _ = center.y + (far * time) * (point.y - center.y) := by ring1
      _ = _ := by rewrite [inverse]; ring1

/-- An affine segment parameter reverses with its two original endpoints. -/
private theorem rayPoint_reverse (first last : Point Rational) (time : Rational) :
    rayPoint last first (1 - time) = rayPoint first last time := by
  apply Point.ext <;> unfold rayPoint <;> ring1

/-- Reversing the complement of a unit parameter leaves it in the unit interval. -/
private theorem complement_le_one {time : Rational} (nonnegative : 0 ≤ time) : 1 - time ≤ 1 := by
  exact (Arithmetic.sub_le_sub_left_direct nonnegative 1).trans_eq (by ring1)

/-- A point on an original affine graph lies on its displayed lower-to-upper abscissa segment. -/
private theorem graph_hit (edge : Edge) (span : Interval) {x : Rational}
    (inside : span.lower ≤ x ∧ x ≤ span.upper) :
    ∃ time, 0 ≤ time ∧ time ≤ 1 ∧
      rayPoint ⟨span.lower, edge.ordinate span.lower⟩ ⟨span.upper, edge.ordinate span.upper⟩ time =
        ⟨x, edge.ordinate x⟩ := by
  let time := (x - span.lower) / (span.upper - span.lower)
  have range := interval_clock_bounds span inside.1 inside.2
  have clock := interval_clock span x
  have image := edge.ordinate_interpolate span.lower span.upper time
  change edge.ordinate (span.lower + ((x - span.lower) / (span.upper - span.lower)) *
    (span.upper - span.lower)) = _ at image
  rewrite [clock] at image
  refine ⟨time, range.1, range.2, Point.ext clock ?_⟩
  change edge.ordinate span.lower + time * (edge.ordinate span.upper - edge.ordinate span.lower) = edge.ordinate x
  rw [image]
  ring1

/-- Locate the exact original subdivided vertical side containing its selected ordinate. -/
private theorem ascendingSide_hit (events : List Canonical) (x low high y : Rational)
    (proper : low < high) (inside : low ≤ y ∧ y ≤ high) :
    ∃ edge ∈ ascendingSide events x low high, ∃ time, 0 ≤ time ∧ time ≤ 1 ∧
      rayPoint (Chain.point edge.1) (Chain.point edge.2) time = ⟨x, y⟩ := by
  let cuts := (events.filter fun point => decide (point.re = x)).map Canonical.im
  let partition := AxisPartition.build low high proper cuts
  let selected := partition.locate y inside
  let interval := selected.interval
  let edge : Canonical × Canonical := (⟨x, interval.lower⟩, ⟨x, interval.upper⟩)
  let time := (y - interval.lower) / (interval.upper - interval.lower)
  have bounds := interval_clock_bounds interval selected.inside.1 selected.inside.2
  refine ⟨edge, ?_, time, bounds.1, bounds.2, ?_⟩
  · unfold ascendingSide
    rw [dite_eq_left proper]
    exact Map.mem_map.mpr ⟨interval, selected.member, rfl⟩
  · apply Point.ext
    · change x + time * (x - x) = x
      ring1
    · exact interval_clock interval y

/-- A vanishing rational slack equates the two displayed values. -/
private theorem eq_of_zero_sub {first last : Rational} (zero : first - last = 0) : first = last := by
  calc
    _ = first - last + last := by ring1
    _ = _ := by rewrite [zero]; ring1

/-- A hit on one of the four original sides belongs to a retained physical boundary segment. -/
private theorem Band.boundary_hit (band : Band edges span) (events : List Canonical) (point : Point Rational)
    (member : band.Contains point) (gate : Gate) (onSide : gate.slack band point = 0) :
    ∃ edge ∈ band.boundary events, ∃ time, 0 ≤ time ∧ time ≤ 1 ∧
      rayPoint (Chain.point edge.1) (Chain.point edge.2) time = point := by
  let leftLow := (edgeAt edges band.lower).ordinate span.lower
  let rightLow := (edgeAt edges band.lower).ordinate span.upper
  let rightHigh := (edgeAt edges band.upper).ordinate span.upper
  let leftHigh := (edgeAt edges band.upper).ordinate span.lower
  let bottom : Canonical × Canonical := (⟨span.lower, leftLow⟩, ⟨span.upper, rightLow⟩)
  let top : Canonical × Canonical := (⟨span.upper, rightHigh⟩, ⟨span.lower, leftHigh⟩)
  have bottomOccurs : bottom ∈ band.boundary events := List.Mem.head _
  have rightOccurs {edge : Canonical × Canonical}
      (part : edge ∈ ascendingSide events span.upper rightLow rightHigh) : edge ∈ band.boundary events :=
    List.Mem.tail _ (Membership.mem_append.mpr (Or.inl part))
  have topOccurs : top ∈ band.boundary events :=
    List.Mem.tail _ (Membership.mem_append.mpr (Or.inr (List.Mem.head _)))
  have leftOccurs {edge : Canonical × Canonical}
      (part : edge ∈ ascendingSide events span.lower leftLow leftHigh) : edge.swap ∈ band.boundary events :=
    List.Mem.tail _ (Membership.mem_append.mpr (Or.inr (List.Mem.tail _
      (Map.mem_map.mpr ⟨edge, (Reverse.mem_reverse _).mpr part, rfl⟩))))
  have bottomHit (equal : point.y = (edgeAt edges band.lower).ordinate point.x) :
      ∃ edge ∈ band.boundary events, ∃ time, 0 ≤ time ∧ time ≤ 1 ∧
        rayPoint (Chain.point edge.1) (Chain.point edge.2) time = point := by
    obtain ⟨time, lower, upper, read⟩ := graph_hit (edgeAt edges band.lower) span ⟨member.1, member.2.1⟩
    exact ⟨bottom, bottomOccurs, time, lower, upper, read.trans (Point.ext rfl equal.symm)⟩
  cases gate with
  | lower => exact bottomHit (eq_of_zero_sub onSide)
  | upper =>
      have equal : (edgeAt edges band.upper).ordinate point.x = point.y :=
        eq_of_zero_sub onSide
      obtain ⟨time, lower, upper, read⟩ := graph_hit (edgeAt edges band.upper) span ⟨member.1, member.2.1⟩
      exact ⟨top, topOccurs, 1 - time, Arithmetic.sub_nonneg_direct upper, complement_le_one lower,
        (rayPoint_reverse _ _ time).trans (read.trans (Point.ext rfl equal))⟩
  | left =>
      have equal : point.x = span.lower := eq_of_zero_sub onSide
      have height : leftLow ≤ point.y ∧ point.y ≤ leftHigh := by
        have reading := member.2.2
        rewrite [equal] at reading
        exact reading
      if proper : leftLow < leftHigh then
        obtain ⟨edge, selected, time, lower, upper, read⟩ :=
          ascendingSide_hit events span.lower leftLow leftHigh point.y proper height
        exact ⟨edge.swap, leftOccurs selected, 1 - time, Arithmetic.sub_nonneg_direct upper, complement_le_one lower,
          (rayPoint_reverse _ _ time).trans (read.trans (Point.ext equal.symm rfl))⟩
      else
        have same := Basic.le_antisymm _ _ (height.2.trans (le_of_not_gt proper)) height.1
        exact bottomHit (same.trans (congrArg (edgeAt edges band.lower).ordinate equal).symm)
  | right =>
      have equal : span.upper = point.x := eq_of_zero_sub onSide
      have height : rightLow ≤ point.y ∧ point.y ≤ rightHigh := by
        have reading := member.2.2
        rewrite [← equal] at reading
        exact reading
      if proper : rightLow < rightHigh then
        obtain ⟨edge, selected, time, lower, upper, read⟩ :=
          ascendingSide_hit events span.upper rightLow rightHigh point.y proper height
        exact ⟨edge, rightOccurs selected, time, lower, upper, read.trans (Point.ext equal rfl)⟩
      else
        have same := Basic.le_antisymm _ _ (height.2.trans (le_of_not_gt proper)) height.1
        exact bottomHit (same.trans (congrArg (edgeAt edges band.lower).ordinate equal))

/-- The positively ordered fan uses the common side subdivisions of the original band.

A pinched side contributes no segment. The other sides retain their actual
boundary edges and every extra seam cut requested by either neighboring chamber.
-/
def Band.triangles (events : List Canonical) (band : Band edges span) : List CoordinateTriangle :=
  let center := band.center
  (band.boundary events).map fun edge => ⟨edge.1, edge.2, center⟩

/-- The closed triangle retained from an oriented boundary occurrence. -/
@[expose] def faceContains (face : CoordinateTriangle) (point : Point Rational) : Prop :=
  LiesOnTriangle point (Chain.point face.first) (Chain.point face.second) (Chain.point face.third)

/-- Every point of the closed occupied band belongs to an actual generated fan triangle.

The exact ray exits through a segment of the same subdivided boundary.
A pinched vertical end is a shared vertex of the two affine graphs.
-/
theorem Band.triangles_cover (band : Band edges span) (events : List Canonical)
    (point : Point Rational) (member : band.Contains point) :
    ∃ face ∈ band.triangles events, faceContains face point := by
  if same : point = band.centerPoint then
    let bottom : Canonical × Canonical :=
      (⟨span.lower, (edgeAt edges band.lower).ordinate span.lower⟩,
        ⟨span.upper, (edgeAt edges band.lower).ordinate span.upper⟩)
    refine ⟨⟨bottom.1, bottom.2, band.center⟩, Map.mem_map.mpr ⟨bottom, List.Mem.head _, rfl⟩, ?_⟩
    apply LiesOnTriangle.ofWeights point _ _ _ 0 0 1 (by decide) (by decide) (by decide) (by decide)
    rewrite [same]
    apply Point.ext <;> unfold Point.Affine.affineCombinationThree Band.centerPoint Chain.point <;> ring1
  else
    obtain ⟨hit, along, hitInside, alongLower, alongUpper, line, gate, onSide⟩ :=
      band.reaches_side point member same
    obtain ⟨edge, edgeMember, clock, clockLower, clockUpper, read⟩ :=
      band.boundary_hit events hit hitInside gate onSide
    refine ⟨⟨edge.1, edge.2, band.center⟩, Map.mem_map.mpr ⟨edge, edgeMember, rfl⟩, ?_⟩
    have alongRest := Arithmetic.sub_nonneg_direct alongUpper
    have clockRest := Arithmetic.sub_nonneg_direct clockUpper
    apply LiesOnTriangle.ofWeights point _ _ _ (along * (1 - clock)) (along * clock) (1 - along)
      (Arithmetic.mul_nonneg_direct alongLower clockRest)
      (Arithmetic.mul_nonneg_direct alongLower clockLower) alongRest (by ring1)
    rewrite [← line, ← read]
    apply Point.ext
    · change along * (1 - clock) * (Chain.point edge.1).x + along * clock * (Chain.point edge.2).x +
        (1 - along) * band.centerPoint.x = _
      unfold rayPoint
      ring1
    · change along * (1 - clock) * (Chain.point edge.1).y + along * clock * (Chain.point edge.2).y +
        (1 - along) * band.centerPoint.y = _
      unfold rayPoint
      ring1

/-- The two generated endpoints of a vertical piece lie on the original side. -/
private theorem ascendingSide_endpoints {events : List Canonical} {x low high : Rational}
    {edge : Canonical × Canonical} (member : edge ∈ ascendingSide events x low high) :
    edge.1.re = x ∧ edge.2.re = x ∧ low ≤ edge.1.im ∧ edge.1.im ≤ high ∧ low ≤ edge.2.im ∧ edge.2.im ≤ high := by
  unfold ascendingSide at member
  split at member
  · rename_i proper
    let cuts := (events.filter fun point => decide (point.re = x)).map Canonical.im
    let partition := AxisPartition.build low high proper cuts
    obtain ⟨interval, actual, rfl⟩ := Map.mem_map.mp member
    have bounded := partition.interval_bounds actual
    exact ⟨rfl, rfl, bounded.1, interval.ordered.le.trans bounded.2,
      bounded.1.trans interval.ordered.le, bounded.2⟩
  · exact (List.not_mem_nil member).elim

/-- Every endpoint of an actual subdivided boundary edge stays in the original closed band. -/
private theorem Band.boundary_inside (band : Band edges span) (events : List Canonical)
    (edge : Canonical × Canonical) (member : edge ∈ band.boundary events) :
    band.Contains (Chain.point edge.1) ∧ band.Contains (Chain.point edge.2) := by
  have left := band.ordered.1
  have right := band.ordered.2.1
  have verticalInside (point : Canonical) {x : Rational} (same : point.re = x)
      (lower : span.lower ≤ x) (upper : x ≤ span.upper)
      (heightLower : (edgeAt edges band.lower).ordinate x ≤ point.im)
      (heightUpper : point.im ≤ (edgeAt edges band.upper).ordinate x) :
      band.Contains (Chain.point point) := by
    change span.lower ≤ point.re ∧ point.re ≤ span.upper ∧
      (edgeAt edges band.lower).ordinate point.re ≤ point.im ∧
      point.im ≤ (edgeAt edges band.upper).ordinate point.re
    rewrite [same]
    exact ⟨lower, upper, heightLower, heightUpper⟩
  unfold Band.boundary at member
  rcases Membership.mem_cons.mp member with rfl | other
  · exact ⟨⟨Basic.le_refl _, span.ordered.le, Basic.le_refl _, left⟩,
      ⟨span.ordered.le, Basic.le_refl _, Basic.le_refl _, right⟩⟩
  rcases Membership.mem_append.mp other with vertical | other
  · obtain ⟨first, last, lowFirst, highFirst, lowLast, highLast⟩ := ascendingSide_endpoints vertical
    exact ⟨verticalInside _ first span.ordered.le (Basic.le_refl _) lowFirst highFirst,
      verticalInside _ last span.ordered.le (Basic.le_refl _) lowLast highLast⟩
  rcases Membership.mem_cons.mp other with rfl | vertical
  · exact ⟨⟨span.ordered.le, Basic.le_refl _, right, Basic.le_refl _⟩,
      ⟨Basic.le_refl _, span.ordered.le, left, Basic.le_refl _⟩⟩
  · obtain ⟨piece, retained, rfl⟩ := Map.mem_map.mp vertical
    obtain ⟨first, last, lowFirst, highFirst, lowLast, highLast⟩ :=
      ascendingSide_endpoints ((Reverse.mem_reverse _).mp retained)
    exact ⟨verticalInside _ last (Basic.le_refl _) span.ordered.le lowLast highLast,
      verticalInside _ first (Basic.le_refl _) span.ordered.le lowFirst highFirst⟩

/-- The slack reads the same original affine combination of three vertices with normalized weights. -/
private theorem Gate.slack_affine (gate : Gate) (band : Band edges span) (a b c : Rational)
    (first second third : Point Rational) (normalized : a + b + c = 1) :
    gate.slack band (Point.Affine.affineCombinationThree a first b second c third) =
      a * gate.slack band first + b * gate.slack band second + c * gate.slack band third := by
  have last : c = 1 - a - b := by
    calc
      _ = a + b + c - a - b := by ring1
      _ = _ := by rewrite [normalized]; rfl
  rewrite [last]
  cases gate <;> dsimp only [Gate.slack, Point.Affine.affineCombinationThree, Edge.ordinate] <;> ring1

/-- Every original generated affine triangle lies wholly inside its retained parent band. -/
theorem Band.triangles_inside (band : Band edges span) (events : List Canonical)
    (face : CoordinateTriangle) (faceMember : face ∈ band.triangles events)
    (point : Point Rational) (member : faceContains face point) : band.Contains point := by
  obtain ⟨edge, original, rfl⟩ := Map.mem_map.mp faceMember
  have ends := band.boundary_inside events edge original
  obtain ⟨a, b, c, aBound, bBound, cBound, normalized, read⟩ := member
  apply (band.contains_iff_slack point).mpr
  intro gate
  rewrite [← read, gate.slack_affine band _ _ _ _ _ _ normalized]
  have first := (band.contains_iff_slack _).mp ends.1 gate
  have last := (band.contains_iff_slack _).mp ends.2 gate
  exact (show (0 : Rational) = 0 + 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct aBound first)
        (Arithmetic.mul_nonneg_direct bBound last))
      (Arithmetic.mul_nonneg_direct cBound (band.center_positive gate).le))

end Purelib.Geometry.Rational.Polygon.Vertical

end
