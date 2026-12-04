module

public import Purelib.Geometry.Rational.Box.Rotation.Interpolation
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Data.Fin.Product.Code
public import Purelib.Data.Vector.Dependent
public import Purelib.Geometry.Rational.Box.Sample
import Purelib.Data.List.Filter
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Pairwise
import Purelib.Data.List.Sort.RationalKey.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Finite signed pair events for a change of chart

Both endpoint orders belong to the same original indexed family of boxes.
An inverted pair retains its actual signed tie geometry and rational
window. Events are addressed by original pair indices, including when
two events have the same witness time or overlapping windows.
-/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Coordinates.Rotation (rotate)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Fin.Product
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Rotation (Before Inversion interpolate crossingParameter before_interpolate)
open Purelib.Topology.Knot.Braid (CrossingSign)

/-- Two strict projection orders on the same actual finite frame. -/
public structure Orders {count : Nat} (boxes : Fin count → Box) (first last : Rational) : Prop where
  /-- At the first slope every pair of distinct original boxes has a strict order. -/
  firstOrder : ∀ left right, left ≠ right → Before first (boxes left) (boxes right) ∨
    Before first (boxes right) (boxes left)
  /-- At the last slope every pair of distinct original boxes has a strict order. -/
  lastOrder : ∀ left right, left ≠ right → Before last (boxes left) (boxes right) ∨
    Before last (boxes right) (boxes left)

set_option genInjectivity false in
/-- One inverted pair's signed geometric data under affine change of the original slopes.

The original boxes index both endpoint comparisons and every possible
contained tie. The rational anchor tie is retained as a displayed sample
of that geometry. The same event window contains the ties of all contained
readings of the pair.
-/
public structure Crossing (first last : Rational) (left right : Box) where
  /-- The two strict comparisons of the same original boxes. -/
  inversion : Inversion first last left right
  /-- The bound on all actual tie parameters from these two original boxes. -/
  window : Interval.Bounds
  /-- The retained interval is the literal one computed by the inverted pair. -/
  window_eq : window = inversion.window
  /-- The exact tie parameter of the two original box anchors. -/
  anchorTime : Rational
  /-- The stored rational sample uses those same two original anchors. -/
  anchorTime_eq : anchorTime = crossingParameter first last left.anchor right.anchor
  /-- The sign uses the standard convention that the initially left strand is below at a positive crossing. -/
  sign : CrossingSign
  /-- Increasing the projection slope gives the negative height convention. -/
  sign_eq : sign = if first < last then .negative else .positive

/-- Prepare the actual rational event window, anchor tie, and sign of this inverted pair. -/
public def Crossing.ofInversion {first last : Rational} {left right : Box}
    (inversion : Inversion first last left right) : Crossing first last left right :=
  ⟨inversion, inversion.window, rfl, crossingParameter first last left.anchor right.anchor, rfl,
    if first < last then .negative else .positive, rfl⟩

/-- The exact retained event window lies inside the original unit interval. -/
public theorem Crossing.window_inside {first last : Rational} {left right : Box}
    (crossing : Crossing first last left right) : 0 < crossing.window.lower ∧ crossing.window.upper < 1 := by
  rw [crossing.window_eq]
  exact crossing.inversion.window_inside

/-- The retained anchor time gives exactly equal projected real readings of the two original anchors. -/
public theorem Crossing.anchor_tie {first last : Rational} {left right : Box}
    (crossing : Crossing first last left right) :
    (rotate (interpolate first last crossing.anchorTime) left.anchor).re =
      (rotate (interpolate first last crossing.anchorTime) right.anchor).re :=
  (crossing.inversion.reading_eq_iff left.contains_anchor right.contains_anchor crossing.anchorTime).mpr
    crossing.anchorTime_eq

/-- Every tie of contained readings belongs to this same indexed event window. -/
public theorem Crossing.contains_tie {first last parameter : Rational} {left right : Box}
    (crossing : Crossing first last left right) {leftPoint rightPoint : Canonical}
    (leftInside : left.Contains leftPoint) (rightInside : right.Contains rightPoint)
    (equal : (rotate (interpolate first last parameter) leftPoint).re =
      (rotate (interpolate first last parameter) rightPoint).re) :
    crossing.window.Contains parameter := by
  have time := (crossing.inversion.reading_eq_iff leftInside rightInside parameter).mp equal
  rw [crossing.window_eq, time]
  exact crossing.inversion.window_contains leftInside rightInside

/-- The crossing sign describes the actual strict height order at any tie of contained readings. -/
public theorem Crossing.height_at_tie {first last slope : Rational} {left right : Box}
    (crossing : Crossing first last left right) {leftPoint rightPoint : Canonical}
    (leftInside : left.Contains leftPoint) (rightInside : right.Contains rightPoint)
    (same : (rotate slope leftPoint).re = (rotate slope rightPoint).re) :
    match crossing.sign with
    | .positive => (rotate slope leftPoint).im < (rotate slope rightPoint).im
    | .negative => (rotate slope rightPoint).im < (rotate slope leftPoint).im := by
  rw [crossing.sign_eq]
  by_cases forward : first < last
  · rw [ite_eq_left forward]
    exact crossing.inversion.above_at_tie forward leftInside rightInside same
  · rw [ite_eq_right forward]
    have ordered : last ≤ first := Arithmetic.le_of_not_gt_direct forward
    have reverse : last < first := ⟨ordered,
      fun other => crossing.inversion.slopes_ne (Basic.le_antisymm _ _ other ordered)⟩
    exact crossing.inversion.below_at_tie reverse leftInside rightInside same

set_option genInjectivity false in
/-- The classification at an original ordered pair index of a change of projection.

Only the orientation facing forward in the first chart can report the
pair's crossing. Both orientations and the diagonal remain explicit in
the finite table of classifications.
-/
public inductive Event {count : Nat} (boxes : Fin count → Box) (first last : Rational)
    (pair : Fin (count * count)) where
  /-- Both positions read the identical original owner index. -/
  | diagonal (same : Code.left pair = Code.right pair)
  /-- This orientation is the reverse of the pair's original first-chart order. -/
  | reverse (initial : Before first (boxes (Code.right pair)) (boxes (Code.left pair)))
  /-- This original forward pair keeps its strict order through the chart change. -/
  | ordered (initial : Before first (boxes (Code.left pair)) (boxes (Code.right pair)))
      (final : Before last (boxes (Code.left pair)) (boxes (Code.right pair)))
  /-- This original forward pair reverses order, with a retained signed geometric crossing. -/
  | crossing (certificate : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair)))

/-- Classify the supplied original pair by the two decidable projected orders. -/
public def classify {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (orders : Orders boxes first last) (pair : Fin (count * count)) : Event boxes first last pair :=
  let left := Code.left pair
  let right := Code.right pair
  if same : left = right then
    .diagonal same
  else if initial : Before first (boxes left) (boxes right) then
    if final : Before last (boxes left) (boxes right) then
      .ordered initial final
    else
      let reversed := (orders.lastOrder left right same).resolve_left final
      .crossing (Crossing.ofInversion ⟨initial, reversed⟩)
  else
    .reverse ((orders.firstOrder left right same).resolve_left initial)

/-- A retained classification at every original pair index, including coincident events. -/
public abbrev Events {count : Nat} (boxes : Fin count → Box) (first last : Rational) :=
  DependentVector (fun pair : Fin (count * count) => Event boxes first last pair)

/-- Materialize all actual pair classifications once in original pair index order. -/
public def prepare {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (orders : Orders boxes first last) : Events boxes first last :=
  DependentVector.ofFn (classify orders)

/-- A previous-chart forward pair at a true tie is a classified signed event.

This is an original indexed event, even if several pair events occur
at the same parameter. The proof uses the actual contained pair of
readings and excludes the unchanged-order branch on the whole interval.
-/
public theorem Event.crossing_of_tie {count : Nat} {boxes : Fin count → Box} {first last parameter : Rational}
    {pair : Fin (count * count)} (event : Event boxes first last pair)
    (initial : Before first (boxes (Code.left pair)) (boxes (Code.right pair)))
    (unit : 0 ≤ parameter ∧ parameter ≤ 1) {leftPoint rightPoint : Canonical}
    (leftInside : (boxes (Code.left pair)).Contains leftPoint)
    (rightInside : (boxes (Code.right pair)).Contains rightPoint)
    (tie : (rotate (interpolate first last parameter) leftPoint).re =
      (rotate (interpolate first last parameter) rightPoint).re) :
    ∃ crossing, event = .crossing crossing ∧ crossing.window.Contains parameter := by
  cases event with
  | diagonal same =>
      have equal := congrArg boxes same
      have proof : Before first (boxes (Code.left pair)) (boxes (Code.left pair)) := by
        change (Box.Rotation.realBounds first (boxes (Code.left pair))).upper <
          (Box.Rotation.realBounds first (boxes (Code.left pair))).lower
        have replace := congrArg (fun box : Box => (Box.Rotation.realBounds first box).lower) equal.symm
        exact initial.trans_eq replace
      exact (proof.2 (Box.Rotation.realBounds first (boxes (Code.left pair))).valid).elim
  | reverse backward => exact (initial.not_reverse backward).elim
  | ordered start finish =>
      have strict := before_interpolate start finish unit leftInside rightInside
      exact (strict.2 (le_of_eq tie.symm)).elim
  | crossing crossing => exact ⟨crossing, rfl, crossing.contains_tie leftInside rightInside tie⟩

/-- A finite exact list of original pair indices whose retained event window contains the parameter.

The list makes one Boolean decision on each original pair. Equal windows
leave their pair indices as separate occurrences.
-/
public def Events.activeAt {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) (parameter : Rational) : List (Fin (count * count)) :=
  (List.ofFn fun pair : Fin (count * count) => pair).filter (fun pair =>
    match events.get pair with
    | .crossing crossing => decide (crossing.window.Contains parameter)
    | _ => false)

/-- The active list preserves every original pair whose signed event window contains the reading. -/
public theorem Events.mem_activeAt {count : Nat} {boxes : Fin count → Box} {first last parameter : Rational}
    (events : Events boxes first last) {pair : Fin (count * count)}
    {crossing : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair))}
    (found : events.get pair = .crossing crossing) (inside : crossing.window.Contains parameter) :
    pair ∈ events.activeAt parameter := by
  unfold Events.activeAt
  apply Purelib.Data.List.Filter.mem_filter.mpr
  refine ⟨Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨pair, rfl⟩, ?_⟩
  rw [found]
  exact decide_eq_true inside

/-- An active index reads the exact crossing and window that admitted it. -/
public theorem Events.mem_activeAt_iff {count : Nat} {boxes : Fin count → Box} {first last parameter : Rational}
    (events : Events boxes first last) {pair : Fin (count * count)} :
    pair ∈ events.activeAt parameter ↔
      ∃ crossing, events.get pair = .crossing crossing ∧ crossing.window.Contains parameter := by
  constructor
  · intro active
    unfold Events.activeAt at active
    have tested := (Purelib.Data.List.Filter.mem_filter.mp active).2
    cases found : events.get pair with
    | diagonal same =>
        rw [found] at tested
        exact (Bool.noConfusion tested : False).elim
    | reverse initial =>
        rw [found] at tested
        exact (Bool.noConfusion tested : False).elim
    | ordered initial final =>
        rw [found] at tested
        exact (Bool.noConfusion tested : False).elim
    | crossing crossing =>
        rw [found] at tested
        exact ⟨crossing, rfl, of_decide_eq_true tested⟩
  · intro active
    obtain ⟨crossing, found, inside⟩ := active
    exact Events.mem_activeAt events found inside

/-- Every simultaneously tied forward pair is retained in the same active list.

This applies pair by pair to arbitrary tied groups with no assumption of
distinct parameters or disjoint event windows.
-/
public theorem Events.mem_activeAt_of_tie {count : Nat} {boxes : Fin count → Box} {first last parameter : Rational}
    (events : Events boxes first last) {pair : Fin (count * count)}
    (initial : Before first (boxes (Code.left pair)) (boxes (Code.right pair)))
    (unit : 0 ≤ parameter ∧ parameter ≤ 1) {leftPoint rightPoint : Canonical}
    (leftInside : (boxes (Code.left pair)).Contains leftPoint)
    (rightInside : (boxes (Code.right pair)).Contains rightPoint)
    (tie : (rotate (interpolate first last parameter) leftPoint).re =
      (rotate (interpolate first last parameter) rightPoint).re) :
    pair ∈ events.activeAt parameter := by
  obtain ⟨crossing, found, inside⟩ := (events.get pair).crossing_of_tie initial unit leftInside rightInside tie
  exact Events.mem_activeAt events found inside

/-- Read a reported pair's two certified window endpoints. -/
private def Event.windowEnds {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    {pair : Fin (count * count)} : Event boxes first last pair → List Rational
  | .crossing event => [event.window.lower, event.window.upper]
  | _ => []

/-- Each reported endpoint is strictly inside the interpolation parameter interval. -/
private theorem Event.windowEnds_inside {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    {pair : Fin (count * count)} (event : Event boxes first last pair) {parameter : Rational}
    (member : parameter ∈ event.windowEnds) : 0 < parameter ∧ parameter < 1 := by
  cases event with
  | diagonal _ => cases member
  | reverse _ => cases member
  | ordered _ _ => cases member
  | crossing crossing =>
      change parameter ∈ [crossing.window.lower, crossing.window.upper] at member
      rcases Purelib.Data.List.Membership.mem_cons.mp member with first | last
      · rw [first]
        exact ⟨crossing.window_inside.1, crossing.window.valid.trans_lt crossing.window_inside.2⟩
      · rw [Purelib.Data.List.Membership.mem_singleton.mp last]
        exact ⟨crossing.window_inside.1.trans_le crossing.window.valid, crossing.window_inside.2⟩

/-- Read both endpoints of every actual reported window in the original pair enumeration. -/
private def Events.windowEnds {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) : List Rational :=
  (List.ofFn fun pair : Fin (count * count) => pair).flatMap (fun pair => (events.get pair).windowEnds)

/-- Sorted distinct interior parameter cuts for the exact original direction interpolation.

Only equal numeric cut values are merged. The crossing payload and all
pair indices remain in the original classification table.
-/
public def Events.interiorCuts {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) : List Rational :=
  Purelib.Data.List.Sort.RationalKey.Basic.sort id events.windowEnds

/-- The cuts contain precisely the original reported window endpoints. -/
private theorem Events.mem_interiorCuts {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) (parameter : Rational) :
    parameter ∈ events.interiorCuts ↔ parameter ∈ events.windowEnds := by
  have same := Purelib.Data.List.Sort.RationalKey.Basic.keys_sort id events.windowEnds parameter
  rw [Purelib.Data.List.Map.map_id, Purelib.Data.List.Map.map_id] at same
  exact same

/-- Every actual reported window contributes both of its exact endpoints to the finite cuts. -/
public theorem Events.windowCuts_mem {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) {pair : Fin (count * count)}
    {crossing : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair))}
    (found : events.get pair = .crossing crossing) :
    crossing.window.lower ∈ events.interiorCuts ∧ crossing.window.upper ∈ events.interiorCuts := by
  have included (parameter : Rational) (member : parameter ∈ [crossing.window.lower, crossing.window.upper]) :
      parameter ∈ events.interiorCuts := by
    apply (events.mem_interiorCuts parameter).mpr
    unfold Events.windowEnds
    apply Purelib.Data.List.Flatten.mem_flatMap.mpr
    refine ⟨pair, Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨pair, rfl⟩, ?_⟩
    rw [found]
    exact member
  exact ⟨included _ (List.Mem.head _), included _ (List.Mem.tail _ (List.Mem.head _))⟩

/-- The finite cuts of the exact interpolation include the two literal chart endpoints. -/
public def Events.parameters {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) : List Rational :=
  0 :: (events.interiorCuts ++ [1])

/-- Read back the literal endpoints around the computed finite interior cuts. -/
public theorem Events.parameters_eq {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) : events.parameters = 0 :: (events.interiorCuts ++ [1]) := (rfl)

/-- The full original parameter partition is strictly ordered, including the empty event case. -/
public theorem Events.parameters_ordered {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) : events.parameters.Pairwise (· < ·) := by
  have inside (parameter : Rational) (member : parameter ∈ events.interiorCuts) : 0 < parameter ∧ parameter < 1 := by
    have reported := (events.mem_interiorCuts parameter).mp member
    unfold Events.windowEnds at reported
    obtain ⟨pair, _, atPair⟩ := Purelib.Data.List.Flatten.mem_flatMap.mp reported
    exact (events.get pair).windowEnds_inside atPair
  have ordered : events.interiorCuts.Pairwise (· < ·) :=
    Purelib.Data.List.Sort.RationalKey.Basic.pairwise_sort id events.windowEnds
  have appended : (events.interiorCuts ++ [1]).Pairwise (· < ·) :=
    Purelib.Data.List.Pairwise.pairwise_append ordered
      (Purelib.Data.List.Pairwise.pairwise_singleton (· < ·) (1 : Rational))
      (fun left member right last => by
        rw [Purelib.Data.List.Membership.mem_singleton.mp last]
        exact (inside left member).2)
  apply List.Pairwise.cons _ appended
  intro parameter member
  rcases Purelib.Data.List.Membership.mem_append.mp member with interior | last
  · exact (inside parameter interior).1
  · rw [Purelib.Data.List.Membership.mem_singleton.mp last]
    decide +kernel

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
