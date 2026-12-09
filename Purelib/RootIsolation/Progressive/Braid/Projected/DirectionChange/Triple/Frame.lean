module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Triple.Resolution
public import Purelib.Data.Fin.Check
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.Append
import Purelib.Data.List.Filter
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Pairwise
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Tactic.QuotientFreeOmega

/-! # Three-strand resolution on the original indexed chart frame

The three geometric events are read from the retained classification
table. The original first-chart positions determine the generator index.
A finite assertion that the other pairs keep their order protects all
the original strands outside this tied block during both resolutions.
-/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Coordinates.Rotation (rotate)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Rotation (Before interpolate before_interpolate crossingParameter)
open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Product
open Purelib.Data.List
open Purelib.Topology.Knot.Braid

/-- Read an actual forward crossing from the same original pair table.

Reindexing the stored certificate transports only its two owner box
indices. Its numerical window, anchor time and sign come from the table.
-/
public def Events.crossingAt? {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) (left right : Fin count) :
    Option (Crossing first last (boxes left) (boxes right)) :=
  let pair := Code.encodePair (left, right)
  match events.get pair with
  | .crossing crossing =>
      some (Eq.mp (congrArg₂ (Crossing first last)
        (congrArg boxes (Code.left_encode (left, right))) (congrArg boxes (Code.right_encode (left, right))))
        crossing)
  | _ => none

/-- A true simultaneous or isolated tie always has a stored forward event at its original indices. -/
private theorem Events.crossingAt?_ne_none {count : Nat} {boxes : Fin count → Box} {first last parameter : Rational}
    (events : Events boxes first last) {left right : Fin count} (initial : Before first (boxes left) (boxes right))
    (unit : 0 ≤ parameter ∧ parameter ≤ 1) {a b : Canonical} (inLeft : (boxes left).Contains a)
    (inRight : (boxes right).Contains b)
    (tie : (rotate (interpolate first last parameter) a).re = (rotate (interpolate first last parameter) b).re) :
    events.crossingAt? left right ≠ none := by
  let pair := Code.encodePair (left, right)
  have leftBox := congrArg boxes (Code.left_encode (left, right))
  have rightBox := congrArg boxes (Code.right_encode (left, right))
  have before := Eq.mpr (congrArg₂ (Before first) leftBox rightBox) initial
  have leftRead := Eq.mpr (congrArg (fun box : Box => box.Contains a) leftBox) inLeft
  have rightRead := Eq.mpr (congrArg (fun box : Box => box.Contains b) rightBox) inRight
  obtain ⟨crossing, found, _⟩ := (events.get pair).crossing_of_tie before unit leftRead rightRead tie
  unfold Events.crossingAt?
  change (match events.get pair with
    | .crossing crossing => some (Eq.mp (congrArg₂ (Crossing first last) leftBox rightBox) crossing)
    | _ => none) ≠ none
  rw [found]
  exact Option.some_ne_none _

/-- Read the actual existing crossing certificate at a displayed tie. -/
public def Events.crossingAtTie {count : Nat} {boxes : Fin count → Box} {first last parameter : Rational}
    (events : Events boxes first last) {left right : Fin count} (initial : Before first (boxes left) (boxes right))
    (unit : 0 ≤ parameter ∧ parameter ≤ 1) {a b : Canonical} (inLeft : (boxes left).Contains a)
    (inRight : (boxes right).Contains b)
    (tie : (rotate (interpolate first last parameter) a).re = (rotate (interpolate first last parameter) b).re) :
    {crossing : Crossing first last (boxes left) (boxes right) // events.crossingAt? left right = some crossing} :=
  match found : events.crossingAt? left right with
  | some crossing => ⟨crossing, rfl⟩
  | none => False.elim (events.crossingAt?_ne_none initial unit inLeft inRight tie found)

set_option genInjectivity false in
/-- The actual simultaneous triple and its three original event-table readbacks. -/
public structure FrameTriple {count : Nat} (boxes : Fin count → Box) (first last : Rational)
    (events : Events boxes first last) (left middle right : Fin count) where
  /-- A genuine tie of three readings from their exact original owner boxes. -/
  tie : TripleTie first last (boxes left) (boxes middle) (boxes right)
  /-- The first event is the original selected occurrence at this pair. -/
  leftMiddle_eq : events.crossingAt? left middle = some tie.leftMiddle
  /-- The outer event is the original selected occurrence at this pair. -/
  leftRight_eq : events.crossingAt? left right = some tie.leftRight
  /-- The last event is the original selected occurrence at this pair. -/
  middleRight_eq : events.crossingAt? middle right = some tie.middleRight

/-- Collect the three original event-table entries from an actual triple tie.

The exact points and the original owner indices remain as supplied. The
middle point needs horizontal interior room for the two resolved paths.
-/
public def FrameTriple.ofReadings {count : Nat} {boxes : Fin count → Box} {first last parameter : Rational}
    (events : Events boxes first last) {left middle right : Fin count}
    (leftMiddle : Before first (boxes left) (boxes middle)) (leftRight : Before first (boxes left) (boxes right))
    (middleRight : Before first (boxes middle) (boxes right)) (unit : 0 ≤ parameter ∧ parameter ≤ 1)
    (a : {point : Canonical // (boxes left).Contains point})
    (b : {point : Canonical // (boxes middle).Contains point})
    (c : {point : Canonical // (boxes right).Contains point})
    (room : (boxes middle).xLower < b.val.re ∧ b.val.re < (boxes middle).xUpper)
    (firstTie : (rotate (interpolate first last parameter) a.val).re =
      (rotate (interpolate first last parameter) b.val).re)
    (lastTie : (rotate (interpolate first last parameter) b.val).re =
      (rotate (interpolate first last parameter) c.val).re) :
    FrameTriple boxes first last events left middle right :=
  let firstEvent := events.crossingAtTie leftMiddle unit a.property b.property firstTie
  let outerEvent := events.crossingAtTie leftRight unit a.property c.property (firstTie.trans lastTie)
  let lastEvent := events.crossingAtTie middleRight unit b.property c.property lastTie
  ⟨⟨firstEvent.val, outerEvent.val, lastEvent.val, a, b, c, room, parameter, firstTie, lastTie⟩,
    firstEvent.property, outerEvent.property, lastEvent.property⟩

/-- A constructed frame retains the supplied three readings and exact common parameter. -/
public theorem FrameTriple.ofReadings_sample {count : Nat} {boxes : Fin count → Box} {first last parameter : Rational}
    (events : Events boxes first last) {left middle right : Fin count}
    (leftMiddle : Before first (boxes left) (boxes middle)) (leftRight : Before first (boxes left) (boxes right))
    (middleRight : Before first (boxes middle) (boxes right)) (unit : 0 ≤ parameter ∧ parameter ≤ 1)
    (a : {point : Canonical // (boxes left).Contains point})
    (b : {point : Canonical // (boxes middle).Contains point})
    (c : {point : Canonical // (boxes right).Contains point})
    (room : (boxes middle).xLower < b.val.re ∧ b.val.re < (boxes middle).xUpper)
    (firstTie : (rotate (interpolate first last parameter) a.val).re =
      (rotate (interpolate first last parameter) b.val).re)
    (lastTie : (rotate (interpolate first last parameter) b.val).re =
      (rotate (interpolate first last parameter) c.val).re) :
    let actual := ofReadings events leftMiddle leftRight middleRight unit a b c room firstTie lastTie
    actual.tie.leftReading = a ∧ actual.tie.middleReading = b ∧
      actual.tie.rightReading = c ∧ actual.tie.time = parameter :=
  ⟨rfl, rfl, rfl, rfl⟩

namespace FrameTriple

variable {count : Nat} {boxes : Fin count → Box} {first last : Rational} {events : Events boxes first last}
  {left middle right : Fin count}

/-- An outside index is distinct from every original active owner. -/
@[expose] public def Outside (left middle right index : Fin count) : Prop :=
  index ≠ left ∧ index ≠ middle ∧ index ≠ right

/-- The literal projection order of pairs involving any inactive owner is unchanged. -/
@[expose] public def Quiet (boxes : Fin count → Box) (first last : Rational) (left middle right : Fin count)
    (pair : Fin (count * count)) : Prop :=
  (Outside left middle right (Code.left pair) ∨ Outside left middle right (Code.right pair)) →
    Before first (boxes (Code.left pair)) (boxes (Code.right pair)) →
    Before last (boxes (Code.left pair)) (boxes (Code.right pair))

/-- Each original quiet-pair condition uses only decidable index and endpoint comparisons. -/
private instance quietDecidable (boxes : Fin count → Box) (first last : Rational) (left middle right : Fin count) :
    DecidablePred (Quiet boxes first last left middle right) :=
  fun pair => by unfold Quiet Outside; infer_instance

/-- Check all other actual pairs and retain the first unmatched original order when this test fails. -/
public def checkQuiet (boxes : Fin count → Box) (first last : Rational) (left middle right : Fin count) :
    Purelib.Data.Fin.Check (Quiet boxes first last left middle right) :=
  Purelib.Data.Fin.Check.check (Quiet boxes first last left middle right)

/-- A checked quiet pair keeps its order for every contained reading across all interpolated directions. -/
public theorem quiet_order {a b : Fin count} (quiet : ∀ pair, Quiet boxes first last left middle right pair)
    (outside : Outside left middle right a ∨ Outside left middle right b)
    (initial : Before first (boxes a) (boxes b)) {parameter : Rational} (unit : 0 ≤ parameter ∧ parameter ≤ 1)
    {aPoint bPoint : Canonical} (inA : (boxes a).Contains aPoint) (inB : (boxes b).Contains bPoint) :
    (rotate (interpolate first last parameter) aPoint).re < (rotate (interpolate first last parameter) bPoint).re := by
  have preserved := quiet (Code.encodePair (a, b))
  unfold Quiet at preserved
  rw [Code.left_encode, Code.right_encode] at preserved
  exact before_interpolate initial (preserved outside initial) unit inA inB

/-- Strict planar projection order is transitive on the same nominal box family. -/
private theorem before_trans {slope : Rational} {a b c : Box}
    (ab : Before slope a b) (bc : Before slope b c) : Before slope a c :=
  ab.trans ((Box.Rotation.realBounds slope b).valid.trans_lt bc)

/-- The closer projected interval gaps exclude equality of the supplied original indices. -/
private theorem before_different {a b : Fin count} (before : Before first (boxes a) (boxes b)) : a ≠ b := by
  intro same
  cases same
  exact before.2 (Box.Rotation.realBounds first (boxes a)).valid

/-- The original triple is a consecutive block relative to each quiet outside owner.

At the original triple tie, an outside owner between any two of the three
would have strict projection separation from both through the same parameter.
Each outside owner therefore has one common side relative to all three
in the first chart.
-/
public theorem outside_side (frame : FrameTriple boxes first last events left middle right)
    (orders : Orders boxes first last) (quiet : ∀ pair, Quiet boxes first last left middle right pair)
    {other : Fin count} (outside : Outside left middle right other) :
    (Before first (boxes other) (boxes left) ∧ Before first (boxes other) (boxes middle) ∧
      Before first (boxes other) (boxes right)) ∨
    (Before first (boxes left) (boxes other) ∧ Before first (boxes middle) (boxes other) ∧
      Before first (boxes right) (boxes other)) := by
  let tied := frame.tie
  have timeInside := tied.leftRight.inversion.crossingParameter_inside
    tied.leftReading.property tied.rightReading.property
  rw [tied.outer_time] at timeInside
  have unit : 0 ≤ tied.time ∧ tied.time ≤ 1 := ⟨timeInside.1.le, timeInside.2.le⟩
  rcases orders.firstOrder other left outside.1 with earlier | later
  · exact Or.inl ⟨earlier, before_trans earlier tied.leftMiddle.inversion.initial,
      before_trans earlier tied.leftRight.inversion.initial⟩
  · have beforeOther : (rotate (interpolate first last tied.time) tied.leftReading.val).re <
        (rotate (interpolate first last tied.time) (boxes other).anchor).re :=
      quiet_order quiet (Or.inr outside) later unit tied.leftReading.property (boxes other).contains_anchor
    refine Or.inr ⟨later, ?_, ?_⟩
    · rcases orders.firstOrder other middle outside.2.1 with between | after
      · have within := quiet_order quiet (Or.inl outside) between unit
          (boxes other).contains_anchor tied.middleReading.property
        exact ((beforeOther.trans within).2 (le_of_eq tied.leftTie.symm)).elim
      · exact after
    · rcases orders.firstOrder other right outside.2.2 with between | after
      · have within := quiet_order quiet (Or.inl outside) between unit
          (boxes other).contains_anchor tied.rightReading.property
        exact ((beforeOther.trans within).2 (le_of_eq (tied.leftTie.trans tied.rightTie).symm)).elim
      · exact after

/-- An isolated triple retains the actual strict chart orders and the finite quiet-pair check. -/
public structure Isolated (_frame : FrameTriple boxes first last events left middle right) : Prop where
  /-- Both strict endpoint orders belong to the very same original chart frame. -/
  orders : Orders boxes first last
  /-- Every pair with an outside index keeps its actual endpoint order. -/
  quiet : ∀ pair, Quiet boxes first last left middle right pair

/-- Outside readings stay on the same side of the whole active block under either perturbation.

The middle reading may vary anywhere in its actual original box. The
other two active readings and all outside readings keep their original
owner boxes. The first-chart side remains fixed at every interpolation
parameter, including either collar's fixed direction.
-/
public theorem Isolated.outside_readings
    {frame : FrameTriple boxes first last events left middle right} (isolated : Isolated frame)
    {other : Fin count} (outside : Outside left middle right other)
    {parameter : Rational} (unit : 0 ≤ parameter ∧ parameter ≤ 1)
    {otherPoint middlePoint : Canonical} (otherInside : (boxes other).Contains otherPoint)
    (middleInside : (boxes middle).Contains middlePoint) :
    let slope := interpolate first last parameter
    let otherRe := (rotate slope otherPoint).re
    let leftRe := (rotate slope frame.tie.leftReading.val).re
    let middleRe := (rotate slope middlePoint).re
    let rightRe := (rotate slope frame.tie.rightReading.val).re
    (Before first (boxes other) (boxes left) ∧ otherRe < leftRe ∧ otherRe < middleRe ∧ otherRe < rightRe) ∨
      (Before first (boxes left) (boxes other) ∧ leftRe < otherRe ∧ middleRe < otherRe ∧ rightRe < otherRe) := by
  rcases frame.outside_side isolated.orders isolated.quiet outside with earlier | later
  · exact Or.inl ⟨earlier.1,
      quiet_order isolated.quiet (Or.inl outside) earlier.1 unit otherInside frame.tie.leftReading.property,
      quiet_order isolated.quiet (Or.inl outside) earlier.2.1 unit otherInside middleInside,
      quiet_order isolated.quiet (Or.inl outside) earlier.2.2 unit otherInside frame.tie.rightReading.property⟩
  · exact Or.inr ⟨later.1,
      quiet_order isolated.quiet (Or.inr outside) later.1 unit frame.tie.leftReading.property otherInside,
      quiet_order isolated.quiet (Or.inr outside) later.2.1 unit middleInside otherInside,
      quiet_order isolated.quiet (Or.inr outside) later.2.2 unit frame.tie.rightReading.property otherInside⟩

/-- List every original owner index to the left of the original triple in the first chart. -/
private def earlierLabels (boxes : Fin count → Box) (first : Rational) (left : Fin count) : List (Fin count) :=
  (List.ofFn fun index : Fin count => index).filter (fun index => decide (Before first (boxes index) (boxes left)))

/-- Membership in the retained earlier list is its exact original projection comparison. -/
private theorem mem_earlierLabels {index : Fin count} :
    index ∈ earlierLabels boxes first left ↔ Before first (boxes index) (boxes left) := by
  unfold earlierLabels
  constructor
  · intro member
    exact of_decide_eq_true (Filter.mem_filter.mp member).2
  · intro before
    exact Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, decide_eq_true before⟩

/-- The original position of the triple block is the exact number of preceding owner labels. -/
public def position (frame : FrameTriple boxes first last events left middle right) : Fin (count - 2) := by
  let tied := frame.tie
  let before := earlierLabels boxes first left
  have lm := before_different tied.leftMiddle.inversion.initial
  have lr := before_different tied.leftRight.inversion.initial
  have mr := before_different tied.middleRight.inversion.initial
  have uniqueTriple : ([left, middle, right] : List (Fin count)).Nodup := by
    apply List.Pairwise.cons
    · intro label member
      rcases Membership.mem_cons.mp member with atMiddle | inRight
      · exact atMiddle ▸ lm
      · exact (Membership.mem_singleton.mp inRight) ▸ lr
    · apply List.Pairwise.cons
      · intro label member
        exact (Membership.mem_singleton.mp member) ▸ mr
      · exact Purelib.Data.List.Pairwise.pairwise_singleton (· ≠ ·) _
  have separated : ∀ a ∈ ([left, middle, right] : List (Fin count)), ∀ b ∈ before, a ≠ b := by
    intro a member b previous same
    cases same
    have earlier := mem_earlierLabels.mp previous
    rcases Membership.mem_cons.mp member with atLeft | remaining
    · cases atLeft
      exact (before_different earlier) rfl
    · rcases Membership.mem_cons.mp remaining with atMiddle | inRight
      · cases atMiddle
        exact tied.leftMiddle.inversion.initial.not_reverse earlier
      · have atRight := Membership.mem_singleton.mp inRight
        cases atRight
        exact tied.leftRight.inversion.initial.not_reverse earlier
  let carrier := List.ofFn fun index : Fin count => index
  have carrierUnique : carrier.Nodup := OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)
  have beforeUnique : before.Nodup := Filter.pairwise_filter _ carrierUnique
  have combination := Nodup.nodup_append uniqueTriple beforeUnique separated
  have bounded := Nodup.nodup_length_le_of_mem combination carrierUnique
    (fun index _ => OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)
  rw [Append.length_append, OfFn.Basic.length_ofFn] at bounded
  have length : 3 + before.length ≤ count := bounded
  exact ⟨before.length, by omega0⟩

/-- Read the original position as the number of preceding owners in the original finite frame. -/
public theorem position_val (frame : FrameTriple boxes first last events left middle right) :
    frame.position.val = ((List.ofFn fun index : Fin count => index).filter
      (fun index => decide (Before first (boxes index) (boxes left)))).length := by
  unfold position earlierLabels
  rfl

/-- Moving through the full left horizontal room gives a strictly negative offset. -/
private theorem leftShift (frame : FrameTriple boxes first last events left middle right) :
    -frame.tie.radius < 0 := by
  have negative := Arithmetic.neg_lt_neg_direct frame.tie.radius_positive
  rw [show -(0 : Rational) = 0 by decide +kernel] at negative
  exact negative

/-- The computed left resolution uses the original triple block position and its same three pair occurrences. -/
public def leftWord (frame : FrameTriple boxes first last events left middle right)
    (_isolated : Isolated frame) : Word count :=
  frame.tie.resolveLeft.negativeWord frame.position frame.leftShift

/-- The computed right resolution uses the same original indices and signed occurrences. -/
public def rightWord (frame : FrameTriple boxes first last events left middle right)
    (_isolated : Isolated frame) : Word count :=
  frame.tie.resolveRight.positiveWord frame.position frame.tie.radius_positive

/-- The two readback words are an Artin pair at the exact original frame position. -/
public theorem words_artin (frame : FrameTriple boxes first last events left middle right)
    (isolated : Isolated frame) : Artin.Equivalent (frame.leftWord isolated) (frame.rightWord isolated) := by
  unfold leftWord rightWord
  exact frame.tie.resolutions_artin frame.position _ _ _ _

/-- Both words exchange the original outer block positions and preserve every outside position. -/
public theorem words_transport (frame : FrameTriple boxes first last events left middle right)
    (isolated : Isolated frame) (position : Fin count) :
    let exchanged := Transposition.swapIndices (AdjacentTriple.tripleLeft frame.position)
      (AdjacentTriple.tripleRight frame.position) position
    (frame.leftWord isolated).permutation.forward position = exchanged ∧
      (frame.rightWord isolated).permutation.forward position = exchanged :=
  frame.tie.resolutions_transport frame.position frame.tie.resolveLeft frame.tie.resolveRight frame.leftShift
    frame.tie.radius_positive position

end FrameTriple

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
