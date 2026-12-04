module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip
public import Purelib.Data.Rat.Interval.Bisection.Bracket
public import Purelib.Geometry.Rational.Box.Content
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # An isolated switch between two original upper boundary graphs -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket midpoint)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Read a rational graph at its original horizontal coordinate. -/
@[expose] public def ordinate (graph : RationalFunction 2) (x : Rational) : Rational :=
  graph.eval (environment ⟨x, 0⟩)

/-- The second boundary graph's height minus the first boundary graph's height. -/
@[expose] public def heightDifference (first second : RationalFunction 2) (x : Rational) : Rational :=
  ordinate second x - ordinate first x

set_option genInjectivity false in
/-- One isolated upper-envelope switch of two defined graphs over the original horizontal extent.

The original graphs and interval remain indices. The strictly increasing
difference certifies the branch order. The retained inverse bracket stores
the actual endpoint observations of that same difference.
-/
public structure UpperCrossing (extent : Bounds) (first second : RationalFunction 2) where
  /-- The original initial sign bracket of the two heights. -/
  initial : Bracket (heightDifference first second) 0
  /-- The isolated switch is bracketed inside the original common horizontal extent. -/
  inside : initial.interval.Refines extent
  /-- The two exact graph quotients are defined throughout the original extent. -/
  defined : ∀ x, extent.Contains x → first.Defined (environment ⟨x, 0⟩) ∧
    second.Defined (environment ⟨x, 0⟩)
  /-- Strict increase excludes a second switch and fixes the active branches on either side. -/
  increasing : ∀ firstX lastX, extent.Contains firstX → extent.Contains lastX → firstX < lastX →
    heightDifference first second firstX < heightDifference first second lastX

namespace UpperCrossing

variable {extent : Bounds} {first second : RationalFunction 2}

/-- Read the newest state of the existing retained endpoint refinement. -/
public def bracket (crossing : UpperCrossing extent first second) (depth : Nat) :
    Bracket (heightDifference first second) 0 :=
  Bracket.latest (crossing.initial.refine depth)

/-- The initial stage retains the original supplied sign bracket. -/
public theorem bracket_zero (crossing : UpperCrossing extent first second) :
    crossing.bracket 0 = crossing.initial :=
  crossing.initial.refine_latest_zero

/-- A successor stage is the same finite bisection of its preceding retained bracket. -/
public theorem bracket_succ (crossing : UpperCrossing extent first second) (depth : Nat) :
    crossing.bracket (depth + 1) = (crossing.bracket depth).bisect :=
  crossing.initial.refine_latest_succ depth

/-- A retained bracket refines the same original sign bracket. -/
public theorem bracket_from_initial (crossing : UpperCrossing extent first second) (depth : Nat) :
    (crossing.bracket depth).interval.Refines crossing.initial.interval :=
  crossing.initial.refine_latest_refines depth

/-- Every retained bracket stays in the same original graph extent. -/
public theorem bracket_inside (crossing : UpperCrossing extent first second) (depth : Nat) :
    (crossing.bracket depth).interval.Refines extent :=
  let child := crossing.initial.refine_latest_refines depth
  ⟨crossing.inside.1.trans child.1, child.2.trans crossing.inside.2⟩

/-- A later retained bracket refines the same earlier bracket, preserving the branch order. -/
public theorem bracket_refines (crossing : UpperCrossing extent first second) {earlier later : Nat}
    (ordered : earlier ≤ later) :
    (crossing.bracket later).interval.Refines (crossing.bracket earlier).interval := by
  induction ordered with
  | refl => exact ⟨Basic.le_refl _, Basic.le_refl _⟩
  | @step depth _ previous =>
      have after : (crossing.bracket (depth + 1)).interval.Refines (crossing.bracket depth).interval := by
        change (Bracket.latest (crossing.initial.refine (depth + 1))).interval.Refines _
        rw [crossing.initial.refine_latest_succ]
        exact (crossing.bracket depth).bisect_refines
      exact ⟨previous.1.trans after.1, after.2.trans previous.2⟩

/-- Every retained bisection halves the original horizontal uncertainty. -/
public theorem bracket_width (crossing : UpperCrossing extent first second) (depth : Nat) :
    (crossing.bracket depth).interval.width = (1 / 2 : Rational) ^ depth * crossing.initial.interval.width := by
  induction depth with
  | zero => rw [bracket, Bracket.refine_latest_zero, pow_zero, Fraction.Field.one_mul]
  | succ depth retained =>
    have step : (crossing.bracket (depth + 1)).interval.width =
        (1 / 2 : Rational) * (crossing.bracket depth).interval.width :=
      (congrArg (fun b : Bracket (heightDifference first second) 0 => b.interval.width)
        (crossing.initial.refine_latest_succ depth)).trans ((crossing.bracket depth).bisect_width)
    rw [step, retained, pow_succ]
    ring1

/-- Two rational equal-height points in the original extent must be the same parameter. -/
public theorem join_unique (crossing : UpperCrossing extent first second) {x y : Rational}
    (xInside : extent.Contains x) (yInside : extent.Contains y)
    (xZero : heightDifference first second x = 0) (yZero : heightDifference first second y = 0) : x = y := by
  rcases lt_trichotomy x y with before | equal | after
  · have strict := crossing.increasing x y xInside yInside before
    rw [xZero, yZero] at strict
    exact False.elim (strict.2 (Basic.le_refl _))
  · exact equal
  · have strict := crossing.increasing y x yInside xInside after
    rw [xZero, yZero] at strict
    exact False.elim (strict.2 (Basic.le_refl _))

/-- The first graph is on top strictly to the left of the enclosure. -/
public theorem first_above (crossing : UpperCrossing extent first second) (depth : Nat) {x : Rational}
    (inside : extent.Contains x) (before : x < (crossing.bracket depth).interval.lower) :
    ordinate second x < ordinate first x := by
  let saved := crossing.bracket depth
  have atLower := crossing.bracket_inside depth
  have order := crossing.increasing x saved.interval.lower inside
    ⟨atLower.1, saved.interval.valid.trans atLower.2⟩ before
  have lowerRead := saved.below
  rw [saved.lower_eq] at lowerRead
  exact Arithmetic.lt_of_sub_neg_direct (order.trans_le lowerRead)

/-- The second graph is on top strictly to the right of the enclosure. -/
public theorem second_above (crossing : UpperCrossing extent first second) (depth : Nat) {x : Rational}
    (inside : extent.Contains x) (after : (crossing.bracket depth).interval.upper < x) :
    ordinate first x < ordinate second x := by
  let saved := crossing.bracket depth
  have atUpper := crossing.bracket_inside depth
  have order := crossing.increasing saved.interval.upper x
    ⟨atUpper.1.trans saved.interval.valid, atUpper.2⟩ inside after
  have upperRead := saved.above
  rw [saved.upper_eq] at upperRead
  exact Arithmetic.lt_of_sub_pos_direct (upperRead.trans_lt order)

/-- The actual upper envelope independently reads the larger of its two original ordinates. -/
@[expose] public def upper (first second : RationalFunction 2) (x : Rational) : Rational :=
  max (ordinate first x) (ordinate second x)

/-- A rational switch in the retained bracket reads each original upper graph on its assigned side. -/
@[expose] public def switched (first second : RationalFunction 2) (cut x : Rational) : Rational :=
  if x ≤ cut then ordinate first x else ordinate second x

/-- On either side of the retained uncertainty the rational switch reads the exact upper boundary. -/
public theorem upper_eq_switched (crossing : UpperCrossing extent first second) (depth : Nat)
    {cut x : Rational} (cutInside : (crossing.bracket depth).interval.Contains cut)
    (inside : extent.Contains x)
    (outside : x < (crossing.bracket depth).interval.lower ∨ (crossing.bracket depth).interval.upper < x) :
    upper first second x = switched first second cut x := by
  rcases outside with before | after
  · rw [upper, Basic.max_eq_left (crossing.first_above depth inside before).le,
      switched, ite_eq_left (before.le.trans cutInside.1)]
  · rw [upper, Basic.max_eq_right (crossing.second_above depth inside after).le,
      switched, ite_eq_right ((cutInside.2.trans_lt after).2)]

/-- The two original arc heights on the bracket lie between the second graph's endpoint values.

For nondecreasing graphs, the endpoint signs put both arcs between the
second graph's left and right heights. This uses the actual bracket,
including any rational ties at its ends.
-/
public theorem ordinate_bounds (crossing : UpperCrossing extent first second) (depth : Nat)
    (firstMono : ∀ x y, extent.Contains x → extent.Contains y → x ≤ y → ordinate first x ≤ ordinate first y)
    (secondMono : ∀ x y, extent.Contains x → extent.Contains y → x ≤ y → ordinate second x ≤ ordinate second y)
    {x : Rational} (atJoin : (crossing.bracket depth).interval.Contains x) :
    let b := (crossing.bracket depth).interval
    let low := ordinate second b.lower
    let high := ordinate second b.upper
    (low ≤ ordinate first x ∧ ordinate first x ≤ high) ∧
      low ≤ ordinate second x ∧ ordinate second x ≤ high := by
  let saved := crossing.bracket depth
  let b := saved.interval
  have extentRead := crossing.bracket_inside depth
  have lowerInside : extent.Contains b.lower := ⟨extentRead.1, b.valid.trans extentRead.2⟩
  have upperInside : extent.Contains b.upper := ⟨extentRead.1.trans b.valid, extentRead.2⟩
  have xInside : extent.Contains x := ⟨extentRead.1.trans atJoin.1, atJoin.2.trans extentRead.2⟩
  have left := saved.below
  have right := saved.above
  rw [saved.lower_eq, heightDifference] at left
  rw [saved.upper_eq, heightDifference] at right
  exact ⟨⟨(Fraction.Order.Boundary.sub_nonpositive_iff.mp left).trans (firstMono _ _ lowerInside xInside atJoin.1),
    (firstMono _ _ xInside upperInside atJoin.2).trans (Arithmetic.le_of_sub_nonneg_direct right)⟩,
    secondMono _ _ lowerInside xInside atJoin.1, secondMono _ _ xInside upperInside atJoin.2⟩

/-- Form the actual physical uncertainty box from the retained horizontal bracket and second arc heights. -/
public def box (crossing : UpperCrossing extent first second) (depth : Nat)
    (secondMono : ∀ x y, extent.Contains x → extent.Contains y → x ≤ y → ordinate second x ≤ ordinate second y) :
    Box :=
  let b := (crossing.bracket depth).interval
  let contained := crossing.bracket_inside depth
  ⟨b.lower, b.upper, ordinate second b.lower, ordinate second b.upper, b.valid,
    secondMono _ _ ⟨contained.1, b.valid.trans contained.2⟩ ⟨contained.1.trans b.valid, contained.2⟩ b.valid⟩

/-- Both original graph arcs at a bracketed parameter lie in the same retained physical box. -/
public theorem arcs_enclosed (crossing : UpperCrossing extent first second) (depth : Nat)
    (firstMono : ∀ x y, extent.Contains x → extent.Contains y → x ≤ y → ordinate first x ≤ ordinate first y)
    (secondMono : ∀ x y, extent.Contains x → extent.Contains y → x ≤ y → ordinate second x ≤ ordinate second y)
    {x : Rational} (inside : (crossing.bracket depth).interval.Contains x) :
    (crossing.box depth secondMono).Contains ⟨x, ordinate first x⟩ ∧
      (crossing.box depth secondMono).Contains ⟨x, ordinate second x⟩ := by
  have bounds := crossing.ordinate_bounds depth firstMono secondMono inside
  exact ⟨⟨inside.1, inside.2, bounds.1.1, bounds.1.2⟩, ⟨inside.1, inside.2, bounds.2.1, bounds.2.2⟩⟩

/-- A common vertical modulus turns the shrinking horizontal bracket into a squared area bound. -/
public theorem box_content_le (crossing : UpperCrossing extent first second) (depth : Nat)
    (secondMono : ∀ x y, extent.Contains x → extent.Contains y → x ≤ y → ordinate second x ≤ ordinate second y)
    (slope : Rational)
    (variation : ∀ x y, extent.Contains x → extent.Contains y → x ≤ y →
      ordinate second y - ordinate second x ≤ slope * (y - x)) :
    Box.Content.boxContent (crossing.box depth secondMono) ≤ slope * (crossing.bracket depth).interval.width ^ 2 := by
  let b := (crossing.bracket depth).interval
  have inside := crossing.bracket_inside depth
  have vertical := variation b.lower b.upper ⟨inside.1, b.valid.trans inside.2⟩
    ⟨inside.1.trans b.valid, inside.2⟩ b.valid
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct vertical (Arithmetic.sub_nonneg_direct b.valid)).trans_eq
    (by dsimp only [Bounds.width]; ring1)

/-- Membership disagreement lies in any box containing the two original arc fragments in the bracket. -/
public theorem mem_box_of_arc_ranges (crossing : UpperCrossing extent first second) (depth : Nat)
    (box : Box) (enclosed : ∀ {x : Rational}, (crossing.bracket depth).interval.Contains x →
      box.Contains ⟨x, ordinate first x⟩ ∧ box.Contains ⟨x, ordinate second x⟩)
    {cut : Rational} (cutInside : (crossing.bracket depth).interval.Contains cut)
    (point : Canonical) (within : extent.Contains point.re)
    (different : ¬ (point.im ≤ upper first second point.re ↔ point.im ≤ switched first second cut point.re)) :
    box.Contains point := by
  let b := (crossing.bracket depth).interval
  have xInside : b.Contains point.re := by
    constructor
    · apply Arithmetic.le_of_not_gt_direct
      intro before
      exact different (by rw [crossing.upper_eq_switched depth cutInside within (Or.inl before)])
    · apply Arithmetic.le_of_not_gt_direct
      intro after
      exact different (by rw [crossing.upper_eq_switched depth cutInside within (Or.inr after)])
  obtain ⟨firstInside, secondInside⟩ := enclosed xInside
  have envelope : box.yLower ≤ upper first second point.re ∧ upper first second point.re ≤ box.yUpper :=
    ⟨firstInside.2.2.1.trans (Basic.le_max_left _ _), Basic.max_le firstInside.2.2.2 secondInside.2.2.2⟩
  have approximate : box.yLower ≤ switched first second cut point.re ∧
      switched first second cut point.re ≤ box.yUpper := by
    unfold switched
    split
    · exact firstInside.2.2
    · exact secondInside.2.2
  refine ⟨firstInside.1, firstInside.2.1, ?_, ?_⟩
  · apply Arithmetic.le_of_not_gt_direct
    intro below
    exact different ⟨fun _ => below.le.trans approximate.1, fun _ => below.le.trans envelope.1⟩
  · apply Arithmetic.le_of_not_gt_direct
    intro above
    exact different ⟨fun member => False.elim (above.2 (member.trans envelope.2)),
      fun member => False.elim (above.2 (member.trans approximate.2))⟩

/-- Any disagreement in vertical membership on the same horizontal extent lies in the retained box. -/
public theorem mem_box_of_different (crossing : UpperCrossing extent first second) (depth : Nat)
    (firstMono : ∀ x y, extent.Contains x → extent.Contains y → x ≤ y → ordinate first x ≤ ordinate first y)
    (secondMono : ∀ x y, extent.Contains x → extent.Contains y → x ≤ y → ordinate second x ≤ ordinate second y)
    {cut : Rational} (cutInside : (crossing.bracket depth).interval.Contains cut)
    (point : Canonical) (within : extent.Contains point.re)
    (different : ¬ (point.im ≤ upper first second point.re ↔ point.im ≤ switched first second cut point.re)) :
    (crossing.box depth secondMono).Contains point :=
  crossing.mem_box_of_arc_ranges depth (crossing.box depth secondMono)
    (crossing.arcs_enclosed depth firstMono secondMono) cutInside point within different

set_option genInjectivity false in
/-- A bounded inspection of the same original crossing records its paid width or remaining uncertainty.

A stop retains the actual bracket, the original arc expressions and their
observed endpoint signs. Its strict width discrepancy concerns exactly
the supplied finite depth and the remaining refinement obligation.
-/
public inductive Inspection (crossing : UpperCrossing extent first second) (depth : Nat) (targetSq : Rational)
  | paid (saved : Bracket (heightDifference first second) 0)
      (original : saved = crossing.bracket depth) (payment : saved.interval.width ^ 2 ≤ targetSq)
  | inconclusive (saved : Bracket (heightDifference first second) 0)
      (original : saved = crossing.bracket depth) (remaining : targetSq < saved.interval.width ^ 2)

constructive_injectivity Inspection

/-- Decide whether the actual retained bracket pays the supplied width at exactly the proposed depth. -/
public def inspect (crossing : UpperCrossing extent first second) (depth : Nat) (targetSq : Rational) :
    Inspection crossing depth targetSq :=
  let saved := crossing.bracket depth
  if paid : saved.interval.width ^ 2 ≤ targetSq then .paid saved rfl paid
  else .inconclusive saved rfl (Arithmetic.lt_of_not_ge_direct paid)

namespace Inspection

variable {crossing : UpperCrossing extent first second} {depth : Nat} {targetSq : Rational}

/-- Both finite outcomes retain identical original width observations at the selected depth. -/
public def bracket : Inspection crossing depth targetSq → Bracket (heightDifference first second) 0
  | .paid saved .. | .inconclusive saved .. => saved

/-- The reader adopts exactly the bracket selected at the original proposed depth. -/
public theorem bracket_eq (checked : Inspection crossing depth targetSq) :
    checked.bracket = crossing.bracket depth := by
  cases checked with
  | paid _ actual _ => exact actual
  | inconclusive _ actual _ => exact actual

/-- The finite inspection leaves an explicit width obligation exactly in its inconclusive case. -/
public def Unresolved : Inspection crossing depth targetSq → Prop
  | .paid .. => False
  | .inconclusive .. => True

/-- An insufficient proposed width proof is retained as an inconclusive inspection. -/
public theorem unresolved_of_width (short : targetSq < (crossing.bracket depth).interval.width ^ 2) :
    (crossing.inspect depth targetSq).Unresolved := by
  unfold inspect
  rw [dite_eq_right short.2]
  exact True.intro

end Inspection

/-- An arbitrary positive squared width request chooses a sufficient finite original bisection depth. -/
public def sufficientDepth (crossing : UpperCrossing extent first second) (targetSq : Rational) : Nat :=
  crossing.initial.sufficientDepth 1 targetSq

/-- The same retained branch bracket at that selected depth pays the original squared width request. -/
public theorem sufficientDepth_paid (crossing : UpperCrossing extent first second) {targetSq : Rational}
    (positive : 0 < targetSq) :
    (crossing.bracket (crossing.sufficientDepth targetSq)).interval.width ^ 2 ≤ targetSq := by
  have selected := crossing.initial.sufficientDepth_small 1 targetSq (by decide +kernel) positive
  rwa [Fraction.Field.one_mul] at selected

end UpperCrossing

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
