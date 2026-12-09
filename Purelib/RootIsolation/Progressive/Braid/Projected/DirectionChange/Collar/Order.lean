module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Collar
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Fin.Product.Code
import Purelib.Tactic.Ring

/-! # Actual original box orders at quiet interpolation cuts

The rotated real bounds are attained by original box corners. Thus the
pointwise affine order away from every reported crossing gives a strict
box order among the original owners at the exact cut direction.
-/

namespace Purelib.Geometry.Rational.Box.Rotation

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Coordinates.Rotation (rotate rotate_real)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

/-- Both enclosing projected real endpoints are attained by original rational corners. -/
private theorem realBounds_attained (slope : Rational) (box : Box) :
    ∃ lower upper : Canonical, box.Contains lower ∧ box.Contains upper ∧
      (rotate slope lower).re = (realBounds slope box).lower ∧
      (rotate slope upper).re = (realBounds slope box).upper := by
  by_cases nonnegative : 0 ≤ slope
  · have ordered := Arithmetic.mul_le_mul_of_nonneg_left_direct box.y_valid nonnegative
    refine ⟨⟨box.xLower, box.yLower⟩, ⟨box.xUpper, box.yUpper⟩,
      ⟨le_rfl, box.x_valid, le_rfl, box.y_valid⟩, ⟨box.x_valid, le_rfl, box.y_valid, le_rfl⟩, ?_, ?_⟩
    · rw [rotate_real]
      change box.xLower + slope * box.yLower = box.xLower + min (slope * box.yLower) (slope * box.yUpper)
      rw [Basic.min_eq_left ordered]
    · rw [rotate_real]
      change box.xUpper + slope * box.yUpper = box.xUpper + max (slope * box.yLower) (slope * box.yUpper)
      rw [Basic.max_eq_right ordered]
  · have ordered := Arithmetic.mul_le_mul_of_nonpositive_left box.y_valid
      (Arithmetic.lt_of_not_ge_direct nonnegative).le
    refine ⟨⟨box.xLower, box.yUpper⟩, ⟨box.xUpper, box.yLower⟩,
      ⟨le_rfl, box.x_valid, box.y_valid, le_rfl⟩, ⟨box.x_valid, le_rfl, le_rfl, box.y_valid⟩, ?_, ?_⟩
    · rw [rotate_real]
      change box.xLower + slope * box.yUpper = box.xLower + min (slope * box.yLower) (slope * box.yUpper)
      rw [Basic.min_eq_right ordered]
    · rw [rotate_real]
      change box.xUpper + slope * box.yLower = box.xUpper + max (slope * box.yLower) (slope * box.yUpper)
      rw [Basic.max_eq_left ordered]

/-- Strict projection order of all contained points separates the original projected boxes. -/
public theorem before_of_readings {slope : Rational} {left right : Box}
    (ordered : ∀ {a b : Canonical}, left.Contains a → right.Contains b → (rotate slope a).re < (rotate slope b).re) :
    Before slope left right := by
  obtain ⟨_, a, _, inA, _, atA⟩ := realBounds_attained slope left
  obtain ⟨b, _, inB, _, atB, _⟩ := realBounds_attained slope right
  unfold Before
  rw [show (realBounds slope left).upper = (rotate slope a).re from atA.symm, ← atB]
  exact ordered inA inB

/-- Reparameterization between two exact cut directions reads the same original affine slope. -/
public theorem interpolate_between (first last lower upper parameter : Rational) :
    interpolate (interpolate first last lower) (interpolate first last upper) parameter =
      interpolate first last (interpolate lower upper parameter) := by
  unfold interpolate
  ring1

end Purelib.Geometry.Rational.Box.Rotation

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange

open Purelib.Data.Fin.Product
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Rotation (Before before_interpolate before_of_readings interpolate)

variable {count : Nat} {boxes : Fin count → Box} {first last : Rational}

/-- Every earlier or later window gives a strict order of the original boxes on the whole block. -/
public theorem Block.outside_before {events : Events boxes first last} (block : Block events)
    {pair : Fin (count * count)}
    {crossing : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair))}
    (found : events.get pair = .crossing crossing) (outside : pair ∉ block.indices) :
    (∀ {cut}, block.interval.Contains cut →
      Before (interpolate first last cut) (boxes (Code.right pair)) (boxes (Code.left pair))) ∨
    (∀ {cut}, block.interval.Contains cut →
      Before (interpolate first last cut) (boxes (Code.left pair)) (boxes (Code.right pair))) := by
  rcases block.outside_order found outside with reversed | forward
  · exact Or.inl (fun {_} contained => before_of_readings (fun inB inA => reversed contained inA inB))
  · exact Or.inr (fun {_} contained => before_of_readings (forward contained))

/-- Any pair, read in its original first-chart orientation, has strict order at a paid cut. -/
private theorem Event.forwardAt {pair : Fin (count * count)} (event : Event boxes first last pair)
    (initial : Before first (boxes (Code.left pair)) (boxes (Code.right pair))) {cut : Rational}
    (unit : 0 ≤ cut ∧ cut ≤ 1) (quiet : event.AwayAt cut) :
    Before (interpolate first last cut) (boxes (Code.left pair)) (boxes (Code.right pair)) ∨
      Before (interpolate first last cut) (boxes (Code.right pair)) (boxes (Code.left pair)) := by
  cases event with
  | diagonal same =>
      have impossible : Before first (boxes (Code.left pair)) (boxes (Code.left pair)) :=
        Eq.mpr (congrArg (Before first (boxes (Code.left pair))) (congrArg boxes same)) initial
      exact (impossible.2 (Box.Rotation.realBounds first (boxes (Code.left pair))).valid).elim
  | reverse backward => exact (initial.not_reverse backward).elim
  | ordered start finish => exact Or.inl (before_of_readings (before_interpolate start finish unit))
  | crossing crossing =>
      rcases quiet with earlier | later
      · exact Or.inr (before_of_readings (fun inB inA => crossing.readings_afterWindow earlier inA inB))
      · exact Or.inl (before_of_readings (crossing.readings_beforeWindow later))

/-- The original event classification gives strict order of the actual original boxes at any computed quiet cut. -/
public theorem Events.orderAt (events : Events boxes first last) (orders : Orders boxes first last)
    {cut : Rational} (quiet : cut ∈ events.quietCuts) (left right : Fin count) (different : left ≠ right) :
    Before (interpolate first last cut) (boxes left) (boxes right) ∨
      Before (interpolate first last cut) (boxes right) (boxes left) := by
  have checked := events.quietCut_spec quiet
  have atPair {a b : Fin count} (before : Before first (boxes a) (boxes b)) :
      Before (interpolate first last cut) (boxes a) (boxes b) ∨
        Before (interpolate first last cut) (boxes b) (boxes a) := by
    let pair := Code.encodePair (a, b)
    have forward : Before first (boxes (Code.left pair)) (boxes (Code.right pair)) := by
      unfold pair
      rewrite [Code.left_encode, Code.right_encode]
      exact before
    have result := (events.get pair).forwardAt forward checked.1 (checked.2 pair)
    unfold pair at result
    rw [Code.left_encode, Code.right_encode] at result
    exact result
  rcases orders.firstOrder left right different with forward | reverse
  · exact atPair forward
  · exact (atPair reverse).elim Or.inr Or.inl

/-- Both endpoints of a paid block carry strict orders of the original, unchanged owner frame. -/
public theorem Block.orders {events : Events boxes first last} (block : Block events)
    (original : Orders boxes first last) :
    Orders boxes (interpolate first last block.interval.lower) (interpolate first last block.interval.upper) :=
  ⟨events.orderAt original block.cuts.1, events.orderAt original block.cuts.2⟩

/-- An indexed crossing belonging to a block has its literal forward and reverse box orders at the two cuts. -/
public theorem Block.crossing_endpoints {events : Events boxes first last} (block : Block events)
    {pair : Fin (count * count)}
    {crossing : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair))}
    (found : events.get pair = .crossing crossing) (active : pair ∈ block.indices) :
    Before (interpolate first last block.interval.lower) (boxes (Code.left pair)) (boxes (Code.right pair)) ∧
      Before (interpolate first last block.interval.upper) (boxes (Code.right pair)) (boxes (Code.left pair)) :=
  let interior := (block.mem_indices found).mp active
  ⟨before_of_readings (crossing.readings_beforeWindow interior.1),
    before_of_readings (fun inB inA => crossing.readings_afterWindow interior.2 inA inB)⟩

/-- A forward original pair outside the block keeps one strict projection order throughout it. -/
private theorem Block.original_order {events : Events boxes first last} (block : Block events)
    {pair : Fin (count * count)}
    (initial : Before first (boxes (Code.left pair)) (boxes (Code.right pair))) (outside : pair ∉ block.indices) :
    (∀ {cut}, block.interval.Contains cut →
      Before (interpolate first last cut) (boxes (Code.left pair)) (boxes (Code.right pair))) ∨
    (∀ {cut}, block.interval.Contains cut →
      Before (interpolate first last cut) (boxes (Code.right pair)) (boxes (Code.left pair))) := by
  cases found : events.get pair with
  | diagonal same =>
      have impossible : Before first (boxes (Code.left pair)) (boxes (Code.left pair)) :=
        Eq.mpr (congrArg (Before first (boxes (Code.left pair))) (congrArg boxes same)) initial
      exact (impossible.2 (Box.Rotation.realBounds first (boxes (Code.left pair))).valid).elim
  | reverse backward => exact (initial.not_reverse backward).elim
  | ordered start finish =>
      exact Or.inl (fun {_} inBlock => before_of_readings (before_interpolate start finish (block.unit inBlock)))
  | crossing certificate =>
      exact (block.outside_before found outside).elim Or.inr Or.inl

/-- Either orientation outside the block stays strict in one order at all its parameters. -/
public theorem Block.quiet_order {events : Events boxes first last} (block : Block events)
    (orders : Orders boxes first last) {left right : Fin count} (different : left ≠ right)
    (outside : Code.encodePair (left, right) ∉ block.indices)
    (reverseOutside : Code.encodePair (right, left) ∉ block.indices) :
    (∀ {cut}, block.interval.Contains cut → Before (interpolate first last cut) (boxes left) (boxes right)) ∨
    (∀ {cut}, block.interval.Contains cut → Before (interpolate first last cut) (boxes right) (boxes left)) := by
  have fromOriginal {a b : Fin count} (forward : Before first (boxes a) (boxes b))
      (excluded : Code.encodePair (a, b) ∉ block.indices) :
      (∀ {cut}, block.interval.Contains cut → Before (interpolate first last cut) (boxes a) (boxes b)) ∨
      (∀ {cut}, block.interval.Contains cut → Before (interpolate first last cut) (boxes b) (boxes a)) := by
    have initial : Before first (boxes (Code.left (Code.encodePair (a, b))))
        (boxes (Code.right (Code.encodePair (a, b)))) :=
      Eq.mpr (congrArg₂ (Before first) (congrArg boxes (Code.left_encode (a, b)))
        (congrArg boxes (Code.right_encode (a, b)))) forward
    have result := block.original_order initial excluded
    rw [Code.left_encode, Code.right_encode] at result
    exact result
  rcases orders.firstOrder left right different with forward | reverse
  · exact fromOriginal forward outside
  · exact (fromOriginal reverse reverseOutside).elim Or.inr Or.inl

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
