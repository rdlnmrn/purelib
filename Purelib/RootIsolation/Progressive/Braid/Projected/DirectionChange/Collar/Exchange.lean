module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Collar.Order
public import Purelib.Data.Fin.Bijection.Transposition
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.Membership

/-! # The adjacent exchange at a single-crossing collar

The same actual owner boxes are compared at both paid cuts. All outside
comparisons remain strict, so the single signed crossing exchanges
adjacent original labels and induces the literal endpoint order change.
-/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Block

open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Product
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Rotation (Before interpolate realBounds)

variable {count : Nat} {boxes : Fin count → Box} {first last : Rational} {events : Events boxes first last}
  {pair : Fin (count * count)}

set_option genInjectivity false in
/-- An original singleton collar retains the signed event and the exact endpoint order of its label exchange. -/
public structure SingletonExchange (block : Block events) (pair : Fin (count * count)) where
  /-- The literal crossing reported at the original pair index. -/
  crossing : {value : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair)) //
    events.get pair = .crossing value}
  /-- This event is the only original occurrence in the collar. -/
  only : block.indices = [pair]
  /-- No original owner lies strictly between the exchanged pair in the lower chart. -/
  adjacent : ∀ other, ¬ (Before (interpolate first last block.interval.lower) (boxes (Code.left pair)) (boxes other) ∧
    Before (interpolate first last block.interval.lower) (boxes other) (boxes (Code.right pair)))
  /-- The same transposition sends the entire lower lexical order to the upper lexical order. -/
  order : ∀ a b,
    Before (interpolate first last block.interval.lower) (boxes a) (boxes b) ↔
      Before (interpolate first last block.interval.upper)
        (boxes (Transposition.swapIndices (Code.left pair) (Code.right pair) a))
        (boxes (Transposition.swapIndices (Code.left pair) (Code.right pair) b))

/-- Two strict projected comparisons compose through their same intervening box. -/
private theorem before_trans {slope : Rational} {a b c : Box}
    (first : Before slope a b) (second : Before slope b c) : Before slope a c :=
  first.trans ((realBounds slope b).valid.trans_lt second)

/-- A strict projected comparison entails distinct original labels. -/
private theorem different_of_before {slope : Rational} {a b : Fin count}
    (before : Before slope (boxes a) (boxes b)) : a ≠ b :=
  fun same => (same ▸ before).not_reverse (same ▸ before)

/-- A pair involving an outside owner cannot be the original singleton crossing. -/
private theorem outside_code {a b : Fin count}
    (outside : (a ≠ Code.left pair ∧ a ≠ Code.right pair) ∨ (b ≠ Code.left pair ∧ b ≠ Code.right pair)) :
    Code.encodePair (a, b) ≠ pair := by
  intro same
  cases outside with
  | inl outside => exact outside.1 ((Code.left_encode (a, b)).symm.trans (congrArg Code.left same))
  | inr outside => exact outside.2 ((Code.right_encode (a, b)).symm.trans (congrArg Code.right same))

/-- The order of any pair involving an outsider is strict and unchanged at both cuts. -/
private theorem singleton_quiet (block : Block events) (orders : Orders boxes first last)
    (only : block.indices = [pair]) {a b : Fin count}
    (different : a ≠ b)
    (outside : (a ≠ Code.left pair ∧ a ≠ Code.right pair) ∨ (b ≠ Code.left pair ∧ b ≠ Code.right pair)) :
    Before (interpolate first last block.interval.lower) (boxes a) (boxes b) ↔
      Before (interpolate first last block.interval.upper) (boxes a) (boxes b) := by
  have forward : Code.encodePair (a, b) ∉ block.indices := by
    rw [only]
    exact fun member => outside_code outside (Purelib.Data.List.Membership.mem_singleton.mp member)
  have reverse : Code.encodePair (b, a) ∉ block.indices := by
    rw [only]
    exact fun member => outside_code (outside.elim Or.inr Or.inl)
      (Purelib.Data.List.Membership.mem_singleton.mp member)
  rcases block.quiet_order orders different forward reverse with same | opposite
  · exact ⟨fun _ => same ⟨block.interval.valid, le_rfl⟩, fun _ => same ⟨le_rfl, block.interval.valid⟩⟩
  · exact ⟨fun start => (start.not_reverse (opposite ⟨le_rfl, block.interval.valid⟩)).elim,
      fun finish => (finish.not_reverse (opposite ⟨block.interval.valid, le_rfl⟩)).elim⟩

/-- Construct the adjacent signed exchange for an actual one-occurrence collar. -/
public def singletonExchange (block : Block events) (orders : Orders boxes first last)
    (crossing : {value : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair)) //
      events.get pair = .crossing value}) (only : block.indices = [pair]) : block.SingletonExchange pair := by
  let a := Code.left pair
  let b := Code.right pair
  let lower := interpolate first last block.interval.lower
  let upper := interpolate first last block.interval.upper
  let swap := Transposition.swapIndices a b
  have active : pair ∈ block.indices := only ▸ List.Mem.head []
  have endpoint := block.crossing_endpoints crossing.property active
  have beforeOrder := (block.orders orders).firstOrder
  have quiet {left right : Fin count} (different : left ≠ right)
      (outside : (left ≠ a ∧ left ≠ b) ∨ (right ≠ a ∧ right ≠ b)) :
      Before lower (boxes left) (boxes right) ↔ Before upper (boxes left) (boxes right) :=
    singleton_quiet block orders only different outside
  have adjacent (other : Fin count) :
      ¬ (Before lower (boxes a) (boxes other) ∧ Before lower (boxes other) (boxes b)) := by
    intro ⟨left, right⟩
    have ua := different_of_before left
    have ub := different_of_before right
    have lastLeft := (quiet ua (Or.inr ⟨Ne.symm ua, ub⟩)).mp left
    have lastRight := (quiet ub (Or.inl ⟨Ne.symm ua, ub⟩)).mp right
    exact endpoint.2.not_reverse (before_trans lastLeft lastRight)
  have outsideSide {other : Fin count} (outside : other ≠ a ∧ other ≠ b) :
      (Before lower (boxes other) (boxes a) ∧ Before lower (boxes other) (boxes b)) ∨
      (Before lower (boxes a) (boxes other) ∧ Before lower (boxes b) (boxes other)) := by
    rcases beforeOrder other a outside.1 with earlier | later
    · exact Or.inl ⟨earlier, before_trans earlier endpoint.1⟩
    · rcases beforeOrder other b outside.2 with between | after
      · exact (adjacent other ⟨later, between⟩).elim
      · exact Or.inr ⟨later, after⟩
  have swapA : swap a = b := Transposition.swapIndices_left a b
  have swapB : swap b = a := Transposition.swapIndices_right a b
  have swapOther {other : Fin count} (outside : other ≠ a ∧ other ≠ b) : swap other = other :=
    Transposition.swapIndices_of_ne outside.1 outside.2
  have forward {left right : Fin count} (before : Before lower (boxes left) (boxes right)) :
      Before upper (boxes (swap left)) (boxes (swap right)) := by
    have different := different_of_before before
    by_cases atA : left = a
    · subst left
      by_cases atB : right = b
      · subst right
        rw [swapA, swapB]
        exact endpoint.2
      · have outside : right ≠ a ∧ right ≠ b := ⟨Ne.symm different, atB⟩
        rw [swapA, swapOther outside]
        rcases outsideSide outside with earlier | after
        · exact (before.not_reverse earlier.1).elim
        · exact (quiet (Ne.symm outside.2) (Or.inr outside)).mp after.2
    · by_cases atB : left = b
      · subst left
        by_cases rightA : right = a
        · subst right
          exact (endpoint.1.not_reverse before).elim
        · have outside : right ≠ a ∧ right ≠ b := ⟨rightA, Ne.symm different⟩
          rw [swapB, swapOther outside]
          rcases outsideSide outside with earlier | after
          · exact (before.not_reverse earlier.2).elim
          · exact (quiet (Ne.symm outside.1) (Or.inr outside)).mp after.1
      · have outsideLeft : left ≠ a ∧ left ≠ b := ⟨atA, atB⟩
        rw [swapOther outsideLeft]
        by_cases rightA : right = a
        · subst right
          rw [swapA]
          rcases outsideSide outsideLeft with earlier | after
          · exact (quiet outsideLeft.2 (Or.inl outsideLeft)).mp earlier.2
          · exact (before.not_reverse after.1).elim
        · by_cases rightB : right = b
          · subst right
            rw [swapB]
            rcases outsideSide outsideLeft with earlier | after
            · exact (quiet outsideLeft.1 (Or.inl outsideLeft)).mp earlier.1
            · exact (before.not_reverse after.2).elim
          · have outsideRight : right ≠ a ∧ right ≠ b := ⟨rightA, rightB⟩
            rw [swapOther outsideRight]
            exact (quiet different (Or.inl outsideLeft)).mp before
  refine ⟨crossing, only, adjacent, fun left right => ⟨forward, ?_⟩⟩
  intro ending
  have different : left ≠ right := fun same =>
    (different_of_before ending) (congrArg swap same)
  rcases beforeOrder left right different with before | reverse
  · exact before
  · exact (ending.not_reverse (forward reverse)).elim

/-- The signed exchange preserves the entire original crossing, including its original sign. -/
public theorem singletonExchange_crossing (block : Block events) (orders : Orders boxes first last)
    (crossing : {value : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair)) //
      events.get pair = .crossing value}) (only : block.indices = [pair]) :
    (block.singletonExchange orders crossing only).crossing = crossing := by
  unfold singletonExchange
  rfl

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Block
