module

public import Purelib.Data.Fin.Bijection.Derived.Projection
public import Purelib.Data.Fin.Bijection.Generated.Decomposition
public import Purelib.Data.Fin.Bijection.Perfect.Five

/-!
# Ratio-preserving abelian kernels and partial orbit obstructions

A fiber action whose kernel preserves pairwise ratios commutes on every
nonzero fiber without constructing explicit cyclic generators. Partial
equivariant lifts of adjacent swaps obstruct every finite derived bound in
degree at least five from a single selected state.
-/

public section

namespace Purelib.Data.Fin.Bijection.Action

open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Transposition (transposition swapIndices)

/-- Pointwise fiber-kernel commutation from singleton or ratio-preserving fibers.

Each fiber of `observe` is either a singleton (such as a zero radicand branch)
or carries fiber-injective values in a commutative, cancellative relation
preserved by every kernel element via `gamma(x) * y ≈ x * gamma(y)`.
-/
theorem FiberKernelCommutes.of_ratio_or_singleton {sourceCount targetCount : Nat} {V : Type*}
    (source : Action sourceCount) (observe : Fin sourceCount → Fin targetCount)
    (mul : V → V → V) (eqv : V → V → Prop) (val : Fin sourceCount → V)
    (eqv_symm : ∀ {a b}, eqv a b → eqv b a)
    (eqv_trans : ∀ {a b c}, eqv a b → eqv b c → eqv a c)
    (mul_comm : ∀ a b, eqv (mul a b) (mul b a))
    (fiber_cases : ∀ base : Fin sourceCount,
      (∀ x, observe x = observe base → x = base) ∨
      ((∀ {a b}, eqv (mul a (val base)) (mul b (val base)) → eqv a b) ∧
       (∀ {x y}, observe x = observe base → observe y = observe base → eqv (val x) (val y) → x = y) ∧
       (∀ ⦃gamma⦄, source.contains gamma → (∀ i, observe (gamma.forward i) = observe i) →
         ∀ x y, observe x = observe base → observe y = observe base →
           eqv (mul (val (gamma.forward x)) (val y)) (mul (val x) (val (gamma.forward y)))))) :
    FiberKernelCommutes source observe := by
  intro left right leftMem rightMem leftFixed rightFixed index
  change left.forward (right.forward index) = right.forward (left.forward index)
  have rightSame : observe (right.forward index) = observe index := rightFixed index
  have leftSame : observe (left.forward index) = observe index := leftFixed index
  have lrSame : observe (left.forward (right.forward index)) = observe index :=
    (leftFixed (right.forward index)).trans rightSame
  have rlSame : observe (right.forward (left.forward index)) = observe index :=
    (rightFixed (left.forward index)).trans leftSame
  cases fiber_cases index with
  | inl singleton =>
      exact (singleton _ lrSame).trans (singleton _ rlSame).symm
  | inr regular =>
      obtain ⟨cancel, injective, ratio⟩ := regular
      have leftEq := ratio leftMem leftFixed (right.forward index) index rightSame rfl
      have rightEq := ratio rightMem rightFixed (left.forward index) index leftSame rfl
      have combined := eqv_trans (eqv_trans leftEq (mul_comm _ _)) (eqv_symm rightEq)
      exact injective lrSame rlSame (cancel combined)

/-- A partial observation is equivariant between a source and target bijection.

States with `none` remain unmapped, while every `some` root label transforms
according to the target bijection.
-/
@[expose] def OptionRelated {sourceCount targetCount : Nat}
    (observe : Fin sourceCount → Option (Fin targetCount))
    (sourceValue : Bijection sourceCount sourceCount)
    (targetValue : Bijection targetCount targetCount) : Prop :=
  ∀ index, observe (sourceValue.forward index) = (observe index).map targetValue.forward

/-- Every target member lifts to an `OptionRelated` member of the source action. -/
@[expose] def OptionLifts {sourceCount targetCount : Nat}
    (source : Action sourceCount) (target : Action targetCount)
    (observe : Fin sourceCount → Option (Fin targetCount)) : Prop :=
  ∀ ⦃value⦄, target.contains value →
    ∃ sourceValue, source.contains sourceValue ∧ OptionRelated observe sourceValue value

namespace OptionRelated

/-- The identity bijections are partially equivariant for any observation. -/
theorem identity {sourceCount targetCount : Nat}
    (observe : Fin sourceCount → Option (Fin targetCount)) :
    OptionRelated observe (Bijection.identity sourceCount) (Bijection.identity targetCount) := by
  intro index
  rw [Bijection.identity_forward]
  cases observe index with
  | none => rfl
  | some k => exact congrArg some (Bijection.identity_forward targetCount k).symm

/-- Partial equivariance composes along matching bijection compositions. -/
theorem comp {sourceCount targetCount : Nat}
    {observe : Fin sourceCount → Option (Fin targetCount)}
    {sLeft sRight : Bijection sourceCount sourceCount}
    {tLeft tRight : Bijection targetCount targetCount}
    (leftRel : OptionRelated observe sLeft tLeft)
    (rightRel : OptionRelated observe sRight tRight) :
    OptionRelated observe (Bijection.comp sRight sLeft) (Bijection.comp tRight tLeft) := by
  intro index
  rw [Bijection.comp_forward, rightRel, leftRel]
  cases observe index <;> rfl

/-- Partial equivariance reverses by applying the inverse target bijection. -/
theorem reverse {sourceCount targetCount : Nat}
    {observe : Fin sourceCount → Option (Fin targetCount)}
    {sourceValue : Bijection sourceCount sourceCount}
    {targetValue : Bijection targetCount targetCount}
    (rel : OptionRelated observe sourceValue targetValue) :
    OptionRelated observe sourceValue.reverse targetValue.reverse := by
  intro index
  have h := rel (sourceValue.backward index)
  rw [sourceValue.forward_backward] at h
  change observe (sourceValue.backward index) = (observe index).map targetValue.backward
  rw [h]
  cases observe (sourceValue.backward index) with
  | none => rfl
  | some k =>
      change some k = some (targetValue.backward (targetValue.forward k))
      rw [targetValue.backward_forward]

/-- Pointwise agreement on either side preserves partial equivariance. -/
theorem same {sourceCount targetCount : Nat}
    {observe : Fin sourceCount → Option (Fin targetCount)}
    {sFirst sSecond : Bijection sourceCount sourceCount}
    {tFirst tSecond : Bijection targetCount targetCount}
    (rel : OptionRelated observe sFirst tFirst)
    (sSame : Bijection.Same sFirst sSecond) (tSame : Bijection.Same tFirst tSecond) :
    OptionRelated observe sSecond tSecond := by
  intro index
  rw [← sSame index, rel index]
  cases observe index with
  | none => rfl
  | some k => exact congrArg some (tSame k)

/-- Partial equivariance respects commutators. -/
theorem commutator {sourceCount targetCount : Nat}
    {observe : Fin sourceCount → Option (Fin targetCount)}
    {sLeft sRight : Bijection sourceCount sourceCount}
    {tLeft tRight : Bijection targetCount targetCount}
    (leftRel : OptionRelated observe sLeft tLeft)
    (rightRel : OptionRelated observe sRight tRight) :
    OptionRelated observe (Bijection.commutator sLeft sRight) (Bijection.commutator tLeft tRight) :=
  comp (comp (comp leftRel rightRel) leftRel.reverse) rightRel.reverse

end OptionRelated

namespace OptionLifts

/-- Lifting every generator of a generated action lifts the entire generated action. -/
theorem of_generated {sourceCount targetCount generatorCount : Nat}
    {source : Action sourceCount} {generators : Fin generatorCount → Bijection targetCount targetCount}
    {observe : Fin sourceCount → Option (Fin targetCount)}
    (genLifts : ∀ g, ∃ s, source.contains s ∧ OptionRelated observe s (generators g)) :
    OptionLifts source (Action.generated generators) observe := by
  intro value member
  induction member with
  | identity => exact ⟨Bijection.identity sourceCount, source.identity, OptionRelated.identity observe⟩
  | generator g => exact genLifts g
  | reverse _ ih =>
      obtain ⟨s, sMem, rel⟩ := ih
      exact ⟨s.reverse, source.reverse sMem, rel.reverse⟩
  | comp _ _ ihLeft ihRight =>
      obtain ⟨sLeft, sLeftMem, relLeft⟩ := ihLeft
      obtain ⟨sRight, sRightMem, relRight⟩ := ihRight
      exact ⟨Bijection.comp sRight sLeft, source.comp sLeftMem sRightMem, relLeft.comp relRight⟩
  | same _ agreement ih =>
      obtain ⟨s, sMem, rel⟩ := ih
      exact ⟨s, sMem, rel.same (Bijection.same_refl s) agreement⟩

/-- Partial equivariant lifts descend to derived actions. -/
theorem derived {sourceCount targetCount : Nat}
    {source : Action sourceCount} {target : Action targetCount}
    {observe : Fin sourceCount → Option (Fin targetCount)}
    (lifts : OptionLifts source target observe) :
    OptionLifts (Bijection.derived source) (Bijection.derived target) observe := by
  intro value member
  induction member with
  | identity => exact ⟨Bijection.identity sourceCount, .identity, OptionRelated.identity observe⟩
  | commutator leftMem rightMem =>
      obtain ⟨sLeft, sLeftMem, relLeft⟩ := lifts leftMem
      obtain ⟨sRight, sRightMem, relRight⟩ := lifts rightMem
      exact ⟨Bijection.commutator sLeft sRight, .commutator sLeftMem sRightMem, relLeft.commutator relRight⟩
  | reverse _ ih =>
      obtain ⟨s, sMem, rel⟩ := ih
      exact ⟨s.reverse, .reverse sMem, rel.reverse⟩
  | comp _ _ ihLeft ihRight =>
      obtain ⟨sLeft, sLeftMem, relLeft⟩ := ihLeft
      obtain ⟨sRight, sRightMem, relRight⟩ := ihRight
      exact ⟨Bijection.comp sRight sLeft, .comp sLeftMem sRightMem, relLeft.comp relRight⟩
  | same _ agreement ih =>
      obtain ⟨s, sMem, rel⟩ := ih
      exact ⟨s, sMem, rel.same (Bijection.same_refl s) agreement⟩

/-- Partial equivariant lifts descend to every finite derived depth. -/
theorem derivedAt {sourceCount targetCount : Nat}
    {source : Action sourceCount} {target : Action targetCount}
    {observe : Fin sourceCount → Option (Fin targetCount)}
    (lifts : OptionLifts source target observe) (depth : Nat) :
    OptionLifts (Bijection.derivedAt source depth) (Bijection.derivedAt target depth) observe := by
  induction depth with
  | zero => exact lifts
  | succ depth ih => exact ih.derived

/-- If `source` is trivial at derived depth `depth` and `observe selected = some initial`, then every
member of `derivedAt target depth` fixes `initial`. -/
theorem fixes_of_trivial {sourceCount targetCount : Nat}
    {source : Action sourceCount} {target : Action targetCount}
    {observe : Fin sourceCount → Option (Fin targetCount)}
    (lifts : OptionLifts source target observe)
    {selected : Fin sourceCount} {initial : Fin targetCount}
    (hObs : observe selected = some initial) (depth : Nat)
    (hTriv : Trivial (Bijection.derivedAt source depth)) :
    ∀ ⦃value⦄, (Bijection.derivedAt target depth).contains value → value.forward initial = initial := by
  intro value hMem
  obtain ⟨sourceVal, hSrc, hRel⟩ := lifts.derivedAt depth hMem
  have hEq := hRel selected
  rw [hTriv hSrc selected, hObs] at hEq
  exact (Option.some.inj hEq).symm

/-- If `target` acts transitively from `initial` and `observe selected = some initial`, then `observe`
reaches every target index. -/
theorem surjective_of_transitive {sourceCount targetCount : Nat}
    {source : Action sourceCount} {target : Action targetCount}
    {observe : Fin sourceCount → Option (Fin targetCount)}
    (lifts : OptionLifts source target observe)
    {selected : Fin sourceCount} {initial : Fin targetCount}
    (hObs : observe selected = some initial)
    (hTrans : ∀ targetIdx : Fin targetCount, ∃ value, target.contains value ∧ value.forward initial = targetIdx) :
    ∀ targetIdx : Fin targetCount, ∃ sourceIdx : Fin sourceCount, observe sourceIdx = some targetIdx := by
  intro targetIdx
  obtain ⟨value, hMem, hFwd⟩ := hTrans targetIdx
  obtain ⟨sourceVal, _, hRel⟩ := lifts hMem
  refine ⟨sourceVal.forward selected, ?_⟩
  rw [hRel selected, hObs]
  exact congrArg some hFwd

/-- If `observe` reaches every target index and `derivedAt source depth` is trivial, then
`derivedAt target depth` is pointwise trivial. -/
theorem trivial_derivedAt {sourceCount targetCount : Nat}
    {source : Action sourceCount} {target : Action targetCount}
    {observe : Fin sourceCount → Option (Fin targetCount)}
    (lifts : OptionLifts source target observe)
    (hSurj : ∀ targetIdx : Fin targetCount, ∃ sourceIdx : Fin sourceCount, observe sourceIdx = some targetIdx)
    (depth : Nat) (hTriv : Trivial (Bijection.derivedAt source depth)) :
    Trivial (Bijection.derivedAt target depth) := by
  intro value hMem targetIdx
  obtain ⟨sourceIdx, hObs⟩ := hSurj targetIdx
  exact lifts.fixes_of_trivial hObs depth hTriv hMem

end OptionLifts

/-- A finite derived bound obstructs partial equivariant lifts of adjacent swaps in degree at least five.

A single selected state carrying any initial root label suffices: adjacent
transpositions generate the full symmetric action, transporting that state to
every target index before applying the all-depth five-point perfect witness.
-/
theorem no_adjacent_option_lifts_of_bound {sourceCount edges : Nat}
    (source : Action sourceCount) (depth : Nat)
    (trivial : Trivial (Bijection.derivedAt source depth))
    (five : 5 ≤ edges + 1)
    (observe : Fin sourceCount → Option (Fin (edges + 1)))
    (selected : Fin sourceCount) (initial : Fin (edges + 1))
    (initialRoot : observe selected = some initial)
    (adjacentLifts : ∀ edge : Fin edges, ∃ value, source.contains value ∧
      OptionRelated observe value (transposition edge.castSucc edge.succ)) : False := by
  let adj : Fin edges → Bijection (edges + 1) (edges + 1) :=
    fun edge => transposition edge.castSucc edge.succ
  let target : Action (edges + 1) := Action.generated adj
  have full : ∀ perm : Bijection (edges + 1) (edges + 1), target.contains perm :=
    Generated.contains_of_adjacent edges target (fun edge => .generator edge)
  have lifts : OptionLifts source target observe := OptionLifts.of_generated adjacentLifts
  obtain ⟨perm, permMem, targetIdx, moved⟩ := Perfect.Five.full_derived_moves five target full depth
  obtain ⟨move, _, moveRel⟩ := lifts (full (transposition initial targetIdx))
  have atTarget : observe (move.forward selected) = some targetIdx := by
    rw [moveRel selected, initialRoot]
    change some (swapIndices initial targetIdx initial) = some targetIdx
    rw [Transposition.swapIndices_left]
  obtain ⟨derivedVal, derivedMem, derivedRel⟩ := (lifts.derivedAt depth) permMem
  have actionEq := derivedRel (move.forward selected)
  rw [trivial derivedMem (move.forward selected), atTarget] at actionEq
  exact moved (Option.some.inj actionEq).symm

end Purelib.Data.Fin.Bijection.Action
