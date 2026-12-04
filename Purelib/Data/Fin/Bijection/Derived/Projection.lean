module

public import Purelib.Data.Fin.Bijection.Derived
import Purelib.Data.Fin

/-!
# Projections of derived actions

An observation relates two original finite permutations pointwise. Projection
and lifting hypotheses carry related members through derived stages without
choosing representatives. An abelian observation kernel raises a derived
triviality bound by at most one.
-/

public section

namespace Purelib.Data.Fin.Bijection.Action

open Purelib.Data.Fin.Bijection

/-- Two permutations commute with the same finite observation. -/
@[expose] def Related {sourceCount targetCount : Nat} (observe : Fin sourceCount → Fin targetCount)
    (source : Bijection sourceCount sourceCount) (target : Bijection targetCount targetCount) : Prop :=
  ∀ index, observe (source.forward index) = target.forward (observe index)

/-- Every original source member has a related target member. -/
@[expose] def Projects {sourceCount targetCount : Nat} (source : Action sourceCount)
    (target : Action targetCount) (observe : Fin sourceCount → Fin targetCount) : Prop :=
  ∀ ⦃value⦄, source.contains value → ∃ result, target.contains result ∧ Related observe value result

/-- Every original target member has a related source member. -/
@[expose] def Lifts {sourceCount targetCount : Nat} (source : Action sourceCount)
    (target : Action targetCount) (observe : Fin sourceCount → Fin targetCount) : Prop :=
  ∀ ⦃value⦄, target.contains value → ∃ result, source.contains result ∧ Related observe result value

/-- Every member of an action fixes every finite index. -/
@[expose] def Trivial {count : Nat} (action : Action count) : Prop :=
  ∀ ⦃value⦄, action.contains value → ∀ index, value.forward index = index

/-- Members fixing every observed value commute pointwise with one another. -/
@[expose] def FiberKernelCommutes {sourceCount targetCount : Nat} (source : Action sourceCount)
    (observe : Fin sourceCount → Fin targetCount) : Prop :=
  ∀ ⦃left right⦄, source.contains left → source.contains right →
    (∀ index, observe (left.forward index) = observe index) →
    (∀ index, observe (right.forward index) = observe index) →
    Bijection.Same (Bijection.comp left right) (Bijection.comp right left)

/-- Identity permutations are related by every observation. -/
theorem related_identity {sourceCount targetCount : Nat} (observe : Fin sourceCount → Fin targetCount) :
    Related observe (Bijection.identity sourceCount) (Bijection.identity targetCount) := fun _ => rfl

/-- Composition preserves a pair of pointwise observation relations. -/
theorem Related.comp {sourceCount targetCount : Nat} {observe : Fin sourceCount → Fin targetCount}
    {first second : Bijection sourceCount sourceCount} {firstTarget secondTarget : Bijection targetCount targetCount}
    (firstRelated : Related observe first firstTarget) (secondRelated : Related observe second secondTarget) :
    Related observe (Bijection.comp second first) (Bijection.comp secondTarget firstTarget) := by
  intro index
  change observe (second.forward (first.forward index)) = secondTarget.forward (firstTarget.forward (observe index))
  exact (secondRelated (first.forward index)).trans (congrArg secondTarget.forward (firstRelated index))

/-- Reversal preserves a pointwise observation relation.

The original inverse laws transport the relation at the source preimage
through the retained target inverse. -/
theorem Related.reverse {sourceCount targetCount : Nat} {observe : Fin sourceCount → Fin targetCount}
    {source : Bijection sourceCount sourceCount} {target : Bijection targetCount targetCount}
    (related : Related observe source target) : Related observe source.reverse target.reverse := by
  intro index
  change observe (source.backward index) = target.backward (observe index)
  calc
    observe (source.backward index) = target.backward (target.forward (observe (source.backward index))) :=
      (target.backward_forward _).symm
    _ = target.backward (observe (source.forward (source.backward index))) :=
      congrArg target.backward (related (source.backward index)).symm
    _ = target.backward (observe index) := congrArg (fun value => target.backward (observe value))
      (source.forward_backward index)

/-- Pointwise replacement of the source preserves an observation relation. -/
theorem Related.source_same {sourceCount targetCount : Nat} {observe : Fin sourceCount → Fin targetCount}
    {first second : Bijection sourceCount sourceCount} {target : Bijection targetCount targetCount}
    (related : Related observe first target) (same : Bijection.Same first second) : Related observe second target := by
  intro index
  exact (congrArg observe (same index)).symm.trans (related index)

/-- Pointwise replacement of the target preserves an observation relation. -/
theorem Related.target_same {sourceCount targetCount : Nat} {observe : Fin sourceCount → Fin targetCount}
    {source : Bijection sourceCount sourceCount} {first second : Bijection targetCount targetCount}
    (related : Related observe source first) (same : Bijection.Same first second) : Related observe source second := by
  intro index
  exact (related index).trans (same (observe index))

/-- Related permutations have related original commutators. -/
theorem Related.commutator {sourceCount targetCount : Nat} {observe : Fin sourceCount → Fin targetCount}
    {first second : Bijection sourceCount sourceCount} {firstTarget secondTarget : Bijection targetCount targetCount}
    (firstRelated : Related observe first firstTarget) (secondRelated : Related observe second secondTarget) :
    Related observe (Bijection.commutator first second) (Bijection.commutator firstTarget secondTarget) :=
  ((firstRelated.comp secondRelated).comp firstRelated.reverse).comp secondRelated.reverse

/-- Projection of action members lifts to their commutator-generated actions. -/
theorem Projects.derived {sourceCount targetCount : Nat} {source : Action sourceCount}
    {target : Action targetCount} {observe : Fin sourceCount → Fin targetCount}
    (projects : Projects source target observe) :
    Projects (Bijection.derived source) (Bijection.derived target) observe := by
  intro value member
  induction member with
  | identity => exact ⟨Bijection.identity targetCount, .identity, related_identity observe⟩
  | commutator leftMem rightMem =>
      obtain ⟨left, leftMem, leftRelated⟩ := projects leftMem
      obtain ⟨right, rightMem, rightRelated⟩ := projects rightMem
      exact ⟨Bijection.commutator left right, .commutator leftMem rightMem, leftRelated.commutator rightRelated⟩
  | reverse _ ih =>
      obtain ⟨value, member, related⟩ := ih
      exact ⟨value.reverse, .reverse member, related.reverse⟩
  | comp _ _ ihLeft ihRight =>
      obtain ⟨left, leftMem, leftRelated⟩ := ihLeft
      obtain ⟨right, rightMem, rightRelated⟩ := ihRight
      exact ⟨Bijection.comp right left, .comp leftMem rightMem, leftRelated.comp rightRelated⟩
  | same _ same ih =>
      obtain ⟨value, member, related⟩ := ih
      exact ⟨value, member, related.source_same same⟩

/-- Lifting target members lifts to their commutator-generated actions. -/
theorem Lifts.derived {sourceCount targetCount : Nat} {source : Action sourceCount}
    {target : Action targetCount} {observe : Fin sourceCount → Fin targetCount}
    (lifts : Lifts source target observe) : Lifts (Bijection.derived source) (Bijection.derived target) observe := by
  intro value member
  induction member with
  | identity => exact ⟨Bijection.identity sourceCount, .identity, related_identity observe⟩
  | commutator leftMem rightMem =>
      obtain ⟨left, leftMem, leftRelated⟩ := lifts leftMem
      obtain ⟨right, rightMem, rightRelated⟩ := lifts rightMem
      exact ⟨Bijection.commutator left right, .commutator leftMem rightMem, leftRelated.commutator rightRelated⟩
  | reverse _ ih =>
      obtain ⟨value, member, related⟩ := ih
      exact ⟨value.reverse, .reverse member, related.reverse⟩
  | comp _ _ ihLeft ihRight =>
      obtain ⟨left, leftMem, leftRelated⟩ := ihLeft
      obtain ⟨right, rightMem, rightRelated⟩ := ihRight
      exact ⟨Bijection.comp right left, .comp leftMem rightMem, leftRelated.comp rightRelated⟩
  | same _ same ih =>
      obtain ⟨value, member, related⟩ := ih
      exact ⟨value, member, related.target_same same⟩

/-- Projection is preserved at every derived depth. -/
theorem Projects.derivedAt {sourceCount targetCount : Nat} {source : Action sourceCount}
    {target : Action targetCount} {observe : Fin sourceCount → Fin targetCount}
    (projects : Projects source target observe) (depth : Nat) :
    Projects (Bijection.derivedAt source depth) (Bijection.derivedAt target depth) observe := by
  induction depth with
  | zero => exact projects
  | succ depth ih => exact ih.derived

/-- Lifting is preserved at every derived depth. -/
theorem Lifts.derivedAt {sourceCount targetCount : Nat} {source : Action sourceCount}
    {target : Action targetCount} {observe : Fin sourceCount → Fin targetCount}
    (lifts : Lifts source target observe) (depth : Nat) :
    Lifts (Bijection.derivedAt source depth) (Bijection.derivedAt target depth) observe := by
  induction depth with
  | zero => exact lifts
  | succ depth ih => exact ih.derived

/-- A surjective observation transports a source derived triviality bound to its target. -/
theorem Lifts.trivial_derivedAt {sourceCount targetCount : Nat} {source : Action sourceCount}
    {target : Action targetCount} {observe : Fin sourceCount → Fin targetCount}
    (lifts : Lifts source target observe) (surjective : ∀ value, ∃ index, observe index = value)
    (depth : Nat) (trivial : Trivial (Bijection.derivedAt source depth)) :
    Trivial (Bijection.derivedAt target depth) := by
  intro value member index
  obtain ⟨sourceValue, sourceMem, related⟩ := lifts.derivedAt depth member
  obtain ⟨sourceIndex, same⟩ := surjective index
  have result := related sourceIndex
  rw [trivial sourceMem sourceIndex, same] at result
  exact result.symm

/-- Every iterated derived action is included in its original action. -/
theorem derivedAt_included {count : Nat} (action : Action count) (depth : Nat) :
    Included (Bijection.derivedAt action depth) action := by
  induction depth with
  | zero => intro value member; exact member
  | succ depth ih =>
      intro value member
      exact ih (Bijection.derived_included (Bijection.derivedAt action depth) member)

/-- Pointwise commuting permutations have a pointwise trivial commutator. -/
private theorem commutator_fixes {count : Nat} {left right : Bijection count count}
    (commutes : Bijection.Same (Bijection.comp left right) (Bijection.comp right left)) :
    ∀ index, (Bijection.commutator left right).forward index = index := by
  intro index
  change right.backward (left.backward (right.forward (left.forward index))) = index
  have commuteAt := commutes index
  change left.forward (right.forward index) = right.forward (left.forward index) at commuteAt
  rw [← commuteAt, left.backward_forward, right.backward_forward]

/-- A pointwise commutative action has a trivial derived action. -/
theorem derived_trivial {count : Nat} (action : Action count)
    (commutes : ∀ ⦃left right⦄, action.contains left → action.contains right →
      Bijection.Same (Bijection.comp left right) (Bijection.comp right left)) :
    Trivial (Bijection.derived action) := by
  intro value member
  induction member with
  | identity => intro index; rfl
  | commutator leftMem rightMem => exact commutator_fixes (commutes leftMem rightMem)
  | reverse member ih =>
      intro index
      exact (ih _).symm.trans (Bijection.forward_backward _ index)
  | comp leftMem rightMem ihLeft ihRight =>
      intro index
      rw [Bijection.comp_forward, ihLeft, ihRight]
  | same member same ih =>
      intro index
      exact (same index).symm.trans (ih index)

/-- An abelian observation kernel increases a projected derived bound by one.

Every member at the supplied source depth projects into the trivial target
stage and hence fixes the observation. Kernel commutation then makes the next
source derived stage pointwise trivial. -/
theorem Projects.trivial_derivedAt_succ {sourceCount targetCount : Nat} {source : Action sourceCount}
    {target : Action targetCount} {observe : Fin sourceCount → Fin targetCount}
    (projects : Projects source target observe) (kernel : FiberKernelCommutes source observe)
    (depth : Nat) (trivial : Trivial (Bijection.derivedAt target depth)) :
    Trivial (Bijection.derivedAt source (depth + 1)) := by
  apply derived_trivial
  intro left right leftMem rightMem
  apply kernel (derivedAt_included source depth leftMem) (derivedAt_included source depth rightMem)
  · intro index
    obtain ⟨targetValue, targetMem, related⟩ := projects.derivedAt depth leftMem
    exact (related index).trans (trivial targetMem (observe index))
  · intro index
    obtain ⟨targetValue, targetMem, related⟩ := projects.derivedAt depth rightMem
    exact (related index).trans (trivial targetMem (observe index))

/-- A finite chain of abelian-kernel projections gives a derived bound at every level.

Each observation and projection connects the original adjacent actions. The
action at index `i` is trivial after `i.val` derived steps when the original
base action is trivial. -/
theorem Projects.trivial_derivedAt_chain {height : Nat} (counts : Fin (height + 1) → Nat)
    (levels : (index : Fin (height + 1)) → Action (counts index))
    (observe : (index : Fin height) → Fin (counts index.succ) → Fin (counts index.castSucc))
    (base : Trivial (levels 0))
    (projects : ∀ index, Projects (levels index.succ) (levels index.castSucc) (observe index))
    (kernels : ∀ index, FiberKernelCommutes (levels index.succ) (observe index))
    (index : Fin (height + 1)) : Trivial (Bijection.derivedAt (levels index) index.val) := by
  induction index using Purelib.Data.Fin.induction with
  | zero => exact base
  | succ index ih => exact (projects index).trivial_derivedAt_succ (kernels index) index.val ih

end Purelib.Data.Fin.Bijection.Action
