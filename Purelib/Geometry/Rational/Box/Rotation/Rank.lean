module

public import Purelib.Geometry.Rational.Box.Rotation.Interpolation
public import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Search
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.Vector.Dependent

/-! # Ordinal ranks of an ordered finite box projection

The rank is the number of strictly preceding original labels. A strict
total projected order turns these counts into a finite bijection with the
ordinal positions. A certified exchange of orders transports the ranks
by mapping the same predecessor labels.
-/

namespace Purelib.Geometry.Rational.Box.Rotation

open Purelib.Data.Fin
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)

variable {count : Nat}

/-- Enumerate the original labels whose projected boxes strictly precede the displayed label. -/
@[expose] public def precedingLabels (slope : Rational) (boxes : Fin count → Box) (label : Fin count) :
    List (Fin count) :=
  (List.ofFn fun index : Fin count => index).filter (fun index => decide (Before slope (boxes index) (boxes label)))

/-- Membership in the retained finite list reads the exact projected comparison. -/
public theorem mem_precedingLabels {slope : Rational} {boxes : Fin count → Box} {before label : Fin count} :
    before ∈ precedingLabels slope boxes label ↔ Before slope (boxes before) (boxes label) := by
  unfold precedingLabels
  constructor
  · intro member
    exact of_decide_eq_true (Filter.mem_filter.mp member).2
  · intro ordered
    exact Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨before, rfl⟩, decide_eq_true ordered⟩

/-- The original finite label enumeration contains each index once. -/
private theorem labels_nodup : (List.ofFn fun index : Fin count => index).Nodup :=
  OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)

/-- The list of actual predecessors contains each of its original labels once. -/
private theorem preceding_nodup (slope : Rational) (boxes : Fin count → Box) (label : Fin count) :
    (precedingLabels slope boxes label).Nodup :=
  Filter.pairwise_filter _ labels_nodup

/-- No label strictly precedes itself in any projection of the same box. -/
private theorem not_before_self (slope : Rational) (box : Box) : ¬ Before slope box box :=
  fun before => before.not_reverse before

/-- A label and its strictly preceding labels form a duplicate-free list. -/
private theorem label_preceding_nodup (slope : Rational) (boxes : Fin count → Box) (label : Fin count) :
    (label :: precedingLabels slope boxes label).Nodup :=
  List.Pairwise.cons (by
    intro other present same
    cases same
    exact not_before_self slope (boxes label) (mem_precedingLabels.mp present))
    (preceding_nodup slope boxes label)

/-- The exact ordinal rank of an original projected label. -/
public def rank (slope : Rational) (boxes : Fin count → Box) (label : Fin count) : Fin count := by
  have bounded := Nodup.nodup_length_le_of_mem (label_preceding_nodup slope boxes label) labels_nodup
    (fun index _ => OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)
  rw [List.length_cons, OfFn.Basic.length_ofFn] at bounded
  exact ⟨(precedingLabels slope boxes label).length, Nat.lt_of_succ_le bounded⟩

/-- The ordinal coordinate reads the cardinality of its original predecessor list. -/
public theorem rank_val (slope : Rational) (boxes : Fin count → Box) (label : Fin count) :
    (rank slope boxes label).val = (precedingLabels slope boxes label).length := (rfl)

/-- Projected order compares the original ranks strictly.

The later label's predecessor list contains both the earlier label and
every predecessor of that earlier label.
-/
public theorem rank_lt {slope : Rational} {boxes : Fin count → Box} {left right : Fin count}
    (ordered : Before slope (boxes left) (boxes right)) : rank slope boxes left < rank slope boxes right := by
  have subset (label : Fin count) (present : label ∈ left :: precedingLabels slope boxes left) :
      label ∈ precedingLabels slope boxes right := by
    apply mem_precedingLabels.mpr
    cases present with
    | head => exact ordered
    | tail _ prior =>
      exact (mem_precedingLabels.mp prior).trans ((realBounds slope (boxes left)).valid.trans_lt ordered)
  have bounded := Nodup.nodup_length_le_of_mem (label_preceding_nodup slope boxes left)
    (preceding_nodup slope boxes right) subset
  rw [List.length_cons] at bounded
  exact Nat.lt_of_succ_le bounded

/-- In a strict total projected order the ordinal comparison recovers the exact original box comparison. -/
public theorem rank_lt_iff {slope : Rational} {boxes : Fin count → Box}
    (ordered : ∀ a b, a ≠ b → Before slope (boxes a) (boxes b) ∨ Before slope (boxes b) (boxes a))
    {left right : Fin count} :
    rank slope boxes left < rank slope boxes right ↔ Before slope (boxes left) (boxes right) := by
  refine ⟨?_, rank_lt⟩
  intro before
  have different : left ≠ right := fun same =>
    Nat.lt_irrefl _ (same ▸ before)
  rcases ordered left right different with forward | reverse
  · exact forward
  · exact (Nat.lt_asymm before (rank_lt reverse)).elim

/-- A strictly ordered projected frame supplies an executable label-to-rank bijection.

One materialized table of the original predecessor counts serves both
forward queries and the finite inverse search.
-/
public def rankBijection (slope : Rational) (boxes : Fin count → Box)
    (ordered : ∀ a b, a ≠ b → Before slope (boxes a) (boxes b) ∨ Before slope (boxes b) (boxes a)) :
    Bijection count count :=
  let entries : DependentVector (fun _ : Fin count => Fin count) := DependentVector.ofFn (rank slope boxes)
  Bijection.ofInjectiveEndomap entries.get (by
    intro left right equal
    have rankEqual := (DependentVector.ofFn_get (rank slope boxes) left).symm.trans
      (equal.trans (DependentVector.ofFn_get (rank slope boxes) right))
    by_cases same : left = right
    · exact same
    · rcases ordered left right same with forward | reverse
      · exact (Nat.lt_irrefl _ (rankEqual ▸ rank_lt forward)).elim
      · exact (Nat.lt_irrefl _ (rankEqual.symm ▸ rank_lt reverse)).elim)

/-- The forward map of the rank bijection is the literal predecessor count. -/
public theorem rankBijection_forward (slope : Rational) (boxes : Fin count → Box)
    (ordered : ∀ a b, a ≠ b → Before slope (boxes a) (boxes b) ∨ Before slope (boxes b) (boxes a))
    (label : Fin count) :
    (rankBijection slope boxes ordered).forward label = rank slope boxes label :=
  DependentVector.ofFn_get (rank slope boxes) label

/-- Two ordered labels with no intervening original label occupy adjacent ordinal ranks. -/
public theorem rank_adjacent {slope : Rational} {boxes : Fin count → Box}
    (ordered : ∀ a b, a ≠ b → Before slope (boxes a) (boxes b) ∨ Before slope (boxes b) (boxes a))
    {left right : Fin count} (before : Before slope (boxes left) (boxes right))
    (adjacent : ∀ other, ¬ (Before slope (boxes left) (boxes other) ∧ Before slope (boxes other) (boxes right))) :
    (rank slope boxes right).val = (rank slope boxes left).val + 1 := by
  have forward : (rank slope boxes left).val + 1 ≤ (rank slope boxes right).val := rank_lt before
  apply Nat.le_antisymm _ forward
  by_cases bounded : (rank slope boxes right).val ≤ (rank slope boxes left).val + 1
  · exact bounded
  · have gap := Nat.lt_of_not_ge bounded
    let middle : Fin count := ⟨(rank slope boxes left).val + 1, gap.trans (rank slope boxes right).isLt⟩
    let ranks := rankBijection slope boxes ordered
    let label := ranks.backward middle
    have atMiddle : rank slope boxes label = middle :=
      (rankBijection_forward slope boxes ordered label).symm.trans (ranks.forward_backward middle)
    have leftRank : rank slope boxes left < rank slope boxes label :=
      atMiddle.symm ▸ (show rank slope boxes left < middle from Nat.lt_succ_self _)
    have rightRank : rank slope boxes label < rank slope boxes right :=
      atMiddle.symm ▸ (show middle < rank slope boxes right from gap)
    exact (adjacent label ⟨(rank_lt_iff ordered).mp leftRank, (rank_lt_iff ordered).mp rightRank⟩).elim

/-- Mapping the actual predecessor labels through an order-preserving bijection cannot decrease rank. -/
private theorem rank_map_le {sourceSlope targetSlope : Rational} {source target : Fin count → Box}
    (labels : Bijection count count)
    (preserves : ∀ a b, Before sourceSlope (source a) (source b) →
      Before targetSlope (target (labels.forward a)) (target (labels.forward b))) (label : Fin count) :
    (rank sourceSlope source label).val ≤ (rank targetSlope target (labels.forward label)).val := by
  let image := (precedingLabels sourceSlope source label).map labels.forward
  have unique : image.Nodup :=
    Nodup.nodup_map_of_injective labels.forward_injective (preceding_nodup sourceSlope source label)
  have included (index : Fin count) (member : index ∈ image) :
      index ∈ precedingLabels targetSlope target (labels.forward label) := by
    obtain ⟨original, prior, same⟩ := Map.mem_map.mp member
    exact same ▸ mem_precedingLabels.mpr (preserves original label (mem_precedingLabels.mp prior))
  have bounded := Nodup.nodup_length_le_of_mem unique
    (preceding_nodup targetSlope target (labels.forward label)) included
  unfold image at bounded
  rw [Map.length_map] at bounded
  exact (rank_val sourceSlope source label).le.trans (bounded.trans_eq
    (rank_val targetSlope target (labels.forward label)).symm)

/-- An exact comparison of two projected orders transports all original ordinal ranks.

The same label bijection maps each of the two original predecessor lists
into the other. Both finite length comparisons use its actual inverse.
-/
public theorem rank_transport {sourceSlope targetSlope : Rational} {source target : Fin count → Box}
    (labels : Bijection count count)
    (ordered : ∀ a b, Before sourceSlope (source a) (source b) ↔
      Before targetSlope (target (labels.forward a)) (target (labels.forward b))) (label : Fin count) :
    rank targetSlope target (labels.forward label) = rank sourceSlope source label := by
  apply Fin.ext
  have forward := rank_map_le labels (fun a b => (ordered a b).mp) label
  have inverse (a b : Fin count) (before : Before targetSlope (target a) (target b)) :
      Before sourceSlope (source (labels.reverse.forward a)) (source (labels.reverse.forward b)) := by
    rw [Bijection.reverse_forward, Bijection.reverse_forward]
    apply (ordered (labels.backward a) (labels.backward b)).mpr
    rw [labels.forward_backward, labels.forward_backward]
    exact before
  have backward := rank_map_le labels.reverse inverse (labels.forward label)
  rw [Bijection.reverse_forward, labels.backward_forward] at backward
  exact Nat.le_antisymm backward forward

end Purelib.Geometry.Rational.Box.Rotation
