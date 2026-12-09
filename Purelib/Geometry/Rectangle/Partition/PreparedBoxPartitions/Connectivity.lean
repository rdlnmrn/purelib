module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Reverse
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Data.Fin

/-! # Connectivity of the original dyadic leaf pairs -/

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

open Purelib.Data.Fin (block divNat modNat mkDivMod_divNat_modNat)
open Purelib.Data.List

/-- Quotient and remainder identify the two original indices of a row-major block. -/
private theorem block_read {rows width : Nat} (leaf : Fin (rows * width)) :
    block (divNat leaf) (modNat leaf) = leaf := by
  apply Fin.ext
  change (divNat leaf).val * width + (modNat leaf).val = leaf.val
  rewrite [Nat.mul_comm (divNat leaf).val width]
  exact congrArg Fin.val (mkDivMod_divNat_modNat leaf)

/-- A zip of two nonempty words contains their paired heads. -/
private theorem zip_member {α β : Type} (left : List α) (right : List β)
    (leftPositive : 0 < left.length) (rightPositive : 0 < right.length) :
    ∃ pair, pair ∈ left.zip right := by
  cases left with
  | nil => exact (Nat.not_lt_zero _ leftPositive).elim
  | cons head tail =>
    cases right with
    | nil => exact (Nat.not_lt_zero _ rightPositive).elim
    | cons other rest => exact ⟨(head, other), List.Mem.head _⟩

/-- A property propagated in both directions along the original internal side pairs reaches every leaf.

The four actual child pair words propagate within each quadrant. The
retained lower vertical and both horizontal interfaces connect all four
quadrants using entries of the same pair word.
-/
public theorem decomposeSides_connected (depth : Nat)
    (holds : Fin (decomposeSides depth).width → Prop)
    (cross : ∀ pair ∈ (decomposeSides depth).pairs, holds pair.1.1 ↔ holds pair.2.1)
    (start : Fin (decomposeSides depth).width) (initial : holds start) :
    ∀ finish, holds finish := by
  induction depth with
  | zero =>
    intro finish
    have same : start = finish := Fin.ext
      ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ start.isLt)).trans
        (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ finish.isLt)).symm)
    exact same ▸ initial
  | succ depth retained =>
    let lower := decomposeSides depth
    let width := lower.width
    let join := (joinSideBanks width lower.sides lower.pairs).2
    change Fin (4 * width) → Prop at holds
    change ∀ pair ∈ join, holds pair.1.1 ↔ holds pair.2.1 at cross
    have left {α : Type} {entry : α} {first last : List α} (member : entry ∈ first) :
        entry ∈ first ++ last := Membership.mem_append.mpr (.inl member)
    have right {α : Type} {entry : α} {first last : List α} (member : entry ∈ last) :
        entry ∈ first ++ last := Membership.mem_append.mpr (.inr member)
    have inherited (quadrant : Fin 4) (pair : SideOccurrence width × SideOccurrence width)
        (member : pair ∈ lower.pairs) :
        (blockSide width quadrant pair.1, blockSide width quadrant pair.2) ∈ join := by
      let embed (q : Fin 4) (p : SideOccurrence width × SideOccurrence width) :=
        (blockSide width q p.1, blockSide width q p.2)
      have mapped (q : Fin 4) := (Map.mem_map (function := embed q)).mpr ⟨pair, member, rfl⟩
      have inside : embed quadrant pair ∈
          lower.pairs.map (embed 0) ++ lower.pairs.map (embed 1) ++
            lower.pairs.map (embed 2) ++ lower.pairs.map (embed 3) := by
        refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)))) quadrant
        · exact left (left (left (mapped 0)))
        · exact left (left (right (mapped 1)))
        · exact left (right (mapped 2))
        · exact right (mapped 3)
      exact left (left (left (left inside)))
    have child (q : Fin 4) (code : Fin width) (startInChild : holds (block q code)) (target : Fin width) :
        holds (block q target) :=
      retained (fun leaf => holds (block q leaf)) (fun pair member => cross _ (inherited q pair member))
        code startInChild target
    have positive (side : Fin 4) : 0 < (lower.sides side).length :=
      (decomposeSides_length depth side).symm ▸
        Nat.pow_pos (by decide : 0 < 2)
    have reversePositive (side : Fin 4) : 0 < (lower.sides side).reverse.length :=
      (Reverse.length_reverse (lower.sides side)).symm ▸ positive side
    obtain ⟨vertical, verticalMember⟩ :=
      zip_member (lower.sides 1) (lower.sides 3).reverse (positive 1) (reversePositive 3)
    obtain ⟨horizontal, horizontalMember⟩ :=
      zip_member (lower.sides 2) (lower.sides 0).reverse (positive 2) (reversePositive 0)
    have cross01 : holds (block (0 : Fin 4) vertical.1) ↔ holds (block (1 : Fin 4) vertical.2) := by
      apply cross (((block (0 : Fin 4) vertical.1), 1), ((block (1 : Fin 4) vertical.2), 3))
      exact left (left (left (right (Map.mem_map.mpr ⟨vertical, verticalMember, rfl⟩))))
    have cross02 : holds (block (0 : Fin 4) horizontal.1) ↔ holds (block (2 : Fin 4) horizontal.2) := by
      apply cross (((block (0 : Fin 4) horizontal.1), 2), ((block (2 : Fin 4) horizontal.2), 0))
      exact left (right (Map.mem_map.mpr ⟨horizontal, horizontalMember, rfl⟩))
    have cross13 : holds (block (1 : Fin 4) horizontal.1) ↔ holds (block (3 : Fin 4) horizontal.2) := by
      apply cross (((block (1 : Fin 4) horizontal.1), 2), ((block (3 : Fin 4) horizontal.2), 0))
      exact right (Map.mem_map.mpr ⟨horizontal, horizontalMember, rfl⟩)
    have across (q : Fin 4) (code : Fin width) : holds (block q code) → holds (block (0 : Fin 4) vertical.1) := by
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)))) q
      · exact fun reached => child 0 code reached vertical.1
      · exact fun reached => cross01.mpr (child 1 code reached vertical.2)
      · exact fun reached => child 0 horizontal.1 (cross02.mpr (child 2 code reached horizontal.2)) vertical.1
      · exact fun reached => cross01.mpr
          (child 1 horizontal.1 (cross13.mpr (child 3 code reached horizontal.2)) vertical.2)
    change Fin (4 * width) at start
    have initialBlock : holds (block (divNat start) (modNat start)) := (block_read start).symm ▸ initial
    have initial0 := across (divNat start) (modNat start) initialBlock
    have start0 := child 0 vertical.1 initial0
    have start1 := child 1 vertical.2 (cross01.mp initial0)
    have start2 := child 2 horizontal.2 (cross02.mp (start0 horizontal.1))
    have start3 := child 3 horizontal.2 (cross13.mp (start1 horizontal.1))
    have every (q : Fin 4) (code : Fin width) : holds (block q code) := by
      exact Fin.cases (start0 code) (Fin.cases (start1 code) (Fin.cases (start2 code)
        (Fin.cases (start3 code) (fun impossible => nomatch impossible)))) q
    intro finish
    change Fin (4 * width) at finish
    exact (block_read finish) ▸ every (divNat finish) (modNat finish)

end Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
