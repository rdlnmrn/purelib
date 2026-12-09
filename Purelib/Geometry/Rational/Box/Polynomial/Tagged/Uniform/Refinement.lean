module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Grid
public import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Data.Fin
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Blocks
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Reverse
import Purelib.Data.Nat.Multiplication
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Algebra.NatCast
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-! # Ordered indices for refinement of the original uniform mesh -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Fin
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Approximation.Rational.Grid

/-- The fine segment at an original coarse index and its bounded offset.

The natural index is the row-major position in the coarse and offset table.
The cast retains that value while identifying the product of dyadic counts
with the count at the combined depth. -/
@[expose] def refinedIndex (depth extra : Nat) (coarse : Fin (2 ^ depth))
    (offset : Fin (2 ^ extra)) : Fin (2 ^ (depth + extra)) :=
  Fin.cast (Nat.pow_add 2 depth extra).symm (block coarse offset)

/-- The refined index reads back the original coarse and offset coordinates. -/
theorem refinedIndex_val (depth extra : Nat) (coarse : Fin (2 ^ depth))
    (offset : Fin (2 ^ extra)) :
    (refinedIndex depth extra coarse offset).val = coarse.val * 2 ^ extra + offset.val := rfl

/-- A fine node is the affine interpolation of its original coarse segment.

The supplied index equation retains the actual fine and coarse indices. The
offset may include either endpoint of the original subdivided segment.
-/
theorem node_refined_affine (depth extra : Nat) (coarse : Fin (2 ^ depth))
    (offset : Fin (2 ^ extra + 1)) (fine : Fin (2 ^ (depth + extra) + 1))
    (index : fine.val = coarse.val * 2 ^ extra + offset.val) :
    Unit.node (2 ^ (depth + extra)) fine =
      (1 - Unit.node (2 ^ extra) offset) * Unit.node (2 ^ depth) coarse.castSucc +
        Unit.node (2 ^ extra) offset * Unit.node (2 ^ depth) coarse.succ := by
  let n := 2 ^ depth
  let m := 2 ^ extra
  have hn : 0 < n := Nat.pow_pos (by decide)
  have hm : 0 < m := Nat.pow_pos (by decide)
  have hnm : 0 < 2 ^ (depth + extra) := Nat.pow_pos (by decide)
  have hnonzero : (((2 ^ (depth + extra) : Nat) : Rational)) ≠ 0 :=
    (Fraction.Cast.Order.natCast_pos_direct hnm).ne'
  have hc := Unit.node_scaled hn coarse.castSucc
  have hs := Unit.node_scaled hn coarse.succ
  have ho := Unit.node_scaled hm offset
  apply Fraction.Field.mul_right_cancel_of_ne hnonzero
  rw [Unit.node_scaled hnm fine, index, Nat.pow_add,
    Purelib.Algebra.NatCast.add, Purelib.Algebra.NatCast.mul,
    Purelib.Algebra.NatCast.mul]
  change (coarse.val : Rational) * (m : Rational) + (offset.val : Rational) =
    ((1 - Unit.node m offset) * Unit.node n coarse.castSucc +
      Unit.node m offset * Unit.node n coarse.succ) * ((n : Rational) * (m : Rational))
  change Unit.node n coarse.castSucc * (n : Rational) = (coarse.val : Rational) at hc
  change Unit.node n coarse.succ * (n : Rational) = ((coarse.val + 1 : Nat) : Rational) at hs
  rw [Purelib.Algebra.NatCast.add] at hs
  have gap : Unit.node n coarse.succ * (n : Rational) -
      Unit.node n coarse.castSucc * (n : Rational) = 1 := by
    rw [hs, hc]
    ring1
  rw [← hc, ← ho]
  calc
    _ = (Unit.node n coarse.castSucc * (n : Rational)) * (m : Rational) +
        Unit.node m offset * (m : Rational) := by ring1
    _ = (Unit.node n coarse.castSucc * (n : Rational)) * (m : Rational) +
        Unit.node m offset * (m : Rational) *
          (Unit.node n coarse.succ * (n : Rational) -
            Unit.node n coarse.castSucc * (n : Rational)) := by rw [gap]; ring1
    _ = _ := by ring1

/-- Both original fine-segment endpoints have the corresponding affine coarse coordinates. -/
theorem refinedIndex_node_endpoints (depth extra : Nat) (coarse : Fin (2 ^ depth))
    (offset : Fin (2 ^ extra)) :
    let fine := refinedIndex depth extra coarse offset
    Unit.node (2 ^ (depth + extra)) fine.castSucc =
        (1 - Unit.node (2 ^ extra) offset.castSucc) * Unit.node (2 ^ depth) coarse.castSucc +
          Unit.node (2 ^ extra) offset.castSucc * Unit.node (2 ^ depth) coarse.succ ∧
      Unit.node (2 ^ (depth + extra)) fine.succ =
        (1 - Unit.node (2 ^ extra) offset.succ) * Unit.node (2 ^ depth) coarse.castSucc +
          Unit.node (2 ^ extra) offset.succ * Unit.node (2 ^ depth) coarse.succ := by
  constructor
  · exact node_refined_affine depth extra coarse offset.castSucc _ rfl
  · exact node_refined_affine depth extra coarse offset.succ _ (by
      change coarse.val * 2 ^ extra + offset.val + 1 =
        coarse.val * 2 ^ extra + (offset.val + 1)
      exact Nat.add_assoc _ _ _)

/-- Recover the original coarse coordinate of a fine index by division. -/
@[expose] def refinedCoarse (depth extra : Nat) (index : Fin (2 ^ (depth + extra))) : Fin (2 ^ depth) :=
  divNat (Fin.cast (Nat.pow_add 2 depth extra) index)

/-- Recover the original fine offset by remainder. -/
@[expose] def refinedOffset (depth extra : Nat) (index : Fin (2 ^ (depth + extra))) : Fin (2 ^ extra) :=
  modNat (Fin.cast (Nat.pow_add 2 depth extra) index)

/-- Division recovers the original coarse coordinate. -/
theorem refinedCoarse_index (depth extra : Nat) (coarse : Fin (2 ^ depth))
    (offset : Fin (2 ^ extra)) : refinedCoarse depth extra (refinedIndex depth extra coarse offset) = coarse := by
  apply Fin.ext
  exact Product.Code.div_code coarse.val offset

/-- Remainder recovers the original fine offset. -/
theorem refinedOffset_index (depth extra : Nat) (coarse : Fin (2 ^ depth))
    (offset : Fin (2 ^ extra)) : refinedOffset depth extra (refinedIndex depth extra coarse offset) = offset := by
  apply Fin.ext
  exact Product.Code.mod_code coarse.val offset

/-- Recovering both coordinates and re-encoding gives the same original fine index. -/
theorem refinedIndex_decode (depth extra : Nat) (index : Fin (2 ^ (depth + extra))) :
    refinedIndex depth extra (refinedCoarse depth extra index) (refinedOffset depth extra index) = index := by
  apply Fin.ext
  let coded := Fin.cast (Nat.pow_add 2 depth extra) index
  exact (congrArg (fun value => value + (modNat coded).val)
    (Nat.mul_comm (divNat coded).val (2 ^ extra))).trans
      (congrArg Fin.val (mkDivMod_divNat_modNat coded))

/-- The ordered table preserves the original coarse and offset enumeration. -/
@[expose] def refinedIndices (depth extra : Nat) : List (Fin (2 ^ (depth + extra))) :=
  (List.ofFn fun coarse : Fin (2 ^ depth) =>
    List.ofFn fun offset : Fin (2 ^ extra) => refinedIndex depth extra coarse offset).flatten

/-- Flattening the original rows gives exactly the increasing fine-index table. -/
theorem refinedIndices_eq (depth extra : Nat) :
    refinedIndices depth extra = List.ofFn (fun index : Fin (2 ^ (depth + extra)) => index) := by
  let values : Fin (2 ^ depth * 2 ^ extra) → Fin (2 ^ (depth + extra)) :=
    fun index => Fin.cast (Nat.pow_add 2 depth extra).symm index
  have rows := OfFn.Basic.ofFn_blocks values
  have sameRows : (List.ofFn (fun coarse : Fin (2 ^ depth) =>
      List.ofFn (fun offset : Fin (2 ^ extra) => values (block coarse offset)))).flatten =
      refinedIndices depth extra := rfl
  have sameFine : List.ofFn values =
      List.ofFn (fun index : Fin (2 ^ (depth + extra)) => index) := by
    apply OfFn.Basic.ofFn_congr_size (Nat.pow_add 2 depth extra).symm
    intro first second equal
    exact Fin.ext equal
  exact sameRows.symm.trans (rows.symm.trans sameFine)

/-- Every fine segment occurs exactly once in the ordered flattening. -/
theorem refinedIndices_nodup (depth extra : Nat) : (refinedIndices depth extra).Nodup := by
  rw [refinedIndices_eq]
  exact OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal)

/-- Every bounded fine segment occurs in the ordered flattening. -/
theorem refinedIndex_mem (depth extra : Nat) (index : Fin (2 ^ (depth + extra))) :
    index ∈ refinedIndices depth extra := by
  rw [refinedIndices_eq]
  exact (OfFn.Basic.mem_ofFn).mpr ⟨index, rfl⟩

/-- Reversing the ordered flattening reads every fine index in descending order. -/
theorem refinedIndices_reverse (depth extra : Nat) :
    (refinedIndices depth extra).reverse =
      List.ofFn (fun index : Fin (2 ^ (depth + extra)) => index.rev) := by
  let entries := List.ofFn (fun index : Fin (2 ^ (depth + extra)) => index)
  have size : entries.length = 2 ^ (depth + extra) := OfFn.Basic.length_ofFn
  have reverseSize : entries.reverse.length = 2 ^ (depth + extra) :=
    (Reverse.length_reverse entries).trans size
  have table : List.ofFn (fun index : Fin entries.reverse.length =>
      entries.reverse[index.val]'index.isLt) =
      List.ofFn (fun index : Fin (2 ^ (depth + extra)) => index.rev) := by
    apply OfFn.Basic.ofFn_congr_size reverseSize
    intro first second equal
    have bound : first.val < entries.length := size.symm ▸ (equal.symm ▸ second.isLt)
    have originalBound : entries.length - (first.val + 1) < entries.length :=
      Nat.sub_lt (Nat.zero_lt_of_lt bound) (Nat.succ_pos _)
    have reading := Reverse.getElem_reverse entries first.val bound first.isLt originalBound
    have indexed := OfFn.Basic.getElem_ofFn (fun index : Fin (2 ^ (depth + extra)) => index)
      (⟨entries.length - (first.val + 1),
        Nat.lt_of_lt_of_le originalBound (Nat.le_of_eq size)⟩ : Fin (2 ^ (depth + extra))) originalBound
    apply reading.trans
    apply indexed.trans
    apply Fin.ext
    change entries.length - (first.val + 1) = 2 ^ (depth + extra) - (second.val + 1)
    rw [size, equal]
  have materialized := OfFn.Basic.ofFn_getElem entries.reverse
  rw [refinedIndices_eq]
  exact materialized.symm.trans table

/-- The original right-edge fine sample at the retained pair of indices. -/
@[expose] def refinedOuterSample (box : Box) (depth extra : Nat)
    (coarse : Fin (2 ^ depth)) (offset : Fin (2 ^ extra))
    (source : Canonical → Rational) : Sample source :=
  outerSample box (depth + extra) (refinedIndex depth extra coarse offset) source

/-- The fine right-edge sample belongs to the original fine uniform mesh. -/
theorem refinedOuterSample_mem (box : Box) (depth extra : Nat)
    (coarse : Fin (2 ^ depth)) (offset : Fin (2 ^ extra))
    (source : Canonical → Rational) :
    refinedOuterSample box depth extra coarse offset source ∈
      (uniform box (depth + extra)).samples source :=
  outerSample_mem box (depth + extra) _ source

/-- The original fine grid sample at the retained vertical pair and horizontal index. -/
@[expose] def refinedGridSample (box : Box) (depth extra : Nat)
    (horizontal : Fin (2 ^ (depth + extra))) (coarse : Fin (2 ^ depth))
    (offset : Fin (2 ^ extra)) (source : Canonical → Rational) : Sample source :=
  gridSample box (depth + extra) horizontal (refinedIndex depth extra coarse offset) source

/-- The indexed grid sample belongs to the original fine uniform mesh. -/
theorem refinedGridSample_mem (box : Box) (depth extra : Nat)
    (horizontal : Fin (2 ^ (depth + extra))) (coarse : Fin (2 ^ depth))
    (offset : Fin (2 ^ extra)) (source : Canonical → Rational) :
    refinedGridSample box depth extra horizontal coarse offset source ∈
      (uniform box (depth + extra)).samples source :=
  gridSample_mem box (depth + extra) horizontal _ source

/-- Reverse traversal uses the same fine segment with its endpoints exchanged. -/
@[expose] def reversedRefinedIndex (depth extra : Nat) (coarse : Fin (2 ^ depth))
    (offset : Fin (2 ^ extra)) : Fin (2 ^ (depth + extra)) :=
  (refinedIndex depth extra coarse offset).rev

/-- Reversal counts fine segments down from the final original index. -/
theorem reversedRefinedIndex_val (depth extra : Nat) (coarse : Fin (2 ^ depth))
    (offset : Fin (2 ^ extra)) :
    (reversedRefinedIndex depth extra coarse offset).val =
      2 ^ (depth + extra) - (coarse.val * 2 ^ extra + offset.val + 1) := rfl

/-- Reversing both original coordinates reverses the fine row-major index. -/
theorem refinedIndex_reverse (depth extra : Nat) (coarse : Fin (2 ^ depth))
    (offset : Fin (2 ^ extra)) :
    refinedIndex depth extra coarse.rev offset.rev = reversedRefinedIndex depth extra coarse offset := by
  apply Fin.ext
  change coarse.rev.val * 2 ^ extra + offset.rev.val =
    2 ^ (depth + extra) - (coarse.val * 2 ^ extra + offset.val + 1)
  have coarseSum : coarse.rev.val + coarse.val + 1 = 2 ^ depth := by
    change 2 ^ depth - (coarse.val + 1) + coarse.val + 1 = 2 ^ depth
    have bound := coarse.isLt
    omega0
  have offsetSum : offset.rev.val + offset.val + 1 = 2 ^ extra := by
    change 2 ^ extra - (offset.val + 1) + offset.val + 1 = 2 ^ extra
    have bound := offset.isLt
    omega0
  have product := congrArg (fun value : Nat => value * 2 ^ extra) coarseSum
  rw [Purelib.Data.Nat.Multiplication.right_distrib,
    Purelib.Data.Nat.Multiplication.right_distrib, Nat.one_mul] at product
  rw [Nat.pow_add]
  omega0

/-- The oriented endpoints of an original unit-box outer sample are the indexed nodes. -/
theorem refinedOuterSample_endpoints (depth extra : Nat) (coarse : Fin (2 ^ depth))
    (offset : Fin (2 ^ extra)) (source : Canonical → Rational) :
    let index := refinedIndex depth extra coarse offset
    let sample := refinedOuterSample Box.unit depth extra coarse offset source
    sample.box.yLower = Purelib.Approximation.Rational.Grid.Unit.node (2 ^ (depth + extra)) index.castSucc ∧
    sample.box.yUpper = Purelib.Approximation.Rational.Grid.Unit.node (2 ^ (depth + extra)) index.succ :=
  outerSample_unit_vertical (depth + extra) _ source

/-- Reversing orientation exchanges the original sample's two node endpoints. -/
theorem reversedOuterSample_endpoints (depth extra : Nat) (coarse : Fin (2 ^ depth))
    (offset : Fin (2 ^ extra)) (source : Canonical → Rational) :
    let index := reversedRefinedIndex depth extra coarse offset
    let sample := outerSample Box.unit (depth + extra) index source
    sample.box.yUpper = Purelib.Approximation.Rational.Grid.Unit.node (2 ^ (depth + extra)) index.succ ∧
    sample.box.yLower = Purelib.Approximation.Rational.Grid.Unit.node (2 ^ (depth + extra)) index.castSucc := by
  have endpoints := outerSample_unit_vertical (depth + extra)
    (reversedRefinedIndex depth extra coarse offset) source
  exact ⟨endpoints.2, endpoints.1⟩

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

end
