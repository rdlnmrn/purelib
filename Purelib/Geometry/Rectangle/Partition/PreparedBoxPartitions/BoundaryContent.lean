module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Tactic.Ring

/-! # Content of the exact original dyadic boundary occurrences -/

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_ite_eq sumFin_zero)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum_eq_sum coordinateSum_map_const)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Content (boxContent boxContent_nonneg)

/-- A finite selected sum is paid by an occurrence list containing all selected indices. -/
private theorem selected_le_cover {count : Nat} (cover : List (Fin count)) (weight : Fin count → Rational)
    (nonnegative : ∀ i, 0 ≤ weight i) (selected : Fin count → Bool)
    (covered : ∀ i, selected i = true → i ∈ cover) :
    sumFin (fun i => if selected i then weight i else 0) ≤ (cover.map weight).sum := by
  induction cover generalizing selected with
  | nil =>
    have zero : sumFin (fun i => if selected i then weight i else 0) = 0 := by
      refine (sumFin_congr (fun i => ?_)).trans sumFin_zero
      exact ite_eq_right (fun present => List.not_mem_nil (covered i present))
    exact zero.trans_le (Basic.le_refl 0)
  | cons head rest previous =>
    let entry := fun i => if selected i then weight i else 0
    let retained := fun i => if i = head then false else selected i
    have restCovered (i : Fin count) (present : retained i = true) : i ∈ rest := by
      by_cases equal : i = head
      · unfold retained at present
        rw [ite_eq_left equal] at present
        exact (Bool.false_ne_true present).elim
      · unfold retained at present
        rw [ite_eq_right equal] at present
        rcases Membership.mem_cons.mp (covered i present) with same | member
        · exact (equal same).elim
        · exact member
    have split : sumFin entry =
        entry head + sumFin (fun i => if retained i then weight i else 0) := by
      calc
        _ = sumFin (fun i => (if i = head then entry i else 0) +
            (if retained i then weight i else 0)) := by
          apply sumFin_congr
          intro i
          by_cases equal : i = head
          · rw [ite_eq_left equal]
            have removed : retained i = false := ite_eq_left equal
            rw [ite_eq_right (fun present => Bool.false_ne_true (removed.symm.trans present))]
            ring1
          · rw [ite_eq_right equal]
            have kept : retained i = selected i := ite_eq_right equal
            rw [kept, Fraction.Field.zero_add]
        _ = _ := by rw [sumFin_add, sumFin_ite_eq]
    have headBound : entry head ≤ weight head := by
      unfold entry
      by_cases keep : selected head = true
      · rw [ite_eq_left keep]
      · rw [ite_eq_right keep]
        exact nonnegative head
    exact split.trans_le (Arithmetic.add_le_add_direct headBound (previous retained restCovered))

/-- The exact dyadic count cancels its own rational half power. -/
private theorem dyadic_count_mul_half (depth : Nat) :
    (((2 : Nat) ^ depth : Nat) : Rational) * (1 / 2 : Rational) ^ depth = 1 := by
  induction depth with
  | zero => decide +kernel
  | succ depth previous =>
    rw [pow_succ, Fraction.Cast.natCast_mul_direct, pow_succ]
    have two : ((2 : Nat) : Rational) = 2 := by decide +kernel
    rw [two]
    calc
      _ = ((((2 : Nat) ^ depth : Nat) : Rational) * (1 / 2 : Rational) ^ depth) * (2 * (1 / 2)) := by ring1
      _ = _ := by rw [previous]; decide +kernel

/-- The content of one actual oriented boundary word is the root content times the dyadic side fraction. -/
public theorem boundaryIndices_content (depth : Nat) (box : Box) (side : Fin 4) :
    ((boundaryIndices depth box side).map fun index => boxContent ((cells depth box).get index)).sum =
      boxContent box * (1 / 2 : Rational) ^ depth := by
  let halfPower := (1 / 2 : Rational) ^ depth
  let cellContent := boxContent box * halfPower * halfPower
  have constant (index : Fin (cells depth box).length) :
      boxContent ((cells depth box).get index) = cellContent := by
    have member : (cells depth box).get index ∈ cells depth box := List.getElem_mem index.isLt
    unfold cellContent boxContent
    rw [cells_widthX depth box member, cells_widthY depth box member]
    ring1
  calc
    _ = ((boundaryIndices depth box side).map fun _ => cellContent).sum :=
      Rat.Linear.sum_congr _ _ _ (fun index _ => constant index)
    _ = ((boundaryIndices depth box side).length : Rational) * cellContent :=
      (coordinateSum_eq_sum _).symm.trans (coordinateSum_map_const _ _)
    _ = _ := by
      rw [boundaryIndices_length]
      unfold cellContent
      calc
        _ = (boxContent box * halfPower) * ((((2 : Nat) ^ depth : Nat) : Rational) * halfPower) := by ring1
        _ = _ := by rw [dyadic_count_mul_half depth, Fraction.Field.mul_one_direct]

/-- Any selection covered by the four exact original boundary words has a dyadically shrinking content.

Corner occurrences may appear on more than one side. The selection
retains the original quadtree index once and pays it through the
boundary occurrences that already certify the physical side indexing.
-/
public theorem selectedContent_le_boundary (depth : Nat) (box : Box)
    (selected : Fin (cells depth box).length → Bool)
    (covered : ∀ index, selected index = true → ∃ side : Fin 4, index ∈ boundaryIndices depth box side) :
    sumFin (fun index => if selected index then boxContent ((cells depth box).get index) else 0) ≤
      4 * boxContent box * (1 / 2 : Rational) ^ depth := by
  let side := boundaryIndices depth box
  let cover := side 0 ++ (side 1 ++ (side 2 ++ side 3))
  let weight := fun index : Fin (cells depth box).length => boxContent ((cells depth box).get index)
  have present (index : Fin (cells depth box).length) (selectedIndex : selected index = true) : index ∈ cover := by
    obtain ⟨edge, member⟩ := covered index selectedIndex
    have edges : ∀ edge : Fin 4, edge = 0 ∨ edge = 1 ∨ edge = 2 ∨ edge = 3 := by decide +kernel
    unfold cover
    rcases edges edge with rfl | rfl | rfl | rfl
    · exact Membership.mem_append.mpr (.inl member)
    · exact Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inl member)))
    · exact Membership.mem_append.mpr
        (.inr (Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inl member)))))
    · exact Membership.mem_append.mpr
        (.inr (Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inr member)))))
  apply (selected_le_cover cover weight (fun _ => boxContent_nonneg _) selected present).trans_eq
  unfold cover side weight
  rw [Map.map_append, Map.map_append, Map.map_append,
    Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc,
    Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc,
    Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc,
    boundaryIndices_content, boundaryIndices_content, boundaryIndices_content, boundaryIndices_content]
  ring1

end Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
