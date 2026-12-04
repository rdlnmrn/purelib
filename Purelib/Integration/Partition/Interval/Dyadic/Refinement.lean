module

public import Purelib.Integration.Partition.Interval.Dyadic
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.Flatten.Occurrence
import Purelib.Data.List.Map
import Purelib.Data.List.Prefix.Take

/-! # Ordered indices of the actual dyadic descendants -/

namespace Purelib.Integration.Partition.Interval

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_cast sumFin_product sumFin_congr sumFin_mul_right)
open Purelib.Data.Fin (divNat modNat divNat_mkDivMod mkDivMod_divNat_modNat)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection (parts parts_add parts_split parts_subset parts_width leftHalf rightHalf)

/-- The original interval bisection retains exactly the finite binary word count. -/
public theorem parts_count (span : Bounds) (depth : Nat) : (parts depth span).length = 2 ^ depth := by
  induction depth generalizing span with
  | zero => rfl
  | succ depth retained =>
    rw [parts_split, Append.length_append, retained (leftHalf span), retained (rightHalf span), Nat.pow_succ,
      Nat.mul_two]

/-- The actual endpoint partition has the original binary word count. -/
public theorem dyadic_count (span : Bounds) (depth : Nat) : (dyadic span depth).length = 2 ^ depth := by
  change ((parts depth span).map _).length = 2 ^ depth
  rw [Map.length_map, parts_count]

/-- Read the original closed dyadic part at its index. -/
@[expose] public def dyadicPart (span : Bounds) (depth : Nat) (index : Fin (2 ^ depth)) : Bounds :=
  (parts depth span).get (Fin.cast (parts_count span depth).symm index)

/-- Read the original endpoint cell at the same dyadic index. -/
public def dyadicCell (span : Bounds) (depth : Nat) (index : Fin (2 ^ depth)) : Interval :=
  (dyadic span depth).get (Fin.cast (dyadic_count span depth).symm index)

/-- The indexed endpoint cell reads the exact original list occurrence. -/
public theorem dyadicCell_get (span : Bounds) (depth : Nat) (index : Fin (2 ^ depth)) :
    dyadicCell span depth index = (dyadic span depth).get (Fin.cast (dyadic_count span depth).symm index) := (rfl)

/-- The indexed closed interval is among the original bisection parts. -/
public theorem dyadicPart_mem (span : Bounds) (depth : Nat) (index : Fin (2 ^ depth)) :
    dyadicPart span depth index ∈ parts depth span :=
  List.getElem_mem (Fin.cast (parts_count span depth).symm index).isLt

/-- The indexed closed interval is contained in the same original span. -/
public theorem dyadicPart_refines (span : Bounds) (depth : Nat) (index : Fin (2 ^ depth)) :
    (dyadicPart span depth index).Refines span := by
  let chosen := dyadicPart span depth index
  have contained {time} (inside : chosen.Contains time) :=
    parts_subset depth span (dyadicPart_mem span depth index) inside
  exact ⟨(contained (time := chosen.lower) ⟨le_rfl, chosen.valid⟩).1,
    (contained (time := chosen.upper) ⟨chosen.valid, le_rfl⟩).2⟩

/-- Both indexed partitions read the same original ordered endpoints. -/
public theorem dyadicCell_eq_part (span : Bounds) (depth : Nat) (index : Fin (2 ^ depth)) :
    let part := dyadicPart span depth index
    dyadicCell span depth index = ⟨part.lower, part.upper⟩ := by
  unfold dyadicCell dyadicPart dyadic
  exact Map.getElem_map _ _ index.val (Fin.cast (parts_count span depth).symm index).isLt
    (Fin.cast (dyadic_count span depth).symm index).isLt

/-- Every original closed dyadic part has the displayed width at its actual depth. -/
public theorem dyadicPart_width (span : Bounds) (depth : Nat) (index : Fin (2 ^ depth)) :
    (dyadicPart span depth index).width = span.width * (1 / 2 : Rational) ^ depth :=
  parts_width depth span (dyadicPart_mem span depth index)

/-- The signed endpoint weight is the width of the same original closed part. -/
public theorem dyadicCell_signedLength (span : Bounds) (depth : Nat) (index : Fin (2 ^ depth)) :
    (dyadicCell span depth index).signedLength = (dyadicPart span depth index).width := by
  rw [dyadicCell_eq_part]
  rfl

/-- The original cell's midpoint belongs to the same closed dyadic part. -/
public theorem dyadicCell_midpoint_inside (span : Bounds) (depth : Nat) (index : Fin (2 ^ depth)) :
    (dyadicPart span depth index).Contains (dyadicCell span depth index).midpoint := by
  rw [dyadicCell_eq_part]
  exact (Interval.mk _ _).midpoint_bounds (dyadicPart span depth index).valid

/-- The actual refined index appends the original descendant offset after the original parent coordinate. -/
public abbrev dyadicChildIndex (depth extra : Nat) (parent : Fin (2 ^ depth))
    (child : Fin (2 ^ extra)) : Fin (2 ^ (depth + extra)) :=
  Fin.cast (Nat.pow_add 2 depth extra).symm (Fin.mkDivMod parent child)

/-- The original coarse occurrence of a given bounded fine index. -/
public def dyadicParent (depth extra : Nat) (fine : Fin (2 ^ (depth + extra))) : Fin (2 ^ depth) :=
  divNat (leftSize := 2 ^ depth) (rightSize := 2 ^ extra) (Fin.cast (Nat.pow_add 2 depth extra) fine)

/-- The original offset within the coarse occurrence of a given bounded fine index. -/
public def dyadicOffset (depth extra : Nat) (fine : Fin (2 ^ (depth + extra))) : Fin (2 ^ extra) :=
  modNat (leftSize := 2 ^ depth) (rightSize := 2 ^ extra) (Fin.cast (Nat.pow_add 2 depth extra) fine)

/-- Recovering the original parent index of a packed child returns its same coarse occurrence. -/
public theorem dyadicParent_child (depth extra : Nat) (parent : Fin (2 ^ depth)) (child : Fin (2 ^ extra)) :
    dyadicParent depth extra (dyadicChildIndex depth extra parent child) = parent :=
  divNat_mkDivMod parent child

/-- The original parent and offset reassemble their exact fine occurrence. -/
public theorem dyadicChild_parent_offset (depth extra : Nat) (fine : Fin (2 ^ (depth + extra))) :
    dyadicChildIndex depth extra (dyadicParent depth extra fine) (dyadicOffset depth extra fine) = fine := by
  apply Fin.ext
  have retained := mkDivMod_divNat_modNat (leftSize := 2 ^ depth) (rightSize := 2 ^ extra)
    (Fin.cast (Nat.pow_add 2 depth extra) fine)
  exact congrArg (fun index : Fin (2 ^ depth * 2 ^ extra) => index.val) retained

/-- The original flattened fixed-width rows retain each actual pair of ordered indices. -/
private theorem flatMap_get {A B : Type} (items : List A) (fiber : A → List B) (count : Nat)
    (uniform : ∀ item, (fiber item).length = count) (row : Fin items.length) (column : Fin count)
    (packed : Nat) (within : packed < (items.flatMap fiber).length)
    (index_eq : packed = row.val * count + column.val) :
    (items.flatMap fiber)[packed]'within =
      (fiber (items.get row))[column.val]'((uniform _).symm ▸ column.isLt) := by
  let blocks := items.map fiber
  let rowIndex : Fin blocks.length := ⟨row.val, (Map.length_map fiber items).symm ▸ row.isLt⟩
  have original := Map.getElem_map fiber items row.val row.isLt rowIndex.isLt
  have colBound : column.val < (fiber (items.get row)).length := (uniform _).symm ▸ column.isLt
  let block := blocks[rowIndex.val]'rowIndex.isLt
  let columnIndex : Fin block.length :=
    ⟨column.val, Eq.mp (congrArg (fun row => column.val < row.length) original.symm) colBound⟩
  let found := Flatten.position blocks rowIndex columnIndex
  have prefixLength : (blocks.take row.val).flatten.length = row.val * count := by
    unfold blocks
    rw [← Map.map_take, ← Flatten.flatMap_eq,
      Flatten.flatMap_length_of_constant _ _ count (fun item _ => uniform item),
      Prefix.Take.length_take_of_le row.isLt.le]
  have address := found.property.2
  change found.val.val = (blocks.take row.val).flatten.length + column.val at address
  have same := index_eq.trans (address.trans (congrArg (· + column.val) prefixLength)).symm
  exact (getElem_congr (Flatten.flatMap_eq items fiber) same within).trans
    (found.property.1.trans (getElem_congr original rfl columnIndex.isLt))

/-- The packed fine index reads the same actual closed part within its original coarse parent. -/
public theorem dyadicPart_child (span : Bounds) (depth extra : Nat) (parent : Fin (2 ^ depth))
    (child : Fin (2 ^ extra)) :
    dyadicPart span (depth + extra) (dyadicChildIndex depth extra parent child) =
      dyadicPart (dyadicPart span depth parent) extra child := by
  let row := Fin.cast (parts_count span depth).symm parent
  let packed := (dyadicChildIndex depth extra parent child).val
  have expansion := parts_add depth extra span
  have bounded : packed < (parts (depth + extra) span).length :=
    (parts_count span (depth + extra)).symm ▸ (dyadicChildIndex depth extra parent child).isLt
  have expanded : packed < ((parts depth span).flatMap (parts extra)).length := expansion ▸ bounded
  have offset : packed = row.val * 2 ^ extra + child.val :=
    congrArg (· + child.val) (Nat.mul_comm (2 ^ extra) parent.val)
  exact (getElem_congr expansion rfl bounded).trans
    (flatMap_get (parts depth span) (parts extra) (2 ^ extra) (fun item => parts_count item extra)
      row child packed expanded offset)

/-- A fine dyadic part is contained in the actual coarse parent of its packed index. -/
public theorem dyadicChild_refines (span : Bounds) (depth extra : Nat) (parent : Fin (2 ^ depth))
    (child : Fin (2 ^ extra)) :
    (dyadicPart span (depth + extra) (dyadicChildIndex depth extra parent child)).Refines
      (dyadicPart span depth parent) := by
  rw [dyadicPart_child]
  exact dyadicPart_refines (dyadicPart span depth parent) extra child

/-- Summing over the original finite endpoint index gives the chain's signed total length. -/
public theorem sumFin_intervalLength : ∀ cells : List Interval,
    sumFin (fun index : Fin cells.length => (cells.get index).signedLength) = lengthSum cells
  | [] => rfl
  | cell :: tail => by
    rw [sumFin_succ]
    change cell.signedLength + sumFin (fun index : Fin tail.length => (tail.get index).signedLength) =
      cell.signedLength + lengthSum tail
    rw [sumFin_intervalLength tail]

/-- The original indexed dyadic signed lengths telescope to the original span width. -/
public theorem sumFin_dyadicLength (span : Bounds) (depth : Nat) :
    sumFin (fun index => (dyadicCell span depth index).signedLength) = span.width := by
  exact (sumFin_cast (dyadic_count span depth).symm
    (fun index => ((dyadic span depth).get index).signedLength)).trans
    ((sumFin_intervalLength (dyadic span depth)).trans (dyadic_chain span depth).lengthSum)

/-- A finite dyadic sum can be regrouped by its exact ordered parent and offset indices. -/
public theorem sumFin_dyadicChildren (depth extra : Nat) (read : Fin (2 ^ (depth + extra)) → Rational) :
    sumFin read = sumFin (fun parent => sumFin (fun child => read (dyadicChildIndex depth extra parent child))) :=
  (sumFin_cast (Nat.pow_add 2 depth extra).symm read).symm.trans (sumFin_product _ _ _)

/-- Prolonging a coarse reading across its actual descendant weights preserves the signed sum. -/
public theorem sumFin_dyadicParent_reading (span : Bounds) (depth extra : Nat)
    (read : Fin (2 ^ depth) → Rational) :
    sumFin (fun fine => (dyadicCell span (depth + extra) fine).signedLength * read (dyadicParent depth extra fine)) =
      sumFin (fun parent => (dyadicCell span depth parent).signedLength * read parent) := by
  rw [sumFin_dyadicChildren depth extra]
  apply sumFin_congr
  intro parent
  let region := dyadicPart span depth parent
  have weights (child : Fin (2 ^ extra)) :
      (dyadicCell span (depth + extra) (dyadicChildIndex depth extra parent child)).signedLength =
        (dyadicCell region extra child).signedLength := by
    rw [dyadicCell_signedLength, dyadicCell_signedLength, dyadicPart_child]
  calc
    _ = sumFin (fun child => (dyadicCell region extra child).signedLength * read parent) :=
      sumFin_congr (fun child => by rw [dyadicParent_child depth extra, weights])
    _ = _ := by rw [sumFin_mul_right, sumFin_dyadicLength, dyadicCell_signedLength]

end Purelib.Integration.Partition.Interval
