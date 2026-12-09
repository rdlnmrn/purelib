module

public import Purelib.Data.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Consecutive indices of finite families

Each family retains its original natural size. Consecutive indices enumerate
the families in their displayed order, and decoding recovers both the original
family index and its bounded local index. Zero-sized families are skipped.
-/

public section

namespace Purelib.Data.Fin.Family

open Purelib.Data.Nat
open Purelib.Data.List

universe u

/-- Sum the sizes of the first displayed families in their original order. -/
@[expose] def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | count + 1, sizes => sizes 0 + total count (fun index => sizes (index + 1))

/-- A coordinate retains its original family index and bounded local index. -/
abbrev Coordinate (count : Nat) (sizes : Nat → Nat) :=
  (family : Fin count) × Fin (sizes family.val)

/-- Decode a consecutive finite index into its original family and local coordinate.

The first block has its retained original size. Later indices subtract that
size before decoding the remaining families; their original bounds certify
the subtraction and each recovered coordinate. -/
@[expose] def decode : (count : Nat) → (sizes : Nat → Nat) →
    Fin (total count sizes) → Coordinate count sizes
  | 0, _, index => Fin.elim0 index
  | count + 1, sizes, index =>
      if below : index.val < sizes 0 then
        ⟨⟨0, Nat.zero_lt_succ count⟩, ⟨index.val, below⟩⟩
      else
        let tail := decode count (fun family => sizes (family + 1))
          ⟨index.val - sizes 0, by
            have bound := index.isLt
            change index.val < sizes 0 + total count (fun family => sizes (family + 1)) at bound
            omega0⟩
        ⟨tail.1.succ, tail.2⟩

/-- Encode an original family coordinate as its consecutive finite index.

The first family retains its local index. Every following family is encoded
in the remaining range and shifted by the original first block's size. -/
@[expose] def encode : (count : Nat) → (sizes : Nat → Nat) →
    Coordinate count sizes → Fin (total count sizes)
  | 0, _, coordinate => Fin.elim0 coordinate.1
  | count + 1, sizes, coordinate =>
      casesDependent
        (motive := fun family : Fin (count + 1) => Fin (sizes family.val) → Fin (total (count + 1) sizes))
        (fun entry => Fin.castAdd (total count (fun family => sizes (family + 1))) entry)
        (fun family entry => Fin.natAdd (sizes 0)
          (encode count (fun family => sizes (family + 1)) ⟨family, entry⟩))
        coordinate.1 coordinate.2

/-- The first encoded block retains the original local index. -/
theorem encode_first (count : Nat) (sizes : Nat → Nat) (entry : Fin (sizes 0)) :
    encode (count + 1) sizes ⟨⟨0, Nat.zero_lt_succ count⟩, entry⟩ =
      Fin.castAdd (total count (fun family => sizes (family + 1))) entry := rfl

/-- A following encoded block shifts the same original tail coordinate. -/
theorem encode_succ (count : Nat) (sizes : Nat → Nat)
    (family : Fin count) (entry : Fin (sizes (family.val + 1))) :
    encode (count + 1) sizes ⟨family.succ, entry⟩ =
      Fin.natAdd (sizes 0) (encode count (fun family => sizes (family + 1)) ⟨family, entry⟩) := rfl

/-- Decoding the first block recovers the original bounded local coordinate. -/
theorem decode_first (count : Nat) (sizes : Nat → Nat) (entry : Fin (sizes 0)) :
    decode (count + 1) sizes (Fin.castAdd (total count (fun family => sizes (family + 1))) entry) =
      ⟨⟨0, Nat.zero_lt_succ count⟩, entry⟩ := by
  change (if below : entry.val < sizes 0 then
    (⟨⟨0, Nat.zero_lt_succ count⟩, ⟨entry.val, below⟩⟩ : Coordinate (count + 1) sizes) else _) = _
  rw [dite_eq_left entry.isLt]

/-- Decoding a shifted tail index retains its original tail family and local coordinate. -/
theorem decode_succ (count : Nat) (sizes : Nat → Nat)
    (index : Fin (total count (fun family => sizes (family + 1)))) :
    decode (count + 1) sizes (Fin.natAdd (sizes 0) index) =
      ⟨(decode count (fun family => sizes (family + 1)) index).1.succ,
        (decode count (fun family => sizes (family + 1)) index).2⟩ := by
  change (if below : sizes 0 + index.val < sizes 0 then _ else _) = _
  have notBelow : ¬sizes 0 + index.val < sizes 0 :=
    Nat.not_lt.mpr (Nat.le_add_right _ _)
  rw [dite_eq_right notBelow]
  let source : Fin (total count (fun family => sizes (family + 1))) :=
    ⟨sizes 0 + index.val - sizes 0, by
      have bound := index.isLt
      omega0⟩
  have same : source = index := by
    apply Fin.ext
    exact Subtraction.add_sub_cancel_left _ _
  change (⟨(decode count (fun family => sizes (family + 1)) source).1.succ,
    (decode count (fun family => sizes (family + 1)) source).2⟩ : Coordinate (count + 1) sizes) = _
  rw [same]

/-- Decoding an encoded coordinate recovers the same original family and local index. -/
theorem decode_encode : ∀ (count : Nat) (sizes : Nat → Nat) (coordinate : Coordinate count sizes),
    decode count sizes (encode count sizes coordinate) = coordinate
  | 0, _, coordinate => Fin.elim0 coordinate.1
  | count + 1, sizes, coordinate => by
      rcases coordinate with ⟨family, entry⟩
      refine cases_induction
        (motive := fun family : Fin (count + 1) => ∀ entry : Fin (sizes family.val),
          decode (count + 1) sizes (encode (count + 1) sizes ⟨family, entry⟩) = ⟨family, entry⟩)
        ?_ ?_ family entry
      · intro first
        rw [encode_first, decode_first]
      · intro prior entry
        rw [encode_succ, decode_succ]
        exact congrArg
          (fun original : Coordinate count (fun family => sizes (family + 1)) =>
            (⟨original.1.succ, original.2⟩ : Coordinate (count + 1) sizes))
          (decode_encode count (fun family => sizes (family + 1)) ⟨prior, entry⟩)

/-- Encoding a decoded consecutive index recovers that same original bounded index. -/
theorem encode_decode : ∀ (count : Nat) (sizes : Nat → Nat) (index : Fin (total count sizes)),
    encode count sizes (decode count sizes index) = index
  | 0, _, index => Fin.elim0 index
  | count + 1, sizes, index => by
      rcases addCases_split (leftSize := sizes 0)
          (rightSize := total count (fun family => sizes (family + 1))) index with
        ⟨first, equal⟩ | ⟨following, equal⟩
      · subst index
        rw [decode_first, encode_first]
      · subst index
        rw [decode_succ, encode_succ]
        exact congrArg (Fin.natAdd (sizes 0))
          (encode_decode count (fun family => sizes (family + 1)) following)

/-- Enumerating consecutive decoded indices retains every original family table in its original order.

Each family contributes precisely its bounded local entries, including empty
families. The equality compares the materialized lists directly and requires
no equality between indexing functions.
-/
theorem ofFn_decode {Alpha : Type u} : ∀ (count : Nat) (sizes : Nat → Nat)
    (entries : (family : Fin count) → Fin (sizes family.val) → Alpha),
    List.ofFn (fun index =>
      entries (decode count sizes index).1 (decode count sizes index).2) =
        (List.ofFn fun family => List.ofFn (entries family)).flatten
  | 0, _, _ => rfl
  | count + 1, sizes, entries => by
      let following := fun (family : Fin count) (index : Fin (sizes (family.val + 1))) =>
        entries family.succ index
      have first := OfFn.Basic.ofFn_congr fun index : Fin (sizes 0) =>
        congrArg (fun original : Coordinate (count + 1) sizes => entries original.1 original.2)
          (decode_first count sizes index)
      have last := OfFn.Basic.ofFn_congr
        fun index : Fin (total count (fun family => sizes (family + 1))) =>
          congrArg (fun original : Coordinate (count + 1) sizes => entries original.1 original.2)
            (decode_succ count sizes index)
      have split := OfFn.Basic.ofFn_add
        (function := fun index : Fin (sizes 0 + total count (fun family => sizes (family + 1))) =>
          entries (decode (count + 1) sizes index).1 (decode (count + 1) sizes index).2)
      exact (split.trans (congrArg₂ List.append first last)).trans
        ((congrArg (List.append (List.ofFn (entries 0)))
          (ofFn_decode count (fun family => sizes (family + 1)) following)).trans
            (congrArg List.flatten (OfFn.Basic.ofFn_succ
              (function := fun family : Fin (count + 1) => List.ofFn (entries family)))).symm)

set_option genInjectivity false in
/-- A consecutive index in finite families on their original mathematical parent.

The parent remains a nominal parameter. Coincidentally equal family sizes do
not identify indices belonging to distinct original parents. -/
structure Index {Parent : Type u} (parent : Parent) (count : Nat) (sizes : Nat → Nat) where
  /-- The bounded consecutive index across all the original family blocks. -/
  index : Fin (total count sizes)

constructive_injectivity Index

variable {Parent : Type u} {parent : Parent}

/-- Recover the original family and local coordinate of a retained consecutive index. -/
@[expose] def Index.coordinate {count : Nat} {sizes : Nat → Nat} (index : Index parent count sizes) :
    Coordinate count sizes := decode count sizes index.index

/-- Recover the original family of a retained consecutive index. -/
@[expose] def Index.family {count : Nat} {sizes : Nat → Nat} (index : Index parent count sizes) : Fin count :=
  index.coordinate.1

/-- Recover the bounded local index in that same retained original family. -/
@[expose] def Index.entry {count : Nat} {sizes : Nat → Nat} (index : Index parent count sizes) :
    Fin (sizes index.family.val) := index.coordinate.2

/-- Retain a supplied original family coordinate as its consecutive index. -/
@[expose] def Index.ofCoordinate {count : Nat} {sizes : Nat → Nat} (coordinate : Coordinate count sizes) :
    Index parent count sizes := ⟨encode count sizes coordinate⟩

/-- A retained coordinate constructor decodes to that same original coordinate. -/
theorem Index.coordinate_ofCoordinate {count : Nat} {sizes : Nat → Nat}
    (coordinate : Coordinate count sizes) : (ofCoordinate (parent := parent) coordinate).coordinate = coordinate :=
  decode_encode count sizes coordinate

/-- A coordinate constructor retains its original family index. -/
theorem Index.family_ofCoordinate {count : Nat} {sizes : Nat → Nat}
    (coordinate : Coordinate count sizes) : (ofCoordinate (parent := parent) coordinate).family = coordinate.1 :=
  congrArg Sigma.fst (coordinate_ofCoordinate (parent := parent) coordinate)

/-- A coordinate constructor retains the original local index value. -/
theorem Index.entry_ofCoordinate_val {count : Nat} {sizes : Nat → Nat}
    (coordinate : Coordinate count sizes) : (ofCoordinate (parent := parent) coordinate).entry.val = coordinate.2.val :=
  congrArg (fun original => original.2.val) (coordinate_ofCoordinate (parent := parent) coordinate)

/-- One-family decoding preserves the original single bounded coordinate. -/
theorem Index.coordinate_single {sizes : Nat → Nat} (index : Index parent 1 sizes) :
    index.coordinate = ⟨⟨0, Nat.zero_lt_succ 0⟩, index.index⟩ :=
  decode_first 0 sizes index.index

/-- A one-family index belongs to its only original family. -/
theorem Index.family_single {sizes : Nat → Nat} (index : Index parent 1 sizes) :
    index.family = ⟨0, Nat.zero_lt_succ 0⟩ :=
  congrArg Sigma.fst index.coordinate_single

/-- One-family local readback equals the original consecutive index value. -/
theorem Index.entry_single_val {sizes : Nat → Nat} (index : Index parent 1 sizes) :
    index.entry.val = index.index.val :=
  congrArg (fun original => original.2.val) index.coordinate_single

end Purelib.Data.Fin.Family
