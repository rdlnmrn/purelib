module

public import Purelib.Data.Fin.Family
import Purelib.Data.Nat.Addition

/-!
# Finite family blocks after a shared prefix

Each family retains the same shared prefix and its original local block.
The local block is embedded at its original consecutive family coordinate;
decoding recovers both the original family and the bounded local index.
-/

public section

namespace Purelib.Data.Fin.Family

open Purelib.Data.Nat
open Purelib.Data.Fin (addCases addCases_left addCases_right addCases_split)

/-- Embed one original family block after the same retained shared prefix.

Shared indices retain their original values. Inner indices are shifted
past the prefix after encoding their original family and local coordinate.
The supplied count and sizes remain actual arguments of the operation.
-/
def lift (shared count : Nat) (sizes : Nat → Nat) (family : Fin count) :
    Fin (shared + sizes family.val) → Fin (shared + total count sizes) :=
  addCases (Fin.castAdd (total count sizes))
    (fun index => Fin.natAdd shared (encode count sizes ⟨family, index⟩))

/-- A shared index retains its original value before all family blocks. -/
theorem lift_shared (shared count : Nat) (sizes : Nat → Nat) (family : Fin count)
    (index : Fin shared) :
    lift shared count sizes family (Fin.castAdd (sizes family.val) index) =
      Fin.castAdd (total count sizes) index := by
  unfold lift
  exact addCases_left _ _ index

/-- An inner index retains its original encoded family coordinate after the shared prefix. -/
theorem lift_inner (shared count : Nat) (sizes : Nat → Nat) (family : Fin count)
    (index : Fin (sizes family.val)) :
    lift shared count sizes family (Fin.natAdd shared index) =
      Fin.natAdd shared (encode count sizes ⟨family, index⟩) := by
  unfold lift
  exact addCases_right _ _ index

/-- Equal lifted inner indices identify the exact original family and local coordinate.

Natural cancellation removes only the common shared prefix. Decoding the
remaining original encoded indices retains their full dependent coordinate,
even when the two displayed families have different sizes.
-/
theorem lift_inner_eq_coordinate (shared count : Nat) (sizes : Nat → Nat)
    {first last : Fin count} (firstIndex : Fin (sizes first.val)) (lastIndex : Fin (sizes last.val))
    (same : lift shared count sizes first (Fin.natAdd shared firstIndex) =
      lift shared count sizes last (Fin.natAdd shared lastIndex)) :
    (⟨first, firstIndex⟩ : Coordinate count sizes) = ⟨last, lastIndex⟩ := by
  have shifted : Fin.natAdd shared (encode count sizes ⟨first, firstIndex⟩) =
      Fin.natAdd shared (encode count sizes ⟨last, lastIndex⟩) :=
    (lift_inner shared count sizes first firstIndex).symm.trans
      (same.trans (lift_inner shared count sizes last lastIndex))
  have values : shared + (encode count sizes ⟨first, firstIndex⟩).val =
      shared + (encode count sizes ⟨last, lastIndex⟩).val :=
    congrArg (fun index : Fin (shared + total count sizes) => index.val) shifted
  have encoded : encode count sizes ⟨first, firstIndex⟩ = encode count sizes ⟨last, lastIndex⟩ :=
    Fin.ext (Addition.add_left_cancel values)
  exact (decode_encode count sizes ⟨first, firstIndex⟩).symm.trans
    ((congrArg (decode count sizes) encoded).trans (decode_encode count sizes ⟨last, lastIndex⟩))

/-- No lifted inner index belongs to the retained shared prefix. -/
theorem lift_inner_ne_shared (shared count : Nat) (sizes : Nat → Nat) (family : Fin count)
    (inner : Fin (sizes family.val)) (initial : Fin shared) :
    lift shared count sizes family (Fin.natAdd shared inner) ≠
      Fin.castAdd (total count sizes) initial := by
  intro same
  have shifted : Fin.natAdd shared (encode count sizes ⟨family, inner⟩) =
      Fin.castAdd (total count sizes) initial :=
    (lift_inner shared count sizes family inner).symm.trans same
  have values : shared + (encode count sizes ⟨family, inner⟩).val = initial.val :=
    congrArg (fun index : Fin (shared + total count sizes) => index.val) shifted
  have above : shared ≤ initial.val :=
    (Nat.le_add_right shared (encode count sizes ⟨family, inner⟩).val).trans_eq values
  exact Nat.not_le_of_gt initial.isLt above

/-- Lifting one original family preserves every original shared or inner index.

The two branches are disjoint. Shared values are unchanged, and decoding
an equal pair of inner values recovers the same original local index.
-/
theorem lift_injective (shared count : Nat) (sizes : Nat → Nat) (family : Fin count) :
    Function.Injective (lift shared count sizes family) := by
  intro first last same
  rcases addCases_split (leftSize := shared) (rightSize := sizes family.val) first with
    ⟨firstShared, first_eq⟩ | ⟨firstInner, first_eq⟩
  · rcases addCases_split (leftSize := shared) (rightSize := sizes family.val) last with
      ⟨lastShared, last_eq⟩ | ⟨lastInner, last_eq⟩
    · subst first
      subst last
      have retained : Fin.castAdd (total count sizes) firstShared =
          Fin.castAdd (total count sizes) lastShared :=
        (lift_shared shared count sizes family firstShared).symm.trans
          (same.trans (lift_shared shared count sizes family lastShared))
      have originals : firstShared = lastShared :=
        Fin.ext (congrArg (fun index : Fin (shared + total count sizes) => index.val) retained)
      exact congrArg (Fin.castAdd (sizes family.val)) originals
    · subst first
      subst last
      exact False.elim (lift_inner_ne_shared shared count sizes family lastInner firstShared
        (same.symm.trans (lift_shared shared count sizes family firstShared)))
  · rcases addCases_split (leftSize := shared) (rightSize := sizes family.val) last with
      ⟨lastShared, last_eq⟩ | ⟨lastInner, last_eq⟩
    · subst first
      subst last
      exact False.elim (lift_inner_ne_shared shared count sizes family firstInner lastShared
        (same.trans (lift_shared shared count sizes family lastShared)))
    · subst first
      subst last
      have coordinates := lift_inner_eq_coordinate shared count sizes firstInner lastInner same
      have originals : firstInner = lastInner :=
        Fin.ext (congrArg (fun coordinate : Coordinate count sizes => coordinate.2.val) coordinates)
      exact congrArg (Fin.natAdd shared) originals

end Purelib.Data.Fin.Family

end
