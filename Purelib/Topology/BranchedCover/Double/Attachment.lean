module

public import Purelib.Topology.BranchedCover.Attachment
public import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin
import Purelib.Tactic.QuotientFreeOmega

/-!
# Two-sheet labels and cover attachments

The sheet flip exchanges the two labels. Lift selection retains their
involutive addition law. Edges, hemisphere faces and cyclic boundary walks
are the two-sheet instances of the common finite-cover attachment records.
-/

public section

namespace Purelib.Topology.BranchedCover.Double.Attachment

open Purelib
open Purelib.Topology

/-- Cyclic successor on a positive finite index type. -/
@[expose] def cyclicSucc {count : Nat} (positive : 0 < count) (index : Fin count) : Fin count :=
  if below : index.val + 1 < count then
    ⟨index.val + 1, below⟩
  else
    ⟨0, positive⟩

/-- The two sheet labels, represented by `Fin 2`. -/
abbrev Sheet := Fin 2

/-- The first sheet label. -/
@[expose] def sheetZero : Sheet := ⟨0, by decide⟩
/-- The second sheet label. -/
@[expose] def sheetOne : Sheet := ⟨1, by decide⟩

/-- Exchange the two sheet labels. -/
@[expose] def toggleSheet (sheet : Attachment.Sheet) : Sheet :=
  if sheet.val = 0 then Attachment.sheetOne else Attachment.sheetZero

/-- Exchanging sheet zero gives sheet one. -/
theorem toggleSheet_zero : Attachment.toggleSheet
  Attachment.sheetZero = sheetOne := by
  rfl

/-- Exchanging sheet one gives sheet zero. -/
theorem toggleSheet_one : Attachment.toggleSheet
  Attachment.sheetOne = sheetZero := by
  rfl

/-- Every sheet label equals zero or one. -/
theorem sheet_eq_zero_or_one (sheet : Attachment.Sheet) :
    sheet = Attachment.sheetZero \/ sheet = sheetOne := by
  refine Data.Fin.cases_induction (Or.inl rfl) (fun tail => ?_) sheet
  exact Data.Fin.cases_induction (Or.inr rfl) (fun impossible => Fin.elim0 impossible) tail

/-- Exchanging sheet labels preserves their distinctness. -/
theorem toggleSheet_injective : Function.Injective toggleSheet
  := by
  intro left right equal
  rcases sheet_eq_zero_or_one left with leftZero | leftOne <;>
    rcases sheet_eq_zero_or_one right with rightZero | rightOne
  · exact leftZero.trans rightZero.symm
  · rw [leftZero, rightOne, toggleSheet_zero, toggleSheet_one] at equal
    have valueEqual := congrArg Fin.val equal
    change (1 : Nat) = 0 at valueEqual
    omega0
  · rw [leftOne, rightZero, toggleSheet_one, toggleSheet_zero] at equal
    have valueEqual := congrArg Fin.val equal
    change (0 : Nat) = 1 at valueEqual
    omega0
  · exact leftOne.trans rightOne.symm

/-- Select the base sheet or its complement according to the lift label. -/
@[expose] def selectLift (base lift : Attachment.Sheet) : Sheet
  :=
  if lift.val = 0 then base else Attachment.toggleSheet base

/-- Equal base sheets give equal selected lifts. -/
theorem selectLift_congr {left right : Attachment.Sheet} (equal
  : left = right)
    (lift : Sheet) : selectLift left lift = selectLift right lift := by
  subst right
  rfl

/-- Selecting twice with a fixed base sheet recovers the lift label.

For base sheet zero selection is the identity; for base sheet one it exchanges the two labels. -/
theorem selectLift_involutive (base lift : Attachment.Sheet) :
    Attachment.selectLift base (Attachment.selectLift base lift) = lift := by
  rcases sheet_eq_zero_or_one base with rfl | rfl <;>
    rcases sheet_eq_zero_or_one lift with rfl | rfl <;> rfl

/-- Retain the two-sheet lift selection with its explicit inverse map. -/
@[expose] def selectLiftBijection (base : Sheet) : Data.Fin.Bijection 2 2 where
  forward := selectLift base
  backward := selectLift base
  backward_forward := selectLift_involutive base
  forward_backward := selectLift_involutive base

/-- A base edge with one of the two retained sheet labels. -/
abbrev Edge (baseCount : Nat) := BranchedCover.Attachment.Edge 2 baseCount

/-- The upper or lower hemisphere of the base sphere. -/
abbrev Hemisphere := BranchedCover.Attachment.Hemisphere

/-- A base hemisphere with one of its two retained lift labels. -/
abbrev Face := BranchedCover.Attachment.Face 2

/-- A two-sheet cyclic edge walk with its original endpoint incidence. -/
abbrev CyclicAttachment (baseCount : Nat) (Vertex : Type)
    (edgeStart edgeFinish : Edge baseCount → Vertex) :=
  BranchedCover.Attachment.CyclicAttachment 2 baseCount Vertex edgeStart edgeFinish

end Purelib.Topology.BranchedCover.Double.Attachment
