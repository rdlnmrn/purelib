module

public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Fin.Family

/-! # Finite sums of consecutively indexed dependent families -/

namespace Purelib.Algebra.FiniteSum.Fin

open Purelib.Data

/-- Summing the consecutive family reads each original bounded block in order.

The two sums retain the original family and local indices, including empty
blocks. No equality between indexing functions is needed.
-/
public theorem sumFin_family {K : Type*} [CommRing K] : ∀ (count : Nat) (sizes : Nat → Nat)
    (values : (block : _root_.Fin count) → _root_.Fin (sizes block.val) → K),
    sumFin (fun index => values (Fin.Family.decode count sizes index).1 (Fin.Family.decode count sizes index).2) =
      sumFin (fun block => sumFin (values block))
  | 0, _, _ => rfl
  | count + 1, sizes, values => by
    let flat (index : _root_.Fin (Fin.Family.total (count + 1) sizes)) :=
      let coordinate := Fin.Family.decode (count + 1) sizes index
      values coordinate.1 coordinate.2
    let tailSizes := fun block => sizes (block + 1)
    let tailValues (block : _root_.Fin count) (index : _root_.Fin (tailSizes block.val)) :=
      values block.succ index
    have firstRead (index : _root_.Fin (sizes 0)) :
        flat (_root_.Fin.castAdd (Fin.Family.total count tailSizes) index) = values 0 index :=
      congrArg (fun original : Fin.Family.Coordinate (count + 1) sizes => values original.1 original.2)
        (Fin.Family.decode_first count sizes index)
    have laterRead (index : _root_.Fin (Fin.Family.total count tailSizes)) :
        flat (_root_.Fin.natAdd (sizes 0) index) =
          tailValues (Fin.Family.decode count tailSizes index).1 (Fin.Family.decode count tailSizes index).2 :=
      congrArg (fun original : Fin.Family.Coordinate (count + 1) sizes => values original.1 original.2)
        (Fin.Family.decode_succ count sizes index)
    calc
      sumFin flat = sumFin (fun index => flat (_root_.Fin.castAdd (Fin.Family.total count tailSizes) index)) +
          sumFin (fun index => flat (_root_.Fin.natAdd (sizes 0) index)) := sumFin_split flat
      _ = sumFin (values 0) + sumFin (fun block => sumFin (tailValues block)) :=
        congrArg₂ (· + ·) (sumFin_congr firstRead)
          ((sumFin_congr laterRead).trans (sumFin_family count tailSizes tailValues))
      _ = _ := (sumFin_succ (fun block => sumFin (values block))).symm

end Purelib.Algebra.FiniteSum.Fin
