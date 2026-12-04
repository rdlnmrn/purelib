module

public import Purelib.Data.Vector.Basic
public import Purelib.Data.Vector.Dependent

/-! # Readback of materialized vector rows

Each stored row has its own finite column count. Readback recovers the
original entry at its row and column, including its column-dependent type
when the row is itself dependent.
-/

public section

namespace Purelib.Data.Vector.DependentVector

open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

universe u

/-- Read an original entry from materialized rows with row-specific lengths. -/
theorem ofFn_vectorOfFn_get {rows : Nat} {lengthAt : Fin rows → Nat} {Value : Type u}
    (entries : (row : Fin rows) → Fin (lengthAt row) → Value)
    (row : Fin rows) (column : Fin (lengthAt row)) :
    ((ofFn fun index => vectorOfFn (entries index)).get row).get column = entries row column :=
  (congrArg (fun values : Purelib.Data.Vector Value (lengthAt row) => values.get column)
    (ofFn_get (fun index => vectorOfFn (entries index)) row)).trans (vectorOfFn_apply (entries row) column)

/-- Read an original entry from materialized rows with row- and column-dependent entry types. -/
theorem ofFn_ofFn_get {rows : Nat} {lengthAt : Fin rows → Nat}
    {family : (row : Fin rows) → Fin (lengthAt row) → Type u}
    (entries : (row : Fin rows) → (column : Fin (lengthAt row)) → family row column)
    (row : Fin rows) (column : Fin (lengthAt row)) :
    ((ofFn fun index => ofFn (entries index)).get row).get column = entries row column :=
  (congrArg (fun values : DependentVector (family row) => values.get column)
    (ofFn_get (fun index => ofFn (entries index)) row)).trans (ofFn_get (entries row) column)

end Purelib.Data.Vector.DependentVector
