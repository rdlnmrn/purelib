module

public import Purelib.Geometry.Rectangle.Partition.Transport
import Purelib.Data.Fin
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.List.OfFn.Basic

/-! Finite commuting strips compare their original ordered row transports. -/

public section

namespace Purelib.Geometry.Rectangle.Partition.Transport

open Purelib.Data

variable {count : Nat}

section IndexedRows

open Purelib.Data.List

/-- Commuting consecutive cells compare the two complete routes across one bounded strip.

The original finite horizontal words keep their order. Induction removes
only their first occurrence, applying the corresponding cell equation
before the retained remaining top-row action.
-/
public theorem indexed_strip_commute (columns : Nat)
    (bottom top : Fin columns → Fin.Bijection count count)
    (vertical : Fin (columns + 1) → Fin.Bijection count count)
    (cells : ∀ column label,
      (vertical column.succ).forward ((bottom column).forward label) =
        (top column).forward ((vertical column.castSucc).forward label))
    (label : Fin count) :
    (vertical (Fin.last columns)).forward ((Fin.Bijection.along id (List.ofFn bottom)).forward label) =
      (Fin.Bijection.along id (List.ofFn top)).forward ((vertical 0).forward label) := by
  induction columns generalizing label with
  | zero => rfl
  | succ columns inductionHypothesis =>
      rewrite [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ]
      change (vertical (Fin.last (columns + 1))).forward
          ((Fin.Bijection.along id (List.ofFn (fun column => bottom column.succ))).forward
            ((bottom 0).forward label)) =
        (Fin.Bijection.along id (List.ofFn (fun column => top column.succ))).forward
          ((top 0).forward ((vertical 0).forward label))
      have remaining := inductionHypothesis
        (bottom := fun column => bottom column.succ) (top := fun column => top column.succ)
        (vertical := fun column => vertical column.succ)
        (cells := fun column index => cells column.succ index) (label := (bottom 0).forward label)
      have initial := congrArg
        (Fin.Bijection.along id (List.ofFn (fun column => top column.succ))).forward (cells 0 label)
      exact remaining.trans initial

/-- Commuting bounded cells compare full rows with their actual moving boundary-column actions.

The two vertical words keep all their original ordered occurrences.
Only local cell commutation is used; neither boundary column is required
to be stationary or identified with a separately prepared owner.
-/
theorem indexed_rows_commute {rows columns : Nat}
    (horizontal : Fin (rows + 1) → Fin columns → Fin.Bijection count count)
    (vertical : Fin rows → Fin (columns + 1) → Fin.Bijection count count)
    (cells : ∀ row column label,
      (vertical row column.succ).forward ((horizontal row.castSucc column).forward label) =
        (horizontal row.succ column).forward ((vertical row column.castSucc).forward label))
    (label : Fin count) :
    (Fin.Bijection.along id (List.ofFn fun row => vertical row (Fin.last columns))).forward
        ((Fin.Bijection.along id (List.ofFn (horizontal 0))).forward label) =
      (Fin.Bijection.along id (List.ofFn (horizontal (Fin.last rows)))).forward
        ((Fin.Bijection.along id (List.ofFn fun row => vertical row 0)).forward label) := by
  induction rows generalizing label with
  | zero => rfl
  | succ rows inductionHypothesis =>
      rewrite [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ]
      have initial := indexed_strip_commute columns (horizontal 0) (horizontal ((0 : Fin (rows + 1)).succ))
        (vertical 0) (cells 0) label
      have remaining := inductionHypothesis
        (horizontal := fun row => horizontal row.succ)
        (vertical := fun row => vertical row.succ)
        (cells := fun row column index => cells row.succ column index)
        (label := (vertical 0 0).forward label)
      exact (congrArg
        (Fin.Bijection.along id (List.ofFn fun row : Fin rows => vertical row.succ (Fin.last columns))).forward
        initial).trans remaining

/-- Bounded commuting cells with stationary endpoint columns preserve the complete ordered row action.

Each horizontal and vertical step is supplied only at its original finite
position. No transport at an arbitrary coordinate edge is required. The
pointwise column identities remove the two actual endpoint transports,
and finite row induction retains every horizontal occurrence.
-/
theorem indexed_rows_eq {rows columns : Nat}
    (horizontal : Fin (rows + 1) → Fin columns → Fin.Bijection count count)
    (vertical : Fin rows → Fin (columns + 1) → Fin.Bijection count count)
    (cells : ∀ row column label,
      (vertical row column.succ).forward ((horizontal row.castSucc column).forward label) =
        (horizontal row.succ column).forward ((vertical row column.castSucc).forward label))
    (leftStationary : ∀ row label, (vertical row 0).forward label = label)
    (rightStationary : ∀ row label, (vertical row (Fin.last columns)).forward label = label)
    (label : Fin count) :
    (Fin.Bijection.along id (List.ofFn (horizontal 0))).forward label =
      (Fin.Bijection.along id (List.ofFn (horizontal (Fin.last rows)))).forward label := by
  have adjacent (row : Fin rows) (index : Fin count) :
      (Fin.Bijection.along id (List.ofFn (horizontal row.castSucc))).forward index =
        (Fin.Bijection.along id (List.ofFn (horizontal row.succ))).forward index := by
    have rectangle := indexed_strip_commute columns (horizontal row.castSucc) (horizontal row.succ)
      (vertical row) (cells row) index
    have left := congrArg (Fin.Bijection.along id (List.ofFn (horizontal row.succ))).forward
      (leftStationary row index)
    exact (rightStationary row
      ((Fin.Bijection.along id (List.ofFn (horizontal row.castSucc))).forward index)).symm.trans
        (rectangle.trans left)
  exact Purelib.Data.Fin.induction
    (motive := fun row =>
      (Fin.Bijection.along id (List.ofFn (horizontal 0))).forward label =
        (Fin.Bijection.along id (List.ofFn (horizontal row))).forward label)
    rfl (fun row preceding => preceding.trans (adjacent row label)) (Fin.last rows)

/-- A prefix of the retained cyclic strip commutes with its original two boundary columns.

The last action belongs to the actual successor of the last included
occurrence. The full-length prefix lands back at the original first column.
-/
theorem indexed_cyclic_prefix_commute {sources : Nat} (positive : 0 < sources)
    (steps : Nat) (within : steps ≤ sources)
    (bottom top boundary : Fin sources → Fin.Bijection count count)
    (cells : ∀ source label,
      (boundary (Fin.Cyclic.Successor.cyclicSuccessor positive source)).forward
          ((bottom source).forward label) =
        (top source).forward ((boundary source).forward label))
    (label : Fin count) :
    let prefixIndex := fun index : Fin steps => Fin.castLE within index
    let last : Fin sources := if below : steps < sources then ⟨steps, below⟩ else ⟨0, positive⟩
    (boundary last).forward
        ((Fin.Bijection.along id (List.ofFn fun index => bottom (prefixIndex index))).forward label) =
      (Fin.Bijection.along id (List.ofFn fun index => top (prefixIndex index))).forward
        ((boundary ⟨0, positive⟩).forward label) := by
  let prefixIndex := fun index : Fin steps => Fin.castLE within index
  let column := fun index : Nat =>
    if below : index < sources then (⟨index, below⟩ : Fin sources) else ⟨0, positive⟩
  let vertical := fun index : Fin (steps + 1) => boundary (column index.val)
  have atSource (source : Fin steps) : vertical source.castSucc = boundary (prefixIndex source) := by
    change boundary (if below : source.val < sources then ⟨source.val, below⟩ else ⟨0, positive⟩) = _
    rewrite [dite_eq_left (source.isLt.trans_le within)]
    rfl
  have atTarget (source : Fin steps) :
      vertical source.succ = boundary (Fin.Cyclic.Successor.cyclicSuccessor positive (prefixIndex source)) := by
    change boundary (column (source.val + 1)) =
      boundary (if below : source.val + 1 < sources then ⟨source.val + 1, below⟩ else ⟨0, positive⟩)
    rfl
  have atFirst : vertical 0 = boundary ⟨0, positive⟩ := by
    change boundary (if below : 0 < sources then ⟨0, below⟩ else ⟨0, positive⟩) = _
    rewrite [dite_eq_left positive]
    rfl
  have squares (source : Fin steps) (index : Fin count) :
      (vertical source.succ).forward ((bottom (prefixIndex source)).forward index) =
        (top (prefixIndex source)).forward ((vertical source.castSucc).forward index) := by
    rewrite [atSource source, atTarget source]
    exact cells (prefixIndex source) index
  have strip := indexed_strip_commute steps (fun index => bottom (prefixIndex index))
    (fun index => top (prefixIndex index)) vertical squares label
  rw [atFirst] at strip
  exact strip

/-- Ordered cyclic strips with one actual stationary base column preserve the complete outer row action.

Each source uses its original successor column, including the final return
to the same first column. The finite strip law cancels only those shared
column actions; it does not replace any of them by a coordinate identity.
-/
theorem indexed_cyclic_rows_eq {sources : Nat} (positive : 0 < sources)
    (bottom top boundary : Fin sources → Fin.Bijection count count)
    (cells : ∀ source label,
      (boundary (Fin.Cyclic.Successor.cyclicSuccessor positive source)).forward
          ((bottom source).forward label) =
        (top source).forward ((boundary source).forward label))
    (stationary : ∀ label, (boundary ⟨0, positive⟩).forward label = label) (label : Fin count) :
    (Fin.Bijection.along id (List.ofFn bottom)).forward label =
      (Fin.Bijection.along id (List.ofFn top)).forward label := by
  have commute := indexed_cyclic_prefix_commute positive sources (Nat.le_refl sources)
    bottom top boundary cells label
  have castRead (index : Fin sources) : Fin.castLE (Nat.le_refl sources) index = index := Fin.ext rfl
  have bottomWord : (List.ofFn fun index => bottom (Fin.castLE (Nat.le_refl sources) index)) =
      List.ofFn bottom :=
    List.OfFn.Basic.ofFn_congr fun index => congrArg bottom (castRead index)
  have topWord : (List.ofFn fun index => top (Fin.castLE (Nat.le_refl sources) index)) =
      List.ofFn top :=
    List.OfFn.Basic.ofFn_congr fun index => congrArg top (castRead index)
  have closed : (boundary ⟨0, positive⟩).forward
        ((Fin.Bijection.along id (List.ofFn bottom)).forward label) =
      (Fin.Bijection.along id (List.ofFn top)).forward ((boundary ⟨0, positive⟩).forward label) := by
    change (boundary (if below : sources < sources then ⟨sources, below⟩ else ⟨0, positive⟩)).forward
        ((Fin.Bijection.along id (List.ofFn fun index => bottom (Fin.castLE (Nat.le_refl sources) index))).forward
          label) =
      (Fin.Bijection.along id (List.ofFn fun index => top (Fin.castLE (Nat.le_refl sources) index))).forward
        ((boundary ⟨0, positive⟩).forward label) at commute
    rw [dite_eq_right (Nat.lt_irrefl sources), bottomWord, topWord] at commute
    exact commute
  exact (stationary ((Fin.Bijection.along id (List.ofFn bottom)).forward label)).symm.trans
    (closed.trans (congrArg (Fin.Bijection.along id (List.ofFn top)).forward (stationary label)))

end IndexedRows

end Purelib.Geometry.Rectangle.Partition.Transport

end
