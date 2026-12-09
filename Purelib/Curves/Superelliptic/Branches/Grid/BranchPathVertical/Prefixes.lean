module

public import Purelib.Curves.Superelliptic.Branches.Grid.BranchPathVertical
public import Purelib.Topology.Chain.PathBoundary.BijectionWords
import Purelib.Data.List.Attach.Words

/-! # One retained prefix table for the original vertical column actions -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed

open Purelib.Data.Fin (Bijection)
open Purelib.Data.List
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Geometry.Grid (ClearGrid)
open Purelib.RootIsolation.Power.Grid (FrameBank EdgeBank)

variable {polynomial : Purelib.Polynomial.Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {degree : RootDegree} {frames : FrameBank grid degree}

/-- The same attached grid-membership proofs follow a strict prefix without changing the original entries. -/
private theorem attachWith_take {Value : Type} {predicate : Value → Prop} (entries : List Value)
    (proof : ∀ entry ∈ entries, predicate entry) (count : Nat) :
    (entries.attachWith predicate proof).take count =
      (entries.take count).attachWith predicate (fun entry member => proof entry (List.mem_of_mem_take member)) := by
  induction entries generalizing count with
  | nil => cases count <;> rfl
  | cons head tail previous =>
    cases count with
    | zero => rfl
    | succ count =>
      exact congrArg (List.cons ⟨head, proof head List.mem_cons_self⟩)
        (previous (fun entry member => proof entry (List.mem_cons_of_mem head member)) count)

/-- The strict prefix table on the same actual ordered grid cells and their positive right-side actions. -/
@[expose] public def RightColumnPrefixes (edges : EdgeBank frames) (cells : List (ClearGrid.Cell polynomial ambient))
    (member : ∀ cell ∈ cells, cell ∈ grid.cells) : Type :=
  Bijection.Prefixes
    (fun row : {cell // cell ∈ grid.cells} => edges.sideMatching row.val row.property .right)
    (Bijection.identity degree.value) (cells.attachWith (fun cell => cell ∈ grid.cells) member)

namespace RightColumnPrefixes

variable {edges : EdgeBank frames} {cells : List (ClearGrid.Cell polynomial ambient)}
  {member : ∀ cell ∈ cells, cell ∈ grid.cells}

/-- The original column and its attached membership word have identical lengths. -/
private theorem attached_length :
    (cells.attachWith (fun cell => cell ∈ grid.cells) member).length = cells.length := by
  induction cells with
  | nil => rfl
  | cons _ _ previous => exact congrArg Nat.succ previous

/-- Materialize the original strict prefix action at each retained column position once. -/
public def prepare (edges : EdgeBank frames) (cells : List (ClearGrid.Cell polynomial ambient))
    (member : ∀ cell ∈ cells, cell ∈ grid.cells) : RightColumnPrefixes edges cells member :=
  Bijection.prefixes (fun row : {cell // cell ∈ grid.cells} => edges.sideMatching row.val row.property .right)
    (Bijection.identity degree.value) (cells.attachWith (fun cell => cell ∈ grid.cells) member)

/-- Read the saved incoming sheet at the same bounded original cell position. -/
public def paid (table : RightColumnPrefixes edges cells member) (initial : Fin degree.value)
    (index : Fin cells.length) : Fin degree.value :=
  (table.values (Fin.cast (attached_length (member := member)).symm index)).forward initial

/-- The original saved incoming sheet agrees with the actual strict coarse column prefix. -/
public theorem paid_eq (table : RightColumnPrefixes edges cells member) (initial : Fin degree.value)
    (index : Fin cells.length) :
    table.paid initial index = (rightColumnMatching edges (cells.take index.val)
      (fun cell included => member cell (List.mem_of_mem_take included))).forward initial :=
  (table.forward (Fin.cast (attached_length (member := member)).symm index) initial).trans
    (congrArg (fun selected => (Bijection.along
      (fun row : {cell // cell ∈ grid.cells} => edges.sideMatching row.val row.property .right)
      selected).forward initial) (attachWith_take cells member index.val))

/-- Taking through a bounded cell appends exactly that same stored cell to its strict prefix. -/
private theorem take_through {Value : Type} : ∀ (items : List Value) (index : Nat) (bound : index < items.length),
    items.take (index + 1) = items.take index ++ [items[index]'bound]
  | [], index, bound => (Nat.not_lt_zero index bound).elim
  | _ :: _, 0, _ => rfl
  | head :: tail, index + 1, bound =>
    congrArg (List.cons head) (take_through tail index (Nat.lt_of_succ_lt_succ bound))

/-- The selected cell's actual positive action advances the saved incoming label to its inclusive prefix. -/
public theorem paid_through (table : RightColumnPrefixes edges cells member) (initial : Fin degree.value)
    (index : Fin cells.length) :
    let cell := cells[index.val]'index.isLt
    (edges.sideMatching cell (member cell (List.getElem_mem index.isLt)) .right).forward
      (table.paid initial index) = (rightColumnMatching edges (cells.take (index.val + 1))
        (fun row included => member row (List.mem_of_mem_take included))).forward initial := by
  let cell := cells[index.val]'index.isLt
  let traversed := cells.take index.val
  let step := fun row : {value // value ∈ grid.cells} => edges.sideMatching row.val row.property .right
  have split : cells.take (index.val + 1) = traversed ++ [cell] := take_through cells index.val index.isLt
  let witnessed : ∀ row ∈ cells.take (index.val + 1), row ∈ grid.cells :=
    fun row included => member row (List.mem_of_mem_take included)
  let joined := fun row (included : row ∈ traversed ++ [cell]) => witnessed row (split.symm ▸ included)
  have shape := (attachWith_congr split witnessed joined).trans (attachWith_append traversed [cell] joined)
  have append := (congrArg (fun rows => (Bijection.along step rows).forward initial) shape).trans
    (Bijection.along_append step _ _ initial)
  exact (congrArg (edges.sideMatching cell (member cell (List.getElem_mem index.isLt)) .right).forward
    (table.paid_eq initial index)).trans append.symm

/-- The first saved sheet is exactly the original incoming sheet of the column. -/
public theorem paid_first (table : RightColumnPrefixes edges cells member) (initial : Fin degree.value)
    (positive : 0 < cells.length) : table.paid initial ⟨0, positive⟩ = initial :=
  table.paid_eq initial ⟨0, positive⟩

/-- Taking the full original length retains the identical ordered spine. -/
private theorem take_full {Value : Type} : ∀ (items : List Value), items.take items.length = items
  | [] => rfl
  | head :: rest => congrArg (List.cons head) (take_full rest)

/-- Advancing the last saved label reaches the exact full original column action. -/
public theorem paid_final (table : RightColumnPrefixes edges cells member) (initial : Fin degree.value)
    (positive : 0 < cells.length) :
    let last : Fin cells.length := ⟨cells.length - 1, Nat.sub_lt positive Nat.zero_lt_one⟩
    let cell := cells[last.val]'last.isLt
    (edges.sideMatching cell (member cell (List.getElem_mem last.isLt)) .right).forward (table.paid initial last) =
      (rightColumnMatching edges cells member).forward initial := by
  let last : Fin cells.length := ⟨cells.length - 1, Nat.sub_lt positive Nat.zero_lt_one⟩
  have final : last.val + 1 = cells.length := Nat.sub_add_cancel positive
  have word : cells.take (last.val + 1) = cells := (congrArg (fun count => cells.take count) final).trans (take_full _)
  let witnessed : ∀ row ∈ cells.take (last.val + 1), row ∈ grid.cells :=
    fun row included => member row (List.mem_of_mem_take included)
  let step := fun row : {value // value ∈ grid.cells} => edges.sideMatching row.val row.property .right
  have folded := congrArg (fun rows => (Bijection.along step rows).forward initial)
    (attachWith_congr word witnessed member)
  exact (table.paid_through initial last).trans folded

end RightColumnPrefixes

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed
