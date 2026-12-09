module

public import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.Data.List.Flatten.Index
import Purelib.Data.List.Flatten
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.Data.Fin.Product.Code

/-! Exact exterior selection provenance locates the same retained Entry in
its original four-side leaf traversal. Only cached keys are searched; the
complete stored move payload is identified by original selection readback. -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Fin.Product
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget}

/-- The key of a bounded original leaf entry is its same positive rectangle side. -/
private theorem leafEntry_side {leaf : Box} {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces mesh.vertices leaf member) (side : Fin 4) :
    PreparedBoxBoundary.Side leaf (faces.edgeEntries[side.val]'side.isLt).key := by
  match side with
  | ⟨0, _⟩ => exact .inl rfl
  | ⟨1, _⟩ => exact .inr (.inl rfl)
  | ⟨2, _⟩ => exact .inr (.inr (.inl rfl))
  | ⟨3, _⟩ => exact .inr (.inr (.inr rfl))
  | ⟨value + 4, bound⟩ => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 value) bound)

/-- Every original retained leaf contributes exactly four stored entries to the same complete move spine. -/
private theorem entries_length (bank : EdgeBank mesh) (count : Nat) (count_eq : count = mesh.leaves.length) :
    bank.entries.length = 4 * count :=
  (congrArg List.length bank.entries_eq).trans
    ((Flatten.flatMap_length_of_constant mesh.leaves (fun leaf => leaf.2.edgeEntries)
      4 (fun _leaf _member => rfl)).trans
        ((Nat.mul_comm _ _).trans (congrArg (Nat.mul 4) count_eq.symm)))

/-- Decoding an original entry position reads its same bounded retained leaf and side occurrence. -/
private theorem entry_at_position (bank : EdgeBank mesh) (count : Nat)
    (count_eq : count = mesh.leaves.length) (position : Fin bank.entries.length) :
    let combined := Fin.cast (entries_length bank count count_eq) position
    let row := Code.first (show 0 < 4 by decide) combined
    let side := Code.second (show 0 < 4 by decide) combined
    bank.entries[position.val]'position.isLt =
      (mesh.leaves[row.val]'(Nat.lt_of_lt_of_eq row.isLt count_eq)).2.edgeEntries[side.val]'(by
        change side.val < 4
        exact side.isLt) := by
  let combined := Fin.cast (entries_length bank count count_eq) position
  let row := Code.first (show 0 < 4 by decide) combined
  let side := Code.second (show 0 < 4 by decide) combined
  have scalar : position.val = row.val * 4 + side.val :=
    (congrArg (fun index : Fin (4 * count) => index.val)
      (Code.encode_decode (show 0 < 4 by decide) combined)).symm.trans
      (congrArg (fun value => value + side.val) (Nat.mul_comm 4 row.val))
  have bound : position.val < (mesh.leaves.flatMap (fun leaf => leaf.2.edgeEntries)).length :=
    Nat.lt_of_lt_of_eq position.isLt (congrArg List.length bank.entries_eq)
  have shifted : row.val * 4 + side.val <
      (mesh.leaves.flatMap (fun leaf => leaf.2.edgeEntries)).length := scalar ▸ bound
  have original := Flatten.getElem_flatMap_uniform mesh.leaves (fun leaf => leaf.2.edgeEntries)
    4 (fun _leaf _member => rfl) row.val (Nat.lt_of_lt_of_eq row.isLt count_eq)
    side.val side.isLt shifted
  exact (getElem_congr bank.entries_eq scalar position.isLt).trans original

/-- Read one actual stored side Entry from its original four-wide retained leaf row.

The supplied count is the same retained leaf extent. Only the original
bounded row-major bank position is computed; its Entry and cached
matching are read without constructing a Faces entry or a Move matching.
-/
public def leafEntry (bank : EdgeBank mesh) (count : Nat) (count_eq : count = mesh.leaves.length)
    (row : Fin count) (side : Fin 4) : Entry mesh.vertices :=
  let combined := Code.encode row side
  let position := Fin.cast (entries_length bank count count_eq).symm combined
  bank.entries[position.val]'position.isLt

/-- The stored side lookup is the complete same Entry in the original retained leaf's side spine. -/
public theorem leafEntry_eq (bank : EdgeBank mesh) (count : Nat) (count_eq : count = mesh.leaves.length)
    (row : Fin count) (side : Fin 4) :
    bank.leafEntry count count_eq row side =
      (mesh.leaves[row.val]'(Nat.lt_of_lt_of_eq row.isLt count_eq)).2.edgeEntries[side.val]'(by
        change side.val < 4
        exact side.isLt) := by
  let combined := Code.encode row side
  let position := Fin.cast (entries_length bank count count_eq).symm combined
  have combinedSame : Fin.cast (entries_length bank count count_eq) position = combined := Fin.ext rfl
  have rowSame : Code.first (show 0 < 4 by decide)
      (Fin.cast (entries_length bank count count_eq) position) = row :=
    (congrArg (Code.first (show 0 < 4 by decide)) combinedSame).trans
      (Code.first_encode (show 0 < 4 by decide) row side)
  have sideSame : Code.second (show 0 < 4 by decide)
      (Fin.cast (entries_length bank count count_eq) position) = side :=
    (congrArg (Code.second (show 0 < 4 by decide)) combinedSame).trans
      (Code.second_encode (show 0 < 4 by decide) row side)
  exact (entry_at_position bank count count_eq position).trans
    (congrArg₂ (fun (selectedRow : Fin count) (selectedSide : Fin 4) =>
      (mesh.leaves[selectedRow.val]'(Nat.lt_of_lt_of_eq selectedRow.isLt count_eq)).2.edgeEntries[
        selectedSide.val]'(by change selectedSide.val < 4; exact selectedSide.isLt)) rowSame sideSame)

namespace Exterior

/-- Locate an actual saved exterior Entry once in the same original bounded leaf/side traversal.

The retained exterior value supplies exact first-selection provenance.
One original key-only position search and one four-entry product decode
return the actual saved leaf and side. The result identifies the complete
Entry, not merely its endpoints or induced matching. Neither selectEdge,
root preparation, move construction nor inverse-bank preparation is run.
-/
public def entryLocation (mesh : Mesh budget) (bank : EdgeBank mesh) (exterior : Exterior bank)
    (count : Nat) (count_eq : count = mesh.leaves.length) (position : Fin exterior.entries.length) :
    (row : Fin count) ×
      {side : Fin (mesh.leaves[row.val]'(Nat.lt_of_lt_of_eq row.isLt count_eq)).2.edgeEntries.length //
        (mesh.leaves[row.val]'(Nat.lt_of_lt_of_eq row.isLt count_eq)).2.edgeEntries[side.val]'side.isLt =
          (exterior.entryAt position).1} :=
  let selected := exterior.entryAt position
  let key := signedKey selected.1 selected.2
  have keyMember := exterior.entryAt_boundary position
  let original := selectedPosition key bank.entries (bank.exterior_supported key keyMember)
  let combined := Fin.cast (entries_length bank count count_eq) original.val
  let row := Code.first (show 0 < 4 by decide) combined
  let side := Code.second (show 0 < 4 by decide) combined
  have selected_eq : (selectEdge key bank.entries (bank.exterior_supported key keyMember)).1 = selected.1 :=
    bank.exteriorEntries_selected selected
      (exterior.entries_eq ▸ List.getElem_mem position.isLt) keyMember
  have actual : bank.entries[original.val.val]'original.val.isLt = selected.1 :=
    original.property.trans selected_eq
  ⟨row, ⟨side.val, by change side.val < 4; exact side.isLt⟩,
    (entry_at_position bank count count_eq original.val).symm.trans actual⟩

/-- The retained bounded leaf/side lookup identifies the complete same exterior Entry payload. -/
public theorem entryLocation_entry (mesh : Mesh budget) (bank : EdgeBank mesh) (exterior : Exterior bank)
    (count : Nat) (count_eq : count = mesh.leaves.length) (position : Fin exterior.entries.length) :
    let located := exterior.entryLocation mesh bank count count_eq position
    (mesh.leaves[located.1.val]'(Nat.lt_of_lt_of_eq located.1.isLt count_eq)).2.edgeEntries[
      located.2.val.val]'located.2.val.isLt = (exterior.entryAt position).1 :=
  (exterior.entryLocation mesh bank count count_eq position).2.property

/-- The actual retained exterior move follows its located leaf's positive orientation.

The exact location readback identifies the complete Entry in the original
leaf spine. The corresponding directed boundary key cannot reverse that
positive side of the same proper contained leaf.
-/
public theorem entryAt_forward (mesh : Mesh budget) (bank : EdgeBank mesh) (exterior : Exterior bank)
    (count : Nat) (count_eq : count = mesh.leaves.length) (position : Fin exterior.entries.length) :
    (exterior.entryAt position).2 = false := by
  let selected := exterior.entryAt position
  let located := exterior.entryLocation mesh bank count count_eq position
  let leaf := mesh.leaves[located.1.val]'(Nat.lt_of_lt_of_eq located.1.isLt count_eq)
  let side : Fin 4 := located.2.val
  have entrySame : (leaf.2.edgeEntries[side.val]'side.isLt) = selected.1 := located.2.property
  have native : PreparedBoxBoundary.Side leaf.1.val selected.1.key :=
    (congrArg (fun entry : Entry mesh.vertices => PreparedBoxBoundary.Side leaf.1.val entry.key) entrySame).mp
      (leafEntry_side leaf.2 side)
  change selected.2 = false
  cases sign : selected.2 with
  | false => rfl
  | true =>
    have key : signedKey selected.1 selected.2 = selected.1.key.swap := congrArg (signedKey selected.1) sign
    have reversed : selected.1.key.swap ∈ PreparedBoxBoundary.boundaryEdges budget.depth cell.box :=
      key ▸ exterior.entryAt_boundary position
    have proper := PreparedBoxPartitions.cells_proper budget.depth cell.box_proper leaf.1.property
    have refines := PreparedBoxPartitions.cells_refine budget.depth cell.box leaf.1.property
    exact (PreparedBoxBoundary.boundaryEdges_not_reverse_side budget.depth cell.box cell.box_proper
      proper refines reversed native).elim

/-- The same lookup's leaf is an actual bounded occurrence of the original saved mesh leaf bank. -/
public theorem entryLocation_leaf_member (mesh : Mesh budget) (bank : EdgeBank mesh) (exterior : Exterior bank)
    (count : Nat) (count_eq : count = mesh.leaves.length) (position : Fin exterior.entries.length) :
    mesh.leaves[(exterior.entryLocation mesh bank count count_eq position).1.val]'
      (Nat.lt_of_lt_of_eq (exterior.entryLocation mesh bank count count_eq position).1.isLt count_eq) ∈
        mesh.leaves :=
  List.getElem_mem (Nat.lt_of_lt_of_eq (exterior.entryLocation mesh bank count count_eq position).1.isLt count_eq)

end Exterior

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank
