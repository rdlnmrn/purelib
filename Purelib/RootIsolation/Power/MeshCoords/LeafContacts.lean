module

import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Indices

public import Purelib.RootIsolation.Power.MeshCoords.Sides
public import Purelib.RootIsolation.Power.Mesh.Sewing
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

/-!
# Shared sides of the original ordinary mesh leaves

The original dyadic side decomposition gives every internal pair in its
actual occurrence order. Each side retains its original row and side
with the move cached at that position. Endpoint readbacks identify the
seam comparison for each dyadic pair through the two original sheet maps.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rectangle.Partition
open PreparedBoxPartitions (SideDecomposition SideOccurrence SideOpposite
  decomposeSides decomposeSides_opposite decomposeSides_cases)
open Purelib.Polynomial
open Mesh.EdgeBank (Entry SelectedEdge Seam)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget}

/-- An original leaf-side position with its actual cached move from the same bank. -/
@[expose] def LeafSide (coordinates : Coordinates mesh) (bank : EdgeBank mesh) : Type 1 :=
  (row : Fin coordinates.count) × (side : Fin 4) ×
    {entry : Entry mesh.vertices // entry = bank.leafEntry coordinates.count coordinates.count_eq row side}

namespace LeafSide

variable {coordinates : Coordinates mesh} {bank : EdgeBank mesh}

/-- Read the same cached move at the supplied original row and side. -/
private def ofPosition (coordinates : Coordinates mesh) (bank : EdgeBank mesh)
    (row : Fin coordinates.count) (side : Fin 4) : LeafSide coordinates bank :=
  ⟨row, side, bank.leafEntry coordinates.count coordinates.count_eq row side, rfl⟩

/-- The original bounded leaf row of the cached side. -/
@[expose] def row (occurrence : LeafSide coordinates bank) : Fin coordinates.count := occurrence.1

/-- The original directed side number of that leaf. -/
@[expose] def side (occurrence : LeafSide coordinates bank) : Fin 4 := occurrence.2.1

/-- The original signed move in its positive leaf boundary orientation. -/
@[expose] def entry (occurrence : LeafSide coordinates bank) : Entry mesh.vertices := occurrence.2.2.val

/-- The same bounded row and side give the original complete Entry location. -/
def location (occurrence : LeafSide coordinates bank) : EntryLocation coordinates occurrence.entry :=
  ⟨occurrence.row, ⟨occurrence.side.val, occurrence.side.isLt⟩,
    (bank.leafEntry_eq coordinates.count coordinates.count_eq occurrence.row occurrence.side).symm.trans
      occurrence.2.2.property.symm⟩

/-- The original Entry location retains the leaf side's exact row and native side index. -/
theorem location_position (occurrence : LeafSide coordinates bank) :
    occurrence.location.1 = occurrence.row ∧ occurrence.location.2.val = occurrence.side := by
  exact ⟨rfl, rfl⟩

/-- The cached side's complete move belongs to the same original move bank. -/
theorem entry_mem (occurrence : LeafSide coordinates bank) : occurrence.entry ∈ bank.entries :=
  let located := occurrence.location
  bank.entry_mem (coordinates.leaf mesh located.1)
    (List.getElem_mem (Nat.lt_of_lt_of_eq located.1.isLt coordinates.count_eq)) occurrence.entry
    (Eq.ndrec (motive := fun entry => entry ∈ (coordinates.leaf mesh located.1).2.edgeEntries)
      (List.getElem_mem located.2.val.isLt) located.2.property)

end LeafSide

/-- Every retained row reads the original dyadic leaf in its same mesh position. -/
theorem leaf_box (coordinates : Coordinates mesh) (row : Fin coordinates.count) :
    (coordinates.leaf mesh row).1.val =
      (PreparedBoxPartitions.cells budget.depth cell.box)[row.val]'(Nat.lt_of_lt_of_eq row.isLt
        ((coordinates.count_eq.trans mesh.leafCount).trans
          (PreparedBoxPartitions.cells_length budget.depth cell.box).symm)) := by
  let box := fun leaf : Faces.Leaf mesh.vertices => leaf.1.val
  have leaves : mesh.leaves.map box = PreparedBoxPartitions.cells budget.depth cell.box :=
    (congrArg (List.map box) mesh.leaves_eq).trans (mesh.vertices.faces_boxes mesh.atLeastTwo)
  have bound := Nat.lt_of_lt_of_eq row.isLt coordinates.count_eq
  have mapped : row.val < (mesh.leaves.map box).length :=
    Nat.lt_of_lt_of_eq bound (Map.length_map box mesh.leaves).symm
  exact (Map.getElem_map box mesh.leaves row.val bound mapped).symm.trans
    (getElem_congr leaves rfl mapped)

/-- The signed endpoints of a side are the actual earlier and later corner readings of its leaf. -/
private theorem side_key {vertices : Vertices budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) (side : Fin 4) :
    (faces.edgeEntries[side.val]'side.isLt).key = (Corners.sideStart leaf side, Corners.sideFinish leaf side) := by
  obtain ⟨index, bound⟩ := side
  cases index with
  | zero => rfl
  | succ index =>
    cases index with
    | zero => rfl
    | succ index =>
      cases index with
      | zero => rfl
      | succ index =>
        cases index with
        | zero => rfl
        | succ index => exact (Nat.not_lt_of_ge (Nat.le_add_left 4 index) bound).elim

/-- Read the exact ordered coordinate key of the original cached leaf side. -/
theorem LeafSide.key_eq {coordinates : Coordinates mesh} {bank : EdgeBank mesh}
    (occurrence : LeafSide coordinates bank) :
    occurrence.entry.key =
      (Corners.sideStart (coordinates.leaf mesh occurrence.row).1.val occurrence.side,
        Corners.sideFinish (coordinates.leaf mesh occurrence.row).1.val occurrence.side) :=
  (congrArg Entry.key occurrence.location.2.property).symm.trans
    (side_key (coordinates.leaf mesh occurrence.row).2 occurrence.side)

/-- Coerce the same original dyadic leaf count to the stored original coordinate bank's count. -/
private theorem sideWidth_eq (coordinates : Coordinates mesh)
    (decomposition : SideDecomposition budget.depth) : decomposition.width = coordinates.count :=
  (decomposition.width_eq.trans mesh.leafCount.symm).trans coordinates.count_eq.symm

/-- Locate a retained dyadic side code in the same original coordinate and move banks. -/
def leafSideAt (coordinates : Coordinates mesh) (bank : EdgeBank mesh)
    (decomposition : SideDecomposition budget.depth) (side : SideOccurrence decomposition.width) :
    LeafSide coordinates bank :=
  LeafSide.ofPosition coordinates bank (Fin.cast (sideWidth_eq coordinates decomposition) side.1) side.2

/-- Reading a retained dyadic side code preserves its casted row and directed side index. -/
theorem leafSideAt_position (coordinates : Coordinates mesh) (bank : EdgeBank mesh)
    (decomposition : SideDecomposition budget.depth) (side : SideOccurrence decomposition.width) :
    let value := coordinates.leafSideAt bank decomposition side
    value.row =
      Fin.cast ((decomposition.width_eq.trans mesh.leafCount.symm).trans coordinates.count_eq.symm) side.1 ∧
      value.side = side.2 := by
  exact ⟨rfl, rfl⟩

/-- The original same-cell opposite side pair selected by the finite side decomposition. -/
@[expose] def LeafContact (coordinates : Coordinates mesh) (bank : EdgeBank mesh) : Type 1 :=
  {pair : LeafSide coordinates bank × LeafSide coordinates bank // pair.2.entry.key = pair.1.entry.key.swap}

namespace LeafContact

variable {coordinates : Coordinates mesh} {bank : EdgeBank mesh}

/-- The first original directed occurrence of this internal contact. -/
@[expose] def first (contact : LeafContact coordinates bank) : LeafSide coordinates bank := contact.val.1

/-- The second original occurrence with the reversed direction. -/
@[expose] def last (contact : LeafContact coordinates bank) : LeafSide coordinates bank := contact.val.2

/-- Read the first original signed side's geometric edge. -/
@[expose] def edge (contact : LeafContact coordinates bank) : PreparedBoxBoundary.Edge := contact.first.entry.key

/-- Prepare the actual sheet correspondence across the two original leaf sides. -/
def sew (contact : LeafContact coordinates bank) : Seam bank bank contact.edge :=
  let first : SelectedEdge bank.entries contact.edge := ⟨contact.first.entry, false, contact.first.entry_mem, rfl⟩
  let last : SelectedEdge bank.entries contact.edge.swap :=
    ⟨contact.last.entry, false, contact.last.entry_mem, contact.property⟩
  Seam.ofEntries first last

/-- The sewn contact retains both original cached moves in their original orientations. -/
theorem sew_entries (contact : LeafContact coordinates bank) :
    (contact.sew.first.1, contact.sew.first.2.val) = (contact.first.entry, false) ∧
      (contact.sew.last.1, contact.sew.last.2.val) = (contact.last.entry, false) :=
  Seam.ofEntries_entries _ _

end LeafContact

/-- A reversed dyadic pair reads opposite keys from the actual cached mesh moves. -/
private theorem leafSideAt_opposite (coordinates : Coordinates mesh) (bank : EdgeBank mesh)
    (decomposition : SideDecomposition budget.depth)
    (pair : SideOccurrence decomposition.width × SideOccurrence decomposition.width)
    (opposite : SideOpposite budget.depth cell.box cell.box decomposition.width_eq pair) :
    (coordinates.leafSideAt bank decomposition pair.2).entry.key =
      (coordinates.leafSideAt bank decomposition pair.1).entry.key.swap := by
  let first := coordinates.leafSideAt bank decomposition pair.1
  let last := coordinates.leafSideAt bank decomposition pair.2
  have before := first.key_eq.trans
    (congrArg (fun box => (Corners.sideStart box pair.1.2, Corners.sideFinish box pair.1.2))
      (leaf_box coordinates first.row))
  have after := last.key_eq.trans
    (congrArg (fun box => (Corners.sideStart box pair.2.2, Corners.sideFinish box pair.2.2))
      (leaf_box coordinates last.row))
  exact after.trans ((Prod.ext opposite.2.symm opposite.1.symm).trans (congrArg Prod.swap before).symm)

/-- Read an ordered leaf-side pair from the original cached geometric decomposition's same bounded pair position. -/
def leafContactAt (coordinates : Coordinates mesh) (bank : EdgeBank mesh)
    (decomposition : SideDecomposition budget.depth) (original : decomposition = decomposeSides budget.depth)
    (index : Fin decomposition.pairs.length) : LeafContact coordinates bank :=
  let pair := decomposition.pairs[index.val]'index.isLt
  let first := coordinates.leafSideAt bank decomposition pair.1
  let last := coordinates.leafSideAt bank decomposition pair.2
  have opposite : SideOpposite budget.depth cell.box cell.box decomposition.width_eq pair := by
    subst decomposition
    exact decomposeSides_opposite budget.depth cell.box _ (List.getElem_mem index.isLt)
  ⟨⟨first, last⟩, leafSideAt_opposite coordinates bank decomposition pair opposite⟩

/-- Both sides of an indexed leaf contact read the two geometric occurrences of its pair. -/
theorem leafContactAt_sides (coordinates : Coordinates mesh) (bank : EdgeBank mesh)
    (decomposition : SideDecomposition budget.depth) (original : decomposition = decomposeSides budget.depth)
    (index : Fin decomposition.pairs.length) :
    let pair := decomposition.pairs[index.val]'index.isLt
    let contact := coordinates.leafContactAt bank decomposition original index
    contact.first = coordinates.leafSideAt bank decomposition pair.1 ∧
      contact.last = coordinates.leafSideAt bank decomposition pair.2 := by
  exact ⟨rfl, rfl⟩

/-- Each original side occurrence lies in an outer word or as a side of a computed contact.

The complete original occurrence decomposition retains all four side
positions of each leaf and the original bounded row order. The returned
witness refers to the same side decoding on both alternatives.
-/
theorem leafSide_covered (coordinates : Coordinates mesh) (bank : EdgeBank mesh)
    (decomposition : SideDecomposition budget.depth) (original : decomposition = decomposeSides budget.depth)
    (side : SideOccurrence decomposition.width) :
    (∃ outer : Fin 4, side.1 ∈ decomposition.sides outer ∧ side.2 = outer) ∨
      ∃ index : Fin decomposition.pairs.length,
        coordinates.leafSideAt bank decomposition side =
          (coordinates.leafContactAt bank decomposition original index).first ∨
        coordinates.leafSideAt bank decomposition side =
          (coordinates.leafContactAt bank decomposition original index).last := by
  subst decomposition
  rcases decomposeSides_cases budget.depth side with outside | ⟨pair, present, atFirst | atLast⟩
  · exact .inl outside
  · obtain ⟨index, bounded, read⟩ := Membership.getElem_of_mem present
    exact .inr ⟨⟨index, bounded⟩, .inl (congrArg (coordinates.leafSideAt bank _) (atFirst.trans
      (congrArg Prod.fst read).symm))⟩
  · obtain ⟨index, bounded, read⟩ := Membership.getElem_of_mem present
    exact .inr ⟨⟨index, bounded⟩, .inr (congrArg (coordinates.leafSideAt bank _) (atLast.trans
      (congrArg Prod.snd read).symm))⟩

/-- Casting the common extent preserves the membership of the same original bounded leaf code. -/
private theorem cast_code_mem {first last : Nat} (same : first = last)
    {word : List (Fin first)} {code : Fin first} (member : code ∈ word) :
    Fin.cast same code ∈ (same ▸ word : List (Fin last)) := by
  cases same
  exact member

/-- An actual retained outer leaf side cannot reverse an original positive side inside the same cell.

The same stored decomposition determines the original bounded perimeter
index. Its axis and order exclude a reverse traversal by a contained
proper leaf.
-/
theorem leafSide_outer_not_reverse (coordinates : Coordinates mesh) (bank : EdgeBank mesh)
    (decomposition : SideDecomposition budget.depth) (original : decomposition = decomposeSides budget.depth)
    (side : Fin 4) (code : Fin decomposition.width) (member : code ∈ decomposition.sides side)
    {inner : Box} (innerProper : inner.Proper) (refines : inner.Refines cell.box) :
    let saved := coordinates.leafSideAt bank decomposition (code, side)
    ¬ PreparedBoxBoundary.Side inner saved.entry.key.swap := by
  let saved := coordinates.leafSideAt bank decomposition (code, side)
  let size := decomposition.width_eq.trans (PreparedBoxPartitions.cells_length budget.depth cell.box).symm
  have word :
      (size ▸ decomposition.sides side : List (Fin (PreparedBoxPartitions.cells budget.depth cell.box).length)) =
      PreparedBoxPartitions.boundaryIndices budget.depth cell.box side := by
    subst decomposition
    exact PreparedBoxPartitions.decomposeSides_boundary budget.depth cell.box side
  have selected : Fin.cast size code ∈ PreparedBoxPartitions.boundaryIndices budget.depth cell.box side :=
    word ▸ cast_code_mem size member
  obtain ⟨index, bound, oldCode⟩ := Membership.getElem_of_mem selected
  let perimeter := PreparedBoxPartitions.boundaryIndices budget.depth cell.box side
  let leaves := PreparedBoxPartitions.cells budget.depth cell.box
  let read (index : Fin leaves.length) := leaves[index.val]'index.isLt
  have rowRead := leaf_box coordinates saved.row
  have codeRead : Fin.cast size code = perimeter[index]'bound := oldCode.symm
  have rowBound : saved.row.val < leaves.length :=
    Nat.lt_of_lt_of_eq saved.row.isLt
      ((coordinates.count_eq.trans mesh.leafCount).trans
        (PreparedBoxPartitions.cells_length budget.depth cell.box).symm)
  have rowEqual : (⟨saved.row.val, rowBound⟩ : Fin leaves.length) = Fin.cast size code := Fin.ext rfl
  have leafRead : (coordinates.leaf mesh saved.row).1.val = read (perimeter[index]'bound) :=
    (rowRead.trans (congrArg read rowEqual)).trans (congrArg read codeRead)
  let key (leaf : Box) := (Corners.sideStart leaf side, Corners.sideFinish leaf side)
  have same : saved.entry.key = key (read (perimeter[index]'bound)) :=
    saved.key_eq.trans (congrArg key leafRead)
  change ¬ PreparedBoxBoundary.Side inner saved.entry.key.swap
  intro opposite
  have reversed : PreparedBoxBoundary.Side inner (key (read (perimeter[index]'bound))).swap :=
    Eq.mp (congrArg (PreparedBoxBoundary.Side inner) (congrArg Prod.swap same)) opposite
  have border := PreparedBoxBoundary.boundaryIndex_mem budget.depth cell.box side ⟨index, bound⟩
  exact (PreparedBoxBoundary.boundaryEdges_not_reverse_side budget.depth cell.box cell.box_proper
    innerProper refines border) reversed

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
