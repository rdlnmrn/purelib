module

public import Purelib.RootIsolation.Power.MeshCoords.LeafContacts.Queries
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

/-! # Original leaf rows of the retained internal seam positions -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

open Purelib.Data
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Polynomial
open Purelib.Geometry.Rectangle.Partition
open PreparedBoxPartitions (SideOccurrence)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank (Entry)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget}
  {coordinates : Coordinates mesh} {bank : EdgeBank mesh}

/-- Read the native four-side index of a retained leaf-side entry location as `Fin 4`. -/
private abbrev locationSide {entry : Entry mesh.vertices}
    (location : EntryLocation coordinates entry) : Fin 4 :=
  location.2.val

/-- Changing the Entry index preserves the same row and native side number. -/
private theorem location_transport {entry original : Entry mesh.vertices} (same : entry = original)
    (location : EntryLocation coordinates original) :
    let moved := Eq.mpr (congrArg (EntryLocation coordinates) same) location
    moved.1 = location.1 ∧ locationSide moved = locationSide location := by
  cases same
  exact ⟨rfl, rfl⟩

namespace LeafContact.Prepared

variable {contact : LeafContact coordinates bank}

/-- The first saved native location retains the original earlier occurrence's row and side. -/
public theorem firstLocation_position (retained : contact.Prepared) :
    retained.firstLocation.1 = contact.first.row ∧ retained.firstLocation.2.val = contact.first.side := by
  have moved := location_transport retained.first_eq contact.first.location
  exact ⟨(congrArg Sigma.fst retained.firstLocation_eq).trans (moved.1.trans contact.first.location_position.1),
    (congrArg locationSide retained.firstLocation_eq).trans (moved.2.trans contact.first.location_position.2)⟩

/-- The last saved native location retains the original later occurrence's row and side. -/
public theorem lastLocation_position (retained : contact.Prepared) :
    retained.lastLocation.1 = contact.last.row ∧ retained.lastLocation.2.val = contact.last.side := by
  have moved := location_transport retained.last_eq contact.last.location
  exact ⟨(congrArg Sigma.fst retained.lastLocation_eq).trans (moved.1.trans contact.last.location_position.1),
    (congrArg locationSide retained.lastLocation_eq).trans (moved.2.trans contact.last.location_position.2)⟩

/-- The first saved direction is the original positive direction of its leaf. -/
public theorem firstReversed_eq (retained : contact.Prepared) : retained.seam.first.2.val = false :=
  (congrArg (fun value => value.first.2.val) retained.1.property).trans
    (congrArg Prod.snd contact.sew_entries.1)

/-- The last saved direction is the original positive direction of its leaf. -/
public theorem lastReversed_eq (retained : contact.Prepared) : retained.seam.last.2.val = false :=
  (congrArg (fun value => value.last.2.val) retained.1.property).trans
    (congrArg Prod.snd contact.sew_entries.2)

end LeafContact.Prepared

namespace LeafSewing

/-- Transport an actual geometric leaf code to its identical original coordinate row. -/
@[expose] public def geometryRow (sewing : LeafSewing coordinates bank)
    (code : Fin sewing.geometry.width) : Fin coordinates.count :=
  Fin.cast ((sewing.geometry.width_eq.trans mesh.leafCount.symm).trans coordinates.count_eq.symm) code

/-- Every original coordinate row is read from its same geometric leaf code. -/
public theorem geometryRow_surjective (sewing : LeafSewing coordinates bank) :
    Function.Surjective sewing.geometryRow := by
  intro row
  let size := (sewing.geometry.width_eq.trans mesh.leafCount.symm).trans coordinates.count_eq.symm
  exact ⟨Fin.cast size.symm row, Fin.ext rfl⟩

/-- The original geometric occurrence reads the same retained row and native side. -/
public theorem geometrySide_position (sewing : LeafSewing coordinates bank)
    (side : SideOccurrence sewing.geometry.width) :
    let value := coordinates.leafSideAt bank sewing.geometry side
    value.row = sewing.geometryRow side.1 ∧ value.side = side.2 :=
  coordinates.leafSideAt_position bank sewing.geometry side

/-- Both original side positions of a saved seam read the two rows of its actual geometric pair.

The retained Entry identity is used only to transport the original
location. The seam keeps its own incoming and matched sheets and both
native triangle halves.
-/
public theorem positions_rows (sewing : LeafSewing coordinates bank)
    (index : Fin sewing.geometry.pairs.length) (sheet : Fin degree.value) :
    let pair := sewing.geometry.pairs[index.val]'index.isLt
    let retained := (sewing.get index).2
    (retained.firstPosition sheet).1 = sewing.geometryRow pair.1.1 ∧
      (retained.lastPosition sheet).1 = sewing.geometryRow pair.2.1 := by
  let pair := sewing.geometry.pairs[index.val]'index.isLt
  let saved := sewing.get index
  have firstRow := saved.2.firstLocation_position.1
  have lastRow := saved.2.lastLocation_position.1
  have firstSide := (coordinates.leafContactAt_sides bank sewing.geometry sewing.1.property index).1
  have lastSide := (coordinates.leafContactAt_sides bank sewing.geometry sewing.1.property index).2
  have firstOriginal : saved.1.val.first.row = sewing.geometryRow pair.1.1 :=
    (congrArg (fun contact : LeafContact coordinates bank => contact.first.row) saved.1.property).trans
      ((congrArg LeafSide.row firstSide).trans (sewing.geometrySide_position pair.1).1)
  have lastOriginal : saved.1.val.last.row = sewing.geometryRow pair.2.1 :=
    (congrArg (fun contact : LeafContact coordinates bank => contact.last.row) saved.1.property).trans
      ((congrArg LeafSide.row lastSide).trans (sewing.geometrySide_position pair.2).1)
  exact ⟨firstRow.trans firstOriginal, lastRow.trans lastOriginal⟩

/-- Read a retained ordinary side code in its original dyadic leaf list. -/
public abbrev geometryBox (sewing : LeafSewing coordinates bank) (code : Fin sewing.geometry.width) : Box :=
  (PreparedBoxPartitions.cells budget.depth cell.box).get
    (Fin.cast (sewing.geometry.width_eq.trans (PreparedBoxPartitions.cells_length budget.depth cell.box).symm) code)

/-- The original coordinate row and its bounded geometry code read the same actual leaf box. -/
public theorem geometryBox_eq (sewing : LeafSewing coordinates bank) (code : Fin sewing.geometry.width) :
    (coordinates.leaf mesh (sewing.geometryRow code)).1.val = sewing.geometryBox code :=
  leaf_box coordinates (sewing.geometryRow code)

/-- The first paid side has the two exact endpoints of its original ordered geometry occurrence. -/
public theorem first_signed_key (sewing : LeafSewing coordinates bank)
    (index : Fin sewing.geometry.pairs.length) :
    let pair := sewing.geometry.pairs.get index
    let retained := (sewing.get index).2
    let first := retained.seam.first
    let box := sewing.geometryBox pair.1.1
    EdgeBank.signedKey first.1 first.2.val =
      (Corners.sideStart box pair.1.2, Corners.sideFinish box pair.1.2) := by
  let pair := sewing.geometry.pairs.get index
  let contact := (sewing.get index).1.val
  let retained := (sewing.get index).2
  let original := coordinates.leafSideAt bank sewing.geometry pair.1
  have side : contact.first = original :=
    (congrArg LeafContact.first (sewing.get index).1.property).trans
      (coordinates.leafContactAt_sides bank sewing.geometry sewing.1.property index).1
  have entry : retained.seam.first.1 = original.entry :=
    retained.first_eq.trans (congrArg LeafSide.entry side)
  have positive := retained.firstReversed_eq
  have direction : EdgeBank.signedKey retained.seam.first.1 retained.seam.first.2.val =
      retained.seam.first.1.key := congrArg (EdgeBank.signedKey retained.seam.first.1) positive
  have read := sewing.geometrySide_position pair.1
  let leaf := (coordinates.leaf mesh original.row).1.val
  let key (box : Box) (index : Fin 4) := (Corners.sideStart box index, Corners.sideFinish box index)
  have selected : leaf = sewing.geometryBox pair.1.1 :=
    (congrArg (fun row => (coordinates.leaf mesh row).1.val) read.1).trans
      (sewing.geometryBox_eq pair.1.1)
  exact direction.trans ((congrArg Entry.key entry).trans
    (original.key_eq.trans (congrArg₂ key selected read.2)))

end LeafSewing

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
