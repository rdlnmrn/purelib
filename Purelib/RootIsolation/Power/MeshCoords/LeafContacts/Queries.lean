module

public import Purelib.RootIsolation.Power.MeshCoords.LeafContacts
public import Purelib.RootIsolation.Power.Mesh.Sewing.Queries
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Data.Rat.Fraction
public import Purelib.Data.Vector.Dependent

/-!
# Retained paired queries on original shared leaf sides

Preparation retains one actual seam and the two signed-edge inverse
banks for each original pair. Point queries reuse those values and
return the comparisons on the two whole-face programs at opposite clocks.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (SideDecomposition SideOccurrence decomposeSides)
open Purelib.Polynomial
open Mesh.EdgeBank (Entry Seam)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget}
  {coordinates : Coordinates mesh} {bank : EdgeBank mesh}

namespace LeafContact

/-- The original sewing and two actual shared-side inverse banks for one internal leaf contact. -/
@[expose] def Prepared (contact : LeafContact coordinates bank) : Type 1 :=
  (seam : {value : Seam bank bank contact.edge // value = contact.sew}) ×
    Entry.Coordinates mesh seam.val.first.1 × Entry.Coordinates mesh seam.val.last.1

/-- Construct the original sewing and both original inverse banks once. -/
def prepare (budget : Budget cell clearance degree) (mesh : Mesh budget)
    {coordinates : Coordinates mesh} {bank : EdgeBank mesh}
    (contact : LeafContact coordinates bank) : contact.Prepared :=
  let seam := contact.sew
  let first := Entry.Coordinates.ofEntry budget mesh seam.first.1 mesh.atLeastTwo
  let last := Entry.Coordinates.ofEntry budget mesh seam.last.1 mesh.atLeastTwo
  ⟨⟨seam, rfl⟩, first, last⟩

namespace Prepared

variable {contact : LeafContact coordinates bank}

/-- The actual whole-side comparison between the two same original leaf moves. -/
@[expose] def seam (retained : contact.Prepared) : Seam bank bank contact.edge := retained.1.val

/-- The first seam selection is the identical stored earlier leaf-side move. -/
theorem first_eq (retained : contact.Prepared) : retained.seam.first.1 = contact.first.entry :=
  (congrArg (fun value : Seam bank bank contact.edge => value.first.1) retained.1.property).trans
    (congrArg Prod.fst contact.sew_entries.1)

/-- The second seam selection is the identical stored later leaf-side move. -/
theorem last_eq (retained : contact.Prepared) : retained.seam.last.1 = contact.last.entry :=
  (congrArg (fun value : Seam bank bank contact.edge => value.last.1) retained.1.property).trans
    (congrArg Prod.fst contact.sew_entries.2)

/-- The original retained row and side, viewed at the identical first seam move. -/
def firstLocation (retained : contact.Prepared) : EntryLocation coordinates retained.seam.first.1 :=
  Eq.mpr (congrArg (EntryLocation coordinates) retained.first_eq) contact.first.location

/-- The first saved location is the transported earlier leaf-side location. -/
theorem firstLocation_eq (retained : contact.Prepared) :
    retained.firstLocation =
      Eq.mpr (congrArg (EntryLocation coordinates) retained.first_eq) contact.first.location := by
  rfl

/-- The original retained row and side, viewed at the identical second seam move. -/
def lastLocation (retained : contact.Prepared) : EntryLocation coordinates retained.seam.last.1 :=
  Eq.mpr (congrArg (EntryLocation coordinates) retained.last_eq) contact.last.location

/-- The second saved location is the transported later leaf-side location. -/
theorem lastLocation_eq (retained : contact.Prepared) :
    retained.lastLocation =
      Eq.mpr (congrArg (EntryLocation coordinates) retained.last_eq) contact.last.location := by
  rfl

/-- The earlier leaf's exact original row, sheet and triangle half at this seam. -/
@[expose] def firstPosition (retained : contact.Prepared) (sheet : Fin degree.value) : FaceIndex coordinates :=
  sidePosition bank coordinates retained.firstLocation.1 retained.firstLocation.2.val
    retained.seam.first.1 retained.seam.first.2.val sheet

/-- The later leaf's exact original position after the retained opposite sheet comparison. -/
@[expose] def lastPosition (retained : contact.Prepared) (sheet : Fin degree.value) : FaceIndex coordinates :=
  sidePosition bank coordinates retained.lastLocation.1 retained.lastLocation.2.val
    retained.seam.last.1 retained.seam.last.2.val (retained.seam.lastSheet sheet)

/-- The two actual face queries and paired equivalences for this saved same-cell seam. -/
@[expose] def QueriesAt (retained : contact.Prepared) (sheet : Fin degree.value)
    (time : Rat.Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) : Type 1 :=
  Seam.QueriesAt budget mesh bank budget mesh bank contact.edge retained.seam coordinates coordinates
    retained.firstLocation retained.lastLocation sheet time unit

/-- Produce both original face query programs for one saved internal seam and sheet.

The earlier leaf uses the requested clock. The later leaf uses its
reversal and the original seam's opposite source sheet. Both signed
sample programs consume their actual stored inverse banks.
-/
def prepareQueries (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (bank : EdgeBank mesh) (coordinates : Coordinates mesh) {contact : LeafContact coordinates bank}
    (retained : contact.Prepared) (sheet : Fin degree.value)
    (time : Rat.Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) : retained.QueriesAt sheet time unit :=
  let seam := retained.seam
  let firstSamples := Entry.signedSamples budget mesh bank seam.first.1 seam.first.2.property.1
    retained.2.1 seam.first.2.val sheet time unit
  let lastSamples := Entry.signedSamples budget mesh bank seam.last.1 seam.last.2.property.1
    retained.2.2 seam.last.2.val (seam.lastSheet sheet) (1 - time) (Entry.orientedTime_inside true unit)
  Seam.prepareQueries budget mesh bank budget mesh bank contact.edge seam coordinates coordinates
    retained.firstLocation retained.lastLocation retained.2.1 retained.2.2 sheet time unit firstSamples lastSamples

end Prepared

end LeafContact

/-- The actual dyadic side decomposition and one saved query owner per original pair.

Both original selected sides are stored alongside their comparison. The
exact identity with the dyadic pair's positions is a proof field, so
consumers need no new side lookup, sewing or inverse bank preparation.
-/
@[expose] def LeafSewing (coordinates : Coordinates mesh) (bank : EdgeBank mesh) : Type 2 :=
  (geometry : {value : SideDecomposition budget.depth // value = decomposeSides budget.depth}) ×
    DependentVector fun index : Fin geometry.val.pairs.length =>
      (contact : {value : LeafContact coordinates bank //
        value = coordinates.leafContactAt bank geometry.val geometry.property index}) × contact.val.Prepared

namespace LeafSewing

/-- Prepare each internal pair and its actual cached query owner from one original finite decomposition. -/
def ofBank (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (coordinates : Coordinates mesh) (bank : EdgeBank mesh) : LeafSewing coordinates bank :=
  let geometry := decomposeSides budget.depth
  ⟨⟨geometry, rfl⟩, DependentVector.ofFn (size := geometry.pairs.length) fun index =>
    let contact := coordinates.leafContactAt bank geometry rfl index
    ⟨⟨contact, rfl⟩, contact.prepare budget mesh⟩⟩

/-- Read the same original ordered outer and internal side words. -/
@[expose] def geometry (sewing : LeafSewing coordinates bank) : SideDecomposition budget.depth := sewing.1.val

/-- Read the actual original internal contact and query owner at its same bounded pair position. -/
@[expose] def get (sewing : LeafSewing coordinates bank) (index : Fin sewing.geometry.pairs.length) :
    (contact : {value : LeafContact coordinates bank //
      value = coordinates.leafContactAt bank sewing.geometry sewing.1.property index}) × contact.val.Prepared :=
  sewing.2.get index

/-- Each original side belongs to an outer word or one of the actual retained contact owners. -/
theorem covered (sewing : LeafSewing coordinates bank) (side : SideOccurrence sewing.geometry.width) :
    (∃ outer : Fin 4, side.1 ∈ sewing.geometry.sides outer ∧ side.2 = outer) ∨
      ∃ index : Fin sewing.geometry.pairs.length,
        coordinates.leafSideAt bank sewing.geometry side = (sewing.get index).1.val.first ∨
        coordinates.leafSideAt bank sewing.geometry side = (sewing.get index).1.val.last := by
  rcases coordinates.leafSide_covered bank sewing.geometry sewing.1.property side with
      outside | ⟨index, atFirst | atLast⟩
  · exact .inl outside
  · exact .inr ⟨index, .inl (atFirst.trans (congrArg LeafContact.first (sewing.get index).1.property).symm)⟩
  · exact .inr ⟨index, .inr (atLast.trans (congrArg LeafContact.last (sewing.get index).1.property).symm)⟩

end LeafSewing

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
