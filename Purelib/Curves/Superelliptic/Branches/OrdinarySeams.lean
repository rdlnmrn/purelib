module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.Curves.Superelliptic.Branches.MeshCoords
public import Purelib.RootIsolation.Power.Mesh.Sewing.Queries
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.RootIsolation.Power.Mesh.Exterior.Locations
import Purelib.Data.Vector.Dependent

/-! Original occurrence inverse banks and exact leaf locations are retained
once. Canonical saved sewing candidates then supply actual whole-face
queries and paired program comparisons without repeating geometric pairing. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.RootIsolation.Power.Frame.Preparation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

variable {chosenDepth sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing

/-- Existing whole-leaf and selected-entry coordinate data at every same retained occurrence.

The dimension is stored before the dependent-vector callback. Each entry
is just the original bounded leaf/side lookup paired with the original
Occurrence.Coordinates value; no old sewing or boundary tuple is changed.
-/
@[expose] public def Coordinates (sewing : exteriors.Sewing)
    (leafCoordinates : Refinement.Coordinates refined) : Type 2 :=
  (count : {value : Nat // value = sewing.occurrences.length}) ×
    DependentVector fun index : Fin count.val =>
      let occurrence := sewing.occurrences[index.val]'(Nat.lt_of_lt_of_eq index.isLt count.property)
      Mesh.Coordinates.EntryLocation (leafCoordinates.get occurrence.face) occurrence.entry.1 ×
        Occurrence.Coordinates occurrence

/-- Prepare one exact leaf location and one original selected-entry inverse bank per retained occurrence.

Both original counts are read before their respective callbacks. Every
leaf inverse bank is supplied as the same retained value, and every edge
bank is constructed once before any rational point or tolerance requests.
-/
public def prepareCoordinates (cells : faces.CellMeshes edges) (refined : Refinement cells chosenDepth)
    (exteriors : Exteriors refined) (sewing : exteriors.Sewing)
    (leafCoordinates : Refinement.Coordinates refined) : Coordinates sewing leafCoordinates :=
  let original := sewing.occurrences
  let count := original.length
  let entries := DependentVector.ofFn (size := count) fun index : Fin count =>
    let occurrence := original[index.val]'index.isLt
    let mesh := refined.mesh occurrence.face
    let moves := refined.moves occurrence.face
    let leafBank := leafCoordinates.get occurrence.face
    let exterior := exteriors.get occurrence.face
    let found := exterior.entryLocation mesh moves leafBank.count leafBank.count_eq occurrence.position
    have same : (exterior.entryAt occurrence.position).1 = occurrence.entry.1 :=
      congrArg Prod.fst occurrence.2.2.property.symm
    let location : Mesh.Coordinates.EntryLocation leafBank occurrence.entry.1 :=
      ⟨found.1, found.2.val, found.2.property.trans same⟩
    let inverse := Occurrence.Coordinates.ofOccurrence cells refined occurrence
    (location, inverse)
  ⟨⟨count, rfl⟩, entries⟩

namespace Coordinates

/-- Read the actual retained occurrence count. -/
@[expose] public def count {sewing : exteriors.Sewing} {leafCoordinates : Refinement.Coordinates refined}
    (retained : Coordinates sewing leafCoordinates) : Nat := retained.1.val

/-- The stored count is the same original sewing occurrence-spine length. -/
public theorem count_eq {sewing : exteriors.Sewing} {leafCoordinates : Refinement.Coordinates refined}
    (retained : Coordinates sewing leafCoordinates) : retained.count = sewing.occurrences.length :=
  retained.1.property

/-- Read the same bounded occurrence's saved location and original selected-entry inverse bank. -/
@[expose] public def get {sewing : exteriors.Sewing} {leafCoordinates : Refinement.Coordinates refined}
    (retained : Coordinates sewing leafCoordinates) (index : Fin retained.count) := retained.2.get index

/-- Read the same stored cache through an exact original occurrence-index readback. -/
public def atOccurrence {sewing : exteriors.Sewing} {leafCoordinates : Refinement.Coordinates refined}
    (retained : Coordinates sewing leafCoordinates) (occurrence : exteriors.Occurrence)
    (position : {index : Fin retained.count //
      sewing.occurrences[index.val]'(Nat.lt_of_lt_of_eq index.isLt retained.count_eq) = occurrence}) :
    Mesh.Coordinates.EntryLocation (leafCoordinates.get occurrence.face) occurrence.entry.1 ×
      Occurrence.Coordinates occurrence :=
  Eq.mp (congrArg (fun current : exteriors.Occurrence =>
    Mesh.Coordinates.EntryLocation (leafCoordinates.get current.face) current.entry.1 ×
      Occurrence.Coordinates current) position.property) (retained.get position.val)

end Coordinates

set_option genInjectivity false in
/-- The same saved canonical seam and both original occurrence caches at their retained bounded positions.

This is a nominal record of existing values. The two occurrence
positions are found once; each cache is transported by its complete Entry
readback to the same original saved seam selection. No pairing is rerun.
-/
public structure ContactAt (sewing : exteriors.Sewing)
    (leafCoordinates : Refinement.Coordinates refined) (retained : Coordinates sewing leafCoordinates)
    (index : Fin sewing.candidates.length) : Type 1 where
  /-- The retained canonical seam with its equality to `sewing.get index`. -/
  seamData : {value : (sewing.candidateAt index).Seam // value = sewing.get index}
  /-- The bounded position of the first candidate occurrence in the retained coordinate table. -/
  firstPosition : {position : Fin retained.count //
    sewing.occurrences[position.val]'(Nat.lt_of_lt_of_eq position.isLt retained.count_eq) =
      (sewing.candidateAt index).first}
  /-- The bounded position of the last candidate occurrence in the retained coordinate table. -/
  lastPosition : {position : Fin retained.count //
    sewing.occurrences[position.val]'(Nat.lt_of_lt_of_eq position.isLt retained.count_eq) =
      (sewing.candidateAt index).last}
  /-- The retained leaf location and inverse coordinate bank for the first side of the seam. -/
  firstData :
    Mesh.Coordinates.EntryLocation (leafCoordinates.get (sewing.candidateAt index).first.face) seamData.val.first.1 ×
    Mesh.EdgeBank.Entry.Coordinates (refined.mesh (sewing.candidateAt index).first.face) seamData.val.first.1
  /-- The retained leaf location and inverse coordinate bank for the last side of the seam. -/
  lastData :
    Mesh.Coordinates.EntryLocation (leafCoordinates.get (sewing.candidateAt index).last.face) seamData.val.last.1 ×
    Mesh.EdgeBank.Entry.Coordinates (refined.mesh (sewing.candidateAt index).last.face) seamData.val.last.1

/-- Retain one original canonical candidate's seam and exact original occurrence caches.

Only original locateOccurrence searches run, once for each candidate end.
The supplied occurrence bank is reused, and get_retainsEntries transports
its same values to the already materialized original seam selections.
-/
private def prepareContact (sewing : exteriors.Sewing)
    (leafCoordinates : Refinement.Coordinates refined) (retained : Coordinates sewing leafCoordinates)
    (index : Fin sewing.candidates.length) : ContactAt sewing leafCoordinates retained index :=
  let candidate := sewing.candidateAt index
  let seam := sewing.get index
  let firstFound := sewing.locateOccurrence candidate.first
  let lastFound := sewing.locateOccurrence candidate.last
  let firstPosition : {position : Fin retained.count //
      sewing.occurrences[position.val]'(Nat.lt_of_lt_of_eq position.isLt retained.count_eq) = candidate.first} :=
    ⟨Fin.cast retained.count_eq.symm firstFound.val, firstFound.property⟩
  let lastPosition : {position : Fin retained.count //
      sewing.occurrences[position.val]'(Nat.lt_of_lt_of_eq position.isLt retained.count_eq) = candidate.last} :=
    ⟨Fin.cast retained.count_eq.symm lastFound.val, lastFound.property⟩
  let firstSaved := retained.atOccurrence candidate.first firstPosition
  let lastSaved := retained.atOccurrence candidate.last lastPosition
  have firstSame : seam.first.1 = candidate.first.entry.1 :=
    congrArg Prod.fst (sewing.get_retainsEntries index).1
  have lastSame : seam.last.1 = candidate.last.entry.1 :=
    congrArg Prod.fst (sewing.get_retainsEntries index).2
  let first : Mesh.Coordinates.EntryLocation (leafCoordinates.get candidate.first.face) seam.first.1 ×
      Mesh.EdgeBank.Entry.Coordinates (refined.mesh candidate.first.face) seam.first.1 :=
    Eq.mpr (congrArg (fun entry =>
      Mesh.Coordinates.EntryLocation (leafCoordinates.get candidate.first.face) entry ×
        Mesh.EdgeBank.Entry.Coordinates (refined.mesh candidate.first.face) entry) firstSame) firstSaved
  let last : Mesh.Coordinates.EntryLocation (leafCoordinates.get candidate.last.face) seam.last.1 ×
      Mesh.EdgeBank.Entry.Coordinates (refined.mesh candidate.last.face) seam.last.1 :=
    Eq.mpr (congrArg (fun entry =>
      Mesh.Coordinates.EntryLocation (leafCoordinates.get candidate.last.face) entry ×
        Mesh.EdgeBank.Entry.Coordinates (refined.mesh candidate.last.face) entry) lastSame) lastSaved
  ⟨⟨seam, rfl⟩, firstPosition, lastPosition, first, last⟩

/-- Materialized original canonical-contact caches, with the actual candidate dimension retained. -/
@[expose] public def Contacts (sewing : exteriors.Sewing)
    (leafCoordinates : Refinement.Coordinates refined) (retained : Coordinates sewing leafCoordinates) : Type 2 :=
  (count : {value : Nat // value = sewing.candidates.length}) ×
    DependentVector fun index : Fin count.val =>
      ContactAt sewing leafCoordinates retained (Fin.cast count.property index)

/-- Prepare every canonical contact cache once before rational-point or tolerance callbacks. -/
public def prepareContacts (sewing : exteriors.Sewing)
    (leafCoordinates : Refinement.Coordinates refined) (retained : Coordinates sewing leafCoordinates) :
    Contacts sewing leafCoordinates retained :=
  let count := sewing.candidates.length
  let contacts := DependentVector.ofFn (size := count) fun index : Fin count =>
    prepareContact sewing leafCoordinates retained index
  ⟨⟨count, rfl⟩, contacts⟩

namespace Contacts

/-- Read the actual saved canonical-candidate count. -/
@[expose] public def count {sewing : exteriors.Sewing} {leafCoordinates : Refinement.Coordinates refined}
    {retained : Coordinates sewing leafCoordinates} (contacts : Contacts sewing leafCoordinates retained) : Nat :=
  contacts.1.val

/-- The stored contact count is the original retained candidate-list length. -/
public theorem count_eq {sewing : exteriors.Sewing} {leafCoordinates : Refinement.Coordinates refined}
    {retained : Coordinates sewing leafCoordinates} (contacts : Contacts sewing leafCoordinates retained) :
    contacts.count = sewing.candidates.length := contacts.1.property

/-- Read a saved canonical seam and both original location/inverse caches without preparing anything. -/
@[expose] public def get {sewing : exteriors.Sewing} {leafCoordinates : Refinement.Coordinates refined}
    {retained : Coordinates sewing leafCoordinates} (contacts : Contacts sewing leafCoordinates retained)
    (index : Fin contacts.count) :
    ContactAt sewing leafCoordinates retained (Fin.cast contacts.count_eq index) := contacts.2.get index

/-- Read the same canonical contact selected by an already retained regular-seam location.

The original SharedSeam carries its complete input orientation and saved
candidate position. Only the retained contact-vector lookup is performed;
no occurrence search, pairing or endpoint comparison is reconstructed.
-/
@[expose] public def atShared {sewing : exteriors.Sewing} {leafCoordinates : Refinement.Coordinates refined}
    {retained : Coordinates sewing leafCoordinates} (contacts : Contacts sewing leafCoordinates retained)
    {first : exteriors.Occurrence} {lastFace : Fin faces.regulars.length}
    (shared : sewing.SharedSeam first lastFace) :
    ContactAt sewing leafCoordinates retained shared.location.val :=
  contacts.get (Fin.cast contacts.count_eq.symm shared.location.val)

end Contacts

namespace ContactAt

variable {sewing : exteriors.Sewing} {leafCoordinates : Refinement.Coordinates refined}
  {retained : Coordinates sewing leafCoordinates} {index : Fin sewing.candidates.length}

/-- Read the same stored original seam comparison at this canonical candidate. -/
@[expose] public def seam (contact : ContactAt sewing leafCoordinates retained index) := contact.seamData.val

/-- The retained seam is the exact original sewing comparison at that candidate position. -/
public theorem seam_eq (contact : ContactAt sewing leafCoordinates retained index) :
    contact.seam = sewing.get index := contact.seamData.property

/-- Read the same actual first-entry bounded leaf/side location. -/
@[expose] public def firstLocation (contact : ContactAt sewing leafCoordinates retained index) := contact.firstData.1

/-- Read the same actual last-entry bounded leaf/side location. -/
@[expose] public def lastLocation (contact : ContactAt sewing leafCoordinates retained index) := contact.lastData.1

/-- Read the same original first-entry inverse bank retained before point queries. -/
@[expose] public def firstInverse (contact : ContactAt sewing leafCoordinates retained index) := contact.firstData.2

/-- Read the same original last-entry inverse bank retained before point queries. -/
@[expose] public def lastInverse (contact : ContactAt sewing leafCoordinates retained index) := contact.lastData.2

/-- Prepare actual whole-face contact queries from the same canonical retained seam and supplied signed outputs.

The two cell budgets and meshes remain independent. Both signed sample
families are actual inputs, so their saved geometric outputs are not
replaced. The returned tuple retains both QueryAt values and both complete
program comparisons before any later tolerance requests.
-/
public def prepareQueries (cells : faces.CellMeshes edges) (refined : Refinement cells chosenDepth)
    (exteriors : Exteriors refined) (sewing : exteriors.Sewing)
    (leafCoordinates : Refinement.Coordinates refined) (retained : Coordinates sewing leafCoordinates)
    (index : Fin sewing.candidates.length) (contact : ContactAt sewing leafCoordinates retained index)
    (sheet : Fin degree.value) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (firstSamples : Mesh.EdgeBank.Entry.SignedSamples
      ((cells.get (sewing.candidateAt index).first.face).budget.withDepthFloor
        (cells.get (sewing.candidateAt index).first.face).comparison.floor |>.withDepthFloor chosenDepth)
      (refined.mesh (sewing.candidateAt index).first.face) (refined.moves (sewing.candidateAt index).first.face)
      contact.seam.first.1 contact.seam.first.2.property.1 contact.firstInverse
      contact.seam.first.2.val sheet time unit)
    (lastSamples : Mesh.EdgeBank.Entry.SignedSamples
      ((cells.get (sewing.candidateAt index).last.face).budget.withDepthFloor
        (cells.get (sewing.candidateAt index).last.face).comparison.floor |>.withDepthFloor chosenDepth)
      (refined.mesh (sewing.candidateAt index).last.face) (refined.moves (sewing.candidateAt index).last.face)
      contact.seam.last.1 contact.seam.last.2.property.1 contact.lastInverse
      contact.seam.last.2.val (contact.seam.lastSheet sheet) (1 - time)
      (Mesh.EdgeBank.Entry.orientedTime_inside true unit)) :=
  let candidate := sewing.candidateAt index
  let firstOriginal := cells.get candidate.first.face
  let lastOriginal := cells.get candidate.last.face
  let firstBudget := firstOriginal.budget.withDepthFloor firstOriginal.comparison.floor |>.withDepthFloor chosenDepth
  let lastBudget := lastOriginal.budget.withDepthFloor lastOriginal.comparison.floor |>.withDepthFloor chosenDepth
  let firstMesh := refined.mesh candidate.first.face
  let lastMesh := refined.mesh candidate.last.face
  let firstMoves := refined.moves candidate.first.face
  let lastMoves := refined.moves candidate.last.face
  let firstCoordinates := leafCoordinates.get candidate.first.face
  let lastCoordinates := leafCoordinates.get candidate.last.face
  Mesh.EdgeBank.Seam.prepareQueries firstBudget firstMesh firstMoves lastBudget lastMesh lastMoves
    candidate.first.key contact.seam firstCoordinates lastCoordinates contact.firstLocation contact.lastLocation
    contact.firstInverse contact.lastInverse sheet time unit firstSamples lastSamples

end ContactAt

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
