module

public import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Data.Fin.Bijection.Path
import Purelib.Data.List.Map
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Polygon.Stokes

/-! A supplied coordinate word is located in one actual retained exterior.
Its original bounded positions, selected move payloads and indexed lift
are stored once, and sheet propagation uses those same selected payloads. -/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {bank : EdgeBank mesh}

namespace Exterior

/-- The original bounded locations and cached signed moves of a displayed coordinate word.

The two numerical lists remain actual values. Their equations retain the
same exterior positions and the supplied coordinate word, without replacing
an indexed occurrence by a coordinate-only identifier.
-/
@[expose] def LocatedWord (exterior : Exterior bank) (keys : List PreparedBoxBoundary.Edge) : Type 1 :=
  (positions : List (Fin exterior.entries.length)) ×
    {entries : List (Entry mesh.vertices × Bool) //
      entries = positions.map exterior.entryAt ∧ entries.map (fun selected => signedKey selected.1 selected.2) = keys}

/-- Locate each displayed coordinate edge once in the same saved exterior.

Structural recursion retains the supplied word order and repeated
occurrences. The original finite lookup reads the saved exterior entries;
no mesh, move, root fibre or complete exterior is reconstructed.
-/
def locateWord (exterior : Exterior bank) :
    (keys : List PreparedBoxBoundary.Edge) →
    (∀ key ∈ keys, key ∈ PreparedBoxBoundary.boundaryEdges budget.depth cell.box) → LocatedWord exterior keys
  | [], _ => ⟨[], ⟨[], rfl, rfl⟩⟩
  | head :: tail, covered =>
      let selected := exterior.locateKey head (covered head List.mem_cons_self)
      let entry := exterior.entryAt selected.val
      let remaining := locateWord exterior tail (fun key member => covered key (List.mem_cons_of_mem head member))
      ⟨selected.val :: remaining.1, ⟨entry :: remaining.2.val,
        congrArg (List.cons entry) remaining.2.property.1,
        congrArg₂ List.cons selected.property remaining.2.property.2⟩⟩

namespace LocatedWord

/-- Read the same cached signed entries without repeating exterior lookup. -/
@[expose] def entries {exterior : Exterior bank} {keys : List PreparedBoxBoundary.Edge}
    (word : LocatedWord exterior keys) : List (Entry mesh.vertices × Bool) := word.2.val

/-- The retained signed-entry spine has the same length as its exterior position spine. -/
theorem entries_position_length {exterior : Exterior bank} {keys : List PreparedBoxBoundary.Edge}
    (word : LocatedWord exterior keys) : word.entries.length = word.1.length :=
  (congrArg List.length word.2.property.1).trans (Map.length_map exterior.entryAt word.1)

/-- Read the same bounded exterior occurrence from the saved location word. -/
@[expose] def exteriorPosition {exterior : Exterior bank} {keys : List PreparedBoxBoundary.Edge}
    (word : LocatedWord exterior keys) (index : Fin word.entries.length) : Fin exterior.entries.length :=
  word.1[index.val]'(index.isLt.trans_eq (entries_position_length word))

/-- The original position reads the same complete move entry and orientation as the saved word. -/
theorem entryAt_exteriorPosition {exterior : Exterior bank} {keys : List PreparedBoxBoundary.Edge}
    (word : LocatedWord exterior keys) (index : Fin word.entries.length) :
    word.entries[index.val]'index.isLt = exterior.entryAt (word.exteriorPosition index) := by
  have positionBound : index.val < word.1.length := index.isLt.trans_eq (entries_position_length word)
  have mappedBound : index.val < (word.1.map exterior.entryAt).length :=
    index.isLt.trans_eq (congrArg List.length word.2.property.1)
  exact (getElem_congr word.2.property.1 (Eq.refl index.val) index.isLt).trans
    (Map.getElem_map exterior.entryAt word.1 index.val positionBound mappedBound)

/-- The cached signed entries erase to the identical displayed coordinate word. -/
theorem keys_eq {exterior : Exterior bank} {keys : List PreparedBoxBoundary.Edge}
    (word : LocatedWord exterior keys) :
    word.entries.map (fun selected => signedKey selected.1 selected.2) = keys := word.2.property.2

/-- Every cached signed payload belongs to its same actual exterior entry spine. -/
theorem entry_mem {exterior : Exterior bank} {keys : List PreparedBoxBoundary.Edge}
    (word : LocatedWord exterior keys) (selected : Entry mesh.vertices × Bool) (member : selected ∈ word.entries) :
    selected ∈ exterior.entries := by
  have mapped : selected ∈ word.1.map exterior.entryAt := word.2.property.1 ▸ member
  refine Exists.elim (Map.mem_map.mp mapped) ?_
  intro position retained
  exact retained.2 ▸ List.getElem_mem position.isLt

/-- Every cached move remains in its original complete fine move bank. -/
theorem bank_member {exterior : Exterior bank} {keys : List PreparedBoxBoundary.Edge}
    (word : LocatedWord exterior keys) (selected : Entry mesh.vertices × Bool) (member : selected ∈ word.entries) :
    selected.1 ∈ bank.entries := exterior.entries_mem selected (word.entry_mem selected member)

/-- The actual cached signed matching agrees with lookup at its same retained coordinate key. -/
private theorem selected_lookup {exterior : Exterior bank} {keys : List PreparedBoxBoundary.Edge}
    (word : LocatedWord exterior keys) (selected : Entry mesh.vertices × Bool) (member : selected ∈ word.entries)
    (sheet : Fin degree.value) :
    (lookup (signedKey selected.1 selected.2).1 (signedKey selected.1 selected.2).2 bank.entries).forward sheet =
      (signedMatching selected.1 selected.2).forward sheet := by
  cases reversed : selected.2 with
  | false => exact lookup_agrees selected.1 sheet bank.entries (word.bank_member selected member)
  | true => exact lookup_reverse selected.1 sheet bank.entries (word.bank_member selected member)

/-- The cached move word propagates the same sheet as lookup along its complete displayed coordinate word. -/
theorem matching {exterior : Exterior bank} {keys : List PreparedBoxBoundary.Edge}
    (word : LocatedWord exterior keys) (sheet : Fin degree.value) :
    (Fin.Bijection.along (fun selected => signedMatching selected.1 selected.2) word.entries).forward sheet =
      (Fin.Bijection.along (fun key => lookup key.1 key.2 bank.entries) keys).forward sheet := by
  let read := fun selected : Entry mesh.vertices × Bool => signedKey selected.1 selected.2
  let step := fun key : PreparedBoxBoundary.Edge => lookup key.1 key.2 bank.entries
  have same := Fin.Bijection.along_congr
    (fun selected => signedMatching selected.1 selected.2) (fun selected => step (read selected))
    word.entries (fun selected member label => (word.selected_lookup selected member label).symm) sheet
  have mapped := Fin.Bijection.along_map step read word.entries sheet
  exact same.trans (mapped.symm.trans
    (congrArg (fun keys => (Fin.Bijection.along step keys).forward sheet) word.keys_eq))

end LocatedWord

/-- One retained location word and its actual indexed lift at a supplied original sheet.

The indexed edge list is stored as a value, rather than hidden as a
constructor-valued type index. Its exact equation points to the original
liftEntries operation on the same cached fine signed entries.
-/
@[expose] def LiftedWord (exterior : Exterior bank) (keys : List PreparedBoxBoundary.Edge)
    (sheet : Fin degree.value) : Type 1 :=
  (located : LocatedWord exterior keys) ×
    {lifted : List (OrientedEdge mesh.vertices.count) // lifted = liftEntries located.entries sheet}

/-- Locate the supplied coordinate word and lift its cached fine entries exactly once. -/
def liftWord (exterior : Exterior bank) (keys : List PreparedBoxBoundary.Edge)
    (covered : ∀ key ∈ keys, key ∈ PreparedBoxBoundary.boundaryEdges budget.depth cell.box)
    (sheet : Fin degree.value) : LiftedWord exterior keys sheet :=
  let located := exterior.locateWord keys covered
  let lifted := liftEntries located.entries sheet
  ⟨located, lifted, rfl⟩

namespace LiftedWord

/-- Read the same already lifted indexed edge word. -/
@[expose] def edges {exterior : Exterior bank} {keys : List PreparedBoxBoundary.Edge} {sheet : Fin degree.value}
    (word : LiftedWord exterior keys sheet) : List (OrientedEdge mesh.vertices.count) := word.2.val

/-- Erasing the retained indexed vertices reads exactly the supplied ordered coordinate word. -/
theorem coordinates {exterior : Exterior bank} {keys : List PreparedBoxBoundary.Edge} {sheet : Fin degree.value}
    (word : LiftedWord exterior keys sheet) :
    word.edges.map (fun edge => (mesh.vertices.coordinate edge.start, mesh.vertices.coordinate edge.finish)) = keys :=
  (congrArg (List.map (fun edge => (mesh.vertices.coordinate edge.start, mesh.vertices.coordinate edge.finish)))
    word.2.property).trans ((liftEntries_coordinates word.1.entries sheet).trans word.1.keys_eq)

/-- The retained indexed word has the exact endpoints of the supplied coordinate path and sheet fold. -/
theorem endpoints {exterior : Exterior bank} {keys : List PreparedBoxBoundary.Edge} {sheet : Fin degree.value}
    (word : LiftedWord exterior keys sheet) (first last : Gaussian.Basic.Canonical)
    (firstMember : first ∈ mesh.vertices.coordinates) (lastMember : last ∈ mesh.vertices.coordinates)
    (path : PathEndpoints Prod.fst Prod.snd keys first last) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish word.edges
      (mesh.vertices.index first firstMember sheet)
      (mesh.vertices.index last lastMember
        ((Fin.Bijection.along (fun key => lookup key.1 key.2 bank.entries) keys).forward sheet)) := by
  have original : PathEndpoints Prod.fst Prod.snd
      (word.1.entries.map (fun selected => signedKey selected.1 selected.2)) first last := word.1.keys_eq.symm ▸ path
  have lifted := liftEntries_endpoints word.1.entries first last firstMember lastMember original sheet
  have finish := congrArg (mesh.vertices.index last lastMember) (word.1.matching sheet)
  exact Eq.mpr (congrArg (fun edges => PathEndpoints OrientedEdge.start OrientedEdge.finish edges
    (mesh.vertices.index first firstMember sheet)
    (mesh.vertices.index last lastMember
      ((Fin.Bijection.along (fun key : PreparedBoxBoundary.Edge => lookup key.1 key.2 bank.entries)
        keys).forward sheet))) word.2.property) (lifted.castFinish finish)

/-- Each retained indexed descendant belongs to the same actual fine exterior sheet family. -/
theorem edge_mem {exterior : Exterior bank} {keys : List PreparedBoxBoundary.Edge} {sheet : Fin degree.value}
    (word : LiftedWord exterior keys sheet) (edge : OrientedEdge mesh.vertices.count) (member : edge ∈ word.edges) :
    edge ∈ exterior.edges := by
  have lifted : edge ∈ liftEntries word.1.entries sheet := word.2.property ▸ member
  refine Exists.elim (liftEntries_origin word.1.entries sheet edge lifted) ?_
  intro selected retained
  refine Exists.elim retained.2 ?_
  intro source same
  refine Exists.elim (Map.mem_map.mp (show selected ∈ word.1.1.map exterior.entryAt from
    word.1.2.property.1 ▸ retained.1)) ?_
  intro position atPosition
  exact same ▸ (atPosition.2 ▸ exterior.entryAt_indexed_mem position source)

end LiftedWord

end Exterior

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank
