module

public import Purelib.RootIsolation.Power.Mesh.Exterior.Words
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Topology.Polygon.Stokes
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Data.Fin.Bijection.Path
import Purelib.Data.List.Map

/-! Indexed occurrences of a retained exterior word keep their exact
prefix sheet labels and original endpoint root programs. The readbacks
use the stored lifted edge list and selected move list; no lifting,
location search or root preparation is repeated. -/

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

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {bank : EdgeBank mesh}

/-- A lifted occurrence reads its same selected move at the label propagated through its original prefix.

The index bounds retain both original lists. Structural recursion follows
exactly the preceding signed entries and their retained forward actions;
no label is inferred from the complete word's final sheet.
-/
theorem liftEntries_getElem (entries : List (Entry mesh.vertices × Bool))
    (sheet : Fin degree.value) (index : Nat) (bound : index < entries.length)
    (liftedBound : index < (liftEntries entries sheet).length) :
    (liftEntries entries sheet)[index]'liftedBound =
      let selected := entries[index]'bound
      selected.1.indexedEdge selected.2
        ((Fin.Bijection.along (fun entry => signedMatching entry.1 entry.2)
          (entries.take index)).forward sheet) := by
  induction entries generalizing sheet index with
  | nil => exact (Nat.not_lt_zero index bound).elim
  | cons head tail retained =>
      cases index with
      | zero =>
          exact getElem_congr (liftEntries_cons head tail sheet) (Eq.refl 0) liftedBound
      | succ index =>
          let next := (signedMatching head.1 head.2).forward sheet
          have tailBound : index < (liftEntries tail next).length :=
            Nat.lt_of_succ_lt_succ
              (liftedBound.trans_eq (congrArg List.length (liftEntries_cons head tail sheet)))
          have read := getElem_congr (liftEntries_cons head tail sheet) (Eq.refl (index + 1)) liftedBound
          exact read.trans (retained next index (Nat.lt_of_succ_lt_succ bound) tailBound)

/-- Both lifted endpoints use the exact labels before and after the selected original occurrence.

The source label belongs to the strict prefix; the finish label belongs
to the prefix including that same signed move. Original coordinate
membership witnesses and bounded indexed fibres remain unchanged.
-/
theorem liftEntries_getElem_endpoints (entries : List (Entry mesh.vertices × Bool))
    (sheet : Fin degree.value) (index : Nat) (bound : index < entries.length)
    (liftedBound : index < (liftEntries entries sheet).length) :
    let selected := entries[index]'bound
    let edge := (liftEntries entries sheet)[index]'liftedBound
    edge.start = mesh.vertices.index (signedKey selected.1 selected.2).1
        (selected.1.signedFirstMember selected.2)
        ((Fin.Bijection.along (fun entry => signedMatching entry.1 entry.2)
          (entries.take index)).forward sheet) ∧
      edge.finish = mesh.vertices.index (signedKey selected.1 selected.2).2
        (selected.1.signedLastMember selected.2)
        ((Fin.Bijection.along (fun entry => signedMatching entry.1 entry.2)
          (entries.take (index + 1))).forward sheet) := by
  induction entries generalizing sheet index with
  | nil => exact (Nat.not_lt_zero index bound).elim
  | cons head tail retained =>
      cases index with
      | zero =>
          have read := getElem_congr (liftEntries_cons head tail sheet) (Eq.refl 0) liftedBound
          have endpoints := head.1.indexedEdge_endpoints head.2 sheet
          exact ⟨(congrArg OrientedEdge.start read).trans endpoints.1,
            (congrArg OrientedEdge.finish read).trans endpoints.2⟩
      | succ index =>
          let next := (signedMatching head.1 head.2).forward sheet
          have tailBound : index < (liftEntries tail next).length :=
            Nat.lt_of_succ_lt_succ
              (liftedBound.trans_eq (congrArg List.length (liftEntries_cons head tail sheet)))
          have read := getElem_congr (liftEntries_cons head tail sheet) (Eq.refl (index + 1)) liftedBound
          have endpoints := retained next index (Nat.lt_of_succ_lt_succ bound) tailBound
          exact ⟨(congrArg OrientedEdge.start read).trans endpoints.1,
            (congrArg OrientedEdge.finish read).trans endpoints.2⟩

namespace Exterior

namespace LocatedWord

/-- The selected-entry spine retains exactly the extent of its displayed coordinate word. -/
theorem entries_length {exterior : Exterior bank} {keys : List PreparedBoxBoundary.Edge}
    (word : LocatedWord exterior keys) : word.entries.length = keys.length :=
  (Map.length_map (fun selected : Entry mesh.vertices × Bool => signedKey selected.1 selected.2)
    word.entries).symm.trans (congrArg List.length word.keys_eq)

/-- Every retained prefix propagates its exact label along the same displayed coordinate prefix.

The proof restricts the original position and entry lists to the same
count, then uses the existing matching law. These prefix views occur only
in the proof; no executable location or move bank is rebuilt.
-/
theorem matching_take {exterior : Exterior bank} {keys : List PreparedBoxBoundary.Edge}
    (word : LocatedWord exterior keys) (sheet : Fin degree.value) (count : Nat) :
    (Fin.Bijection.along (fun selected => signedMatching selected.1 selected.2)
      (word.entries.take count)).forward sheet =
      (Fin.Bijection.along (fun key => lookup key.1 key.2 bank.entries)
        (keys.take count)).forward sheet := by
  have entries : word.entries.take count = (word.1.take count).map exterior.entryAt :=
    (congrArg (fun entries : List (Entry mesh.vertices × Bool) => entries.take count)
      word.2.property.1).trans (Map.map_take exterior.entryAt word.1 count).symm
  have displayed : (word.entries.take count).map
      (fun selected => signedKey selected.1 selected.2) = keys.take count :=
    (Map.map_take (fun selected : Entry mesh.vertices × Bool => signedKey selected.1 selected.2)
      word.entries count).trans
      (congrArg (fun keys : List PreparedBoxBoundary.Edge => keys.take count) word.keys_eq)
  let retainedPrefix : LocatedWord exterior (keys.take count) :=
    ⟨word.1.take count, ⟨word.entries.take count, entries, displayed⟩⟩
  exact retainedPrefix.matching sheet

end LocatedWord

namespace LiftedWord

variable {exterior : Exterior bank} {keys : List PreparedBoxBoundary.Edge} {sheet : Fin degree.value}

/-- The stored lifted spine has the same extent as its same retained selected-entry spine. -/
theorem entries_length (word : LiftedWord exterior keys sheet) :
    word.edges.length = word.1.entries.length :=
  (congrArg List.length word.2.property).trans (liftEntries_length word.1.entries sheet)

/-- A saved lifted edge is the same selected signed move at its actual propagated source label.

The original bounded edge position is retained. Its entry position comes
from the stored length equation, and the label comes from the same
coordinate prefix read through the original fine move bank.
-/
theorem getElem (word : LiftedWord exterior keys sheet) (index : Fin word.edges.length) :
    word.edges[index.val]'index.isLt =
      let selected := word.1.entries[index.val]'(index.isLt.trans_eq word.entries_length)
      selected.1.indexedEdge selected.2
        ((Fin.Bijection.along (fun key => lookup key.1 key.2 bank.entries)
          (keys.take index.val)).forward sheet) := by
  let selected := word.1.entries[index.val]'(index.isLt.trans_eq word.entries_length)
  have liftedBound : index.val < (liftEntries word.1.entries sheet).length :=
    index.isLt.trans_eq (congrArg List.length word.2.property)
  have same := getElem_congr word.2.property (Eq.refl index.val) index.isLt
  have original := liftEntries_getElem word.1.entries sheet index.val
    (index.isLt.trans_eq word.entries_length) liftedBound
  exact same.trans (original.trans
    (congrArg (selected.1.indexedEdge selected.2) (word.1.matching_take sheet index.val)))

/-- Saved edge endpoints are the original fine fibres at their actual coordinate-prefix labels.

The finish label is obtained from the prefix through the indexed edge,
not merely from the complete word's final label. All coordinates and
membership proofs belong to the same retained selected entry and mesh.
-/
theorem getElem_endpoints (word : LiftedWord exterior keys sheet) (index : Fin word.edges.length) :
    let selected := word.1.entries[index.val]'(index.isLt.trans_eq word.entries_length)
    let edge := word.edges[index.val]'index.isLt
    edge.start = mesh.vertices.index (signedKey selected.1 selected.2).1
        (selected.1.signedFirstMember selected.2)
        ((Fin.Bijection.along (fun key => lookup key.1 key.2 bank.entries)
          (keys.take index.val)).forward sheet) ∧
      edge.finish = mesh.vertices.index (signedKey selected.1 selected.2).2
        (selected.1.signedLastMember selected.2)
        ((Fin.Bijection.along (fun key => lookup key.1 key.2 bank.entries)
          (keys.take (index.val + 1))).forward sheet) := by
  let selected := word.1.entries[index.val]'(index.isLt.trans_eq word.entries_length)
  have liftedBound : index.val < (liftEntries word.1.entries sheet).length :=
    index.isLt.trans_eq (congrArg List.length word.2.property)
  have same := getElem_congr word.2.property (Eq.refl index.val) index.isLt
  have original := liftEntries_getElem_endpoints word.1.entries sheet index.val
    (index.isLt.trans_eq word.entries_length) liftedBound
  constructor
  · exact ((congrArg OrientedEdge.start same).trans original.1).trans
      (congrArg (mesh.vertices.index (signedKey selected.1 selected.2).1
        (selected.1.signedFirstMember selected.2)) (word.1.matching_take sheet index.val))
  · exact ((congrArg OrientedEdge.finish same).trans original.2).trans
      (congrArg (mesh.vertices.index (signedKey selected.1 selected.2).2
        (selected.1.signedLastMember selected.2)) (word.1.matching_take sheet (index.val + 1)))

/-- The selected move at a saved edge position reads the same displayed coordinate key.

The original bounded position is transported only through the retained
length equations and map readback. This identifies the actual selected
signed endpoints with the same supplied fine coordinate interval.
-/
theorem getElem_key (word : LiftedWord exterior keys sheet) (index : Fin word.edges.length) :
    signedKey
      (word.1.entries[index.val]'(index.isLt.trans_eq word.entries_length)).1
      (word.1.entries[index.val]'(index.isLt.trans_eq word.entries_length)).2 =
      keys[index.val]'(index.isLt.trans_eq (word.entries_length.trans word.1.entries_length)) := by
  let read := fun selected : Entry mesh.vertices × Bool => signedKey selected.1 selected.2
  have entryBound : index.val < word.1.entries.length := index.isLt.trans_eq word.entries_length
  have mappedBound : index.val < (word.1.entries.map read).length :=
    entryBound.trans_eq (Map.length_map read word.1.entries).symm
  exact (Map.getElem_map read word.1.entries index.val entryBound mappedBound).symm.trans
    (getElem_congr word.1.keys_eq (Eq.refl index.val) mappedBound)

/-- Both saved endpoint root programs are the same original fine-fibre values at those prefix labels.

Only the fixed retained value projection is applied to the endpoint
readbacks. No root program, selected move, coordinate cache or lifted word
is produced by this theorem.
-/
theorem getElem_values (word : LiftedWord exterior keys sheet) (index : Fin word.edges.length) :
    let selected := word.1.entries[index.val]'(index.isLt.trans_eq word.entries_length)
    let edge := word.edges[index.val]'index.isLt
    (mesh.vertices.value edge.start, mesh.vertices.value edge.finish) =
      (mesh.vertices.valueAt (signedKey selected.1 selected.2).1
        (selected.1.signedFirstMember selected.2)
        ((Fin.Bijection.along (fun key => lookup key.1 key.2 bank.entries)
          (keys.take index.val)).forward sheet),
        mesh.vertices.valueAt (signedKey selected.1 selected.2).2
          (selected.1.signedLastMember selected.2)
          ((Fin.Bijection.along (fun key => lookup key.1 key.2 bank.entries)
            (keys.take (index.val + 1))).forward sheet)) := by
  have endpoints := word.getElem_endpoints index
  exact Prod.ext
    ((congrArg mesh.vertices.value endpoints.1).trans (mesh.vertices.value_index _ _ _))
    ((congrArg mesh.vertices.value endpoints.2).trans (mesh.vertices.value_index _ _ _))

end LiftedWord

end Exterior

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank
