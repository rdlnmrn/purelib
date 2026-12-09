module

public import Purelib.Topology.Mesh.IndexedQuadrilaterals.Rows.FaceIncidence
import Purelib.Topology.Mesh.IndexedQuadrilaterals.Rows.Boundary
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse
import Purelib.Data.List.Split
import Purelib.Data.List.Zip
import Purelib.Tactic.QuotientFreeOmega

/-! # Four oriented boundary words of an actual indexed row mesh -/

public section

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral.Rows.Triangulation

open Purelib.Data
open Purelib.Data.List
open Purelib.Topology.Surface.Triangulation

universe u v w

variable {Row : Type u} {Payload : Type v} {Query : Type w} {count : Nat}
  {length : Row → Fin count → Nat}
  {read : (values : Row) → (row : Fin count) → Fin (length values row) → Payload}
  {minimum : ∀ values row, 2 ≤ length values row} {first : Fin count}
  (retained : Triangulation length read minimum first)

/-- The original saved side words paired in the order of consecutive rows. -/
@[expose] def boundary_neighbors :=
  let side := sideAt retained.sizes retained.sides first
  let middle := List.ofFn (fun position : Fin (count - 2) => side (position.val + 1))
  (side 0 :: middle).zip (middle ++ [side (count - 1)])

/-- The original boundary corners read both ordered endpoints from the same retained vertex bank. -/
@[expose] def boundary_read (query : Payload → Query) (corner : Corner retained.mesh) : Query × Query :=
  (query (retained.vertices corner.vertex), query (retained.vertices corner.next.vertex))

/-- Read the four complete endpoint-query words for the ordered boundary.

The bottom and last side run forward. The top and first side run in
reverse. The radial words read their actual original row values, and the
horizontal words read the same complete global endpoint payloads.
-/
@[expose] def boundary_words (query : Payload → Query) (last : Fin count) :
    List (Query × Query) × List (Query × Query) × List (Query × Query) × List (Query × Query) :=
  let neighbors := retained.boundary_neighbors
  let vertex := fun label => query (retained.vertices label)
  let row (index : Fin count) := List.ofFn (fun position : Fin (length retained.rowValues index) =>
    query (read retained.rowValues index position))
  let endRow := row last
  let startRow := row first
  ⟨neighbors.map (fun pair => (vertex pair.1.1, vertex pair.2.1)), endRow.zip endRow.tail,
    neighbors.reverse.map (fun pair => (vertex pair.2.2.1, vertex pair.1.2.1)),
    (startRow.zip startRow.tail).reverse.map Prod.swap⟩

/-- The exact boundary occurrences and four checked oriented words of this same mesh. -/
@[expose] def Boundary (query : Payload → Query) (last : Fin count) : Type _ :=
  let Occurrences := List (Corner retained.mesh)
  let reading := retained.boundary_read query
  (table : {gluing : Gluing retained.mesh // Incidence gluing}) ×
    {words : Occurrences × Occurrences × Occurrences × Occurrences //
      words.1 ++ (words.2.1 ++ (words.2.2.1 ++ words.2.2.2)) = table.property.boundaryCorners ∧
      (words.1.map reading, words.2.1.map reading, words.2.2.1.map reading, words.2.2.2.map reading) =
        retained.boundary_words query last}

/-- Reading the actual corner table gives the same four stored boundary query words in order. -/
private theorem boundary_words_read (query : Payload → Query) (last : Fin count)
    (firstRead : first.val = 0) (lastRead : last.val = count - 1) (two : 2 ≤ count)
    {gluing : Gluing retained.mesh} (checked : Incidence gluing) :
    let words := retained.boundary_words query last
    checked.boundaryCorners.map (retained.boundary_read query) =
      words.1 ++ (words.2.1 ++ (words.2.2.1 ++ words.2.2.2)) := by
  let words := retained.boundary_words query last
  let side := sideAt retained.sizes retained.sides first
  let vertex := fun label => query (retained.vertices label)
  let sidePairs (index : Nat) := (side index).edges.map (fun edge => (vertex edge.start, vertex edge.finish))
  have following := (congrArg sidePairs lastRead.symm).trans (retained.row_query_pairs query last)
  have current := (congrArg sidePairs firstRead.symm).trans (retained.row_query_pairs query first)
  have replaced := congrArg₂ List.append
    (congrArg (fun word => (words.1 ++ word) ++ words.2.2.1) following)
    (congrArg (fun word => word.reverse.map Prod.swap) current)
  have regrouped : ((words.1 ++ words.2.1) ++ words.2.2.1) ++ words.2.2.2 =
      words.1 ++ (words.2.1 ++ (words.2.2.1 ++ words.2.2.2)) :=
    (Append.append_assoc (words.1 ++ words.2.1) words.2.2.1 words.2.2.2).trans
      (Append.append_assoc words.1 words.2.1 (words.2.2.1 ++ words.2.2.2))
  exact (retained.boundary_corner_pairs checked query).trans
    ((retained.boundary_query_pairs query two).trans (replaced.trans regrouped))

/-- The original pair list has one boundary edge per transition between its saved rows. -/
private theorem neighbors_length (two : 2 ≤ count) : retained.boundary_neighbors.length = count - 1 := by
  let side := sideAt retained.sizes retained.sides first
  let middle := List.ofFn (fun position : Fin (count - 2) => side (position.val + 1))
  have middleLength : middle.length = count - 2 := OfFn.Basic.length_ofFn
  have both : (side 0 :: middle).length = (middle ++ [side (count - 1)]).length :=
    (Append.length_append middle [side (count - 1)]).symm
  exact (Zip.length_zipWith_of_length_eq Prod.mk (side 0 :: middle)
    (middle ++ [side (count - 1)]) both).trans (show middle.length + 1 = count - 1 from by omega0)

/-- The last side's query pairs use its actual stored size minus one. -/
private theorem last_word_length (query : Payload → Query) (last : Fin count) :
    (retained.boundary_words query last).2.1.length =
      sizeAt retained.sizes last.val - 1 := by
  let values := List.ofFn (fun position : Fin (length retained.rowValues last) =>
    query (read retained.rowValues last position))
  have bound : values.tail.length ≤ values.length := List.length_tail.trans_le (Nat.sub_le _ _)
  have paired := congrArg List.length (Zip.map_snd_zip (left := values) (right := values.tail) bound)
  have sizeRead : values.length = sizeAt retained.sizes last.val :=
    OfFn.Basic.length_ofFn.trans (sizeAt_read retained.sizes last).symm
  exact (Map.length_map Prod.snd (values.zip values.tail)).symm.trans
    (paired.trans (List.length_tail.trans (congrArg (fun width => width - 1) sizeRead)))

/-- Prepare the actual four oriented corner words with the supplied row mesh and query projection.

The original incidence table is prepared once. The saved last side size
and row count determine three splits of the actual boundary-corner word.
The proofs bind the entire result to this same table and these queries.
-/
def prepareBoundary (query : Payload → Query) (last : Fin count)
    (firstRead : first.val = 0) (lastRead : last.val = count - 1) (two : 2 ≤ count) :
    retained.Boundary query last := by
  let table := retained.prepareIncidence
  let angular := count - 1
  let radial := sizeAt retained.sizes last.val - 1
  let original := table.property.boundaryCorners
  let bottom := original.splitAt angular
  let following := bottom.2.splitAt radial
  let top := following.2.splitAt angular
  let readPair := retained.boundary_read query
  have angles := retained.neighbors_length two
  have bottomLength : (retained.boundary_words query last).1.length = angular :=
    (Map.length_map _ retained.boundary_neighbors).trans angles
  have topLength : (retained.boundary_words query last).2.2.1.length = angular :=
    (Map.length_map _ retained.boundary_neighbors.reverse).trans ((Reverse.length_reverse _).trans angles)
  have bottomRead := Split.map_parts readPair original angular _ _ bottomLength.symm
    (retained.boundary_words_read query last firstRead lastRead two table.property)
  have followingRead := Split.map_parts readPair bottom.2 radial _ _
    (retained.last_word_length query last).symm bottomRead.2
  have topRead := Split.map_parts readPair following.2 angular _ _ topLength.symm followingRead.2
  have originalRead : bottom.1 ++ (following.1 ++ (top.1 ++ top.2)) = original :=
    (congrArg (fun suffix => bottom.1 ++ (following.1 ++ suffix))
      (Split.append_parts following.2 angular)).trans
      ((congrArg (List.append bottom.1) (Split.append_parts bottom.2 radial)).trans
        (Split.append_parts original angular))
  exact ⟨table, ⟨⟨bottom.1, following.1, top.1, top.2⟩, originalRead,
    congrArg₂ Prod.mk bottomRead.1 (congrArg₂ Prod.mk followingRead.1
      (congrArg₂ Prod.mk topRead.1 topRead.2))⟩⟩

/-- A property of every side's chosen vertex holds for both members of every consecutive pair. -/
private theorem neighbor_property
    (property : SideWord (Fin.Family.total count (sizeAt retained.sizes)) → Prop)
    (all : ∀ position, property (sideAt retained.sizes retained.sides first position))
    (pair : SideWord (Fin.Family.total count (sizeAt retained.sizes)) ×
      SideWord (Fin.Family.total count (sizeAt retained.sizes)))
    (member : pair ∈ retained.boundary_neighbors) : property pair.1 ∧ property pair.2 := by
  let side := sideAt retained.sizes retained.sides first
  let middle := List.ofFn (fun position : Fin (count - 2) => side (position.val + 1))
  change pair ∈ (side 0 :: middle).zip (middle ++ [side (count - 1)]) at member
  have words := Zip.of_mem_zip member
  have interior {word} (inside : word ∈ middle) : property word := by
    obtain ⟨position, read⟩ := OfFn.Basic.mem_ofFn.mp inside
    exact Eq.mp (congrArg property read) (all (position.val + 1))
  constructor
  · rcases Membership.mem_cons.mp words.1 with firstRead | inside
    · exact Eq.mpr (congrArg property firstRead) (all 0)
    · exact interior inside
  · rcases Membership.mem_append.mp words.2 with inside | lastRead
    · exact interior inside
    · exact Eq.mpr (congrArg property (Membership.mem_singleton.mp lastRead)) (all (count - 1))

/-- Each endpoint of a bottom join retains the property of its own first side vertex. -/
theorem boundary_bottom_property (query : Payload → Query) (last : Fin count)
    (property : Query → Prop)
    (all : ∀ position, property (query (retained.vertices (sideAt retained.sizes retained.sides first position).1)))
    {reading : Query × Query} (member : reading ∈ (retained.boundary_words query last).1) :
    property reading.1 ∧ property reading.2 := by
  let read := fun word : SideWord (Fin.Family.total count (sizeAt retained.sizes)) =>
    query (retained.vertices word.1)
  change reading ∈ retained.boundary_neighbors.map (fun pair => (read pair.1, read pair.2)) at member
  obtain ⟨pair, original, same⟩ := Map.mem_map.mp member
  have both := retained.neighbor_property (fun side => property (read side)) all pair original
  exact Eq.mp (congrArg (fun pair => property pair.1 ∧ property pair.2) same) both

/-- Each endpoint of a reversed top join retains the property of its own final side vertex. -/
theorem boundary_top_property (query : Payload → Query) (last : Fin count)
    (property : Query → Prop)
    (all : ∀ position, property
      (query (retained.vertices (sideAt retained.sizes retained.sides first position).2.1)))
    {reading : Query × Query} (member : reading ∈ (retained.boundary_words query last).2.2.1) :
    property reading.1 ∧ property reading.2 := by
  let read := fun word : SideWord (Fin.Family.total count (sizeAt retained.sizes)) =>
    query (retained.vertices word.2.1)
  change reading ∈ retained.boundary_neighbors.reverse.map (fun pair => (read pair.2, read pair.1)) at member
  obtain ⟨pair, original, same⟩ := Map.mem_map.mp member
  have both := retained.neighbor_property (fun side => property (read side)) all pair
    ((Reverse.mem_reverse _).mp original)
  exact Eq.mp (congrArg (fun pair => property pair.1 ∧ property pair.2) same) ⟨both.2, both.1⟩

end Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral.Rows.Triangulation
