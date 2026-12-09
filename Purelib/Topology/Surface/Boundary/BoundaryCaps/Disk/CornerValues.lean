module

public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.Faces
public import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Vector.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Search
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

/-! # Read primitive values at the original opposite disk corners -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk

open Purelib.Data
open Fin.Cyclic.Successor (cyclicSuccessor)
open Gaussian.Basic (Canonical)
open Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)

variable {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}

/-- The center or original rim start at a face corner using the retained length. -/
private def cornerSourceAtCount (disk : Disk component word) (rimCount : Nat)
    (same : rimCount = word.length) (face : Fin disk.1.length) : Fin 3 → Option (Fin word.length) :=
  let start := Fin.cast (disk.word_length.trans same.symm) face
  let finish := cyclicSuccessor ((Nat.zero_le start.val).trans_lt start.isLt) start
  Fin.cases none (Fin.cases (some (Fin.cast same finish)) fun _ => some (Fin.cast same start))

/-- Read the center or original rim occurrence at one ordered disk corner.

The supplied center and rim readings use the same signed corner decoder
as the materialized primitive table on this disk.
-/
public def cornerAtCount {Item : Type u} (disk : Disk component word) (rimCount : Nat)
    (same : rimCount = word.length) (center : Item) (rim : Fin word.length → Item)
    (face : Fin disk.1.length) (slot : Fin 3) : Item :=
  (cornerSourceAtCount disk rimCount same face slot).elim center rim

/-- Apply a reading to the very same selected center or rim occurrence. -/
public theorem cornerAtCount_map {Item : Type u} {Value : Type v}
    (disk : Disk component word) (rimCount : Nat) (same : rimCount = word.length)
    (center : Item) (rim : Fin word.length → Item) (read : Item → Value)
    (face : Fin disk.1.length) (slot : Fin 3) :
    read (disk.cornerAtCount rimCount same center rim face slot) =
      disk.cornerAtCount rimCount same (read center) (fun i => read (rim i)) face slot := by
  unfold cornerAtCount
  cases cornerSourceAtCount disk rimCount same face slot <;> rfl

/-- The original rim indices in the order of the opposite face. -/
private abbrev cornerSource (disk : Disk component word) (face : Fin disk.1.length) :
    Fin 3 → Option (Fin word.length) :=
  cornerSourceAtCount disk word.length rfl face

/-- Read the original corners using the exact retained rim count and a supplied bounded reading.

The actual count is available before materializing the face table.
The signed labels and their original cyclic order are unchanged.
-/
public def cornerValuesAtCount (disk : Disk component word) (rimCount : Nat)
    (same : rimCount = word.length) (rim : Fin word.length → Canonical) (face : Fin disk.1.length) :
    PrimitiveValues 3 :=
  vectorOfFn fun index => (cornerSourceAtCount disk rimCount same face index).elim 0 rim

/-- The materialized corner reads the exact original center or rim occurrence. -/
public theorem cornerValuesAtCount_get (disk : Disk component word) (rimCount : Nat)
    (same : rimCount = word.length) (rim : Fin word.length → Canonical) (face : Fin disk.1.length) (slot : Fin 3) :
    disk.cornerValuesAtCount rimCount same rim face slot = disk.cornerAtCount rimCount same 0 rim face slot :=
  vectorOfFn_apply _ slot

/-- Read the centered primitive at the original three corners of a retained disk face.

The same rim bank stores one centered value at every original rim start.
The opposite disk face reads its center, the following rim start, and the
current rim start, in the order of the actual indexed face.
-/
public def cornerValues (disk : Disk component word) (rim : Data.Vector Canonical word.length)
    (face : Fin disk.1.length) : PrimitiveValues 3 :=
  disk.cornerValuesAtCount word.length rfl rim face

/-- The retained-length reader agrees with the original vector reading at every actual face. -/
public theorem cornerValuesAtCount_eq (disk : Disk component word) (rimCount : Nat)
    (same : rimCount = word.length) (rim : Data.Vector Canonical word.length) (face : Fin disk.1.length) :
    disk.cornerValuesAtCount rimCount same rim face = disk.cornerValues rim face := by
  subst rimCount
  rfl

/-- Pointwise equality of original rim readings preserves each cached face corner. -/
public theorem cornerValuesAtCount_congr (disk : Disk component word) (rimCount : Nat)
    (same : rimCount = word.length) {first last : Fin word.length → Canonical}
    (equal : ∀ position, first position = last position) (face : Fin disk.1.length) :
    disk.cornerValuesAtCount rimCount same first face = disk.cornerValuesAtCount rimCount same last face := by
  apply vector_ext
  intro slot
  unfold cornerValuesAtCount
  rw [vectorOfFn_apply, vectorOfFn_apply]
  cases source : cornerSourceAtCount disk rimCount same face slot with
  | none => rfl
  | some position => exact equal position

/-- The actual disk center has zero centered reading with the retained face count. -/
public theorem cornerValuesAtCount_center (disk : Disk component word) (rimCount : Nat)
    (same : rimCount = word.length) (rim : Fin word.length → Canonical) (face : Fin disk.1.length) :
    disk.cornerValuesAtCount rimCount same rim face 0 = 0 := by
  unfold cornerValuesAtCount
  exact vectorOfFn_apply _ _

/-- The actual disk center has zero centered reading. -/
public theorem cornerValues_center (disk : Disk component word) (rim : Data.Vector Canonical word.length)
    (face : Fin disk.1.length) : disk.cornerValues rim face 0 = 0 :=
  disk.cornerValuesAtCount_center word.length rfl rim face

/-- The two original oriented rim corners read the unchanged adjacent entries of the same bank. -/
public theorem cornerValues_rim (disk : Disk component word) (rim : Data.Vector Canonical word.length)
    (face : Fin disk.1.length) :
    let start := Fin.cast disk.word_length face
    let finish := cyclicSuccessor ((Nat.zero_le start.val).trans_lt start.isLt) start
    disk.cornerValues rim face 1 = rim finish ∧ disk.cornerValues rim face 2 = rim start :=
  ⟨by
    unfold cornerValues cornerValuesAtCount
    exact vectorOfFn_apply _ _, by
    unfold cornerValues cornerValuesAtCount
    exact vectorOfFn_apply _ _⟩

/-- The three readings are ordered by the actual disk vertices on the original closed rim.

The original endpoint law identifies the second vertex with the next
rim start, even when that start is the original first occurrence.
-/
public theorem cornerValues_vertices (disk : Disk component word)
    (face : Fin disk.1.length) :
    let start := Fin.cast disk.word_length face
    let finish := cyclicSuccessor ((Nat.zero_le start.val).trans_lt start.isLt) start
    (word.get start).finish = (word.get finish).start →
    disk.2.val.triangulation.faces face =
      ⟨Fin.natAdd original component, Fin.castAdd count (word.get finish).start,
        Fin.castAdd count (word.get start).start⟩ := by
  intro start finish meeting
  let faceOf (last : Fin original) : OrientedTriangle (original + count) :=
    ⟨Fin.natAdd original component, Fin.castAdd count last, Fin.castAdd count (word.get start).start⟩
  exact (disk.face_eq face).trans (congrArg faceOf meeting)

/-- The next original radial face reads the same primitive value at the common rim corner. -/
public theorem cornerValues_next (disk : Disk component word) (rim : Data.Vector Canonical word.length)
    (face : Fin disk.1.length) :
    let start := Fin.cast disk.word_length face
    let finish := cyclicSuccessor ((Nat.zero_le start.val).trans_lt start.isLt) start
    disk.cornerValues rim (Fin.cast disk.word_length.symm finish) 2 = disk.cornerValues rim face 1 := by
  intro start finish
  have same : Fin.cast disk.word_length (Fin.cast disk.word_length.symm finish) = finish := Fin.ext rfl
  exact ((disk.cornerValues_rim rim _).2.trans (congrArg (fun index => rim index) same)).trans
    (disk.cornerValues_rim rim face).1.symm

/-- Read the actual appended center or original start label in the common disk vertex bank. -/
private def sourceVertex (component : Fin count) (word : List (OrientedEdge original)) :
    Option (Fin word.length) → Fin (original + count) :=
  fun source => source.elim (Fin.natAdd original component) (fun index => Fin.castAdd count (word.get index).start)

/-- The retained rim start labels distinguish the native position and the appended disk center. -/
private theorem sourceVertex_injective (unique : Function.Injective (fun index : Fin word.length =>
    (word.get index).start)) : Function.Injective (sourceVertex component word) := by
  intro first last same
  cases first with
  | none =>
    cases last with
    | none => rfl
    | some last =>
      have read := congrArg (fun label : Fin (original + count) => label.val) same
      change original + component.val = (word.get last).start.val at read
      exact (Nat.not_le_of_gt (word.get last).start.isLt (read ▸ Nat.le_add_right original component.val)).elim
  | some first =>
    cases last with
    | none =>
      have read := congrArg (fun label : Fin (original + count) => label.val) same
      change (word.get first).start.val = original + component.val at read
      exact (Nat.not_le_of_gt (word.get first).start.isLt (read.symm ▸ Nat.le_add_right original component.val)).elim
    | some last =>
      exact congrArg some (unique (Fin.ext (congrArg (fun label : Fin (original + count) => label.val) same)))

/-- An actual disk corner uses the center or original rim occurrence selected by the same reader. -/
private theorem cornerSource_vertex (disk : Disk component word)
    (ordered : ∀ index : Fin word.length, (word.get index).finish =
      (word.get (cyclicSuccessor ((Nat.zero_le index.val).trans_lt index.isLt) index)).start)
    (face : Fin disk.1.length) (slot : Fin 3) :
    corner (disk.2.val.triangulation.faces face) slot = sourceVertex component word (cornerSource disk face slot) := by
  let start := Fin.cast disk.word_length face
  have read := disk.cornerValues_vertices face (ordered start)
  rw [read]
  refine Fin.cases ?_ (fun slot => Fin.cases ?_ ?_ slot) slot
  · rfl
  · rfl
  · intro position
    refine Fin.cases ?_ (fun impossible => Fin.elim0 impossible) position
    rfl

/-- Read an original vertex label from the retained center and bounded rim bank.

The ordered rim search uses the original start labels. The center fills
the appended disk vertex and the labels outside that disk's own fan.
-/
public def vertexReading {Item : Type u} (_disk : Disk component word)
    (center : Item) (rim : Fin word.length → Item) (vertex : Fin (original + count)) : Item :=
  let labels := List.ofFn fun position : Fin word.length => position
  let found := labels.find? fun position => decide (sourceVertex component word (some position) = vertex)
  found.elim center rim

/-- Read the selected center or rim position at its own original vertex label. -/
private theorem vertexReading_source {Item : Type u} (disk : Disk component word)
    (unique : Function.Injective (fun index : Fin word.length => (word.get index).start))
    (center : Item) (rim : Fin word.length → Item) (source : Option (Fin word.length)) :
    disk.vertexReading center rim (sourceVertex component word source) = source.elim center rim := by
  let labels := List.ofFn fun position : Fin word.length => position
  let accepts := fun position =>
    decide (sourceVertex component word (some position) = sourceVertex component word source)
  have injective := sourceVertex_injective (component := component) unique
  change (labels.find? accepts).elim center rim = source.elim center rim
  cases found : labels.find? accepts with
  | none =>
    cases source with
    | none => rfl
    | some position =>
      have member : position ∈ labels := List.OfFn.Basic.mem_ofFn.mpr ⟨position, rfl⟩
      have rejected := List.Search.find?_eq_none.mp found position member
      have accepted : accepts position = true := decide_eq_true rfl
      exact (Bool.noConfusion (accepted.symm.trans rejected))
  | some position =>
    have accepted := List.Search.find?_eq_some_accepts_certificate found
    have same : some position = source := injective (of_decide_eq_true accepted)
    exact congrArg (fun selected => selected.elim center rim) same

/-- Read an original bounded rim value at its original start label. -/
public theorem vertexReading_start {Item : Type u} (disk : Disk component word)
    (unique : Function.Injective (fun index : Fin word.length => (word.get index).start))
    (center : Item) (rim : Fin word.length → Item) (position : Fin word.length) :
    disk.vertexReading center rim (Fin.castAdd count (word.get position).start) = rim position :=
  vertexReading_source disk unique center rim (some position)

/-- The native vertex reading agrees with the original signed corner decoder.

The retained rim joins identify the following start. Start uniqueness
makes that same original bounded position the value selected by the
vertex reader, and the disk center remains the original appended label.
-/
public theorem vertexReading_cornerAtCount {Item : Type u} (disk : Disk component word)
    (ordered : ∀ index : Fin word.length, (word.get index).finish =
      (word.get (cyclicSuccessor ((Nat.zero_le index.val).trans_lt index.isLt) index)).start)
    (unique : Function.Injective (fun index : Fin word.length => (word.get index).start))
    (rimCount : Nat) (same : rimCount = word.length) (center : Item) (rim : Fin word.length → Item)
    (face : Fin disk.1.length) (slot : Fin 3) :
    disk.vertexReading center rim (corner (disk.2.val.triangulation.faces face) slot) =
      disk.cornerAtCount rimCount same center rim face slot := by
  subst rimCount
  exact (congrArg (disk.vertexReading center rim) (cornerSource_vertex disk ordered face slot)).trans
    (vertexReading_source disk unique center rim (cornerSource disk face slot))

/-- Equal actual disk vertex labels read equal values from the same retained rim bank.

The original closed endpoint and start-uniqueness laws identify the
shared bounded rim position. Both center readings use the same zero.
-/
public theorem cornerValues_eq_of_vertex (disk : Disk component word)
    (ordered : ∀ index : Fin word.length, (word.get index).finish =
      (word.get (cyclicSuccessor ((Nat.zero_le index.val).trans_lt index.isLt) index)).start)
    (unique : Function.Injective (fun index : Fin word.length => (word.get index).start))
    (rim : Data.Vector Canonical word.length) {first last : Fin disk.1.length} {before after : Fin 3}
    (same : corner (disk.2.val.triangulation.faces first) before =
      corner (disk.2.val.triangulation.faces last) after) :
    disk.cornerValues rim first before = disk.cornerValues rim last after := by
  have source := sourceVertex_injective unique ((cornerSource_vertex disk ordered first before).symm.trans
    (same.trans (cornerSource_vertex disk ordered last after)))
  let value (position : Option (Fin word.length)) := position.elim 0 (fun index => rim index)
  have read (face : Fin disk.1.length) (slot : Fin 3) :
      disk.cornerValues rim face slot = value (cornerSource disk face slot) :=
    vectorOfFn_apply (fun index => value (cornerSource disk face index)) slot
  exact (read first before).trans ((congrArg value source).trans (read last after).symm)

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk
