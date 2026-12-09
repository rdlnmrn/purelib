module

public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Schedule
import Purelib.Data.List.OfFn.Basic

/-! # Run the original paired edge schedule on a complete triangulation -/

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Schedule

open Purelib.Topology.Polygon

universe u

variable {Point : Type u} {vertices faces : Nat} {owner : Stokes.Triangulation vertices faces}
  {gluing : Gluing owner}

/-- The original bank's completed schedule, or its empty incidence when it has no faces.

For a nonempty bank this is the actual completed schedule. The empty bank
keeps its original owner, because checked incidence gives no original paired
cell to split.
-/
@[expose] public def Whole (checked : Incidence gluing) (points : Fin vertices → Point)
    (request : Fin owner.internalEdges.length → Option Point) : Type u := by
  cases faces with
  | zero => exact Subtype (fun _ : PUnit.{u + 1} => ∀ pair : Fin owner.internalEdges.length, False)
  | succ rest =>
    exact {result : Schedule checked points request //
      ∀ index sample, request index = some sample → result.Inserted index}

/-- Execute every selected original paired edge of the actual input triangulation. -/
public def runWhole (checked : Incidence gluing) (points : Fin vertices → Point)
    (request : Fin owner.internalEdges.length → Option Point) : Whole checked points request := by
  cases faces with
  | zero =>
    exact ⟨PUnit.unit, fun pair => Fin.elim0 (checked.corner (.interior pair false)).face⟩
  | succ rest => exact (Schedule.start checked points request).runAll

namespace Whole

section Readback

variable {checked : Incidence gluing} {points : Fin vertices → Point}
  {request : Fin owner.internalEdges.length → Option Point}

/-- Read the actual bounded endpoint triangulation of the original-pair schedule. -/
@[expose] public def triangulation (saved : Whole checked points request) :
    (nextVertices : Nat) × (nextFaces : Nat) × Stokes.Triangulation nextVertices nextFaces := by
  cases faces with
  | zero => exact ⟨vertices, 0, owner⟩
  | succ rest =>
    change {result : Schedule checked points request // _} at saved
    exact ⟨saved.val.vertexCount, saved.val.faceTail + 1, saved.val.owner⟩

/-- Read the actual position bank at that exact endpoint triangulation. -/
public def point (saved : Whole checked points request) (vertex : Fin saved.triangulation.1) : Point := by
  cases faces with
  | zero => exact points vertex
  | succ rest =>
    change {result : Schedule checked points request // _} at saved
    exact saved.val.point vertex

/-- Read the actual incidence gluing of the retained endpoint triangulation. -/
@[expose] public def targetGluing (saved : Whole checked points request) : Gluing saved.triangulation.2.2 := by
  cases faces with
  | zero => exact gluing
  | succ rest =>
    change {result : Schedule checked points request // _} at saved
    exact saved.val.gluing

/-- The actual endpoint gluing satisfies the incidence conditions. -/
public theorem incidence (saved : Whole checked points request) : Incidence saved.targetGluing := by
  cases faces with
  | zero => exact checked
  | succ rest =>
    change {result : Schedule checked points request // _} at saved
    exact saved.val.checked

/-- The endpoint retains the original producer of each actual current face. -/
public def faceParent (saved : Whole checked points request) (face : Fin saved.triangulation.2.1) : Fin faces := by
  cases faces with
  | zero => exact face
  | succ rest =>
    change {result : Schedule checked points request // _} at saved
    exact saved.val.faceParent face

/-- Embed an original vertex into the same retained bounded endpoint bank. -/
public def oldVertex (saved : Whole checked points request) (vertex : Fin vertices) : Fin saved.triangulation.1 := by
  cases faces with
  | zero => exact vertex
  | succ rest =>
    change {result : Schedule checked points request // _} at saved
    exact saved.val.oldVertex vertex

/-- Each original vertex has exactly its original supplied position in the endpoint. -/
public theorem oldVertex_point (saved : Whole checked points request) (vertex : Fin vertices) :
    saved.point (saved.oldVertex vertex) = points vertex := by
  cases faces with
  | zero => rfl
  | succ rest =>
    change {result : Schedule checked points request // _} at saved
    exact saved.val.laws.oldVertex_point vertex

/-- The final incidence retains the exact outgoing slot of each original directed occurrence. -/
public def oldSlot (saved : Whole checked points request) (slot : Slot owner) : Slot saved.triangulation.2.2 := by
  cases faces with
  | zero => exact slot
  | succ rest =>
    change {result : Schedule checked points request // _} at saved
    exact saved.val.slot slot

/-- The final outgoing occurrence belongs to a child of its actual original face. -/
public theorem oldSlot_parent (saved : Whole checked points request) (slot : Slot owner) :
    saved.faceParent (saved.incidence.corner (saved.oldSlot slot)).face = (checked.corner slot).face := by
  cases faces with
  | zero => rfl
  | succ rest =>
    change {result : Schedule checked points request // _} at saved
    exact saved.val.laws.slot_parent slot

/-- A pair with no split request keeps both original directions in one exact final pair.

The two original directed slots retain their original face ancestry and
read their same two endpoint labels via the original vertex embedding.
-/
public def intactPair (saved : Whole checked points request) (original : Fin owner.internalEdges.length)
    (unasked : request original = none) :
    { pair : Fin saved.triangulation.2.2.internalEdges.length //
      (∀ side, saved.oldSlot (.interior original side) = .interior pair side) ∧
      (∀ side, (Slot.interior pair side : Slot saved.triangulation.2.2).edge =
        ((Slot.interior original side : Slot owner).edge).map saved.oldVertex) } := by
  cases faces with
  | zero =>
    change Subtype (fun _ : PUnit.{u + 1} => ∀ pair : Fin owner.internalEdges.length, False) at saved
    exact (saved.property original).elim
  | succ rest =>
    change {result : Schedule checked points request // _} at saved
    match saved.val.pair original with
    | .intact pair sides => exact ⟨pair, sides, saved.val.intact_edge original pair sides⟩
    | .inserted _ _ reads =>
      have conflict := reads.trans unasked
      cases conflict

/-- Locate the appended vertex for a particular original pair in the exact endpoint bank. -/
public def inserted (saved : Whole checked points request) (index : Fin owner.internalEdges.length) :
    Option (Fin saved.triangulation.1) := by
  cases faces with
  | zero => exact none
  | succ rest =>
    change {result : Schedule checked points request // _} at saved
    exact (saved.val.pair index).vertex

/-- Every requested original pair has its own exact appended sample at the endpoint. -/
public theorem inserted_read (saved : Whole checked points request) (index : Fin owner.internalEdges.length)
    (sample : Point) (requested : request index = some sample) :
    ∃ vertex, saved.inserted index = some vertex ∧ vertices ≤ vertex.val ∧ saved.point vertex = sample := by
  cases faces with
  | zero =>
    change Subtype (fun _ : PUnit.{u + 1} => ∀ pair : Fin owner.internalEdges.length, False) at saved
    exact (saved.property index).elim
  | succ rest =>
    change {result : Schedule checked points request //
      ∀ i sample, request i = some sample → result.Inserted i} at saved
    have complete := saved.property index sample requested
    rcases complete with ⟨vertex, found⟩
    have reads := (saved.val.pair index).vertex_read vertex found
    exact ⟨vertex, found, reads.1, Option.some.inj (reads.2.trans requested)⟩

/-- Read a requested original pair's actual inserted vertex with its exact sample position. -/
public def locateInserted (saved : Whole checked points request) (index : Fin owner.internalEdges.length)
    (sample : Point) (requested : request index = some sample) :
    { vertex : Fin saved.triangulation.1 // saved.inserted index = some vertex ∧ saved.point vertex = sample } := by
  have placedVertex := saved.inserted_read index sample requested
  match found : saved.inserted index with
  | some vertex =>
    refine ⟨vertex, rfl, ?_⟩
    rcases placedVertex with ⟨actual, placed, _, point⟩
    exact (congrArg saved.point (Option.some.inj (found.symm.trans placed))).trans point
  | none =>
    have impossible : False := by
      rcases placedVertex with ⟨actual, placed, _, _⟩
      have conflict := found.symm.trans placed
      cases conflict
    exact impossible.elim

/-- The endpoint retains the actual source-to-target subdivision path. -/
public def path (saved : Whole checked points request) : Subdivision owner saved.triangulation.2.2 := by
  cases faces with
  | zero => exact .retain
  | succ rest =>
    change {result : Schedule checked points request // _} at saved
    exact saved.val.path

/-- The final triangulation has the same boundary count as its checked original. -/
public theorem boundary_count (saved : Whole checked points request) :
    saved.triangulation.2.2.boundary.length = owner.boundary.length := by
  cases faces with
  | zero => rfl
  | succ rest =>
    change {result : Schedule checked points request // _} at saved
    exact saved.val.laws.boundary_count

/-- Read the original directed boundary occurrence at the same bounded position after every split. -/
@[expose] public def boundaryIndex (saved : Whole checked points request) (index : Fin owner.boundary.length) :
    Fin saved.triangulation.2.2.boundary.length :=
  ⟨index.val, saved.boundary_count.symm ▸ index.isLt⟩

/-- The whole schedule preserves both endpoints of each actual original boundary occurrence. -/
public theorem boundary_read (saved : Whole checked points request) (index : Fin owner.boundary.length) :
    saved.triangulation.2.2.boundary.get (saved.boundaryIndex index) =
      (owner.boundary.get index).map saved.oldVertex := by
  cases faces with
  | zero =>
    change owner.boundary.get index = (owner.boundary.get index).map id
    cases owner.boundary.get index
    rfl
  | succ rest =>
    change {result : Schedule checked points request // _} at saved
    exact saved.val.laws.boundary_read index

/-- Inserting the selected original paired crossings preserves the whole original Euler count. -/
public theorem euler_eq (saved : Whole checked points request) :
    saved.triangulation.2.2.eulerCharacteristic = owner.eulerCharacteristic := saved.path.euler_eq

end Readback

/-- Read the actual final one-edge chord from the whole original-pair schedule.

The only geometric premise at this layer is that the selected original
face has just one requested edge. The seed and endpoint are the same
checked incidence and vertex bank used by `runWhole`.
-/
public def vertexChord (checked : Incidence gluing) (points : Fin vertices → Point)
    (request : Fin owner.internalEdges.length → Option Point)
    (index : Fin owner.internalEdges.length) (side : Bool) (sample : Point) (accepted : request index = some sample)
    (only : ∀ other, other ≠ index → ∀ direction,
      (checked.corner (.interior other direction)).face = (checked.corner (.interior index side)).face →
        request other = none) :
    let run := runWhole checked points request
    { pair : Fin run.triangulation.2.2.internalEdges.length //
      let edge := (Slot.interior pair false : Slot run.triangulation.2.2).edge
      run.inserted index = some edge.start ∧ run.point edge.start = sample ∧
      edge.finish = run.oldVertex (checked.corner (.interior index side)).previous.vertex ∧
      ∀ direction, run.faceParent (run.incidence.corner (.interior pair direction)).face =
        (checked.corner (.interior index side)).face } := by
  cases faces with
  | zero => exact Fin.elim0 (checked.corner (.interior index side)).face
  | succ rest =>
    let initial := Schedule.start checked points request
    let order := List.ofFn (fun edge : Fin owner.internalEdges.length => edge)
    have member : index ∈ order := Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
    let final := (initial.run order).target
    let saved := Schedule.runVertexChord checked points request index side sample accepted only order member
    let oldCorner := (checked.corner (.interior index side)).previous.vertex
    change { pair : Fin initial.runAll.val.owner.internalEdges.length //
      let edge := (Slot.interior pair false : Slot initial.runAll.val.owner).edge
      (initial.runAll.val.pair index).vertex = some edge.start ∧ initial.runAll.val.point edge.start = sample ∧
      edge.finish = initial.runAll.val.oldVertex oldCorner ∧
      ∀ direction, initial.runAll.val.pairFace pair direction = (checked.corner (.interior index side)).face }
    rw [initial.runAll_target]
    refine ⟨saved.chord.index, ?_⟩
    have read := saved.endpoints
    change (Slot.interior saved.chord.index false : Slot final.owner).edge =
      ⟨saved.appended, final.oldVertex oldCorner⟩ at read
    dsimp only
    rw [read]
    exact ⟨saved.placed, saved.point, rfl, saved.faces⟩

/-- Read the actual directed final chord from two original requested edges in the whole schedule. -/
public def edgeChord (checked : Incidence gluing) (points : Fin vertices → Point)
    (request : Fin owner.internalEdges.length → Option Point) (arc : Arc checked) (first last : Point)
    (entry : request arc.entry = some first) (exit : request arc.exit = some last)
    (only : arc.OtherEdgesUnrequested request) :
    let run := runWhole checked points request
    { placed : Fin run.triangulation.2.2.internalEdges.length × Bool //
      let edge := (Slot.interior placed.1 placed.2 : Slot run.triangulation.2.2).edge
      run.inserted arc.entry = some edge.start ∧ run.inserted arc.exit = some edge.finish ∧
      ∀ side, run.faceParent (run.incidence.corner (.interior placed.1 side)).face =
        (checked.corner (.interior arc.entry arc.entrySide)).face } := by
  cases faces with
  | zero => exact Fin.elim0 (checked.corner (.interior arc.entry arc.entrySide)).face
  | succ rest =>
    let initial := Schedule.start checked points request
    let order := List.ofFn (fun index : Fin owner.internalEdges.length => index)
    have entryMember : arc.entry ∈ order := Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨arc.entry, rfl⟩
    have exitMember : arc.exit ∈ order := Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨arc.exit, rfl⟩
    let final := (initial.run order).target
    let born := Schedule.runEdgeChord checked points request arc first last entry exit only order entryMember exitMember
    change { placed : Fin initial.runAll.val.owner.internalEdges.length × Bool //
      let edge := (Slot.interior placed.1 placed.2 : Slot initial.runAll.val.owner).edge
      (initial.runAll.val.pair arc.entry).vertex = some edge.start ∧
      (initial.runAll.val.pair arc.exit).vertex = some edge.finish ∧
      ∀ side, initial.runAll.val.pairFace placed.1 side = (checked.corner (.interior arc.entry arc.entrySide)).face }
    rw [initial.runAll_target]
    refine ⟨(born.seam.index, born.side), ?_⟩
    have read := born.endpoints
    change (Slot.interior born.seam.index born.side : Slot final.owner).edge = ⟨born.first, born.last⟩ at read
    dsimp only
    rw [read]
    exact ⟨born.entry, born.exit, born.faces⟩

/-- Every pair of the whole endpoint satisfies the relation on its forward positions. -/
public theorem run_pairs (checked : Incidence gluing) (points : Fin vertices → Point)
    (request : Fin owner.internalEdges.length → Option Point) (relation : Point → Point → Prop)
    (unasked : ∀ index, request index = none → let edge := (Slot.interior index false : Slot owner).edge
      relation (points edge.start) (points edge.finish))
    (stars : ∀ index sample, request index = some sample → ∀ point, relation sample point ∧ relation point sample) :
    let run := runWhole checked points request
    ∀ pair : Fin run.triangulation.2.2.internalEdges.length,
      let edge := (Slot.interior pair false : Slot run.triangulation.2.2).edge
      relation (run.point edge.start) (run.point edge.finish) := by
  cases faces with
  | zero =>
    change ∀ pair : Fin owner.internalEdges.length, _
    exact fun pair => Fin.elim0 (checked.corner (.interior pair false)).face
  | succ rest => exact Schedule.runAll_pairs relation unasked stars

/-- Every original closed schedule triangle has only sides satisfying the endpoint relation.

Both incidence orientations read the same stored edge. Symmetry gives
the relation on the reverse orientation of that exact endpoint pair.
-/
public theorem run_closedSides (checked : Incidence gluing) (points : Fin vertices → Point)
    (request : Fin owner.internalEdges.length → Option Point) (relation : Point → Point → Prop)
    (symmetric : ∀ {first last}, relation first last → relation last first)
    (unasked : ∀ index, request index = none → let edge := (Slot.interior index false : Slot owner).edge
      relation (points edge.start) (points edge.finish))
    (stars : ∀ index sample, request index = some sample → ∀ point, relation sample point ∧ relation point sample)
    (closed : owner.boundary.length = 0) :
    let run := runWhole checked points request
    ∀ corner : Corner run.triangulation.2.2, relation (run.point corner.vertex) (run.point corner.next.vertex) := by
  let run := runWhole checked points request
  change ∀ corner : Corner run.triangulation.2.2, relation (run.point corner.vertex) (run.point corner.next.vertex)
  intro corner
  let slot := run.incidence.slot corner
  have original : slot.edge = corner.edge := run.incidence.slot_edge corner
  have forwards := run_pairs checked points request relation unasked stars
  match read : slot with
  | .boundary index =>
    have empty := run.boundary_count.trans closed
    exact (Nat.not_lt_zero index.val (empty ▸ index.isLt)).elim
  | .interior pair side =>
    change relation (run.point corner.edge.start) (run.point corner.edge.finish)
    rw [← original]
    cases side
    · exact forwards pair
    · have backwards : (Slot.interior pair true : Slot run.triangulation.2.2).edge =
          ((Slot.interior pair false : Slot run.triangulation.2.2).edge).reverse := Slot.opposite_edge pair false
      rw [backwards]
      exact symmetric (forwards pair)

/-- Apply an original face property to the actual completed schedule, including the empty source. -/
public theorem run_faces (checked : Incidence gluing) (points : Fin vertices → Point)
    (request : Fin owner.internalEdges.length → Option Point)
    (property : Fin faces → Point → Point → Point → Prop) (admissible : Point → Point → Point → Prop)
    (initial : ∀ face, let triangle := owner.faces face
      property face (points triangle.first) (points triangle.second) (points triangle.third))
    (cyclic : ∀ parent first last third, property parent first last third → property parent last third first)
    (tested : ∀ index sample, request index = some sample →
      let edge := (Slot.interior index false : Slot owner).edge
      admissible (points edge.start) (points edge.finish) sample)
    (reverse : ∀ {first last sample}, admissible first last sample → admissible last first sample)
    (divide : ∀ parent first last third sample, property parent first last third → admissible first last sample →
      property parent first sample third ∧ property parent sample last third) :
    let run := runWhole checked points request
    ∀ face, let triangle := run.triangulation.2.2.faces face
      property (run.faceParent face) (run.point triangle.first) (run.point triangle.second)
        (run.point triangle.third) := by
  cases faces with
  | zero => exact fun face => Fin.elim0 face
  | succ rest => exact Schedule.runAll_faces property admissible initial cyclic tested reverse divide

end Whole
end Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Schedule
