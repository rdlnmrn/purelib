module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Segment.Comparison
public import Purelib.Topology.Surface.Triangulation.Components
import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Projection
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.Membership
import Purelib.Tactic.Ring
import Purelib.Data.Fin.Check
import Purelib.Geometry.Space.Tetrahedron.CommonFace

/-! # Connected section triangles of the original implicit mesh -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Fin (Check divNat modNat mkDivMod_divNat_modNat)
open Purelib.Data.List.Membership (getElem_of_mem)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → ClockCell
open Purelib.Polynomial.Geometry.Grid.AxisWalks (IncreasingWalk)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index vertices vertices_mkDivMod)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Topology.Surface.Triangulation.Incidence (ComponentPartition)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {point : Fin 3 → Rational}

/-- The packed index of the actual original tetrahedron retained by an observation. -/
private def originalCell (located : SectionVolume.FiberLocation prepared.sections point) : Index input.partition :=
  Fin.mkDivMod located.leaf located.tetrahedron.index

/-- Positive mass on the indicated side is carried by an active original weight with that label. -/
private theorem activeOnSide (weights : Barycentric) (labels : Fin 4 → Bool) (side : Bool)
    (positive : 0 < weights.mass labels side) : ∃ index, labels index = side ∧ weights.weight index ≠ 0 := by
  match Check.check (fun index => weights.part labels side index = 0) with
  | .valid zeros =>
    have sum : weights.mass labels side = 0 := by
      change sumFin (weights.part labels side) = 0
      rw [sumFin_congr zeros]
      decide +kernel
    rw [sum] at positive
    exact (positive.2 positive.1).elim
  | .invalid index nonzero =>
    have label : labels index = side := by
      by_cases selected : labels index = side
      · exact selected
      · exact (nonzero (ite_eq_right selected)).elim
    refine ⟨index, label, fun zero => nonzero ?_⟩
    change (if labels index = side then weights.weight index else 0) = 0
    rw [ite_eq_left label]
    exact zero

/-- The observation's vertex readings use the same original cached ambient values as the section inventory. -/
private theorem originalValue (located : SectionVolume.FiberLocation prepared.sections point) (slot : Fin 4) :
    located.readings.value slot =
      prepared.samples.values.get (prepared.ambient.proposal.corner (originalCell located) slot) := by
  change ((prepared.sections.get located.leaf).get located.tetrahedron.index).readings.value slot = _
  rw [prepared.inspection.readings]
  exact prepared.samples.readings_value located.leaf located.tetrahedron.index slot

/-- If two original tetrahedra locate the same near-zero point, both contain one of its active crossing edges.

The two endpoints have positive carried weight in the original
observation and opposite polynomial signs. The checked tetrahedral
intersection matches their actual ambient indices.
-/
private theorem sharedCrossingKey {other : Fin 3 → Rational}
    (first : SectionVolume.FiberLocation prepared.sections point)
    (last : SectionVolume.FiberLocation prepared.sections other) (same : ∀ axis, point axis = other axis) :
    ∃ (key : EdgeRoot prepared.samples.values.get) (start stop otherStart otherStop : Fin 4),
      key.val.start = prepared.ambient.proposal.corner (originalCell first) start ∧
      key.val.finish = prepared.ambient.proposal.corner (originalCell first) stop ∧
      key.val.start = prepared.ambient.proposal.corner (originalCell last) otherStart ∧
      key.val.finish = prepared.ambient.proposal.corner (originalCell last) otherStop := by
  let weights := first.tetrahedron.barycentric
  let labels := first.readings.label
  obtain ⟨start, startLabel, startWeight⟩ := activeOnSide weights labels false first.mixed.1
  obtain ⟨stop, stopLabel, stopWeight⟩ := activeOnSide weights labels true first.mixed.2
  let left := originalCell first
  let right := originalCell last
  have common := prepared.checkedFaces left right
  dsimp only [left, right, originalCell] at common
  rw [vertices_mkDivMod, vertices_mkDivMod] at common
  have agrees := first.tetrahedron.readback.trans ((Vector3.ext (same 0) (same 1) (same 2)).trans
    last.tetrahedron.readback.symm)
  have matched (slot : Fin 4) (active : weights.weight slot ≠ 0) :
      prepared.ambient.proposal.corner left slot =
        prepared.ambient.proposal.corner right (common.order.forward slot) := by
    have read {source : Fin 3 → Rational}
        (located : SectionVolume.FiberLocation prepared.sections source) (index : Fin 4) :
        prepared.ambient.proposal.positions (prepared.ambient.proposal.corner (originalCell located) index) =
          (input.partition.leaves.get located.leaf).tetrahedronVertices located.tetrahedron.index index := by
      have old := prepared.ambient.vertex_eq (originalCell located) index
      change prepared.ambient.proposal.positions (prepared.ambient.proposal.corner (originalCell located) index) =
        vertices input.partition (Fin.mkDivMod located.leaf located.tetrahedron.index) index at old
      rw [vertices_mkDivMod] at old
      exact old
    exact prepared.ambient.unique _ _
      ((read first slot).trans ((common.active_vertex_eq agrees slot active).trans (read last _).symm))
  have startNonzero : first.readings.value start ≠ 0 := by
    change ((prepared.sections.get first.leaf).get first.tetrahedron.index).readings.value start ≠ 0
    rw [prepared.inspection.readings]
    exact prepared.samples.readings_nonzero prepared.sections prepared.inspection.readings prepared.sectionsReady
      first.leaf first.tetrahedron.index start
  have negative := first.readings.negative start startLabel startNonzero
  have positive := first.readings.positive stop stopLabel
  let key := EdgeRoot.ofTetrahedron (prepared.ambient.proposal.corner left) start stop
    (originalValue first start ▸ negative) (originalValue first stop ▸ positive)
  have ends := EdgeRoot.ofTetrahedron_endpoints (prepared.ambient.proposal.corner left) start stop
    (originalValue first start ▸ negative) (originalValue first stop ▸ positive)
  exact ⟨key, start, stop, common.order.forward start, common.order.forward stop,
    ends.1, ends.2, ends.1.trans (matched start startWeight), ends.2.trans (matched stop stopWeight)⟩

/-- Read a signed original key in an emitted triangle from the same original indexed tetrahedron. -/
private theorem inventory_contains_key (prepared : Prepared input equation) (cell : Index input.partition)
    (key : EdgeRoot prepared.samples.values.get) (first last : Fin 4)
    (start : key.val.start = prepared.ambient.proposal.corner cell first)
    (finish : key.val.finish = prepared.ambient.proposal.corner cell last) :
    ∃ (face : Fin (prepared.inventories.get cell).faceCount) (slot : Fin 3),
      (prepared.inventories.get cell).keys face slot = key := by
  rw [prepared.inventories_eq]
  exact prepared.samples.sectionInventories_contains_key prepared.proper prepared.sections
    prepared.inspection.readings prepared.sectionsReady cell key first last start finish

/-- The actual global position of each triangle in one original tetrahedron retains the same first signed key. -/
private theorem same_first_key (prepared : Prepared input equation) (cell : Index input.partition)
    (first last : Fin (prepared.inventories.get cell).faceCount) :
    prepared.flat.source (prepared.flat.position cell first).val 0 =
      prepared.flat.source (prepared.flat.position cell last).val 0 := by
  rw [congrFun (prepared.flat.position cell first).property.1 0,
    congrFun (prepared.flat.position cell last).property.1 0]
  have same : ∀ (a b : Fin (prepared.inventories.get cell).faceCount),
      (prepared.inventories.get cell).keys a 0 = (prepared.inventories.get cell).keys b 0 := by
    rw [prepared.inventories_eq]
    exact prepared.samples.sectionInventories_first_key prepared.proper prepared.sections
      prepared.inspection.readings prepared.sectionsReady cell
  exact same first last

variable {proposal : MeshProposal prepared.flat.source}

/-- Equal original crossing keys of two section corners identify their actual component roots. -/
private theorem components_eq_of_key (mesh : SectionMesh proposal)
    (partition : ComponentPartition mesh.manifold.incidence)
    (first last : Corner mesh.owner)
    (same : prepared.flat.source first.face first.position = prepared.flat.source last.face last.position) :
    partition.root first.face = partition.root last.face := by
  have keys : MeshProposal.SameKey (prepared.flat.source first.face first.position)
      (prepared.flat.source last.face last.position) :=
    ⟨congrArg (fun key => key.val.start) same, congrArg (fun key => key.val.finish) same⟩
  exact partition.root_eq_of_vertex mesh.manifold first last (mesh.vertex_of_equal_keys first last keys)

/-- Every two faces in the same original tetrahedron have the same checked component root. -/
private theorem components_eq_in_cell (mesh : SectionMesh proposal)
    (partition : ComponentPartition mesh.manifold.incidence) (cell : Index input.partition)
    (first last : Fin (prepared.inventories.get cell).faceCount) :
    partition.root (prepared.flat.position cell first).val =
      partition.root (prepared.flat.position cell last).val :=
  components_eq_of_key mesh partition ⟨(prepared.flat.position cell first).val, 0⟩
    ⟨(prepared.flat.position cell last).val, 0⟩ (same_first_key prepared cell first last)

/-- The retained global face and its original local triangle have the same component. -/
private theorem located_local_root (mesh : SectionMesh proposal)
    (partition : ComponentPartition mesh.manifold.incidence) {source : Fin 3 → Rational}
    (found : LocatedFace prepared source) :
    partition.root found.index =
      partition.root (prepared.flat.position (originalCell found.original) found.triangle).val := by
  let placed := prepared.flat.position (originalCell found.original) found.triangle
  apply components_eq_of_key mesh partition ⟨found.index, 0⟩ ⟨placed.val, 0⟩
  exact (congrFun found.keys_eq 0).trans (congrFun placed.property.1 0).symm

/-- The two locations in one original cell remain in its same component. -/
private theorem components_eq_of_cell (mesh : SectionMesh proposal)
    (partition : ComponentPartition mesh.manifold.incidence)
    {other : Fin 3 → Rational} (first : LocatedFace prepared point) (last : LocatedFace prepared other)
    (same : originalCell first.original = originalCell last.original) :
    partition.root first.index = partition.root last.index := by
  have localRoots {left right : Index input.partition} (equal : left = right)
      (a : Fin (prepared.inventories.get left).faceCount) (b : Fin (prepared.inventories.get right).faceCount) :
      partition.root (prepared.flat.position left a).val = partition.root (prepared.flat.position right b).val := by
    cases equal
    exact components_eq_in_cell mesh partition left a b
  exact (located_local_root mesh partition first).trans
    ((localRoots same first.triangle last.triangle).trans (located_local_root mesh partition last).symm)

/-- Two admitted original locations of the same spatial point lie in one checked mesh component.

The active crossing edge belongs to both original tetrahedra. Each
retained local triangulation shares its first crossing vertex, and the
checked vertex links identify the connected faces through original mates.
-/
public theorem component_eq_of_same_point (mesh : SectionMesh proposal)
    (partition : ComponentPartition mesh.manifold.incidence)
    {other : Fin 3 → Rational} (first : LocatedFace prepared point) (last : LocatedFace prepared other)
    (same : ∀ axis, point axis = other axis) :
    partition.root first.index = partition.root last.index := by
  obtain ⟨key, a, b, c, d, leftStart, leftFinish, rightStart, rightFinish⟩ :=
    sharedCrossingKey first.original last.original same
  let left := originalCell first.original
  let right := originalCell last.original
  obtain ⟨leftFace, leftSlot, leftKey⟩ := inventory_contains_key prepared left key a b leftStart leftFinish
  obtain ⟨rightFace, rightSlot, rightKey⟩ := inventory_contains_key prepared right key c d rightStart rightFinish
  let before := prepared.flat.position left leftFace
  let after := prepared.flat.position right rightFace
  have bridge := components_eq_of_key mesh partition ⟨before.val, leftSlot⟩ ⟨after.val, rightSlot⟩
    ((congrFun before.property.1 leftSlot).trans
      (leftKey.trans (rightKey.symm.trans (congrFun after.property.1 rightSlot).symm)))
  exact (located_local_root mesh partition first).trans
    ((components_eq_in_cell mesh partition left first.triangle leftFace).trans
      (bridge.trans ((components_eq_in_cell mesh partition right rightFace last.triangle).trans
        (located_local_root mesh partition last).symm)))

/-- Locating the retained sample of an original face recovers that face's checked component.

The locator can select any original tetrahedron that admits the same
ambient sample. The original lifted cell and the selected cell then
share a signed crossing key, including when the sample belongs to a seam.
-/
public theorem FaceLift.CrossingSample.component_eq {index : Fin prepared.flat.faceCount}
    {weights : Fin 3 → Rational} {lifted : FaceLift prepared index weights} {depth : Nat}
    (sample : lifted.CrossingSample depth) (mesh : SectionMesh proposal)
    (partition : ComponentPartition mesh.manifold.incidence)
    (found : LocatedFace prepared sample.point)
    (small : ratAbs sample.bracket.lowerValue < prepared.clearance.margin) :
    partition.root index = partition.root found.index := by
  let own := sample.locateInSourceCell small
  let locatedRoot := located_local_root mesh partition own.val
  have inSource {cell : Index input.partition} (same : cell = lifted.cell)
      (triangle : Fin (prepared.inventories.get cell).faceCount) :
      partition.root index = partition.root (prepared.flat.position cell triangle).val := by
    cases same
    exact (congrArg partition.root lifted.index_eq).symm.trans
      (components_eq_in_cell mesh partition lifted.cell lifted.face triangle)
  exact (inSource own.property own.val.triangle).trans
    (locatedRoot.symm.trans (component_eq_of_same_point mesh partition own.val found (fun _ => rfl)))

/-- A label preserved on every retained clock interval remains equal at the endpoints of its walk. -/
private theorem equal_along_walk {faceCount : Nat} {domain : Interval} {intervals : List ClockCell}
    (label : (time : Rational) → domain.Contains time → Fin faceCount)
    (agrees : ∀ cell ∈ intervals, ∀ (below : domain.Contains cell.lower) (above : domain.Contains cell.upper),
      label cell.lower below = label cell.upper above) :
    {first last : Rational} → IncreasingWalk intervals first last →
      ∀ (below : domain.Contains first) (above : domain.Contains last),
        label first below = label last above
  | _, _, .nil _, _, _ => rfl
  | _, _, .cons cell member tail, below, above => by
    have joint : domain.Contains cell.upper :=
      ⟨below.1.trans cell.ordered.le, tail.ordered.trans above.2⟩
    exact (agrees cell member below joint).trans (equal_along_walk label agrees tail joint above)

/-- The covered original ambient segment joins two observations in the same actual mesh component.

Coverage uses the retained finite residual comparison. Every clock
interval uses the original indexed tetrahedron selected by the split.
Shared endpoints agree by their actual crossing key and checked links.
-/
public theorem component_eq_of_covered_segment (mesh : SectionMesh proposal)
    (partition : ComponentPartition mesh.manifold.incidence) {other : Fin 3 → Rational}
    {saved : SecantRanges equation box} {firstValue : {value : Rational // value = equation.eval point}}
    (first : LocatedFace prepared point) (last : LocatedFace prepared other)
    (comparison : SectionVolume.ObservationComparison prepared.clearance saved firstValue
      first.original last.original) :
    partition.root first.index = partition.root last.index := by
  let domain : Interval := ⟨0, 1, by decide +kernel⟩
  let split : Box.Partition.SegmentSplit input.partition point other domain := comparison.split
  have within : 0 ≤ domain.lower ∧ domain.upper ≤ 1 := ⟨le_rfl, le_rfl⟩
  have small (time : Rational) (inside : domain.Contains time) :
      ratAbs (equation.eval (Box.segmentPoint point other time)) < prepared.clearance.margin :=
    (comparison.residual.covers time (within.1.trans inside.1) (inside.2.trans within.2)).trans_lt comparison.covered
  let locate (time : Rational) (inside : domain.Contains time) :=
    prepared.locateNearFace (Box.segmentPoint point other time)
      (box.segmentPoint_contains first.original.insideBox last.original.insideBox
        (within.1.trans inside.1) (inside.2.trans within.2)) (small time inside)
  let label (time : Rational) (inside : domain.Contains time) := partition.root (locate time inside).index
  have agrees (cell : ClockCell) (member : cell ∈ split.clocks.intervals)
      (below : domain.Contains cell.lower) (above : domain.Contains cell.upper) :
      label cell.lower below = label cell.upper above := by
    obtain ⟨index, bound, exactCell⟩ := getElem_of_mem member
    let occurrence : Fin split.clocks.intervals.length := ⟨index, bound⟩
    change split.clocks.intervals.get occurrence = cell at exactCell
    cases exactCell
    let cell := split.clocks.intervals.get occurrence
    let piece := split.pieces.get occurrence
    let begin := prepared.sections.locateOnPiece prepared.sectionsReady prepared.proper prepared.clearance piece
      cell.lower le_rfl cell.ordered.le (small cell.lower below)
    let finish := prepared.sections.locateOnPiece prepared.sectionsReady prepared.proper prepared.clearance piece
      cell.upper cell.ordered.le le_rfl (small cell.upper above)
    let beginFace := prepared.locateFiberFace begin.val
    let finishFace := prepared.locateFiberFace finish.val
    have pieceCell {time : Rational}
        (location : {found : SectionVolume.FiberLocation prepared.sections (Box.segmentPoint point other time) //
          found.leaf = divNat piece.cell ∧
          found.tetrahedron.index = modNat piece.cell}) :
        originalCell (prepared.locateFiberFace location.val).original = piece.cell := by
      rw [prepared.locateFiberFace_original location.val]
      exact (congrArg₂ (fun leaf (index : Fin 6) => Fin.mkDivMod leaf index)
        location.property.1 location.property.2).trans (mkDivMod_divNat_modNat piece.cell)
    have beginCell := pieceCell begin
    have finishCell := pieceCell finish
    exact (component_eq_of_same_point mesh partition (locate cell.lower below) beginFace (fun _ => rfl)).trans
      ((components_eq_of_cell mesh partition beginFace finishFace (beginCell.trans finishCell.symm)).trans
        (component_eq_of_same_point mesh partition finishFace (locate cell.upper above) (fun _ => rfl)))
  let below : domain.Contains domain.lower := ⟨le_rfl, domain.valid⟩
  let above : domain.Contains domain.upper := ⟨domain.valid, le_rfl⟩
  have starts (axis : Fin 3) : point axis = Box.segmentPoint point other domain.lower axis := by
    change point axis = point axis + (other axis - point axis) * 0
    ring1
  have finishes (axis : Fin 3) : Box.segmentPoint point other domain.upper axis = other axis := by
    change point axis + (other axis - point axis) * 1 = other axis
    ring1
  exact (component_eq_of_same_point mesh partition first (locate domain.lower below) starts).trans
    ((equal_along_walk label agrees split.clocks.walk below above).trans
      (component_eq_of_same_point mesh partition (locate domain.upper above) last finishes))

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
