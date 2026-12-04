module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyEventRegionCells
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyMeshReplacement
public import Purelib.Topology.Surface.Triangulation.FaceRegion.Excision.Components
import Purelib.Data.Fin.Check
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation

/-! # Match multiple actual directed seams across an original simultaneous event -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.AtTime

open Purelib.Data.Fin (Bijection Check)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Topology.Surface.Triangulation.RegionProposal

variable {box : Box} {first last : box.Partition} {equation : Sparse Rational 3}
  {source : SectionVolume equation first} {target : SectionVolume equation last}
  {shared : CommonRefinement first last} {saved : Samples source target shared}
  {time early late : Rational} {proper : box.Proper}
  {initial : AtTime saved early} {final : AtTime saved late}
  {before : MeshCheck initial proper} {after : MeshCheck final proper}

/-- A phase face belongs to the selected region when its original common tetrahedron is selected. -/
@[expose] public def RetainedMesh.InCells (phase : RetainedMesh before) (cells : EventCells saved time)
    (face : Fin phase.flat.faceCount) : Prop :=
  cells.keeps (phase.flat.locate face).1 = true

/-- Decide original region membership from the retained phase face's actual original cell. -/
public instance (phase : RetainedMesh before) (cells : EventCells saved time) (face : Fin phase.flat.faceCount) :
    Decidable (phase.InCells cells face) :=
  inferInstanceAs (Decidable (cells.keeps (phase.flat.locate face).1 = true))

/-- The full actual directed component cut of an original phase under the nominated event cells. -/
public abbrev RetainedMesh.ComponentCut (phase : RetainedMesh before) (cells : EventCells saved time) :=
  Selection.ComponentExcision phase.mesh.manifold.incidence (phase.InCells cells)

/-- Find every actual original component boundary of the selected original common cells. -/
public def RetainedMesh.inspectComponents (phase : RetainedMesh before) (cells : EventCells saved time) :
    Selection.ComponentExcisionPreparation phase.mesh.manifold.incidence (phase.InCells cells) :=
  Selection.prepareComponentExcision phase.mesh.manifold.incidence (phase.InCells cells) phase.mesh.closed

/-- Read the original ordered ambient edge and the exact root at a retained mesh corner. -/
private def cornerReading (phase : RetainedMesh before) (corner : Corner phase.mesh.owner) : VertexReading saved :=
  let root := phase.flat.source corner.face corner.position
  ((root.val.start, root.val.finish), root.position saved.ambient.proposal.positions)

/-- Corners at the same original phase vertex have equal exact ambient reads. -/
private theorem cornerReading_same (phase : RetainedMesh before) {first last : Corner phase.mesh.owner}
    (same : first.vertex = last.vertex) : cornerReading phase first = cornerReading phase last := by
  let proposal := MeshProposal.ofSource phase.flat.source
  have key : phase.flat.source first.face first.position = phase.flat.source last.face last.position :=
    (MeshProposal.sameKey_eq (phase.mesh.corner_key first)).symm.trans
      ((congrArg proposal.keys same).trans (MeshProposal.sameKey_eq (phase.mesh.corner_key last)))
  exact congrArg (fun root : EdgeRoot initial.values.get =>
    ((root.val.start, root.val.finish), root.position saved.ambient.proposal.positions)) key

/-- Equal actual ordered ambient keys identify the same original phase mesh vertex. -/
private theorem vertex_eq_of_reading (phase : RetainedMesh before) {first last : Corner phase.mesh.owner}
    (same : cornerReading phase first = cornerReading phase last) : first.vertex = last.vertex :=
  phase.mesh.vertex_of_equal_keys first last
    ⟨congrArg (fun reading : VertexReading saved => reading.1.1) same,
      congrArg (fun reading : VertexReading saved => reading.1.2) same⟩

namespace RetainedMesh

variable {cells : EventCells saved time}

/-- Read the actual original directed seam at its original retained boundary index. -/
public def componentSide (phase : RetainedMesh before) (cut : phase.ComponentCut cells)
    (index : Fin (cut.seams.extra + 1)) : SideReading saved :=
  let pair := cut.seams.entries.get index
  let corner := phase.mesh.manifold.incidence.corner (.interior pair.1 pair.2)
  (cornerReading phase corner, cornerReading phase corner.next)

/-- Each original directed seam start reading identifies one retained occurrence. -/
public theorem componentSide_start_injective (phase : RetainedMesh before) (cut : phase.ComponentCut cells) :
    Function.Injective (fun index => (phase.componentSide cut index).1) := by
  intro first last same
  let incidence := phase.mesh.manifold.incidence
  let left := cut.seams.entries.get first
  let right := cut.seams.entries.get last
  let a := incidence.corner (.interior left.1 left.2)
  let b := incidence.corner (.interior right.1 right.2)
  have vertex : a.vertex = b.vertex := vertex_eq_of_reading phase same
  apply cut.seams.starts_injective
  exact (congrArg OrientedEdge.start (incidence.corner_edge (.interior left.1 left.2))).symm.trans
    (vertex.trans (congrArg OrientedEdge.start (incidence.corner_edge (.interior right.1 right.2))))

/-- Adjacent actual directed sides match the same original endpoint and its exact geometry. -/
public theorem componentSide_next (phase : RetainedMesh before) (cut : phase.ComponentCut cells)
    (index : Fin (cut.seams.extra + 1)) :
    (phase.componentSide cut (cut.seams.nextIndex index)).1 = (phase.componentSide cut index).2 := by
  let incidence := phase.mesh.manifold.incidence
  let left := cut.seams.entries.get index
  let right := cut.seams.entries.get (cut.seams.nextIndex index)
  let a := incidence.corner (.interior left.1 left.2)
  let b := incidence.corner (.interior right.1 right.2)
  have equal : b.vertex = a.next.vertex :=
    (congrArg OrientedEdge.start (incidence.corner_edge (.interior right.1 right.2))).trans
      ((cut.seams.nextIndex_endpoint index).trans
        (congrArg OrientedEdge.finish (incidence.corner_edge (.interior left.1 left.2))).symm)
  exact cornerReading_same phase equal

/-- Retain each actual exterior owner, local position and cyclic exact corner reads. -/
public def componentExterior (phase : RetainedMesh before) (cut : phase.ComponentCut cells) :
    List (ExteriorReading saved) :=
  List.ofFn fun index =>
    let face := cut.exterior.proposal.face index
    let located := phase.flat.locate face
    ((located.1, located.2.val.val), List.ofFn fun slot => cornerReading phase ⟨face, slot⟩)

end RetainedMesh

variable {cells : EventCells saved time} {firstPhase : RetainedMesh before} {lastPhase : RetainedMesh after}
  (firstCut : firstPhase.ComponentCut cells) (lastCut : lastPhase.ComponentCut cells)

set_option genInjectivity false in
/-- The exact original directed seam occurrences match, including their actual component successors. -/
public structure ComponentMatch where
  /-- A complete original correspondence between the directed slot banks. -/
  slots : Bijection (firstCut.seams.extra + 1) (lastCut.seams.extra + 1)
  /-- Every matched slot keeps both of its original ambient edge keys and rational spatial points. -/
  reads : ∀ index, lastPhase.componentSide lastCut (slots.forward index) = firstPhase.componentSide firstCut index
  /-- The actual component successor advances along the same matched directed seam. -/
  next : ∀ index, slots.forward (firstCut.seams.nextIndex index) =
    lastCut.seams.nextIndex (slots.forward index)

set_option genInjectivity false in
/-- The component match retains a precise unmatched original edge or a complete geometric correspondence. -/
public inductive ComponentMatchCheck where
  /-- The specified first original directed side has no exact last occurrence. -/
  | firstSide (index : Fin (firstCut.seams.extra + 1))
      (missing : ∀ other, firstPhase.componentSide firstCut index ≠ lastPhase.componentSide lastCut other)
  /-- The specified last original directed side has no exact first occurrence. -/
  | lastSide (index : Fin (lastCut.seams.extra + 1))
      (missing : ∀ other, lastPhase.componentSide lastCut index ≠ firstPhase.componentSide firstCut other)
  /-- Every actual directed seam occurrence and successor has its original exact mate. -/
  | ready (matched : ComponentMatch firstCut lastCut)

/-- Compare complete directed seam geometry by the actual sided keys and positions.

The two cached finite words retain their original compact boundary positions.
Matching both inventories and the unique actual starting vertices yields an
original-index bijection. Its map preserves every actual component step.
-/
public def matchComponents : ComponentMatchCheck firstCut lastCut := by
  let firstSide := firstPhase.componentSide firstCut
  let lastSide := lastPhase.componentSide lastCut
  let left := List.ofFn firstSide
  let right := List.ofFn lastSide
  have lcount : left.length = firstCut.seams.extra + 1 := OfFn.Basic.length_ofFn
  have rcount : right.length = lastCut.seams.extra + 1 := OfFn.Basic.length_ofFn
  have lget (index : Fin left.length) : left.get index = firstSide (Fin.cast lcount index) := by
    exact OfFn.Basic.getElem_ofFn firstSide (Fin.cast lcount index) index.isLt
  have rget (index : Fin right.length) : right.get index = lastSide (Fin.cast rcount index) := by
    exact OfFn.Basic.getElem_ofFn lastSide (Fin.cast rcount index) index.isLt
  letI : DecidableEq (Fin saved.ambient.proposal.count) := instDecidableEqFin _
  let firstIncluded (index : Fin left.length) : Prop := left.get index ∈ right
  letI : DecidablePred firstIncluded := fun index => Membership.decideEq (left.get index) right
  match Check.check firstIncluded with
  | .invalid index missing =>
    exact .firstSide (Fin.cast lcount index) (fun other same =>
      missing (OfFn.Basic.mem_ofFn.mpr ⟨other, same.symm.trans (lget index).symm⟩))
  | .valid lkept =>
    let lastIncluded (index : Fin right.length) : Prop := right.get index ∈ left
    letI : DecidablePred lastIncluded := fun index => Membership.decideEq (right.get index) left
    match Check.check lastIncluded with
    | .invalid index missing =>
      exact .lastSide (Fin.cast rcount index) (fun other same =>
        missing (OfFn.Basic.mem_ofFn.mpr ⟨other, same.symm.trans (rget index).symm⟩))
    | .valid rkept =>
      have shared (value : SideReading saved) : value ∈ left ↔ value ∈ right := by
        constructor
        · intro preserved
          obtain ⟨index, bounded, read⟩ := Membership.getElem_of_mem preserved
          exact read ▸ lkept ⟨index, bounded⟩
        · intro preserved
          obtain ⟨index, bounded, read⟩ := Membership.getElem_of_mem preserved
          exact read ▸ rkept ⟨index, bounded⟩
      have lunique : left.Nodup := OfFn.Nodup.nodup_ofFn_of_injective
        (fun _ _ same => firstPhase.componentSide_start_injective firstCut (congrArg Prod.fst same))
      have runique : right.Nodup := OfFn.Nodup.nodup_ofFn_of_injective
        (fun _ _ same => lastPhase.componentSide_start_injective lastCut (congrArg Prod.fst same))
      have perm := Permutation.of_nodup_mem_iff lunique runique shared
      let matched := Permutation.bijection left right perm
      let slots := (Bijection.cast rcount).comp (matched.comp (Bijection.cast lcount.symm))
      have reads (index : Fin (firstCut.seams.extra + 1)) :
          lastSide (slots.forward index) = firstSide index := by
        let input := Fin.cast lcount.symm index
        let output := matched.forward input
        have forward : slots.forward index = Fin.cast rcount output := by
          unfold slots output input
          rw [Bijection.comp_forward, Bijection.comp_forward, Bijection.cast_forward, Bijection.cast_forward]
        rw [forward]
        have returned : Fin.cast lcount input = index := Fin.ext rfl
        have original := lget input
        rw [returned] at original
        exact (rget output).symm.trans ((Permutation.bijection_value left right perm input).trans original)
      refine .ready ⟨slots, reads, ?_⟩
      intro index
      apply lastPhase.componentSide_start_injective lastCut
      calc
        _ = (firstSide (firstCut.seams.nextIndex index)).1 := congrArg Prod.fst (reads _)
        _ = (firstSide index).2 := firstPhase.componentSide_next firstCut index
        _ = (lastSide (slots.forward index)).2 := (congrArg Prod.snd (reads index)).symm
        _ = _ := (lastPhase.componentSide_next lastCut (slots.forward index)).symm

set_option genInjectivity false in
/-- A geometric replacement across one event matches all of its directed interfaces and original exterior. -/
public structure ComponentReplacement where
  /-- The two originating phase clocks flank only the same actual simultaneous event group. -/
  window : EventWindow saved early time late
  /-- The actual first selected and complementary regions are an exact excision. -/
  firstChecked : firstCut.seams.Excision firstCut.exterior
  /-- The actual last selected and complementary regions are an exact excision. -/
  lastChecked : lastCut.seams.Excision lastCut.exterior
  /-- The same geometric directed seam correspondence preserves every actual component successor. -/
  seams : ComponentMatch firstCut lastCut
  /-- The complete oriented exterior faces agree in their exact original positions. -/
  exterior : firstPhase.componentExterior firstCut = lastPhase.componentExterior lastCut
  /-- The actual compact region Euler counts agree. -/
  regionEuler : lastCut.region.accepted.triangulation.eulerCharacteristic =
    firstCut.region.accepted.triangulation.eulerCharacteristic
  /-- The actual compact complement Euler counts agree. -/
  exteriorEuler : lastCut.exterior.accepted.triangulation.eulerCharacteristic =
    firstCut.exterior.accepted.triangulation.eulerCharacteristic

/-- Exact original excision accounting derives the whole Euler agreement across all the matched components. -/
public theorem ComponentReplacement.euler_eq {firstCut : firstPhase.ComponentCut cells}
    {lastCut : lastPhase.ComponentCut cells} (ready : ComponentReplacement firstCut lastCut) :
    lastPhase.mesh.owner.eulerCharacteristic = firstPhase.mesh.owner.eulerCharacteristic :=
  ready.lastChecked.euler_eq.trans
    ((congrArg₂ Int.add ready.regionEuler ready.exteriorEuler).trans ready.firstChecked.euler_eq.symm)

set_option genInjectivity false in
/-- An exact comparison of two original component cuts retains the first unmatched geometry or count. -/
public inductive ComponentComparison where
  /-- The first side is absent from the last directed components. -/
  | firstSide (index : Fin (firstCut.seams.extra + 1))
      (missing : ∀ other, firstPhase.componentSide firstCut index ≠ lastPhase.componentSide lastCut other)
  /-- The last side is absent from the first directed components. -/
  | lastSide (index : Fin (lastCut.seams.extra + 1))
      (missing : ∀ other, lastPhase.componentSide lastCut index ≠ firstPhase.componentSide firstCut other)
  /-- The actual complementary geometric face words differ. -/
  | exterior (seams : ComponentMatch firstCut lastCut)
      (different : firstPhase.componentExterior firstCut ≠ lastPhase.componentExterior lastCut)
  /-- The actual selected region Euler counts differ. -/
  | regionEuler (seams : ComponentMatch firstCut lastCut)
      (different : lastCut.region.accepted.triangulation.eulerCharacteristic ≠
        firstCut.region.accepted.triangulation.eulerCharacteristic)
  /-- The actual complementary region Euler counts differ. -/
  | exteriorEuler (seams : ComponentMatch firstCut lastCut)
      (different : lastCut.exterior.accepted.triangulation.eulerCharacteristic ≠
        firstCut.exterior.accepted.triangulation.eulerCharacteristic)
  /-- Both actual regions and their directed components admit the replacement. -/
  | accepted (ready : ComponentReplacement firstCut lastCut)

/-- Compare the retained directed component geometry and only then check the regional Euler counts. -/
public def compareComponents (window : EventWindow saved early time late)
    (firstChecked : firstCut.seams.Excision firstCut.exterior) (lastChecked : lastCut.seams.Excision lastCut.exterior) :
    ComponentComparison firstCut lastCut :=
  match matchComponents firstCut lastCut with
  | .firstSide index missing => .firstSide index missing
  | .lastSide index missing => .lastSide index missing
  | .ready seams =>
    if exterior : firstPhase.componentExterior firstCut = lastPhase.componentExterior lastCut then
      if regionEuler : lastCut.region.accepted.triangulation.eulerCharacteristic =
          firstCut.region.accepted.triangulation.eulerCharacteristic then
        if exteriorEuler : lastCut.exterior.accepted.triangulation.eulerCharacteristic =
            firstCut.exterior.accepted.triangulation.eulerCharacteristic then
          .accepted ⟨window, firstChecked, lastChecked, seams, exterior, regionEuler, exteriorEuler⟩
        else .exteriorEuler seams exteriorEuler
      else .regionEuler seams regionEuler
    else .exterior seams exterior

set_option genInjectivity false in
/-- A multi-component event comparison retains each actual original region and any typed refusal. -/
public inductive ComponentReplacementCheck (cells : EventCells saved time)
    (firstPhase : RetainedMesh before) (lastPhase : RetainedMesh after) where
  /-- The original first selected region did not certify all of its directed components. -/
  | firstCut (attempt : Selection.ComponentExcisionPreparation firstPhase.mesh.manifold.incidence
      (firstPhase.InCells cells)) (missing : attempt.certified = none)
  /-- The original last selected region did not certify all of its directed components. -/
  | lastCut (firstCut : firstPhase.ComponentCut cells) (ready : firstCut.seams.Excision firstCut.exterior)
      (attempt : Selection.ComponentExcisionPreparation lastPhase.mesh.manifold.incidence (lastPhase.InCells cells))
      (missing : attempt.certified = none)
  /-- Both selected regions and their actual components were available for exact comparison. -/
  | compared (firstCut : firstPhase.ComponentCut cells) (lastCut : lastPhase.ComponentCut cells)
      (result : ComponentComparison firstCut lastCut)

/-- Check an original simultaneous event using several exact boundary components of its selected common cells. -/
public def checkComponentReplacement (window : EventWindow saved early time late) (cells : EventCells saved time)
    (firstPhase : RetainedMesh before) (lastPhase : RetainedMesh after) :
    ComponentReplacementCheck cells firstPhase lastPhase := by
  let firstAttempt := firstPhase.inspectComponents cells
  match firstRead : firstAttempt.certified with
  | none => exact .firstCut firstAttempt firstRead
  | some first =>
    let lastAttempt := lastPhase.inspectComponents cells
    match lastRead : lastAttempt.certified with
    | none => exact .lastCut first.val first.property lastAttempt lastRead
    | some last =>
      exact .compared first.val last.val (compareComponents first.val last.val window first.property last.property)

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.AtTime
