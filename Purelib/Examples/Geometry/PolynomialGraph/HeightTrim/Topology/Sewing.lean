module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Strips
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Boundary
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Region
-- The same original one-cell slab vertex inventory defines the two bank labels.
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Triangulation
-- The finite topology of the retained layout is checked by its original incidence computation.
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Integration.Partition.Interval.Chain
import Purelib.Data.List.Permutation -- shake: keep
-- The first proper retained stage supplies a closed input for the coordinate-independent topology check.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
import Purelib.Data.Rat.Interval.Bisection.Bracket
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Topology.Surface.Triangulation.Link
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Sew the exact original rational charts of the finite height-trim disk -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip
open Slabs (Sewing)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {depth : Nat} (saved : Slab unit depth)
variable (proper : (1 / 2 : Rational) < saved.lower.interval.lower)

/-- Retain one actual generated cell in each exact rational chart of the original disk. -/
public abbrev diskBank (index : Fin 2) : Slabs (saved.diskStrip index) [] :=
  Slabs.ofCuts _ [] (saved.diskStrip_proper proper index)

/-- The six reference vertices share the two seam endpoint labels. -/
@[expose] public def sewnDiskParameter (index : Fin 6) : Point Rational :=
  if index.val = 0 then ⟨0, 0⟩
  else if index.val = 1 then ⟨1 / 2, 0⟩
  else if index.val = 2 then ⟨saved.lower.interval.lower, 0⟩
  else if index.val = 3 then ⟨0, 1⟩
  else if index.val = 4 then ⟨1 / 2, 1⟩
  else ⟨saved.lower.interval.lower, 1⟩

/-- The six original boundary vertices are the transported reference vertices of the two banks. -/
@[expose] public def sewnDiskPoints (index : Fin 6) : Point Rational :=
  truncationLift (saved.sewnDiskParameter index)

/-- Both original banks read the consecutive columns of their common two-row vertex table. -/
@[expose] public def diskLabel (bank : Fin 2) (index : (saved.diskBank proper bank).Vertex) : Fin 6 :=
  ⟨index.val + bank.val + (if index.val < 2 then 0 else 1), by
    have bounded : index.val < 4 := index.isLt
    have bankBound := bank.isLt
    split <;> omega0⟩

/-- Each strip keeps its four distinct original local labels. -/
public theorem diskLabel_injective (bank : Fin 2) :
    Function.Injective (saved.diskLabel proper bank) := by
  intro first last same
  apply Fin.ext
  have values := congrArg Fin.val same
  change first.val + bank.val + (if first.val < 2 then 0 else 1) =
    last.val + bank.val + (if last.val < 2 then 0 else 1) at values
  split at values <;> split at values <;> omega0

/-- The first of the original one-cell clock endpoints is its actual lower abscissa. -/
private theorem diskBank_endpoint_first (bank : Fin 2) :
    Clock.Chain.endpoint (saved.diskBank proper bank).intervals (saved.diskStrip bank).horizontal.upper
      (0 : Fin ((saved.diskBank proper bank).intervals.length + 1)) = (saved.diskStrip bank).horizontal.lower :=
  Clock.Chain.endpoint_initial (saved.diskBank proper bank).chain

/-- The last of the original one-cell clock endpoints is its actual upper abscissa. -/
private theorem diskBank_endpoint_last (bank : Fin 2) :
    Clock.Chain.endpoint (saved.diskBank proper bank).intervals (saved.diskStrip bank).horizontal.upper
      (1 : Fin ((saved.diskBank proper bank).intervals.length + 1)) = (saved.diskStrip bank).horizontal.upper :=
  Clock.Chain.endpoint_last _ _

/-- The two-row one-cell bank has its original four vertices. -/
private theorem diskBank_vertex_cases (bank : Fin 2) (index : (saved.diskBank proper bank).Vertex) :
    index = (saved.diskBank proper bank).lowerVertex 0 ∨ index = (saved.diskBank proper bank).lowerVertex 1 ∨
      index = (saved.diskBank proper bank).upperVertex 0 ∨ index = (saved.diskBank proper bank).upperVertex 1 := by
  let bounded : Fin 4 := ⟨index.val, index.isLt⟩
  have entries : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
  rcases entries bounded with first | second | third | fourth
  · exact .inl (Fin.ext (congrArg Fin.val first))
  · exact .inr (.inl (Fin.ext (congrArg Fin.val second)))
  · exact .inr (.inr (.inl (Fin.ext (congrArg Fin.val third))))
  · exact .inr (.inr (.inr (Fin.ext (congrArg Fin.val fourth))))

/-- The common label reads the exact original source vertex before applying the chart. -/
private theorem diskLabel_parameter (bank : Fin 2) (index : (saved.diskBank proper bank).Vertex) :
    saved.sewnDiskParameter (saved.diskLabel proper bank index) =
      Sewing.parameterVertex (saved.diskBank proper bank) index := by
  have bankCases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide +kernel
  rcases saved.diskBank_vertex_cases proper bank index with rfl | rfl | rfl | rfl
  · rw [Sewing.parameterVertex_lower, saved.diskBank_endpoint_first]
    rcases bankCases bank with rfl | rfl
    · exact congrArg (fun strip : GraphStrip => (⟨strip.horizontal.lower, 0⟩ : Point Rational))
        saved.diskStrip_left.symm
    · exact congrArg (fun strip : GraphStrip => (⟨strip.horizontal.lower, 0⟩ : Point Rational))
        saved.diskStrip_right.symm
  · rw [Sewing.parameterVertex_lower, saved.diskBank_endpoint_last]
    rcases bankCases bank with rfl | rfl
    · exact congrArg (fun strip : GraphStrip => (⟨strip.horizontal.upper, 0⟩ : Point Rational))
        saved.diskStrip_left.symm
    · exact congrArg (fun strip : GraphStrip => (⟨strip.horizontal.upper, 0⟩ : Point Rational))
        saved.diskStrip_right.symm
  · rw [Sewing.parameterVertex_upper, saved.diskBank_endpoint_first]
    rcases bankCases bank with rfl | rfl
    · exact congrArg (fun strip : GraphStrip => (⟨strip.horizontal.lower, 1⟩ : Point Rational))
        saved.diskStrip_left.symm
    · exact congrArg (fun strip : GraphStrip => (⟨strip.horizontal.lower, 1⟩ : Point Rational))
        saved.diskStrip_right.symm
  · rw [Sewing.parameterVertex_upper, saved.diskBank_endpoint_last]
    rcases bankCases bank with rfl | rfl
    · exact congrArg (fun strip : GraphStrip => (⟨strip.horizontal.upper, 1⟩ : Point Rational))
        saved.diskStrip_left.symm
    · exact congrArg (fun strip : GraphStrip => (⟨strip.horizontal.upper, 1⟩ : Point Rational))
        saved.diskStrip_right.symm

/-- The left and right source banks keep the actual common physical points. -/
public theorem diskLabel_eq (bank : Fin 2) (index : (saved.diskBank proper bank).Vertex) :
    saved.sewnDiskPoints (saved.diskLabel proper bank index) = (saved.diskBank proper bank).vertex index := by
  unfold sewnDiskPoints
  rw [saved.diskLabel_parameter proper bank index,
    ← saved.diskStrip_forward bank _ (Sewing.parameterVertex_inside (saved.diskBank proper bank) index)]
  exact Sewing.parameterVertex_eval _ (saved.diskStrip_regular bank) index

/-- Assemble the original two-bank decomposition using its exact generated vertices and faces. -/
@[expose] public def sewnDiskLayout : Sewing saved.diskStrip (fun _ => []) saved.sewnDiskPoints :=
  Sewing.ofBanks (saved.diskBank proper) saved.diskStrip_regular (saved.diskLabel proper)
    (saved.diskLabel_eq proper) (saved.diskLabel_injective proper)

namespace SewnDisk

variable {saved proper}

/-- A source vertex in either bank is the inverse of its exact original common point. -/
private theorem sourcePoint_eq (corner : Corner (saved.sewnDiskLayout proper).triangulation) :
    (saved.sewnDiskLayout proper).sourcePoint corner = truncationLower (saved.sewnDiskPoints corner.vertex) := by
  let layout := saved.sewnDiskLayout proper
  let source := layout.sourcePoint corner
  let bank := (layout.source corner.face).1
  have inside := layout.sourcePoint_inside corner
  have image := (saved.diskStrip_forward bank source inside).symm.trans (layout.sourcePoint_eval corner)
  exact (saved.truncation_roundtrip source (saved.diskStrip_horizontal bank inside).2).1.symm.trans
    (congrArg truncationLower image)

/-- Every original edge reads the same transported reference segment and the whole original rational arc. -/
public theorem edge_readback (corner : Corner (saved.sewnDiskLayout proper).triangulation)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (saved.sewnDiskLayout proper).edgePoint corner time =
      truncationLift (affineCombination (1 - time) (truncationLower (saved.sewnDiskPoints corner.vertex))
        time (truncationLower (saved.sewnDiskPoints corner.next.vertex))) := by
  let layout := saved.sewnDiskLayout proper
  unfold Sewing.edgePoint
  rw [saved.diskStrip_forward _ _ (layout.edgeParameter_inside corner time lower upper)]
  unfold Sewing.edgeParameter
  rw [sourcePoint_eq corner, sourcePoint_eq corner.next]

/-- The actual incidence pairs the same whole original geometric curve in the opposite direction. -/
private theorem mate_reversed (first last : Corner (saved.sewnDiskLayout proper).triangulation)
    (paired : (saved.sewnDiskLayout proper).incidence.property.mate first = some last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (saved.sewnDiskLayout proper).edgePoint first time =
      (saved.sewnDiskLayout proper).edgePoint last (1 - time) := by
  let layout := saved.sewnDiskLayout proper
  have reversal := layout.incidence.property.mate_edge first last paired
  have firstVertex : last.vertex = first.next.vertex := congrArg Stokes.OrientedEdge.start reversal
  have lastVertex : last.next.vertex = first.vertex := congrArg Stokes.OrientedEdge.finish reversal
  have reversedUpper : 1 - time ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  rw [edge_readback first time lower upper,
    edge_readback last (1 - time) (Arithmetic.sub_nonneg_direct upper) reversedUpper, firstVertex, lastVertex]
  apply congrArg truncationLift
  apply Point.ext <;> dsimp only [affineCombination] <;> ring1

end SewnDisk

/-- Retain all original paired curves and compare each at its actual reverse parameter. -/
public def sewnDiskIdentifications : (saved.sewnDiskLayout proper).Identifications :=
  let layout := saved.sewnDiskLayout proper
  ⟨layout.incidence.property.mate, SewnDisk.mate_reversed⟩

/-- Check the original manifold on the exact two-bank sewing of the finite disk. -/
public def sewnDiskPreparation : (saved.sewnDiskLayout proper).Preparation (saved.sewnDiskIdentifications proper) :=
  (saved.sewnDiskLayout proper).prepare (saved.sewnDiskIdentifications proper)

/-- A concrete proper stage supplies the same closed incidence computation as every proper truncation. -/
@[expose] public def linkReference : Slab unit 2 := Slab.atDepth unit ⟨le_rfl, le_rfl⟩ 2

/-- The reference stage has a nonstationary original arc. -/
public theorem linkReference_proper : (1 / 2 : Rational) < linkReference.lower.interval.lower := by
  decide +kernel

/-- The fixed original labelled face and boundary tables of the two-bank disk. -/
public abbrev diskFaces : Stokes.Triangulation 6 4 :=
  (linkReference.sewnDiskLayout linkReference_proper).triangulation

/-- The incidence uses the original cancellation and label inventories of that fixed triangle table. -/
private abbrev diskIncidence := Gluing.ofTriangulation diskFaces
  (linkReference.sewnDiskLayout linkReference_proper).distinctFaces

/-- The original ordered link check at one of the six common vertices. -/
private def diskLinkCheck (vertex : Fin 6) :=
  VertexLink.prepare diskIncidence.property vertex (diskIncidence.property.linkOrder vertex)

/-- Read the actual vertex-link check's success tag. -/
private def diskLinkAccepted {vertex : Fin 6} :
    VertexLink.Preparation diskIncidence.property vertex (diskIncidence.property.linkOrder vertex) → Bool
  | .link _ => true
  | _ => false

/-- All six original vertices admit their retained orders. -/
private theorem diskLinksAccepted : ∀ vertex : Fin 6, diskLinkAccepted (diskLinkCheck vertex) = true := by
  decide +kernel

/-- The accepted check supplies each original vertex link, with its actual order. -/
private theorem diskLink (vertex : Fin 6) :
    VertexLink diskIncidence.property vertex (diskIncidence.property.linkOrder vertex) := by
  have result := diskLinksAccepted vertex
  cases checked : diskLinkCheck vertex with
  | link actual => exact actual
  | empty | duplicate | wrongVertex | missing | adjacency | endpoints =>
    rw [checked] at result
    cases result

/-- Every proper stage has exactly the same oriented label incidence; its physical vertices may move. -/
private theorem diskSameFaces : (saved.sewnDiskLayout proper).triangulation = diskFaces :=
  (rfl)

/-- All original accepted vertex links form the checked manifold of the original disk. -/
private theorem diskManifold :
    Manifold diskIncidence.val (Purelib.Data.Vector.Basic.vectorOfFn diskIncidence.property.linkOrder) :=
  Manifold.ofChecks diskIncidence.property (fun vertex => by
    rw [Purelib.Data.Vector.Basic.vectorOfFn_apply]
    exact diskLink vertex)

/-- The same vertex links belong to every proper disk stage. -/
private theorem sameManifold :
    let layout := saved.sewnDiskLayout proper
    Manifold layout.incidence.val (Purelib.Data.Vector.Basic.vectorOfFn layout.incidence.property.linkOrder) := by
  let layout := saved.sewnDiskLayout proper
  unfold Sewing.incidence
  let property : (triangulation : Stokes.Triangulation 6 4) → Corner.DistinctFaces triangulation → Prop :=
    fun triangulation distinct =>
      let incidence := Gluing.ofTriangulation triangulation distinct
      Manifold incidence.val (Purelib.Data.Vector.Basic.vectorOfFn incidence.property.linkOrder)
  change property layout.triangulation layout.distinctFaces
  exact (saved.diskSameFaces proper).symm.recOn
    (motive := fun triangulation _ => ∀ distinct, property triangulation distinct)
    (fun _ => diskManifold) layout.distinctFaces

/-- The submitted pairing for each original corner is its already checked incidence mate. -/
private theorem diskMatching (corner : Corner (saved.sewnDiskLayout proper).triangulation) :
    (saved.sewnDiskLayout proper).incidence.property.mate corner =
      (saved.sewnDiskIdentifications proper).mate corner := by
  unfold sewnDiskIdentifications
  with_reducible
    exact Eq.refl ((saved.sewnDiskLayout proper).incidence.property.mate corner)

/-- The original exact charts have certified seams and vertex links. -/
public theorem sewnDiskAccepted : (saved.sewnDiskPreparation proper).Accepted := by
  unfold sewnDiskPreparation
  with_reducible
    exact (saved.sewnDiskLayout proper).prepare_accepted (saved.sewnDiskIdentifications proper)
      (saved.diskMatching proper) (saved.sameManifold proper)

/-- The retained rational graph-strip atlas covers the independent ambient truncation with disjoint interiors. -/
public theorem sewnDiskRegion : Sewing.Region (saved.sewnDiskPreparation proper) saved.Truncated := by
  have bankCases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide +kernel
  have disjoint : ∀ first last, first ≠ last → ∀ point,
      Sewing.Interior (saved.diskStrip first) point → Sewing.Interior (saved.diskStrip last) point → False := by
    intro first last distinct point onFirst onLast
    rcases bankCases first with rfl | rfl <;> rcases bankCases last with rfl | rfl
    · exact distinct rfl
    · rw [saved.diskStrip_left] at onFirst
      rw [saved.diskStrip_right] at onLast
      exact lt_irrefl _ (onLast.1.trans onFirst.2.1)
    · rw [saved.diskStrip_right] at onFirst
      rw [saved.diskStrip_left] at onLast
      exact lt_irrefl _ (onFirst.1.trans onLast.2.1)
    · exact distinct rfl
  with_reducible
    exact ⟨saved.sewnDiskAccepted proper, saved.diskStrip_proper proper, saved.diskStrip_covers, disjoint⟩

/-- The exact original two-bank incidence has the independently counted disk Euler characteristic. -/
public theorem sewnDiskEuler : (saved.sewnDiskLayout proper).triangulation.eulerCharacteristic = 1 := by
  change (linkReference.sewnDiskLayout linkReference_proper).triangulation.eulerCharacteristic = 1
  decide +kernel

/-- The two-bank boundary has its six original directed occurrences. -/
public theorem sewnDiskBoundary_size : (saved.sewnDiskLayout proper).triangulation.boundary.length = 6 :=
  (congrArg (fun faces : Stokes.Triangulation 6 4 => faces.boundary.length) (saved.diskSameFaces proper)).trans
    (show diskFaces.boundary.length = 6 by decide +kernel)

/-- The temporary vertical cap's original exterior occurrence points upward. -/
@[expose] public def sewnDiskCapSlot : Fin (saved.sewnDiskLayout proper).triangulation.boundary.length :=
  ⟨4, (saved.sewnDiskBoundary_size proper).symm ▸ (show 4 < 6 by decide +kernel)⟩

/-- The original curved level side's exterior occurrence points from the cap toward the rational top meet. -/
@[expose] public def sewnDiskArcSlot : Fin (saved.sewnDiskLayout proper).triangulation.boundary.length :=
  ⟨5, (saved.sewnDiskBoundary_size proper).symm ▸ (show 5 < 6 by decide +kernel)⟩

/-- Each original reference endpoint avoids the zero-height bottom meet beyond the cap. -/
private theorem sewnDiskParameter_x_le (vertex : Fin 6) :
    (saved.sewnDiskParameter vertex).x ≤ saved.lower.interval.lower := by
  have zero : (0 : Rational) ≤ saved.lower.interval.lower :=
    (by decide +kernel : (0 : Rational) ≤ 1 / 2).trans saved.refines.1.1
  unfold sewnDiskParameter
  split
  · exact zero
  split
  · exact saved.refines.1.1
  split
  · exact le_rfl
  split
  · exact zero
  split
  · exact saved.refines.1.1
  · exact le_rfl

/-- The actual directed edge starts at its owning corner. -/
private theorem diskEdgeStart {faces : Stokes.Triangulation 6 4} (corner : Corner faces) :
    corner.edge.start = corner.vertex := rfl

/-- The actual directed edge ends at its own next corner. -/
private theorem diskEdgeFinish {faces : Stokes.Triangulation 6 4} (corner : Corner faces) :
    corner.edge.finish = corner.next.vertex := rfl

/-- Each actual exterior slot reads its exact old reference edge and the original transport of its whole clock. -/
public theorem sewnDiskBoundary_eq (slot : Fin (saved.sewnDiskLayout proper).triangulation.boundary.length)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (saved.sewnDiskLayout proper).boundaryCurve slot time =
      let edge := List.get (saved.sewnDiskLayout proper).triangulation.boundary slot
      truncationLift (affineCombination (1 - time) (saved.sewnDiskParameter edge.start)
        time (saved.sewnDiskParameter edge.finish)) := by
  let layout := saved.sewnDiskLayout proper
  let corner := layout.incidence.property.boundaryCorner slot
  let edge := List.get layout.triangulation.boundary slot
  have original : corner.edge = edge := layout.incidence.property.boundaryCorner_edge slot
  have first := congrArg (fun value : Stokes.OrientedEdge 6 => value.start) original
  have last := congrArg (fun value : Stokes.OrientedEdge 6 => value.finish) original
  have firstVertex := (diskEdgeStart corner).symm.trans first
  have lastVertex := (diskEdgeFinish corner).symm.trans last
  have reference (vertex : Fin 6) :
      truncationLower (saved.sewnDiskPoints vertex) = saved.sewnDiskParameter vertex :=
    (saved.truncation_roundtrip _ (saved.sewnDiskParameter_x_le vertex)).1
  have readFirst := (reference corner.vertex).trans (congrArg saved.sewnDiskParameter firstVertex)
  have readLast := (reference corner.next.vertex).trans (congrArg saved.sewnDiskParameter lastVertex)
  change layout.edgePoint corner time = _
  exact (SewnDisk.edge_readback corner time lower upper).trans
    (congrArg₂ (fun start finish => truncationLift (affineCombination (1 - time) start time finish)) readFirst readLast)

/-- Read one of the fixed boundary occurrences through the actual checked label table. -/
public theorem sewnDiskBoundary_edge (index : Nat)
    (slot : Fin (saved.sewnDiskLayout proper).triangulation.boundary.length)
    (original : slot.val = index) (edge : Stokes.OrientedEdge 6)
    (selected : ∀ bound : index < diskFaces.boundary.length, diskFaces.boundary.get ⟨index, bound⟩ = edge) :
    (saved.sewnDiskLayout proper).triangulation.boundary.get slot = edge := by
  let property (faces : Stokes.Triangulation 6 4) :=
    ∀ bound : index < faces.boundary.length, faces.boundary.get ⟨index, bound⟩ = edge
  have read : property (saved.sewnDiskLayout proper).triangulation :=
    (saved.diskSameFaces proper).symm ▸ selected
  have same : slot = ⟨index, original ▸ slot.isLt⟩ := Fin.ext original
  exact (congrArg ((saved.sewnDiskLayout proper).triangulation.boundary.get) same).trans (read _)

/-- The sewn chart integrates exactly the earlier directed vertical cap at every original clock parameter. -/
public theorem sewnDiskCap_eq (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (saved.sewnDiskLayout proper).boundaryCurve (saved.sewnDiskCapSlot proper) time = saved.truncationCap time := by
  have edge := saved.sewnDiskBoundary_edge proper 4 (saved.sewnDiskCapSlot proper) rfl ⟨2, 5⟩ (fun _ => rfl)
  rw [saved.sewnDiskBoundary_eq proper _ time lower upper]
  dsimp only
  rw [edge]
  change truncationLift (affineCombination (1 - time) ⟨saved.lower.interval.lower, 0⟩
    time ⟨saved.lower.interval.lower, 1⟩) = truncationLift ⟨saved.lower.interval.lower, time⟩
  apply congrArg truncationLift
  apply Point.ext <;> dsimp only [affineCombination] <;> ring1

/-- The sewn chart reads the original backwards-traversed height-level arc, with the actual cap endpoint. -/
public theorem sewnDiskArc_eq (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (saved.sewnDiskLayout proper).boundaryCurve (saved.sewnDiskArcSlot proper) time =
      levelPoint ((1 - time) * saved.lower.interval.lower + time * (1 / 2)) := by
  have edge := saved.sewnDiskBoundary_edge proper 5 (saved.sewnDiskArcSlot proper) rfl ⟨5, 4⟩ (fun _ => rfl)
  rw [saved.sewnDiskBoundary_eq proper _ time lower upper]
  dsimp only
  rw [edge]
  let marker := saved.lower.interval.lower
  let x := (1 - time) * marker + time * (1 / 2)
  change truncationLift (affineCombination (1 - time) ⟨marker, 1⟩ time ⟨1 / 2, 1⟩) = levelPoint x
  have same : affineCombination (1 - time) (⟨marker, 1⟩ : Point Rational) time ⟨1 / 2, 1⟩ = ⟨x, 1⟩ :=
    Point.ext rfl (by dsimp only [affineCombination]; ring1)
  have after : (1 / 2 : Rational) ≤ x := by
    have inside := Purelib.Geometry.Rational.Box.coordinate_between
      (first := marker) (last := (1 / 2 : Rational)) ⟨proper.le, le_rfl⟩ ⟨le_rfl, proper.le⟩ ⟨lower, upper⟩
    exact inside.1.trans_eq (by unfold x; ring1)
  rw [same, truncationLift_arc after]

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
