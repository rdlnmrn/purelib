module

public import Purelib.Examples.Geometry.SquareRing
public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Affine
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Data.Vector.Basic
import Purelib.Tactic.QuotientFreeOmega
-- These closed examples reduce the original strip generators and fine layout.
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Triangulation
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation

/-! # Four original strip charts with the same conforming square-ring triangulation -/

namespace Purelib.Examples.Geometry.SquareRing.Coarse

open Purelib.Data.Rat
open Purelib.Data.Fin (Bijection)
open Purelib.Data.List
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas
open Purelib.Geometry.Surfaces.Atlas.GraphStrip
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (Sewing)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

/-- The lower horizontal lattice coordinate of each original bar. -/
private def firstX (bank : Fin 4) : Nat := if bank.val = 2 then 2 else 0

/-- The upper horizontal lattice coordinate of each original bar. -/
private def lastX (bank : Fin 4) : Nat := if bank.val = 1 then 1 else 3

/-- The lower lattice row of each original bar. -/
private def firstY (bank : Fin 4) : Nat := if bank.val = 0 then 0 else if bank.val = 3 then 2 else 1

/-- The exact rational value of an original natural coordinate. -/
private def coordinate (value : Nat) : Rational := value

/-- The original four horizontal widths are strictly positive. -/
private theorem horizontalProper : ∀ bank : Fin 4, coordinate (firstX bank) < coordinate (lastX bank) := by
  decide +kernel

/-- Each original bar has one unit of vertical extent. -/
private theorem verticalProper : ∀ bank : Fin 4, coordinate (firstY bank) < coordinate (firstY bank + 1) := by
  decide +kernel

/-- The original bars in bottom, left, right, top order. -/
public def boxes (bank : Fin 4) : Box :=
  ⟨coordinate (firstX bank), coordinate (lastX bank),
    coordinate (firstY bank), coordinate (firstY bank + 1), (horizontalProper bank).le, (verticalProper bank).le⟩

/-- The four original bars as graph strip charts. -/
public def strips (bank : Fin 4) : GraphStrip := GraphStrip.ofBox (boxes bank)

/-- The original horizontal strip intervals are proper. -/
public theorem proper (bank : Fin 4) : (strips bank).horizontal.lower < (strips bank).horizontal.upper :=
  horizontalProper bank

/-- The full original bars have separated constant graphs. -/
public theorem regular (bank : Fin 4) : (strips bank).Regular :=
  GraphStrip.ofBox_regular (boxes bank) (verticalProper bank)

/-- Interior breaks separate the original long edges into their three matching boundary or seam clocks. -/
public def cuts (_bank : Fin 4) : List Rational := [1, 2]

/-- Derive the actual conforming strip cells using the common rational breaks. -/
private def banks (bank : Fin 4) : Slabs (strips bank) (cuts bank) :=
  Slabs.ofCuts (strips bank) (cuts bank) (proper bank)

/-- Both rows of one bar use its contiguous run of original lattice labels. -/
private def labelValue (bank : Fin 4) (index : (banks bank).Vertex) : Nat :=
  let width := lastX bank - firstX bank + 1
  firstX bank + index.val % width + 4 * (firstY bank + index.val / width)

/-- Every coarse vertex gets an original common lattice label. -/
private theorem labelBound : ∀ (bank : Fin 4) (index : (banks bank).Vertex), labelValue bank index < 16 := by
  decide +kernel

/-- The coarse bar vertices retain the same lattice coordinate owner as the eight-cell layout. -/
private def label (bank : Fin 4) (index : (banks bank).Vertex) : Fin 16 :=
  ⟨labelValue bank index, labelBound bank index⟩

/-- Every common label records the actual generated coarse endpoint. -/
private theorem labelRead : ∀ (bank : Fin 4) (index : (banks bank).Vertex),
    SquareRing.points (label bank index) = (banks bank).vertex index := by
  decide +kernel

/-- Each bar retains its own distinct original vertex indices. -/
private theorem distinctLabels : ∀ (bank : Fin 4) (first last : (banks bank).Vertex),
    label bank first = label bank last → first = last := by
  decide +kernel

/-- The original four-chart decomposition with its exact refined face table. -/
public def layout : Sewing strips cuts SquareRing.points :=
  Sewing.ofBanks banks regular label labelRead distinctLabels

/-- Every original bar lies on one of the four closed sides of the open central hole. -/
private theorem barBounds : ∀ bank : Fin 4,
    0 ≤ (boxes bank).xLower ∧ (boxes bank).xUpper ≤ 3 ∧ 0 ≤ (boxes bank).yLower ∧ (boxes bank).yUpper ≤ 3 ∧
      ((boxes bank).xUpper ≤ 1 ∨ 2 ≤ (boxes bank).xLower ∨
        (boxes bank).yUpper ≤ 1 ∨ 2 ≤ (boxes bank).yLower) := by
  decide +kernel

/-- Both original strip decompositions cover the same prescribed square ring. -/
public theorem covers : Sewing.CoversRegion strips SquareRing.Contains := by
  intro point
  constructor
  · intro inside
    change 0 ≤ point.x ∧ point.x ≤ 3 ∧ 0 ≤ point.y ∧ point.y ≤ 3 ∧
      (point.x ≤ 1 ∨ 2 ≤ point.x ∨ point.y ≤ 1 ∨ 2 ≤ point.y) at inside
    by_cases below : point.y ≤ 1
    · refine ⟨0, (GraphStrip.ofBox_contains (boxes 0) point).mpr ?_⟩
      exact ⟨inside.1, inside.2.1, inside.2.2.1, below⟩
    by_cases above : 2 ≤ point.y
    · refine ⟨3, (GraphStrip.ofBox_contains (boxes 3) point).mpr ?_⟩
      exact ⟨inside.1, inside.2.1, above, inside.2.2.2.1⟩
    have band : 1 ≤ point.y ∧ point.y ≤ 2 :=
      ⟨(Arithmetic.lt_of_not_ge_direct below).le, (Arithmetic.lt_of_not_ge_direct above).le⟩
    rcases inside.2.2.2.2 with left | right | low | high
    · exact ⟨1, (GraphStrip.ofBox_contains (boxes 1) point).mpr ⟨inside.1, left, band.1, band.2⟩⟩
    · exact ⟨2, (GraphStrip.ofBox_contains (boxes 2) point).mpr ⟨right, inside.2.1, band.1, band.2⟩⟩
    · exact (below low).elim
    · exact (above high).elim
  · rintro ⟨bank, inside⟩
    have cell := (GraphStrip.ofBox_contains (boxes bank) point).mp inside
    have bounds := barBounds bank
    change 0 ≤ point.x ∧ point.x ≤ 3 ∧ 0 ≤ point.y ∧ point.y ≤ 3 ∧
      (point.x ≤ 1 ∨ 2 ≤ point.x ∨ point.y ≤ 1 ∨ 2 ≤ point.y)
    refine ⟨bounds.1.trans cell.1, cell.2.1.trans bounds.2.1, bounds.2.2.1.trans cell.2.2.1,
      cell.2.2.2.trans bounds.2.2.2.1, ?_⟩
    rcases bounds.2.2.2.2 with left | right | bottom | top
    · exact .inl (cell.2.1.trans left)
    · exact .inr (.inl (right.trans cell.1))
    · exact .inr (.inr (.inl (cell.2.2.2.trans bottom)))
    · exact .inr (.inr (.inr (top.trans cell.2.2.1)))

/-- Distinct original bars are weakly separated in at least one coordinate. -/
private theorem separatedBars : ∀ first last : Fin 4, first ≠ last →
    (boxes first).xUpper ≤ (boxes last).xLower ∨ (boxes last).xUpper ≤ (boxes first).xLower ∨
      (boxes first).yUpper ≤ (boxes last).yLower ∨ (boxes last).yUpper ≤ (boxes first).yLower := by
  decide +kernel

/-- The four original interiors are pairwise disjoint. -/
public theorem disjointInteriors {first last : Fin 4} (different : first ≠ last) {point : Canonical}
    (insideFirst : (boxes first).StrictContains point) (insideLast : (boxes last).StrictContains point) : False := by
  rcases separatedBars first last different with left | right | bottom | top
  · exact lt_irrefl _ (insideLast.1.trans (insideFirst.2.1.trans_le left))
  · exact lt_irrefl _ (insideFirst.1.trans (insideLast.2.1.trans_le right))
  · exact lt_irrefl _ (insideLast.2.2.1.trans (insideFirst.2.2.2.trans_le bottom))
  · exact lt_irrefl _ (insideFirst.2.2.1.trans (insideLast.2.2.2.trans_le top))

/-- Match each actual coarse seam with its same reversed affine physical curve. -/
public def identifications : layout.Identifications :=
  Sewing.Identifications.ofAffine layout (layout.edgePoint_ofBoxes boxes (fun _ => rfl))

/-- Run the original seam and vertex-link preparation on the four-strip layout. -/
public def preparation : layout.Preparation identifications :=
  layout.prepare identifications

/-- The checked successor order at one actual original vertex. -/
private def linkCheck (vertex : Fin 16) :=
  VertexLink.prepare layout.incidence.property vertex (layout.incidence.property.linkOrder vertex)

/-- Read whether the original finite link procedure admitted its submitted order. -/
private def linkAccepted {vertex : Fin 16} :
    VertexLink.Preparation layout.incidence.property vertex (layout.incidence.property.linkOrder vertex) → Bool
  | .link _ => true
  | _ => false

/-- The check accepts the actual original successor order at every common vertex. -/
private theorem linksAccepted : ∀ vertex : Fin 16, linkAccepted (linkCheck vertex) = true := by
  decide +kernel

/-- Read the retained original link proof at the selected common vertex. -/
private theorem link (vertex : Fin 16) :
    VertexLink layout.incidence.property vertex (layout.incidence.property.linkOrder vertex) := by
  have result := linksAccepted vertex
  cases checked : linkCheck vertex with
  | link actual => exact actual
  | empty | duplicate | wrongVertex | missing | adjacency | endpoints =>
    rw [checked] at result
    cases result

/-- The four-strip topology keeps every checked original generated vertex link. -/
private theorem manifold :
    Manifold layout.incidence.val (Purelib.Data.Vector.Basic.vectorOfFn layout.incidence.property.linkOrder) :=
  Manifold.ofChecks layout.incidence.property (fun vertex => by
    rw [Purelib.Data.Vector.Basic.vectorOfFn_apply]
    exact link vertex)

/-- The declared affine mates retain the original checked pairings. -/
private theorem matching (corner : Corner layout.triangulation) :
    layout.incidence.property.mate corner = identifications.mate corner :=
  (Sewing.Identifications.ofAffine_mate layout _ corner).symm

/-- The original seams and ordered vertex links of the four-strip layout all pass. -/
public theorem accepted : preparation.Accepted :=
  layout.prepare_accepted identifications matching manifold

/-- The original four rectangles form a checked exact decomposition of the same physical ring. -/
public theorem region : Sewing.Region preparation SquareRing.Contains := by
  have insideBox (bank : Fin 4) (point : Point Rational) :
      Sewing.Interior (strips bank) point ↔ (boxes bank).StrictContains ⟨point.x, point.y⟩ := by
    unfold Sewing.Interior Box.StrictContains
    rw [strips, GraphStrip.ofBox_lowerAt, GraphStrip.ofBox_upperAt]
    exact Iff.rfl
  with_reducible
    exact ⟨accepted, proper, covers, fun first last different point insideFirst insideLast =>
      disjointInteriors different ((insideBox first point).mp insideFirst) ((insideBox last point).mp insideLast)⟩

/-- A successful finite permutation check certifies the two exact supplied lists. -/
private theorem perm_of_success {Item : Type} [DecidableEq Item] (first last : List Item)
    (checked : (Permutation.certify first last).isOk = true) : List.Perm first last := by
  cases result : Permutation.certify first last with
  | ok actual => exact actual.permutation
  | error missing =>
      rw [result] at checked
      cases checked

/-- Read a face by its three original labels in their oriented order. -/
private def faceLabels (face : Stokes.OrientedTriangle 16) : Fin 16 × Fin 16 × Fin 16 :=
  ⟨face.first, face.second, face.third⟩

/-- Reconstruct the same oriented triangle from its ordered labels. -/
private def faceOfLabels (labels : Fin 16 × Fin 16 × Fin 16) : Stokes.OrientedTriangle 16 :=
  ⟨labels.1, labels.2.1, labels.2.2⟩

/-- The conforming decomposition retains the same labelled oriented faces, in their two original orders. -/
public theorem common_faces : List.Perm (List.ofFn layout.faces) (List.ofFn SquareRing.layout.faces) := by
  have same := perm_of_success (List.ofFn fun index => faceLabels (layout.faces index))
    (List.ofFn fun index => faceLabels (SquareRing.layout.faces index)) (by decide +kernel)
  have decoded := Permutation.map faceOfLabels same
  rw [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn] at decoded
  exact decoded

/-- Both conforming triangulations retain the same outward and inward oriented boundary occurrences. -/
public theorem common_boundary : List.Perm layout.triangulation.boundary SquareRing.layout.triangulation.boundary :=
  perm_of_success _ _ (by decide +kernel)

/-- Match each actual exterior occurrence with the same directed segment in the eight-strip decomposition. -/
public def boundarySlots :
    Bijection layout.triangulation.boundary.length SquareRing.layout.triangulation.boundary.length :=
  Permutation.bijection _ _ common_boundary

/-- The paired exterior slots read the same labelled and oriented endpoints. -/
public theorem boundarySlots_edge (index : Fin layout.triangulation.boundary.length) :
    SquareRing.layout.triangulation.boundary.get (boundarySlots.forward index) =
      layout.triangulation.boundary.get index :=
  Permutation.bijection_value _ _ common_boundary index

/-- The original boundary successor is determined by matching both directed endpoint labels. -/
private theorem successor_of_edges {vertexCount firstCount lastCount : Nat}
    {source : Stokes.Triangulation vertexCount firstCount} {target : Stokes.Triangulation vertexCount lastCount}
    {sourceGluing : Gluing source} {targetGluing : Gluing target} {sourceOrders targetOrders : _}
    (before : Manifold sourceGluing sourceOrders) (after : Manifold targetGluing targetOrders)
    (slots : Bijection source.boundary.length target.boundary.length)
    (edges : ∀ index, target.boundary.get (slots.forward index) = source.boundary.get index)
    (index : Fin source.boundary.length) :
    slots.forward (before.nextBoundary index) = after.nextBoundary (slots.forward index) := by
  let nextBefore := before.nextBoundary index
  let nextAfter := after.nextBoundary (slots.forward index)
  have first := congrArg Stokes.OrientedEdge.start (edges nextBefore)
  have last := congrArg Stokes.OrientedEdge.finish (edges index)
  have sameStart := first.trans ((before.nextBoundary_endpoints index).trans
    (last.symm.trans (after.nextBoundary_endpoints (slots.forward index)).symm))
  have same : after.boundaryStart (slots.forward nextBefore) = after.boundaryStart nextAfter := by
    apply Subtype.ext
    exact (after.boundaryStart_vertex _).trans (sameStart.trans (after.boundaryStart_vertex _).symm)
  exact (after.outgoing_boundaryStart _).symm.trans
    ((congrArg (after.outgoingBoundary) same).trans (after.outgoing_boundaryStart _))

/-- Matching the original exterior slots preserves the cyclic successor, including the hole cycle. -/
public theorem boundarySlots_successor (index : Fin layout.triangulation.boundary.length) :
    boundarySlots.forward ((preparation.manifold accepted).nextBoundary index) =
      (SquareRing.preparation.manifold SquareRing.accepted).nextBoundary (boundarySlots.forward index) := by
  with_reducible
    exact successor_of_edges (preparation.manifold accepted)
      (SquareRing.preparation.manifold SquareRing.accepted) boundarySlots boundarySlots_edge index

/-- Each pair of matched exterior observations uses the exact same physical arc and normalized clock. -/
public theorem boundarySlots_curve (index : Fin layout.triangulation.boundary.length)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    layout.boundaryCurve index time = SquareRing.layout.boundaryCurve (boundarySlots.forward index) time := by
  let first := layout.incidence.property.boundaryCorner index
  let last := SquareRing.layout.incidence.property.boundaryCorner (boundarySlots.forward index)
  have firstEdge := layout.incidence.property.boundaryCorner_edge index
  have lastEdge := SquareRing.layout.incidence.property.boundaryCorner_edge (boundarySlots.forward index)
  have labels := (lastEdge.trans (boundarySlots_edge index)).trans firstEdge.symm
  have initial := congrArg Stokes.OrientedEdge.start labels
  have terminal := congrArg Stokes.OrientedEdge.finish labels
  change last.vertex = first.vertex at initial
  change last.next.vertex = first.next.vertex at terminal
  change layout.edgePoint first time = SquareRing.layout.edgePoint last time
  rw [layout.edgePoint_ofBoxes boxes (fun _ => rfl) first time lower upper,
    SquareRing.edgePoint_affine last time lower upper, initial, terminal]

/-- Both original triangulations retain both directed occurrences of every internal seam cell. -/
public theorem common_internal : List.Perm
    (Stokes.pairedEdgeOccurrences layout.triangulation.internalEdges)
    (Stokes.pairedEdgeOccurrences SquareRing.layout.triangulation.internalEdges) :=
  perm_of_success _ _ (by decide +kernel)

/-- The original four-strip and eight-strip triangulations have equal independent Euler counts. -/
public theorem euler_eq : layout.triangulation.eulerCharacteristic =
    SquareRing.layout.triangulation.eulerCharacteristic := by
  have faces := Permutation.length_eq common_faces
  have boundary := Permutation.length_eq common_boundary
  rw [OfFn.Basic.length_ofFn, OfFn.Basic.length_ofFn] at faces
  have firstCount := layout.incidence.property.cell_count
  have lastCount := SquareRing.layout.incidence.property.cell_count
  unfold Stokes.Triangulation.eulerCharacteristic
  omega0

end Purelib.Examples.Geometry.SquareRing.Coarse
