module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Triangulation
import Purelib.Data.Fin.Check
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Nodup
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Surface.Triangulation.Corner
public import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Sewing the original triangle occurrences of finitely many graph strips -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Data.Fin (addCases addCases_left addCases_right addCases_split)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Integration.Partition (Interval)
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Triangulation

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {strip : GraphStrip} {request : List Rational}

/-- The retained source triangle index in one original slab bank. -/
abbrev Face (slabs : Slabs strip request) :=
  Fin (slabs.intervals.length + slabs.intervals.length)

/-- An original bank index together with its original generated face index. -/
abbrev FaceOccurrence (banks : (bank : Fin bankCount) → Slabs (strips bank) (cuts bank)) :=
  Sigma fun bank => (banks bank).Face

/-- Select the exact original face word in one bank. -/
@[expose] def bankFaces (banks : (bank : Fin bankCount) → Slabs (strips bank) (cuts bank))
    (bank : Fin bankCount) : List (FaceOccurrence banks) :=
  List.ofFn fun face : (banks bank).Face => ⟨bank, face⟩

/-- The exact flattened list of original slab face indices, in bank then local face order. -/
@[expose] def faceOccurrences (banks : (bank : Fin bankCount) → Slabs (strips bank) (cuts bank)) :
    List (FaceOccurrence banks) :=
  (List.ofFn (fun bank : Fin bankCount => bank)).flatMap (bankFaces banks)

/-- The original face word retains bank order and the original face order within each bank. -/
theorem faceOccurrences_eq_banks (banks : (bank : Fin bankCount) → Slabs (strips bank) (cuts bank)) :
    faceOccurrences banks = (List.ofFn (fun bank : Fin bankCount => bank)).flatMap
      (fun bank => List.ofFn fun face : (banks bank).Face => ⟨bank, face⟩) :=
  (rfl)

/-- All original slab face indices occur in the flattened list. -/
theorem mem_faceOccurrences (banks : (bank : Fin bankCount) → Slabs (strips bank) (cuts bank))
    (source : FaceOccurrence banks) : source ∈ faceOccurrences banks := by
  rcases source with ⟨bank, face⟩
  exact Flatten.mem_flatMap.mpr ⟨bank, OfFn.Basic.mem_ofFn.mpr ⟨bank, rfl⟩,
    OfFn.Basic.mem_ofFn.mpr ⟨face, rfl⟩⟩

/-- Every original face index is listed exactly once, even when physical triangles coincide. -/
theorem faceOccurrences_unique (banks : (bank : Fin bankCount) → Slabs (strips bank) (cuts bank)) :
    (faceOccurrences banks).Nodup := by
  apply Nodup.flatMap (bankFaces banks)
  · exact OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal)
  · intro bank _
    apply OfFn.Nodup.nodup_ofFn_of_injective
    intro first last same
    exact eq_of_heq (Sigma.mk.inj same).2
  · intro first _ last _ different occurrence fromFirst fromLast
    rcases OfFn.Basic.mem_ofFn.mp fromFirst with ⟨_, readFirst⟩
    rcases OfFn.Basic.mem_ofFn.mp fromLast with ⟨_, readLast⟩
    exact different ((congrArg Sigma.fst readFirst).trans (congrArg Sigma.fst readLast).symm)

set_option genInjectivity false in
/-- A finite layout of actual slab banks in common rational endpoint coordinates.

The label map identifies vertices across banks. It retains the original
coordinate readback and the distinct endpoint indices of each slab bank.
The face table is cached in the exact bank and source-face occurrence order.
-/
structure Sewing (strips : Fin bankCount → GraphStrip) (cuts : Fin bankCount → List Rational)
    (points : Fin vertexCount → Point Rational) where
  /-- The original generated slab banks. -/
  banks : (bank : Fin bankCount) → Slabs (strips bank) (cuts bank)
  /-- The original chart is regular over each of those generated banks. -/
  regular : ∀ bank, (strips bank).Regular
  /-- The original common label selected for each local endpoint. -/
  label : (bank : Fin bankCount) → (banks bank).Vertex → Fin vertexCount
  /-- The common label reads exactly the corresponding original rational endpoint. -/
  label_eq : ∀ bank endpoint, points (label bank endpoint) = (banks bank).vertex endpoint
  /-- Each bank's distinct source endpoints retain distinct indices within that bank. -/
  label_injective : ∀ bank, Function.Injective (label bank)
  /-- The original face occurrence table, stored for all downstream reads. -/
  occurrences : List (FaceOccurrence banks)
  /-- The stored table is the full ordered bank/face enumeration. -/
  occurrences_eq : occurrences = faceOccurrences banks

constructive_injectivity Sewing

namespace Sewing

variable {points : Fin vertexCount → Point Rational}

/-- Retain the original slab banks and build their shared indexed face table once. -/
@[expose] def ofBanks (banks : (bank : Fin bankCount) → Slabs (strips bank) (cuts bank))
    (regular : ∀ bank, (strips bank).Regular)
    (label : (bank : Fin bankCount) → (banks bank).Vertex → Fin vertexCount)
    (label_eq : ∀ bank endpoint, points (label bank endpoint) = (banks bank).vertex endpoint)
    (label_injective : ∀ bank, Function.Injective (label bank)) : Sewing strips cuts points :=
  ⟨banks, regular, label, label_eq, label_injective, faceOccurrences banks, rfl⟩

/-- Read the original source bank and generated triangle selected at a global face position. -/
@[expose] def source (layout : Sewing strips cuts points) (index : Fin layout.occurrences.length) :
    FaceOccurrence layout.banks :=
  layout.occurrences[index.val]'index.isLt

/-- The indexed face table contains every original generated triangle occurrence. -/
theorem occurrence_mem (layout : Sewing strips cuts points) (original : FaceOccurrence layout.banks) :
    original ∈ layout.occurrences := by
  rw [layout.occurrences_eq]
  exact mem_faceOccurrences layout.banks original

/-- Find the unique global face position of a particular original bank and local triangle. -/
@[expose] def faceIndex (layout : Sewing strips cuts points) (original : FaceOccurrence layout.banks) :
    Fin layout.occurrences.length :=
  Membership.indexOf original layout.occurrences (layout.occurrence_mem original)

/-- The computed position reads back the same original bank and generated triangle. -/
theorem source_faceIndex (layout : Sewing strips cuts points) (original : FaceOccurrence layout.banks) :
    layout.source (layout.faceIndex original) = original :=
  Membership.indexOf_getElem original layout.occurrences (layout.occurrence_mem original)

/-- Reading and locating a global face position preserves that exact bounded occurrence. -/
theorem faceIndex_source (layout : Sewing strips cuts points) (index : Fin layout.occurrences.length) :
    layout.faceIndex (layout.source index) = index := by
  apply Fin.ext
  have unique : layout.occurrences.Nodup := by
    rw [layout.occurrences_eq]
    exact faceOccurrences_unique layout.banks
  exact Nodup.getElem_index_injective unique _ _ (layout.source_faceIndex (layout.source index))

/-- Label the corners of each original face in place, preserving its original orientation. -/
@[expose] def faces (layout : Sewing strips cuts points) (index : Fin layout.occurrences.length) :
    Stokes.OrientedTriangle vertexCount :=
  let original := layout.source index
  let localFace := (layout.banks original.1).faces original.2
  VertexSewing.OrientedTriangle.map (layout.label original.1) localFace

/-- Cancel reversals in the exact original occurrence order of the common face table. -/
@[expose] def triangulation (layout : Sewing strips cuts points) :
    Stokes.Triangulation vertexCount layout.occurrences.length :=
  EdgeCancellation.triangulateFaces layout.faces

/-- Address an actual directed edge by its original slab bank, source face and corner position. -/
def corner (layout : Sewing strips cuts points) (original : FaceOccurrence layout.banks) (position : Fin 3) :
    Corner layout.triangulation :=
  ⟨layout.faceIndex original, position⟩

/-- The original face index and its cyclic position determine the sewn corner. -/
theorem corner_eq (layout : Sewing strips cuts points) (original : FaceOccurrence layout.banks)
    (position : Fin 3) : layout.corner original position = ⟨layout.faceIndex original, position⟩ := (rfl)

/-- Advancing a sewn corner advances only the position of its same original face. -/
theorem corner_next (layout : Sewing strips cuts points) (original : FaceOccurrence layout.banks)
    (position : Fin 3) :
    (layout.corner original position).next = layout.corner original (Corner.nextPosition position) :=
  (rfl)

/-- A declared original bank and triangle read back through their actual corner occurrence. -/
theorem source_corner (layout : Sewing strips cuts points) (original : FaceOccurrence layout.banks)
    (position : Fin 3) : layout.source (layout.corner original position).face = original :=
  layout.source_faceIndex original

/-- The label map preserves distinct endpoints of every original generated triangle. -/
theorem distinctFaces (layout : Sewing strips cuts points) : Corner.DistinctFaces layout.triangulation := by
  intro face
  let original := layout.source face
  have localDistinct := (layout.banks original.1).distinctFaces original.2
  rw [Slabs.triangulation_faces] at localDistinct
  rw [triangulation, EdgeCancellation.triangulateFaces_faces]
  exact ⟨fun eq => localDistinct.1 (layout.label_injective original.1 eq),
    fun eq => localDistinct.2.1 (layout.label_injective original.1 eq),
    fun eq => localDistinct.2.2 (layout.label_injective original.1 eq)⟩

/-- Retain the actual original-vertex gluing determined by finite cancellation. -/
@[expose] def incidence (layout : Sewing strips cuts points) :
    {gluing : Gluing layout.triangulation // Incidence gluing} :=
  Gluing.ofTriangulation layout.triangulation layout.distinctFaces

/-- The parameter coordinates of a local vertex before the original strip chart is applied. -/
@[expose] def parameterVertex (slabs : Slabs strip request) : slabs.Vertex → Point Rational :=
  let x := Interval.Chain.endpoint slabs.intervals strip.horizontal.upper
  addCases (fun index => ⟨x index, 0⟩) (fun index => ⟨x index, 1⟩)

/-- A lower-bank source vertex reads its exact horizontal endpoint and zero vertical coordinate. -/
theorem parameterVertex_lower (slabs : Slabs strip request) (index : Fin (slabs.intervals.length + 1)) :
    parameterVertex slabs (slabs.lowerVertex index) =
      ⟨Interval.Chain.endpoint slabs.intervals strip.horizontal.upper index, 0⟩ := by
  dsimp only [parameterVertex, Slabs.lowerVertex]
  exact addCases_left _ _ index

/-- An upper-bank source vertex reads its exact horizontal endpoint and unit vertical coordinate. -/
theorem parameterVertex_upper (slabs : Slabs strip request) (index : Fin (slabs.intervals.length + 1)) :
    parameterVertex slabs (slabs.upperVertex index) =
      ⟨Interval.Chain.endpoint slabs.intervals strip.horizontal.upper index, 1⟩ := by
  dsimp only [parameterVertex, Slabs.upperVertex]
  exact addCases_right _ _ index

/-- Every bounded original horizontal endpoint is in the source strip domain. -/
private theorem endpoint_inside (slabs : Slabs strip request) (index : Fin (slabs.intervals.length + 1)) :
    strip.horizontal.Contains (Interval.Chain.endpoint slabs.intervals strip.horizontal.upper index) := by
  by_cases inside : index.val < slabs.intervals.length
  · let cell : slabs.Cell := ⟨index.val, inside⟩
    have retained : index = cell.castSucc := Fin.ext rfl
    rw [retained, Interval.Chain.endpoint_start]
    exact (slabs.interval_inside _ (List.getElem_mem inside)).1
  · have retained : index = Fin.last slabs.intervals.length :=
      Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ index.isLt) (Nat.le_of_not_gt inside))
    rw [retained, Interval.Chain.endpoint_last]
    exact ⟨strip.horizontal.valid, Basic.le_refl _⟩

/-- Both original parameter banks keep the same bounded horizontal coordinates. -/
theorem parameterVertex_inside (slabs : Slabs strip request) (endpoint : slabs.Vertex) :
    strip.horizontal.Contains (parameterVertex slabs endpoint).x := by
  rcases addCases_split endpoint with ⟨index, selected⟩ | ⟨index, selected⟩
  · rw [selected, parameterVertex, addCases_left]
    exact endpoint_inside slabs index
  · rw [selected, parameterVertex, addCases_right]
    exact endpoint_inside slabs index

/-- The actual admitted strip chart maps each source endpoint to the corresponding physical endpoint. -/
theorem parameterVertex_eval (slabs : Slabs strip request) (regular : strip.Regular)
    (endpoint : slabs.Vertex) :
    strip.forward.eval (parameterVertex slabs endpoint) = slabs.vertex endpoint := by
  rw [forward_eval regular _ (parameterVertex_inside slabs endpoint)]
  rcases addCases_split endpoint with ⟨index, selected⟩ | ⟨index, selected⟩
  · rw [selected, parameterVertex, addCases_left]
    change _ = slabs.vertex (slabs.lowerVertex index)
    rw [slabs.lowerVertex_eval index]
    apply Point.ext
    · rfl
    · change strip.lowerAt _ + 0 * _ = strip.lowerAt _
      ring1
  · rw [selected, parameterVertex, addCases_right]
    change _ = slabs.vertex (slabs.upperVertex index)
    rw [slabs.upperVertex_eval index]
    apply Point.ext
    · rfl
    · let x := Interval.Chain.endpoint slabs.intervals strip.horizontal.upper index
      change strip.lowerAt x + 1 * (strip.upperAt x - strip.lowerAt x) = strip.upperAt x
      ring1

/-- Read the exact slab vertex selected by the original corner before common labelling. -/
@[expose] def localVertex (layout : Sewing strips cuts points) (corner : Corner layout.triangulation) :
    (layout.banks (layout.source corner.face).1).Vertex :=
  let original := layout.source corner.face
  SewnPrimitiveFaces.corner ((layout.banks original.1).faces original.2) corner.position

/-- Read the exact original parameter endpoint at a common triangulation corner. -/
@[expose] def sourcePoint (layout : Sewing strips cuts points) (corner : Corner layout.triangulation) :
    Point Rational :=
  parameterVertex (layout.banks (layout.source corner.face).1) (localVertex layout corner)

/-- The common sewn corner keeps the original bank's parameter vertex at its original corner position. -/
theorem sourcePoint_corner (layout : Sewing strips cuts points) (original : FaceOccurrence layout.banks)
    (position : Fin 3) :
    layout.sourcePoint (layout.corner original position) =
      parameterVertex (layout.banks original.1) (Corner.vertex (⟨original.2, position⟩ :
        Corner (layout.banks original.1).triangulation)) := by
  let vertex (item : FaceOccurrence layout.banks) : Point Rational :=
    parameterVertex (layout.banks item.1) (SewnPrimitiveFaces.corner ((layout.banks item.1).faces item.2) position)
  have recovered : vertex (layout.source (layout.faceIndex original)) = vertex original :=
    congrArg vertex (layout.source_faceIndex original)
  unfold sourcePoint localVertex corner
  exact recovered.trans (by
    dsimp only [vertex, Corner.vertex]
    rw [Slabs.triangulation_faces])

/-- The original source endpoint lies in its own chart's horizontal domain. -/
theorem sourcePoint_inside (layout : Sewing strips cuts points) (corner : Corner layout.triangulation) :
    (strips (layout.source corner.face).1).horizontal.Contains (layout.sourcePoint corner).x :=
  parameterVertex_inside _ _

/-- An original source endpoint lies in the closed vertical coordinate interval of its strip chart. -/
theorem sourcePoint_vertical (layout : Sewing strips cuts points) (corner : Corner layout.triangulation) :
    0 ≤ (layout.sourcePoint corner).y ∧ (layout.sourcePoint corner).y ≤ 1 := by
  unfold sourcePoint parameterVertex
  rcases addCases_split (localVertex layout corner) with ⟨index, selected⟩ | ⟨index, selected⟩
  · rw [selected, addCases_left]
    change (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1
    decide +kernel
  · rw [selected, addCases_right]
    change (0 : Rational) ≤ 1 ∧ (1 : Rational) ≤ 1
    decide +kernel

/-- The original endpoints of distinct slab intervals retain their strict order. -/
private theorem slabEndpoint_lt (slabs : Slabs strip request)
    (first last : Fin (slabs.intervals.length + 1)) (before : first.val < last.val) :
    Interval.Chain.endpoint slabs.intervals strip.horizontal.upper first <
      Interval.Chain.endpoint slabs.intervals strip.horizontal.upper last := by
  let read := Interval.Chain.endpoint slabs.intervals strip.horizontal.upper
  have adjacent (cell : slabs.Cell) : read cell.castSucc < read cell.succ := by
    unfold read
    rw [Interval.Chain.endpoint_start, slabs.chain.endpoint_finish]
    exact slabs.interval_proper _ (List.getElem_mem cell.isLt)
  have advance : ∀ (index : Nat) (bound : index < slabs.intervals.length + 1),
      first.val < index → read first < read ⟨index, bound⟩ := by
    intro index
    induction index with
    | zero => exact fun _ impossible => False.elim (Nat.not_lt_zero _ impossible)
    | succ previous ih =>
      intro bound step
      let cell : slabs.Cell := ⟨previous, Nat.lt_of_succ_lt_succ bound⟩
      change read first < read cell.succ
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ step) with same | prior
      · have recovered : first = cell.castSucc := Fin.ext same
        rw [recovered]
        exact adjacent cell
      · exact (ih (Nat.lt_trans cell.isLt (Nat.lt_succ_self _)) prior).trans (adjacent cell)
  exact advance last.val last.isLt before

/-- The source chart coordinates distinguish the retained slab endpoint vertices. -/
private theorem parameterVertex_injective (slabs : Slabs strip request) :
    Function.Injective (parameterVertex slabs) := by
  have horizontal (first last : Fin (slabs.intervals.length + 1))
      (same : Interval.Chain.endpoint slabs.intervals strip.horizontal.upper first =
        Interval.Chain.endpoint slabs.intervals strip.horizontal.upper last) : first = last := by
    apply Fin.ext
    rcases Nat.lt_trichotomy first.val last.val with before | equal | after
    · exact False.elim ((slabEndpoint_lt slabs first last before).ne same)
    · exact equal
    · exact False.elim ((slabEndpoint_lt slabs last first after).ne same.symm)
  intro first last equal
  rcases addCases_split first with ⟨a, selected⟩ | ⟨a, selected⟩ <;>
    rcases addCases_split last with ⟨b, other⟩ | ⟨b, other⟩ <;> rw [selected, other] at equal ⊢
  · change slabs.lowerVertex a = slabs.lowerVertex b
    change parameterVertex slabs (slabs.lowerVertex a) = parameterVertex slabs (slabs.lowerVertex b) at equal
    rw [parameterVertex_lower, parameterVertex_lower] at equal
    exact congrArg slabs.lowerVertex (horizontal a b (congrArg Point.x equal))
  · change parameterVertex slabs (slabs.lowerVertex a) = parameterVertex slabs (slabs.upperVertex b) at equal
    rw [parameterVertex_lower, parameterVertex_upper] at equal
    exact False.elim ((by decide +kernel : (0 : Rational) ≠ 1) (congrArg Point.y equal))
  · change parameterVertex slabs (slabs.upperVertex a) = parameterVertex slabs (slabs.lowerVertex b) at equal
    rw [parameterVertex_upper, parameterVertex_lower] at equal
    exact False.elim ((by decide +kernel : (1 : Rational) ≠ 0) (congrArg Point.y equal))
  · change slabs.upperVertex a = slabs.upperVertex b
    change parameterVertex slabs (slabs.upperVertex a) = parameterVertex slabs (slabs.upperVertex b) at equal
    rw [parameterVertex_upper, parameterVertex_upper] at equal
    exact congrArg slabs.upperVertex (horizontal a b (congrArg Point.x equal))

/-- The start and finish of an original sewn occurrence differ in its own parameter chart. -/
theorem sourcePoint_ne (layout : Sewing strips cuts points) (corner : Corner layout.triangulation) :
    layout.sourcePoint corner ≠ layout.sourcePoint corner.next := by
  let original := layout.source corner.face
  let localCorner : Corner (layout.banks original.1).triangulation := ⟨original.2, corner.position⟩
  have located : layout.corner original corner.position = corner := by
    rw [layout.corner_eq, layout.faceIndex_source]
  intro identical
  rw [← located, layout.corner_next, layout.sourcePoint_corner, layout.sourcePoint_corner] at identical
  exact (Corner.edge_nonloop (layout.banks original.1).distinctFaces localCorner)
    (parameterVertex_injective (layout.banks original.1) identical)

/-- The source chart reads exactly the physical point of the actual common vertex label. -/
theorem sourcePoint_eval (layout : Sewing strips cuts points) (corner : Corner layout.triangulation) :
    (strips (layout.source corner.face).1).forward.eval (layout.sourcePoint corner) = points corner.vertex := by
  let original := layout.source corner.face
  have mapped : corner.vertex = layout.label original.1 (localVertex layout corner) := by
    change SewnPrimitiveFaces.corner ((EdgeCancellation.triangulateFaces layout.faces).faces corner.face)
      corner.position = _
    rw [EdgeCancellation.triangulateFaces_faces, faces, SewnPrimitiveFaces.corner_map]
    rfl
  rw [mapped, layout.label_eq]
  exact parameterVertex_eval _ (layout.regular original.1) _

/-- The original directed source edge evaluates the affine segment in the chart's own coordinates. -/
@[expose] def edgeParameter (layout : Sewing strips cuts points) (corner : Corner layout.triangulation)
    (time : Rational) : Point Rational :=
  Point.Affine.affineCombination (1 - time) (layout.sourcePoint corner) time (layout.sourcePoint corner.next)

/-- The directed curve traverses the actual source edge in the original strip chart.

The interpolation is in the chart's source coordinates. A graph edge reads
the entire graph restriction, including when another curve shares its endpoints.
-/
@[expose] def edgePoint (layout : Sewing strips cuts points) (corner : Corner layout.triangulation)
    (time : Rational) : Point Rational :=
  (strips (layout.source corner.face).1).forward.eval (layout.edgeParameter corner time)

/-- The whole normalized original side stays in the original horizontal interval. -/
theorem edgeParameter_inside (layout : Sewing strips cuts points) (corner : Corner layout.triangulation)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (strips (layout.source corner.face).1).horizontal.Contains (layout.edgeParameter corner time).x := by
  have bounds := Purelib.Geometry.Rational.Box.coordinate_between
    (layout.sourcePoint_inside corner) (layout.sourcePoint_inside corner.next) ⟨lower, upper⟩
  have read : (layout.edgeParameter corner time).x = (layout.sourcePoint corner).x +
      time * ((layout.sourcePoint corner.next).x - (layout.sourcePoint corner).x) := by
    unfold edgeParameter
    rw [Point.Affine.affineCombination_x]
    ring1
  rw [read]
  exact bounds

/-- Admitted normalized parameters use the original defined strip chart. -/
theorem edgeParameter_defined (layout : Sewing strips cuts points) (corner : Corner layout.triangulation)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (strips (layout.source corner.face).1).forward.Defined (layout.edgeParameter corner time) :=
  forward_defined (layout.regular (layout.source corner.face).1) _ (layout.edgeParameter_inside corner time lower upper)

/-- The original directed edge stays in its complete chart box on the unit clock. -/
theorem edgeParameter_inBox (layout : Sewing strips cuts points) (corner : Corner layout.triangulation)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let parameter := layout.edgeParameter corner time
    (strips (layout.source corner.face).1).box.Contains ⟨parameter.x, parameter.y⟩ := by
  let first := layout.sourcePoint corner
  let last := layout.sourcePoint corner.next
  have vertical := Purelib.Geometry.Rational.Box.coordinate_between
    (layout.sourcePoint_vertical corner) (layout.sourcePoint_vertical corner.next) ⟨lower, upper⟩
  have read : (layout.edgeParameter corner time).y = first.y + time * (last.y - first.y) := by
    unfold edgeParameter
    rw [Point.Affine.affineCombination_y]
    change (1 - time) * first.y + time * last.y = _
    ring1
  have horizontal := layout.edgeParameter_inside corner time lower upper
  exact ⟨horizontal.1, horizontal.2, read.symm ▸ vertical⟩

/-- The actual physical edge lies in the original strip owning its directed occurrence. -/
theorem edgePoint_mem (layout : Sewing strips cuts points) (corner : Corner layout.triangulation)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (strips (layout.source corner.face).1).Contains (layout.edgePoint corner time) :=
  (GraphStrip.chart (layout.regular (layout.source corner.face).1)).image_mem _
    (layout.edgeParameter_inBox corner time lower upper)

/-- The normalized directed curve starts at the actual initial common vertex. -/
theorem edgePoint_start (layout : Sewing strips cuts points) (corner : Corner layout.triangulation) :
    layout.edgePoint corner 0 = points corner.vertex := by
  have endpoint : layout.edgeParameter corner 0 = layout.sourcePoint corner := by
    unfold edgeParameter
    apply Point.ext
    · rw [Point.Affine.affineCombination_x]
      ring1
    · rw [Point.Affine.affineCombination_y]
      ring1
  unfold edgePoint
  rw [endpoint]
  exact layout.sourcePoint_eval corner

/-- The normalized directed curve finishes at the actual next common vertex. -/
theorem edgePoint_finish (layout : Sewing strips cuts points) (corner : Corner layout.triangulation) :
    layout.edgePoint corner 1 = points corner.next.vertex := by
  have endpoint : layout.edgeParameter corner 1 = layout.sourcePoint corner.next := by
    unfold edgeParameter
    apply Point.ext
    · rw [Point.Affine.affineCombination_x]
      ring1
    · rw [Point.Affine.affineCombination_y]
      ring1
  unfold edgePoint
  rw [endpoint]
  exact layout.sourcePoint_eval corner.next

set_option genInjectivity false in
/-- Declared pairs are read at actual original corner indices, with an exact reversed parameter readback.

A none entry declares an exterior original occurrence. Each some entry
compares the two entire directed curves under the common normalized
parameter transport, taking the other edge at one minus the time.
-/
structure Identifications (layout : Sewing strips cuts points) where
  /-- The declared mate of every original directed edge occurrence. -/
  mate : Corner layout.triangulation → Option (Corner layout.triangulation)
  /-- Every declared pair agrees in the original chart images at reversed parameter values. -/
  reversed : ∀ first last, mate first = some last → ∀ time : Rational, 0 ≤ time → time ≤ 1 →
    layout.edgePoint first time = layout.edgePoint last (1 - time)

constructive_injectivity Identifications

set_option genInjectivity false in
/-- The finite result preserves the original mismatching occurrence or the actual manifold check. -/
inductive Preparation (layout : Sewing strips cuts points) (identifications : Identifications layout) where
  /-- A computed mate differs from the declared curve correspondence at this original corner. -/
  | mismatch (corner : Corner layout.triangulation)
      (different : layout.incidence.property.mate corner ≠ identifications.mate corner)
  /-- All computed mates agree, retaining the result of the actual generated-link check. -/
  | topology (agreement : ∀ corner, layout.incidence.property.mate corner = identifications.mate corner)
      (result : Manifold.Preparation layout.incidence.val
        (Purelib.Data.Vector.Basic.vectorOfFn layout.incidence.property.linkOrder))

constructive_injectivity Preparation

namespace Preparation

variable {layout : Sewing strips cuts points} {identifications : Identifications layout}

/-- Every declaration matches the computed incidence, and the original topology check accepts. -/
@[expose] def Accepted : Preparation layout identifications → Prop
  | .mismatch _ _ => False
  | .topology _ result => result.Accepted

/-- Read the original manifold generated by the accepted common-face preparation. -/
theorem manifold (result : Preparation layout identifications) (accepted : result.Accepted) :
    Manifold layout.incidence.val
      (Purelib.Data.Vector.Basic.vectorOfFn layout.incidence.property.linkOrder) := by
  cases result with
  | mismatch => exact False.elim accepted
  | topology agreement topology => exact topology.value accepted

/-- Every actual interior pair of a successful result satisfies the entire directed curve identity. -/
theorem reversed (result : Preparation layout identifications) (accepted : result.Accepted)
    {first last : Corner layout.triangulation} (paired : layout.incidence.property.mate first = some last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    layout.edgePoint first time = layout.edgePoint last (1 - time) := by
  cases result with
  | mismatch => exact False.elim accepted
  | topology agreement topology =>
      exact identifications.reversed first last ((agreement first).symm.trans paired) time lower upper

end Preparation

/-- Check all declared pairs against the actual canceled occurrences, then derive the original vertex links. -/
@[expose] def prepare (layout : Sewing strips cuts points) (identifications : Identifications layout) :
    Preparation layout identifications :=
  let computed := layout.incidence
  let predicate := fun index : Fin (layout.occurrences.length * 3) =>
    let corner := Corner.ofCode layout.triangulation index
    computed.property.mate corner = identifications.mate corner
  match Purelib.Data.Fin.Check.check predicate with
  | .invalid index violation => .mismatch (Corner.ofCode layout.triangulation index) violation
  | .valid agreement => .topology (fun corner => by
      have checked := agreement corner.code
      change computed.property.mate (Corner.ofCode layout.triangulation corner.code) =
        identifications.mate (Corner.ofCode layout.triangulation corner.code) at checked
      rw [Corner.ofCode_code] at checked
      exact checked) (Manifold.prepareFromIncidence computed.property)

/-- Compatible declarations and any checked order of the original links make the actual preparation succeed. -/
theorem prepare_accepted (layout : Sewing strips cuts points) (identifications : Identifications layout)
    (agreement : ∀ corner, layout.incidence.property.mate corner = identifications.mate corner)
    {orders : Purelib.Data.Vector (LinkOrder layout.triangulation) vertexCount}
    (surface : Manifold layout.incidence.val orders) :
    (layout.prepare identifications).Accepted := by
  unfold prepare
  dsimp only
  split
  · rename_i index violation _
    exact False.elim (violation (agreement (Corner.ofCode _ index)))
  · exact Manifold.prepareFromIncidence_accepted surface

end Sewing

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
