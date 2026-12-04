module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Coordinates
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Original inverse-prefix vertex occurrences

Each occurrence retains the original normalized frame scan, inverse-prefix
factor, reflected scan and its segment. The two scans are independent finite
computations and retain their own crossing data.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Incidence CornerEnumeration)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Polygon.Turning (Segment)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path (value)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common}
  {axes : Fin faceCount → Point Rational}
  (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face))
  (segments : common.FrameSegments axes frames)
  {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
  (index : Fin (path.crossings.length + 1))
  (backward : Transport.InversePrefixes bank (Word.ofPath path))

set_option genInjectivity false in
/-- The original finite computations at one indexed inverse-prefix occurrence.

The retained equalities fix each value to the original construction while
allowing subsequent vectors and path assembly to consume the stored values.
-/
structure VertexOccurrence where
  /-- The normalized source segment and its original independent scan. -/
  source : Segment
    (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.initial.direction
    (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.turn
  /-- The source is the original normalized occurrence. -/
  sourceOriginal : source = normalizedOccurrence frames segments path index
  /-- The retained inverse-prefix multiplier and its original identity. -/
  factor : { value // value = occurrenceFactor frames path index backward }
  /-- The independent scan of the actual reflected source edge. -/
  image : Comparison (occurrenceImageEdge frames segments path index backward source factor) parameter
  /-- The retained image is the original independent image scan. -/
  imageOriginal : image = occurrenceImageComparison frames segments path index backward source factor
  /-- The segment constructed from that same image scan. -/
  segment : Segment image.traversal.initial.direction image.traversal.turn
  /-- The segment is the original image-segment construction. -/
  segmentOriginal : segment = occurrenceImageSegment frames segments path index backward source factor image

constructive_injectivity VertexOccurrence

/-- Compute and retain the original source, multiplier, reflected scan and segment once. -/
def vertexOccurrence : VertexOccurrence frames segments path index backward :=
  let source := normalizedOccurrence frames segments path index
  let factor := occurrenceFactorCache frames path index backward
  let image := occurrenceImageComparison frames segments path index backward source factor
  let segment := occurrenceImageSegment frames segments path index backward source factor image
  ⟨source, rfl, factor, image, rfl, segment, rfl⟩

/-- Materialize the original occurrence computations in their path order. -/
def vertexOccurrences : DependentVector
    (fun index => VertexOccurrence frames segments path index backward) :=
  DependentVector.ofFn fun index => vertexOccurrence frames segments path index backward

/-- Each path-indexed entry is the original occurrence computation. -/
theorem vertexOccurrences_get (position : Fin (path.crossings.length + 1)) :
    (vertexOccurrences frames segments path backward).get position =
      vertexOccurrence frames segments path position backward :=
  DependentVector.ofFn_get _ position

/-- Project the retained inverse-prefix factors in original occurrence order. -/
def vertexOccurrenceFactors
    (entries : DependentVector (fun index => VertexOccurrence frames segments path index backward)) :
    VectorData (Pair Rational parameter) (path.crossings.length + 1) :=
  vectorOfFn fun index => (entries.get index).factor.val

/-- Each projected factor is the multiplier of the original inverse prefix. -/
theorem vertexOccurrenceFactors_original
    (entries : DependentVector (fun index => VertexOccurrence frames segments path index backward))
    (position : Fin (path.crossings.length + 1)) :
    vertexOccurrenceFactors frames segments path backward entries position =
      Transport.frameMultiplier bank frames (Transport.pathInverse bank path backward position) := by
  rw [vertexOccurrenceFactors, vectorOfFn_apply]
  exact (entries.get position).factor.property.trans (occurrenceFactor_original frames path position backward)

/-- Project the actual source edges of the stored normalized occurrence scans. -/
def vertexOccurrenceSourceEdges
    (entries : DependentVector (fun index => VertexOccurrence frames segments path index backward)) :
    VectorData PolynomialEdge (path.crossings.length + 1) :=
  vectorOfFn fun index => (entries.get index).source.edge

/-- Adopt each stored source comparison at its projected edge without rescanning it. -/
def vertexOccurrenceSources
    (entries : DependentVector (fun index => VertexOccurrence frames segments path index backward)) :
    DependentVector (fun index => Comparison (vertexOccurrenceSourceEdges frames segments path backward entries index)
      parameter) :=
  DependentVector.ofFn fun index =>
    ((entries.get index).source.comparison).cast
      (vectorOfFn_apply (fun position => (entries.get position).source.edge) index).symm

/-- The projected source comparison retains the original unit interval. -/
theorem vertexOccurrenceSources_unit
    (entries : DependentVector (fun index => VertexOccurrence frames segments path index backward))
    (position : Fin (path.crossings.length + 1)) :
    ((vertexOccurrenceSources frames segments path backward entries).get position).interval.lower = 0 ∧
      ((vertexOccurrenceSources frames segments path backward entries).get position).interval.upper = 1 := by
  rw (config := {transparency := .default})
    [vertexOccurrenceSources, DependentVector.ofFn_get, Comparison.cast_interval,
    (entries.get position).sourceOriginal]
  exact normalizedOccurrence_unit frames segments path position

/-- The projected source comparison reads the same original frame endpoints. -/
theorem vertexOccurrenceSources_readings
    (entries : DependentVector (fun index => VertexOccurrence frames segments path index backward))
    (position : Fin (path.crossings.length + 1)) :
    let scan := (vertexOccurrenceSources frames segments path backward entries).get position
    let original := common.frameSegmentAt segments (path.cornerAt position)
    scan.traversal.initial.direction = original.comparison.traversal.initial.direction ∧
      scan.traversal.terminal.direction = original.comparison.traversal.terminal.direction := by
  dsimp only
  rw (config := {transparency := .default})
    [vertexOccurrenceSources, DependentVector.ofFn_get, Comparison.cast_initial_direction,
    Comparison.cast_terminal_direction, (entries.get position).sourceOriginal]
  exact ⟨normalizedOccurrence_initial frames segments path position,
    normalizedOccurrence_terminal frames segments path position⟩

/-- The retained normalized source is affine between its own scan's two endpoint directions. -/
theorem vertexOccurrenceSources_affine
    (entries : DependentVector (fun index => VertexOccurrence frames segments path index backward))
    (position : Fin (path.crossings.length + 1)) (time : Rational) :
    let scan := (vertexOccurrenceSources frames segments path backward entries).get position
    value
        (vertexOccurrenceSourceEdges frames segments path backward entries position) parameter time =
      (⟨scan.traversal.initial.direction.value.re + time *
          (scan.traversal.terminal.direction.value.re - scan.traversal.initial.direction.value.re),
        scan.traversal.initial.direction.value.im + time *
          (scan.traversal.terminal.direction.value.im - scan.traversal.initial.direction.value.im)⟩ :
        Pair Rational parameter) := by
  dsimp only
  rw (config := {transparency := .default}) [vertexOccurrenceSources, DependentVector.ofFn_get,
    Comparison.cast_initial_direction, Comparison.cast_terminal_direction]
  change value (vectorOfFn (fun index => (entries.get index).source.edge) position) parameter time = _
  rw [vectorOfFn_apply, (entries.get position).sourceOriginal]
  exact normalizedOccurrence_affine frames segments path position time

/-- Project the reflected edges whose independent scans are retained in the occurrence vector. -/
def vertexOccurrenceImageEdges
    (entries : DependentVector (fun index => VertexOccurrence frames segments path index backward)) :
    VectorData PolynomialEdge (path.crossings.length + 1) :=
  vectorOfFn fun index => occurrenceImageEdge frames segments path index backward
    (entries.get index).source (entries.get index).factor

/-- Adopt each stored image comparison at its projected edge without rescanning it. -/
def vertexOccurrenceImages
    (entries : DependentVector (fun index => VertexOccurrence frames segments path index backward)) :
    DependentVector (fun index => Comparison (vertexOccurrenceImageEdges frames segments path backward entries index)
      parameter) :=
  DependentVector.ofFn fun index =>
    ((entries.get index).image).cast
      (vectorOfFn_apply (fun position => occurrenceImageEdge frames segments path position backward
        (entries.get position).source (entries.get position).factor) index).symm

/-- Transport a segment with its original comparison when only the edge index changes. -/
private def castComparisonSegment {edge target : PolynomialEdge}
    (scan : Comparison edge parameter) (same : edge = target)
    (segment : Segment scan.traversal.initial.direction scan.traversal.turn) :
    Segment (scan.cast same).traversal.initial.direction (scan.cast same).traversal.turn := by
  cases same
  exact segment

/-- Edge-index transport leaves the original retained segment product unchanged. -/
private theorem castComparisonSegment_product {edge target : PolynomialEdge}
    (scan : Comparison edge parameter) (same : edge = target)
    (segment : Segment scan.traversal.initial.direction scan.traversal.turn) :
    (castComparisonSegment scan same segment).product = segment.product := by
  cases same
  rfl

/-- Adopt one stored segment and certify its product at the projected image scan. -/
private def vertexOccurrenceSegmentAt
    (entries : DependentVector (fun index => VertexOccurrence frames segments path index backward)) :
    (position : Fin (path.crossings.length + 1)) →
    { segment : Segment
      ((vertexOccurrenceImages frames segments path backward entries).get position).traversal.initial.direction
      ((vertexOccurrenceImages frames segments path backward entries).get position).traversal.turn //
      segment.product =
        ((vertexOccurrenceImages frames segments path backward entries).get position).traversal.terminal.direction
    } := by
  intro position
  rw [vertexOccurrenceImages, DependentVector.ofFn_get]
  refine ⟨castComparisonSegment (entries.get position).image
      (vectorOfFn_apply (fun index => occurrenceImageEdge frames segments path index backward
        (entries.get index).source (entries.get index).factor) position).symm
      (entries.get position).segment, ?_⟩
  rw (config := {transparency := .default})
    [castComparisonSegment_product, Comparison.cast_terminal_direction, (entries.get position).segmentOriginal]
  exact occurrenceImageSegment_product frames segments path position backward _ _ _

/-- Adopt each stored image segment at the projected image comparison's exact indices. -/
def vertexOccurrenceSegments
    (entries : DependentVector (fun index => VertexOccurrence frames segments path index backward)) :
    DependentVector (fun index => Segment
      ((vertexOccurrenceImages frames segments path backward entries).get index).traversal.initial.direction
      ((vertexOccurrenceImages frames segments path backward entries).get index).traversal.turn) :=
  DependentVector.ofFn fun position => (vertexOccurrenceSegmentAt frames segments path backward entries position).val

/-- Each projected segment ends at its same retained image scan's terminal direction. -/
theorem vertexOccurrenceSegments_product
    (entries : DependentVector (fun index => VertexOccurrence frames segments path index backward))
    (position : Fin (path.crossings.length + 1)) :
    ((vertexOccurrenceSegments frames segments path backward entries).get position).product =
      ((vertexOccurrenceImages frames segments path backward entries).get position).traversal.terminal.direction := by
  rw [vertexOccurrenceSegments, DependentVector.ofFn_get]
  exact (vertexOccurrenceSegmentAt frames segments path backward entries position).property

/-- The projected image comparison retains the independently scanned unit interval. -/
theorem vertexOccurrenceImages_unit
    (entries : DependentVector (fun index => VertexOccurrence frames segments path index backward))
    (position : Fin (path.crossings.length + 1)) :
    ((vertexOccurrenceImages frames segments path backward entries).get position).interval.lower = 0 ∧
      ((vertexOccurrenceImages frames segments path backward entries).get position).interval.upper = 1 := by
  rw (config := {transparency := .default})
    [vertexOccurrenceImages, DependentVector.ofFn_get, Comparison.cast_interval,
    (entries.get position).imageOriginal]
  exact occurrenceImage_unit frames segments path position backward _ _

/-- The projected image edge is the same inverse-prefix factor applied to the reflected source edge. -/
theorem vertexOccurrenceImages_whole
    (entries : DependentVector (fun index => VertexOccurrence frames segments path index backward))
    (position : Fin (path.crossings.length + 1)) (time : Rational) :
    value
        (vertexOccurrenceImageEdges frames segments path backward entries position) parameter time =
      vertexOccurrenceFactors frames segments path backward entries position *
        value
          (vertexOccurrenceSourceEdges frames segments path backward entries position) parameter (1 - time) := by
  rw [vertexOccurrenceImageEdges, vertexOccurrenceFactors, vertexOccurrenceSourceEdges,
    vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
  exact occurrenceImage_whole frames segments path position backward _ _ time

/-- Retain the original occurrences of every vertex link and its supplied inverse-prefix family.

Both finite indices retain their original owners. Each row includes the first
corner and all subsequent crossings of that vertex's actual link path.
-/
def vertexOccurrenceFamily
    (backwards : ∀ vertex, Transport.InversePrefixes bank (Word.ofPath (surface.links vertex).path)) :
    DependentVector (fun vertex => DependentVector (fun position =>
      VertexOccurrence frames segments (surface.links vertex).path position (backwards vertex))) :=
  DependentVector.ofFn fun vertex =>
    vertexOccurrences frames segments (surface.links vertex).path (backwards vertex)

/-- A vertex row of the retained family is the original link's occurrence vector. -/
theorem vertexOccurrenceFamily_get
    (backwards : ∀ vertex, Transport.InversePrefixes bank (Word.ofPath (surface.links vertex).path))
    (vertex : Fin vertexCount) :
    (vertexOccurrenceFamily frames segments backwards).get vertex =
      vertexOccurrences frames segments (surface.links vertex).path (backwards vertex) :=
  DependentVector.ofFn_get _ vertex

/-- Assemble one actual inverse-prefix frame word from the stored vertex occurrence row. -/
def vertexFrameWord (bank : Bank common)
    (forwards : ∀ vertex, Transport.Prefixes bank (Word.ofPath (surface.links vertex).path))
    (backwards : ∀ vertex, Transport.InversePrefixes bank (Word.ofPath (surface.links vertex).path))
    (family : DependentVector (fun vertex => DependentVector (fun position =>
      VertexOccurrence frames segments (surface.links vertex).path position (backwards vertex))))
    (vertex : Fin vertexCount) :=
  let path := (surface.links vertex).path
  let entries := family.get vertex
  reversedPath bank frames segments path (forwards vertex) (backwards vertex)
    (vertexOccurrenceFactors frames segments path (backwards vertex) entries)
    (vertexOccurrenceFactors_original frames segments path (backwards vertex) entries)
    (vertexOccurrenceSourceEdges frames segments path (backwards vertex) entries)
    (vertexOccurrenceSources frames segments path (backwards vertex) entries)
    (vertexOccurrenceSources_unit frames segments path (backwards vertex) entries)
    (vertexOccurrenceSources_readings frames segments path (backwards vertex) entries)
    (vertexOccurrenceImageEdges frames segments path (backwards vertex) entries)
    (vertexOccurrenceImages frames segments path (backwards vertex) entries)
    (vertexOccurrenceImages_unit frames segments path (backwards vertex) entries)
    (vertexOccurrenceImages_whole frames segments path (backwards vertex) entries)
    (vertexOccurrenceSegments frames segments path (backwards vertex) entries)
    (vertexOccurrenceSegments_product frames segments path (backwards vertex) entries) none

/-- Sum the actual inverse-prefix frame words with the original vertex normalization. -/
def vertexFrameCharge (bank : Bank common)
    (forwards : ∀ vertex, Transport.Prefixes bank (Word.ofPath (surface.links vertex).path))
    (backwards : ∀ vertex, Transport.InversePrefixes bank (Word.ofPath (surface.links vertex).path))
    (family : DependentVector (fun vertex => DependentVector (fun position =>
      VertexOccurrence frames segments (surface.links vertex).path position (backwards vertex)))) :=
  Lifted.sum common.positive (fun vertex =>
    Lifted.compose (Lifted.multiple (Lifted.halfTurn common.positive)
      (Expression.unitWeight (orders := orders) vertex))
      (vertexFrameWord frames segments bank forwards backwards family vertex).chain.turn)
    (List.ofFn fun vertex : Fin vertexCount => vertex)

/-- The actual frame-word charge is the original metric contribution and independently counted Euler charge.

The supplied occurrence family retains the source and image scans used by
each word. The original corner enumeration supplies the separate Euler count.
-/
theorem vertexFrameCharge_eq (bank : Bank common)
    (forwards : ∀ vertex, Transport.Prefixes bank (Word.ofPath (surface.links vertex).path))
    (backwards : ∀ vertex, Transport.InversePrefixes bank (Word.ofPath (surface.links vertex).path))
    (family : DependentVector (fun vertex => DependentVector (fun position =>
      VertexOccurrence frames segments (surface.links vertex).path position (backwards vertex))))
    (enumeration : CornerEnumeration surface) :
    vertexFrameCharge frames segments bank forwards backwards family =
        (Expression.totalContribution (orders := orders) (realization := realization.bank)).evaluate common ∧
      vertexFrameCharge frames segments bank forwards backwards family =
        Lifted.integerTurns common.positive owner.eulerCharacteristic := by
  exact reversed_vertex_sum bank frames segments forwards backwards
    (fun vertex => vertexOccurrenceFactors frames segments (surface.links vertex).path
      (backwards vertex) (family.get vertex))
    (fun vertex => vertexOccurrenceFactors_original frames segments (surface.links vertex).path
      (backwards vertex) (family.get vertex))
    (fun vertex => vertexOccurrenceSourceEdges frames segments (surface.links vertex).path
      (backwards vertex) (family.get vertex))
    (fun vertex => vertexOccurrenceSources frames segments (surface.links vertex).path
      (backwards vertex) (family.get vertex))
    (fun vertex => vertexOccurrenceSources_unit frames segments (surface.links vertex).path
      (backwards vertex) (family.get vertex))
    (fun vertex => vertexOccurrenceSources_readings frames segments (surface.links vertex).path
      (backwards vertex) (family.get vertex))
    (fun vertex => vertexOccurrenceImageEdges frames segments (surface.links vertex).path
      (backwards vertex) (family.get vertex))
    (fun vertex => vertexOccurrenceImages frames segments (surface.links vertex).path
      (backwards vertex) (family.get vertex))
    (fun vertex => vertexOccurrenceImages_unit frames segments (surface.links vertex).path
      (backwards vertex) (family.get vertex))
    (fun vertex => vertexOccurrenceImages_whole frames segments (surface.links vertex).path
      (backwards vertex) (family.get vertex))
    (fun vertex => vertexOccurrenceSegments frames segments (surface.links vertex).path
      (backwards vertex) (family.get vertex))
    (fun vertex => vertexOccurrenceSegments_product frames segments (surface.links vertex).path
      (backwards vertex) (family.get vertex))
    (fun vertex => vertexOccurrenceSources_affine frames segments (surface.links vertex).path
      (backwards vertex) (family.get vertex)) (fun _ => none) enumeration

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling
