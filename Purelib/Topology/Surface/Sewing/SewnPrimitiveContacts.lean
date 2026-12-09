module

public import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.List.Append
import Purelib.Data.List.Membership
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Norm.Basic

import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Cut.Patch
import Purelib.Topology.Surface.Sewing.PolygonSewing
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Surface.Sewing.VertexSewing
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveRequests
import Purelib.Topology.Surface.Sewing.SewingProjection
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Data.Vector.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Geometry-only source contacts for a retained cut assembly

Every sewn edge is traced back to two original face corners before selecting
primitive accuracy. The resulting finite contact list identifies the actual
local increments for every later sample, including after nonzero ancestor
corrections. Bounds on this list therefore discharge the whole-tree local
accuracy obligations without caller-supplied seam readback equations.
-/

public section

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

open Purelib.Data.List
open Purelib.Geometry.Rational

open Purelib.Data
open Purelib.Data.Gaussian.Norm.Basic
open Purelib.Data.Rat
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Cut.Patch
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.PolygonSewing
open Purelib.Topology.Surface.Sewing.PrimitiveSewing
open Purelib.Topology.Surface.Sewing.PrimitiveSewing.CutPatch
open Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
open Purelib.Topology.Surface.Sewing.VertexSewing

open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (FaceBank Coordinate corner corner_map)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveRequests (LocalMismatch LocalAccuracy Request)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary (TriangleEdgeOwner boundaryOwner)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary.FaceBank (EdgeReading)
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Data.Gaussian.Basic (Canonical)

open Purelib.Data.Gaussian.Basic.Canonical

set_option genInjectivity false in
/-- An oriented increment owned by one original face occurrence.

The source and its ordered corner indices remain available before any primitive values are selected. -/
structure SourceEdge (faceCount : Nat) where
  /-- Index of the original face occurrence. -/ source : Fin faceCount
  /-- Starting corner of the original oriented increment. -/ first : Fin 3
  /-- Finishing corner of the original oriented increment. -/ last : Fin 3

constructive_injectivity SourceEdge

namespace SourceEdge

/-- Project the retained source face's ordered corners to an oriented mesh edge. -/
@[expose] def project {vertexCount faceCount : Nat} (edge : SewnPrimitiveContacts.SourceEdge faceCount)
    (faces : Fin faceCount → Stokes.OrientedTriangle vertexCount) : Stokes.OrientedEdge vertexCount :=
  ⟨corner (faces edge.source) edge.first, SewnPrimitiveFaces.corner (faces edge.source) edge.last⟩

/-- Reverse the traversal of the same original face occurrence by swapping only its corners. -/
@[expose] def reverse {faceCount : Nat} (edge : SewnPrimitiveContacts.SourceEdge faceCount) :
    SewnPrimitiveContacts.SourceEdge faceCount :=
  ⟨edge.source, edge.last, edge.first⟩

/-- Reversing the original source traversal reverses its same projected mesh edge. -/
theorem project_reverse {vertexCount faceCount : Nat} (edge : SewnPrimitiveContacts.SourceEdge faceCount)
    (faces : Fin faceCount → Stokes.OrientedTriangle vertexCount) :
    edge.reverse.project faces = (edge.project faces).reverse := by rfl

/-- Reversing an original source twice retains its same face and ordered corners. -/
theorem reverse_reverse {faceCount : Nat} (edge : SourceEdge faceCount) : edge.reverse.reverse = edge := (rfl)

/-- Reversing the same ordered source occurrences reverses their projected mesh word. -/
theorem project_reverse_list {vertexCount faceCount : Nat}
    (faces : Fin faceCount → Stokes.OrientedTriangle vertexCount)
    (sources : List (SewnPrimitiveContacts.SourceEdge faceCount)) :
    (sources.reverse.map SourceEdge.reverse).map (fun source => source.project faces) =
      (sources.map (fun source => source.project faces)).reverse.map Stokes.OrientedEdge.reverse := by
  rewrite [Map.map_map, ← Reverse.map_reverse (fun source => source.project faces) sources, Map.map_map]
  exact Map.map_congr_left (fun source _ => source.project_reverse faces)

/-- Project a retained stem, middle word and the reverse of the same stem sources in their original order. -/
theorem project_based {vertexCount faceCount : Nat}
    (faces : Fin faceCount → Stokes.OrientedTriangle vertexCount)
    (stem middle : List (SewnPrimitiveContacts.SourceEdge faceCount))
    (stemEdges middleEdges : List (Stokes.OrientedEdge vertexCount))
    (stem_eq : stem.map (fun source => source.project faces) = stemEdges)
    (middle_eq : middle.map (fun source => source.project faces) = middleEdges) :
    ((stem ++ middle) ++ stem.reverse.map SourceEdge.reverse).map (fun source => source.project faces) =
      (stemEdges ++ middleEdges) ++ stemEdges.reverse.map Stokes.OrientedEdge.reverse := by
  rewrite [Map.map_append, Map.map_append]
  exact congrArg₂ List.append (congrArg₂ List.append stem_eq middle_eq)
    ((project_reverse_list faces stem).trans
      (congrArg (fun edges : List (Stokes.OrientedEdge vertexCount) =>
        edges.reverse.map Stokes.OrientedEdge.reverse) stem_eq))

/-- Subtract the original starting corner reading from the finishing corner reading. -/
@[expose] def increment {faceCount : Nat} (edge : SewnPrimitiveContacts.SourceEdge faceCount)
    (values : Fin faceCount → PrimitiveSewing.PrimitiveValues 3) : Gaussian.Basic.Canonical :=
  values edge.source edge.last - values edge.source edge.first

/-- Reversing the same source occurrence negates its original primitive increment. -/
theorem increment_reverse {faceCount : Nat} (edge : SourceEdge faceCount)
    (values : Fin faceCount → PrimitiveValues 3) :
    edge.reverse.increment values = -(edge.increment values) := by
  unfold increment reverse
  ring1

/-- The affine span of an original source occurrence in its own face's supplied local values.

The original face and ordered corner indices stay in the SourceEdge.
The local table is passed as a value, independently of tables on other
faces; no identification of their chart coordinates is made.
-/
@[expose] def span {faceCount : Nat} (edge : SourceEdge faceCount)
    (values : PrimitiveValues 3) (time : Coordinate) : Canonical :=
  Affine.line (values edge.first) (values edge.last - values edge.first) time

/-- The zero span parameter reads the same original starting corner. -/
theorem span_zero {faceCount : Nat} (edge : SourceEdge faceCount) (values : PrimitiveValues 3) :
    edge.span values 0 = values edge.first := Affine.line_zero _ _

/-- The unit span parameter reads the same original finishing corner. -/
theorem span_one {faceCount : Nat} (edge : SourceEdge faceCount) (values : PrimitiveValues 3) :
    edge.span values 1 = values edge.last := Affine.line_one _ _

/-- Reversing the same source occurrence reverses its original affine clock. -/
theorem span_reverse {faceCount : Nat} (edge : SourceEdge faceCount)
    (values : PrimitiveValues 3) (time : Coordinate) :
    edge.reverse.span values (1 - time) = edge.span values time :=
  Affine.Segment.line_reverse _ _ _

/-- Original triangle parameters for every ordered pair of bounded corners.

Stationary pairs retain their own corner. Reversed pairs use the reversed
same clock, including the two distinct parameter readings of corner zero.
No source owner or physical query is selected by this arithmetic operation.
-/
@[expose] def cornerClocks (first last : Fin 3) (time : Coordinate) : Coordinate × Coordinate :=
  if first.val = 0 then
    if last.val = 0 then (0, 0) else if last.val = 1 then (time, 0) else (time, 1)
  else if first.val = 1 then
    if last.val = 0 then (1 - time, 0) else if last.val = 1 then (1, 0) else (1, time)
  else
    if last.val = 0 then (1 - time, 1) else if last.val = 1 then (1, 1 - time) else (1, 1)

/-- Read the ordered-corner clock operation on this SAME original source increment. -/
@[expose] def clocks {faceCount : Nat} (edge : SourceEdge faceCount) (time : Coordinate) :
    Coordinate × Coordinate :=
  cornerClocks edge.first edge.last time

/-- The three original local corner indices are exactly zero, one and two. -/
private theorem clock_corner_cases (index : Fin 3) : index = 0 ∨ index = 1 ∨ index = 2 := by
  by_cases zero : index.val = 0
  · exact .inl (Fin.ext zero)
  · by_cases one : index.val = 1
    · exact .inr (.inl (Fin.ext one))
    · exact .inr (.inr (Fin.ext (by have bound := index.isLt; omega0)))

/-- All nine ordered-corner clocks stay in the same two original unit intervals. -/
theorem cornerClocks_unit (first last : Fin 3) {time : Coordinate} (unit : 0 ≤ time ∧ time ≤ 1) :
    (0 ≤ (cornerClocks first last time).1 ∧ (cornerClocks first last time).1 ≤ 1) ∧
      (0 ≤ (cornerClocks first last time).2 ∧ (cornerClocks first last time).2 ≤ 1) := by
  have zeroUnit : (0 : Coordinate) ≤ 0 ∧ (0 : Coordinate) ≤ 1 := by decide
  have oneUnit : (0 : Coordinate) ≤ 1 ∧ (1 : Coordinate) ≤ 1 := by decide
  have reverseUnit : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Fraction.Order.Arithmetic.sub_nonneg_direct unit.2,
      (Fraction.Order.Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
  rcases clock_corner_cases first with first | first | first
  all_goals rcases clock_corner_cases last with last | last | last
  all_goals simp only [-eq_self, -iff_self, cornerClocks, first, last,
    (show (0 : Fin 3).val = 0 from rfl), (show (1 : Fin 3).val = 1 from rfl),
    (show (2 : Fin 3).val = 2 from rfl),
    ite_eq_left (show (0 : Nat) = 0 from rfl), ite_eq_left (show (1 : Nat) = 1 from rfl),
    ite_eq_right (by decide : (0 : Nat) ≠ 1), ite_eq_right (by decide : (1 : Nat) ≠ 0),
    ite_eq_right (by decide : (2 : Nat) ≠ 0), ite_eq_right (by decide : (2 : Nat) ≠ 1)]
  all_goals first
    | exact And.intro zeroUnit zeroUnit
    | exact And.intro unit zeroUnit
    | exact And.intro unit oneUnit
    | exact And.intro reverseUnit zeroUnit
    | exact And.intro oneUnit zeroUnit
    | exact And.intro oneUnit unit
    | exact And.intro reverseUnit oneUnit
    | exact And.intro oneUnit reverseUnit
    | exact And.intro oneUnit oneUnit

/-- The same original source's two clocks stay in their original unit intervals. -/
theorem clocks_unit {faceCount : Nat} (edge : SourceEdge faceCount) {time : Coordinate}
    (unit : 0 ≤ time ∧ time ≤ 1) :
    (0 ≤ (edge.clocks time).1 ∧ (edge.clocks time).1 ≤ 1) ∧
      (0 ≤ (edge.clocks time).2 ∧ (edge.clocks time).2 ≤ 1) :=
  cornerClocks_unit edge.first edge.last unit

/-- The complete original affine span is read by those same ordered-corner triangle clocks. -/
theorem cornerClocks_span (first last : Fin 3) (values : PrimitiveValues 3) (time : Coordinate) :
    Affine.Triangle.point (values 0) (values 1) (values 2)
        (cornerClocks first last time).1 (cornerClocks first last time).2 =
      Affine.line (values first) (values last - values first) time := by
  rcases clock_corner_cases first with first | first | first
  all_goals rcases clock_corner_cases last with last | last | last
  all_goals simp only [-eq_self, -iff_self, cornerClocks, first, last,
    (show (0 : Fin 3).val = 0 from rfl), (show (1 : Fin 3).val = 1 from rfl),
    (show (2 : Fin 3).val = 2 from rfl),
    ite_eq_left (show (0 : Nat) = 0 from rfl), ite_eq_left (show (1 : Nat) = 1 from rfl),
    ite_eq_right (by decide : (0 : Nat) ≠ 1), ite_eq_right (by decide : (1 : Nat) ≠ 0),
    ite_eq_right (by decide : (2 : Nat) ≠ 0), ite_eq_right (by decide : (2 : Nat) ≠ 1)]
  · exact
      (Affine.line_zero (values 0)
        (Affine.line (values 1) (values 2 - values 1) 0 - values 0)).trans
          (Affine.Segment.line_self (values 0) time).symm
  · exact
      congrArg (fun endpoint : Canonical => Affine.line (values 0) (endpoint - values 0) time)
        (Affine.line_zero (values 1) (values 2 - values 1))
  · exact
      Affine.Triangle.point_last (values 0) (values 1) (values 2) time
  · exact
      (congrArg (fun endpoint : Canonical => Affine.line (values 0) (endpoint - values 0) (1 - time))
        (Affine.line_zero (values 1) (values 2 - values 1))).trans
          (Affine.Segment.line_reverse (values 1) (values 0) time)
  · exact
      ((Affine.Triangle.point_one (values 0) (values 1) (values 2) 0).trans
        (Affine.line_zero (values 1) (values 2 - values 1))).trans
          (Affine.Segment.line_self (values 1) time).symm
  · exact
      Affine.Triangle.point_one (values 0) (values 1) (values 2) time
  · exact
      (Affine.Triangle.point_last (values 0) (values 1) (values 2) (1 - time)).trans
        (Affine.Segment.line_reverse (values 2) (values 0) time)
  · exact
      (Affine.Triangle.point_one (values 0) (values 1) (values 2) (1 - time)).trans
        (Affine.Segment.line_reverse (values 2) (values 1) time)
  · exact
      ((Affine.Triangle.point_one (values 0) (values 1) (values 2) 1).trans
        (Affine.line_one (values 1) (values 2))).trans
          (Affine.Segment.line_self (values 2) time).symm

/-- The actual original source span agrees pointwise with its own triangle-clock interpretation. -/
theorem clocks_span {faceCount : Nat} (edge : SourceEdge faceCount) (values : PrimitiveValues 3)
    (time : Coordinate) :
    Affine.Triangle.point (values 0) (values 1) (values 2) (edge.clocks time).1 (edge.clocks time).2 =
      edge.span values time := cornerClocks_span edge.first edge.last values time

/-- The original starting corner is read at zero, including every stationary source. -/
theorem clocks_zero {faceCount : Nat} (edge : SourceEdge faceCount) (values : PrimitiveValues 3) :
    Affine.Triangle.point (values 0) (values 1) (values 2) (edge.clocks 0).1 (edge.clocks 0).2 =
      values edge.first := (clocks_span edge values 0).trans (span_zero edge values)

/-- The original finishing corner is read at one, without changing the source or either input owner. -/
theorem clocks_one {faceCount : Nat} (edge : SourceEdge faceCount) (values : PrimitiveValues 3) :
    Affine.Triangle.point (values 0) (values 1) (values 2) (edge.clocks 1).1 (edge.clocks 1).2 =
      values edge.last := (clocks_span edge values 1).trans (span_one edge values)

/-- Swapping the same ordered corners reverses the original clock, including stationary pairs. -/
theorem cornerClocks_reverse (first last : Fin 3) (time : Coordinate) :
    cornerClocks last first (1 - time) = cornerClocks first last time := by
  rcases clock_corner_cases first with first | first | first
  all_goals rcases clock_corner_cases last with last | last | last
  all_goals apply Prod.ext <;>
    simp only [-eq_self, -iff_self, cornerClocks, first, last,
      (show (0 : Fin 3).val = 0 from rfl), (show (1 : Fin 3).val = 1 from rfl),
      (show (2 : Fin 3).val = 2 from rfl),
      ite_eq_left (show (0 : Nat) = 0 from rfl), ite_eq_left (show (1 : Nat) = 1 from rfl),
      ite_eq_right (by decide : (0 : Nat) ≠ 1), ite_eq_right (by decide : (1 : Nat) ≠ 0),
      ite_eq_right (by decide : (2 : Nat) ≠ 0), ite_eq_right (by decide : (2 : Nat) ≠ 1)] <;> ring1

/-- The same original source's reversal uses the reversed SAME two clocks. -/
theorem clocks_reverse {faceCount : Nat} (edge : SourceEdge faceCount) (time : Coordinate) :
    edge.reverse.clocks (1 - time) = edge.clocks time := cornerClocks_reverse edge.first edge.last time

end SourceEdge

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → Stokes.OrientedTriangle vertexCount}
  {indices : List (Fin faceCount)} {boundary : List (Stokes.OrientedEdge vertexCount)}
  {patch : Patch.CutPatch faces indices boundary} {edge : Stokes.OrientedEdge patch.count}

/-- The original source is obtained from the retained occurrence order, not from a search for matching projected
coordinates.

The bounded position selects the assembly's original face index, and the two retained corners preserve the oriented
edge. -/
@[expose] def TriangleEdgeOwner.sourceEdge (owner : SewnPrimitiveBoundary.TriangleEdgeOwner patch.triangles edge) :
  SewnPrimitiveContacts.SourceEdge faceCount :=
  ⟨indices[owner.position.val]'(by rw [← patch.triangles_length]; exact owner.position.isLt), owner.first, owner.last⟩

/-- The original source edge projects to the owner's actual cut edge.

The cached triangle-list equation identifies the face at the retained bounded position; the owner's corner equations
then recover the projected edge. -/
theorem TriangleEdgeOwner.sourceEdge_project (owner : SewnPrimitiveBoundary.TriangleEdgeOwner patch.triangles edge) :
    SewnPrimitiveContacts.SourceEdge.project (TriangleEdgeOwner.sourceEdge owner) faces = OrientedEdge.map
      patch.vertexLabels edge := by
  have triangle := List.getElem_of_eq patch.triangles_eq (i := owner.position.val)
    (by rw [Map.length_map]; exact owner.position.isLt)
  have sourceBound : owner.position.val < indices.length := by
    rewrite [← patch.triangles_length]
    exact owner.position.isLt
  rewrite [Map.getElem_map (OrientedTriangle.map patch.vertexLabels) patch.triangles
    owner.position.val owner.position.isLt (by rewrite [Map.length_map]; exact owner.position.isLt),
    Map.getElem_map faces indices owner.position.val sourceBound
      (by rewrite [Map.length_map]; exact sourceBound)] at triangle
  change (⟨corner (faces _) owner.first, SewnPrimitiveFaces.corner (faces _) owner.last⟩ : Stokes.OrientedEdge
    vertexCount) = _
  dsimp only [TriangleEdgeOwner.sourceEdge]
  rw [← triangle, SewnPrimitiveFaces.corner_map, SewnPrimitiveFaces.corner_map, owner.start_eq, owner.finish_eq]
  rfl

namespace FaceBank.EdgeReading

variable {localValues : Fin faceCount → PrimitiveSewing.PrimitiveValues 3} {values : PrimitiveSewing.PrimitiveValues
  patch.count}
  {bank : SewnPrimitiveFaces.FaceBank patch localValues values} {owner : SewnPrimitiveBoundary.TriangleEdgeOwner
    patch.triangles edge}

/-- The cached face reading retains the original source occurrence selected by its owner.

Both readbacks use the owner's retained bounded position in the same face bank, whose source-list equation identifies
the original occurrence. -/
theorem source_eq (reading : FaceBank.EdgeReading bank owner) : reading.trace.source =
  (SewnPrimitiveContacts.TriangleEdgeOwner.sourceEdge owner).source := by
  rw [reading.trace_eq]
  have source := List.getElem_of_eq bank.sources_eq (i := owner.position.val)
    (by rw [Map.length_map, FaceBank.entries_length bank]; exact owner.position.isLt)
  have entryBound : owner.position.val < bank.entries.length := by
    rewrite [FaceBank.entries_length bank]
    exact owner.position.isLt
  rewrite [Map.getElem_map (fun trace => trace.source) bank.entries owner.position.val entryBound
    (by rewrite [Map.length_map]; exact entryBound)] at source
  exact source

/-- The cached local increment equals the original source edge's increment. -/
theorem source_increment (reading : FaceBank.EdgeReading bank owner) :
    reading.localIncrement = SewnPrimitiveContacts.SourceEdge.increment
      (SewnPrimitiveContacts.TriangleEdgeOwner.sourceEdge owner) localValues := by
  rw [reading.localIncrement_eq, EdgeReading.source_eq reading]
  rfl

end FaceBank.EdgeReading

set_option genInjectivity false in
/-- Projected reversal is certified from the actual sewing operation.

The two retained source-face edges project to opposite mesh traversals; their primitive readings remain separate data.
-/
structure SourceContact (faces : Fin faceCount → Stokes.OrientedTriangle vertexCount) where
  /-- Original source increment on the first side of the seam. -/ left : SewnPrimitiveContacts.SourceEdge faceCount
  /-- Original source increment on the second side of the seam. -/ right : SewnPrimitiveContacts.SourceEdge faceCount
  /-- The projected right edge is the reverse of the projected left edge. -/ opposite : right.project faces =
    (left.project faces).reverse

constructive_injectivity SourceContact

namespace SourceContact

/-- Squared norm of the sum of two oppositely oriented original increments. -/
@[expose] def mismatch (contact : SewnPrimitiveContacts.SourceContact faces) (values : Fin faceCount →
  PrimitiveSewing.PrimitiveValues 3) : Fraction.Rational :=
  Data.Gaussian.Norm.Basic.normSq (contact.left.increment values + contact.right.increment values)

variable {firstIndices secondIndices : List (Fin faceCount)}
  {firstBoundary secondBoundary : List (Stokes.OrientedEdge vertexCount)}
  {first : Patch.CutPatch faces firstIndices firstBoundary} {second : Patch.CutPatch faces secondIndices secondBoundary}
  {firstBase : PolygonStokes.BoundarySplit firstBoundary} {secondBase : PolygonStokes.BoundarySplit secondBoundary}

/-- Recover both original source increments and their projected reversal from a retained seam. -/
@[expose] def ofSeam (seam : CutPatch.Seam first second firstBase secondBase)
    (opposite : secondBase.edge = firstBase.edge.reverse) : SewnPrimitiveContacts.SourceContact faces :=
  let left := SewnPrimitiveBoundary.boundaryOwner first seam.firstLift.split.edge seam.firstLift.split.edge_mem
  let right := SewnPrimitiveBoundary.boundaryOwner second seam.secondLift.split.edge seam.secondLift.split.edge_mem
  ⟨TriangleEdgeOwner.sourceEdge left, SewnPrimitiveContacts.TriangleEdgeOwner.sourceEdge right, by
    rw [SewnPrimitiveContacts.TriangleEdgeOwner.sourceEdge_project right,
      SewnPrimitiveContacts.TriangleEdgeOwner.sourceEdge_project left, seam.secondLift.edge_eq, seam.firstLift.edge_eq]
    exact opposite⟩

/-- A source-contact mismatch bound supplies the seam's local accuracy certificate.

The construction retains the two boundary owners and uses the existing face banks for their numeric readbacks. -/
theorem localMismatch (seam : CutPatch.Seam first second firstBase secondBase)
    (opposite : secondBase.edge = firstBase.edge.reverse)
    {localValues : Fin faceCount → PrimitiveSewing.PrimitiveValues 3}
    {leftValues : PrimitiveSewing.PrimitiveValues first.count} {rightValues : PrimitiveSewing.PrimitiveValues
      second.count}
    (left : SewnPrimitiveFaces.FaceBank first localValues leftValues) (right : SewnPrimitiveFaces.FaceBank second
      localValues rightValues)
    (joined : EndpointGluing.PrimitiveSew leftValues rightValues seam.firstLift.split.edge seam.secondLift.split.edge)
    {tolerance : SewnPrimitiveFaces.Coordinate} (bounded : (SourceContact.ofSeam seam opposite).mismatch localValues ≤
      tolerance) :
    SewnPrimitiveRequests.LocalMismatch left right joined tolerance := by
  refine ⟨boundaryOwner first seam.firstLift.split.edge seam.firstLift.split.edge_mem,
    SewnPrimitiveBoundary.boundaryOwner second seam.secondLift.split.edge seam.secondLift.split.edge_mem, ?_⟩
  rw [SewnPrimitiveContacts.FaceBank.EdgeReading.source_increment,
    SewnPrimitiveContacts.FaceBank.EdgeReading.source_increment]
  exact bounded

end SourceContact

/-- Geometry-only enumeration, in the same root/left/right order as the actual seam charges.

A triangle contributes no contact. A sewing node contributes its own retained seam followed by the left and right
contact lists in that order. -/
@[expose] def sourceContacts : {indices : List (Fin faceCount)} → {boundary : List (Stokes.OrientedEdge vertexCount)} →
    {patch : Patch.CutPatch faces indices boundary} → CutPatch.Assembly faces patch → List
      (SewnPrimitiveContacts.SourceContact faces)
  | _, _, _, .triangle _ => []
  | _, _, _, .sew left right _ _ opposite seam =>
      SewnPrimitiveContacts.SourceContact.ofSeam seam opposite ::
        (Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.sourceContacts left ++
        Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.sourceContacts right)

/-- An assembly has exactly one fewer source contact than original face occurrences. -/
theorem sourceContacts_length (assembly : CutPatch.Assembly faces patch) :
    (SewnPrimitiveContacts.sourceContacts assembly).length + 1 = indices.length := by
  induction assembly with
  | triangle => rfl
  | sew left right firstBase secondBase opposite seam ihLeft ihRight =>
      simp only [SewnPrimitiveContacts.sourceContacts, List.length_cons, Append.length_append]
      omega

/-- Original local face bounds pay every seam, even when previous joins have already changed the sewn vertex readings.
-/
theorem localAccuracy_of_sourceContacts {localValues : Fin faceCount → PrimitiveSewing.PrimitiveValues 3}
    {assembly : CutPatch.Assembly faces patch} {values : PrimitiveSewing.PrimitiveValues patch.count}
    (readings : Assembly.Readings localValues assembly values) {tolerance : SewnPrimitiveFaces.Coordinate}
    (bounded : ∀ contact ∈ SewnPrimitiveContacts.sourceContacts assembly, contact.mismatch localValues ≤ tolerance) :
    SewnPrimitiveRequests.LocalAccuracy tolerance readings := by
  induction readings with
  | triangle => exact True.intro
  | sew left right joined ihLeft ihRight =>
      refine ⟨ihLeft (fun contact member => bounded contact (List.mem_cons_of_mem _
        (Membership.mem_append.mpr (Or.inl member)))),
        ihRight (fun contact member => bounded contact (List.mem_cons_of_mem _
          (Membership.mem_append.mpr (Or.inr member)))), ?_⟩
      exact SewnPrimitiveContacts.SourceContact.localMismatch _ _ (FaceBank.build left) (FaceBank.build right) joined
        (bounded _ List.mem_cons_self)

set_option genInjectivity false in
/-- Generated geometry caches need only reproduce the certified source contacts.

The entries retain the assembly's exact root/left/right contact order, with an equation linking the cache to its
original enumeration. -/
structure ContactBank (assembly : CutPatch.Assembly faces patch) where
  /-- Cached source contacts in the assembly's original traversal order. -/ entries : List
    (SewnPrimitiveContacts.SourceContact faces)
  /-- The cached list is exactly the source contacts computed from this assembly. -/ entries_eq : entries =
    SewnPrimitiveContacts.sourceContacts assembly

constructive_injectivity ContactBank

namespace ContactBank

variable {assembly : CutPatch.Assembly faces patch}

/-- Cache the original assembly's finite source-contact enumeration. -/
@[expose] def build (assembly : CutPatch.Assembly faces patch) : SewnPrimitiveContacts.ContactBank assembly :=
  ⟨sourceContacts assembly, rfl⟩

/-- Bounds on all cached original contacts certify the sewn face bank's requested total error. -/
theorem accurate (contacts : SewnPrimitiveContacts.ContactBank assembly) {target : SewnPrimitiveFaces.Coordinate}
    (request : SewnPrimitiveRequests.Request assembly target) {localValues : Fin faceCount →
      PrimitiveSewing.PrimitiveValues 3}
    {values : PrimitiveSewing.PrimitiveValues patch.count} (readings : Assembly.Readings localValues assembly values)
    (bounded : ∀ contact ∈ contacts.entries, contact.mismatch localValues ≤ request.tolerance) :
    (FaceBank.build readings).squaredErrors < target :=
  request.accurate readings (SewnPrimitiveContacts.localAccuracy_of_sourceContacts readings
    (fun contact member => bounded contact (by rw [contacts.entries_eq]; exact member)))

end ContactBank

end Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

end
