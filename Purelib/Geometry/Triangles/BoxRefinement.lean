module

public import Purelib.Geometry.Triangles.BoxRefinement.Incidence
-- The later dependent readbacks reduce the original retained cut data.
public import Purelib.Geometry.Triangles.Containment.Decision
public import Purelib.Geometry.Triangles.InteriorPoint
public import Purelib.Geometry.Triangles.AffineCut
-- The corner search retains the existing finite-avoidance sample and caches.
public import Purelib.Geometry.Projective.Hermitian.Box.Sample
-- The original box-side coordinates require the affine-cut reading body.
-- The local source-index correspondence reduces the original triangle-cut source tables.
public import Purelib.Geometry.Triangles.Crossing.Chain
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
public import Purelib.Geometry.Polygons.SignedArea.CoordinateFan
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.Membership
import Purelib.Data.List.Map
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Finite rectangle insertion in an ordered triangle

The original box corners and their triangle remain the owners of the
retained cut data, geometric corner certificates and indexed readbacks.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon.Stokes (EdgeReordering OrientedEdge OrientedTriangle pairedEdgeOccurrences)
open Purelib.Topology.Surface.Sewing
open Purelib.Integration.Energy
open Purelib.Integration.Energy.AffineTriangle (coordinateTriangleArea)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Projective.Hermitian (HermitianForm distanceSqForm)

/-- The retained faces in the fixed endpoint-cut example. -/
private def endpointExampleLeaves : List CoordinateTriangle :=
  (LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
    [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]).leaves

/-- Every coincident-endpoint side in the example is the same original face and side index. -/
private theorem endpointExample_uniqueLoop :
    ∀ (face : Fin endpointExampleLeaves.length) (side : Fin 3),
      let ends := coordinateSide (endpointExampleLeaves[face.val]'face.isLt) side
      ends.1 = ends.2 → face.val = 4 ∧ side.val = 0 := by decide +kernel

/-- The original boundary tags of the actual endpoint-cut example. -/
private def endpointExampleBoundaryTags : List (Nat × Nat) :=
  let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
    [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]
  work.originalIncidenceWork.boundaries.flatMap fun group =>
    group.2.map fun side => (side.val.source.val, side.val.first.val)

/-- The retained endpoint-loop tags of the actual endpoint-cut example. -/
private def endpointExampleRetainedLoopTags : List (Nat × Nat) :=
  let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
    [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]
  work.originalIncidenceWork.indexedSeams.2.map fun loop => (loop.side.val.source.val, loop.side.val.first.val)

/-- The unit-box cut of the skew triangle retains six original seam pairs. -/
theorem unitBox_skewTriangle_seamCount :
    (boxLineSequence Box.unit ⟨⟨2, -1⟩, ⟨0, 2⟩, ⟨1, 1 / 2⟩⟩).originalIncidenceWork.indexedSeams.1.length = 6 := by
  decide +kernel

/-- The third original seam retains its forward and reverse face and side positions. -/
theorem unitBox_skewTriangle_seam2 :
    ((boxLineSequence Box.unit ⟨⟨2, -1⟩, ⟨0, 2⟩, ⟨1, 1 / 2⟩⟩).originalIncidenceWork.indexedSeams.1[2]?).map
      (fun pair => (pair.forwardSide.val.source.val, pair.forwardSide.val.first.val,
        pair.reverseSide.val.source.val, pair.reverseSide.val.first.val)) = some (3, 1, 2, 2) := by
  decide +kernel

/-- The fourth original seam retains its forward and reverse face and side positions. -/
theorem unitBox_skewTriangle_seam3 :
    ((boxLineSequence Box.unit ⟨⟨2, -1⟩, ⟨0, 2⟩, ⟨1, 1 / 2⟩⟩).originalIncidenceWork.indexedSeams.1[3]?).map
      (fun pair => (pair.forwardSide.val.source.val, pair.forwardSide.val.first.val,
        pair.reverseSide.val.source.val, pair.reverseSide.val.first.val)) = some (6, 1, 2, 0) := by
  decide +kernel

/-- The original unit-box cut has a retained loop at position zero. -/
theorem unitBox_skewTriangle_loopBound :
    0 < (boxLineSequence Box.unit ⟨⟨2, -1⟩, ⟨0, 2⟩, ⟨1, 1 / 2⟩⟩).originalIncidenceWork.indexedSeams.2.length := by
  decide +kernel

/-- The first original loop retains its face and cyclic side positions. -/
theorem unitBox_skewTriangle_loop0 :
    ((boxLineSequence Box.unit ⟨⟨2, -1⟩, ⟨0, 2⟩, ⟨1, 1 / 2⟩⟩).originalIncidenceWork.indexedSeams.2[0]?).map
      (fun loop => (loop.side.val.source.val, loop.side.val.first.val)) = some (2, 1) := by
  decide +kernel

/-- Reversing the skew triangle retains a fifth original seam pair. -/
theorem unitBox_reverseSkewTriangle_seamBound :
    4 < (boxLineSequence Box.unit ⟨⟨1, 1 / 2⟩, ⟨0, 2⟩, ⟨2, -1⟩⟩).originalIncidenceWork.indexedSeams.1.length := by
  decide +kernel

/-- The fifth reversed-triangle seam retains its forward and reverse positions. -/
theorem unitBox_reverseSkewTriangle_seam4 :
    ((boxLineSequence Box.unit ⟨⟨1, 1 / 2⟩, ⟨0, 2⟩, ⟨2, -1⟩⟩).originalIncidenceWork.indexedSeams.1[4]?).map
      (fun pair => (pair.forwardSide.val.source.val, pair.forwardSide.val.first.val,
        pair.reverseSide.val.source.val, pair.reverseSide.val.first.val)) = some (3, 1, 0, 2) := by
  decide +kernel

/-- Leaf two of the unit-box skew cut lies in the box at all three vertices. -/
theorem unitBox_skewTriangle_leaf2_contained :
    ∃ bound : 2 < (boxLineSequence Box.unit ⟨⟨2, -1⟩, ⟨0, 2⟩, ⟨1, 1 / 2⟩⟩).leaves.length,
      let face := (boxLineSequence Box.unit ⟨⟨2, -1⟩, ⟨0, 2⟩, ⟨1, 1 / 2⟩⟩).leaves[2]'bound
      Box.unit.Contains face.first ∧ Box.unit.Contains face.second ∧ Box.unit.Contains face.third := by
  refine ⟨by decide +kernel, ?_⟩
  decide +kernel

/-- Leaf three of the unit-box skew cut has a vertex outside the box. -/
theorem unitBox_skewTriangle_leaf3_notContained :
    ∃ bound : 3 < (boxLineSequence Box.unit ⟨⟨2, -1⟩, ⟨0, 2⟩, ⟨1, 1 / 2⟩⟩).leaves.length,
      let face := (boxLineSequence Box.unit ⟨⟨2, -1⟩, ⟨0, 2⟩, ⟨1, 1 / 2⟩⟩).leaves[3]'bound
      ¬ (Box.unit.Contains face.first ∧ Box.unit.Contains face.second ∧ Box.unit.Contains face.third) := by
  refine ⟨by decide +kernel, ?_⟩
  decide +kernel

/-- Leaf six of the unit-box skew cut lies in the box at all three vertices. -/
theorem unitBox_skewTriangle_leaf6_contained :
    ∃ bound : 6 < (boxLineSequence Box.unit ⟨⟨2, -1⟩, ⟨0, 2⟩, ⟨1, 1 / 2⟩⟩).leaves.length,
      let face := (boxLineSequence Box.unit ⟨⟨2, -1⟩, ⟨0, 2⟩, ⟨1, 1 / 2⟩⟩).leaves[6]'bound
      Box.unit.Contains face.first ∧ Box.unit.Contains face.second ∧ Box.unit.Contains face.third := by
  refine ⟨by decide +kernel, ?_⟩
  decide +kernel

/-- Leaf zero of the reversed skew cut has a vertex outside the unit box. -/
theorem unitBox_reverseSkewTriangle_leaf0_notContained :
    ∃ bound : 0 < (boxLineSequence Box.unit ⟨⟨1, 1 / 2⟩, ⟨0, 2⟩, ⟨2, -1⟩⟩).leaves.length,
      let face := (boxLineSequence Box.unit ⟨⟨1, 1 / 2⟩, ⟨0, 2⟩, ⟨2, -1⟩⟩).leaves[0]'bound
      ¬ (Box.unit.Contains face.first ∧ Box.unit.Contains face.second ∧ Box.unit.Contains face.third) := by
  refine ⟨by decide +kernel, ?_⟩
  decide +kernel

/-- Leaf three of the reversed skew cut lies in the unit box at all three vertices. -/
theorem unitBox_reverseSkewTriangle_leaf3_contained :
    ∃ bound : 3 < (boxLineSequence Box.unit ⟨⟨1, 1 / 2⟩, ⟨0, 2⟩, ⟨2, -1⟩⟩).leaves.length,
      let face := (boxLineSequence Box.unit ⟨⟨1, 1 / 2⟩, ⟨0, 2⟩, ⟨2, -1⟩⟩).leaves[3]'bound
      Box.unit.Contains face.first ∧ Box.unit.Contains face.second ∧ Box.unit.Contains face.third := by
  refine ⟨by decide +kernel, ?_⟩
  decide +kernel

/-- The unique loop side is retained by the actual endpoint-loop work. -/
private theorem endpointExample_retainedLoop : endpointExampleRetainedLoopTags = [(4, 0)] := by decide +kernel

/-- The actual original-boundary descendants retain these ordered face and side tags. -/
private theorem endpointExample_boundaryTags : endpointExampleBoundaryTags =
    [(0, 1), (1, 2), (1, 0), (4, 1), (2, 1), (3, 2)] := by decide +kernel

/-- The unique loop side is not among the actual original-boundary descendants. -/
private theorem endpointExample_loopNotBoundary : (4, 0) ∉ endpointExampleBoundaryTags := by
  rw [endpointExample_boundaryTags]
  intro member
  rcases Membership.mem_cons.mp member with same | member
  · exact (by decide +kernel : (4 : Nat) ≠ 0) (congrArg Prod.fst same)
  rcases Membership.mem_cons.mp member with same | member
  · exact (by decide +kernel : (4 : Nat) ≠ 1) (congrArg Prod.fst same)
  rcases Membership.mem_cons.mp member with same | member
  · exact (by decide +kernel : (4 : Nat) ≠ 1) (congrArg Prod.fst same)
  rcases Membership.mem_cons.mp member with same | member
  · exact (by decide +kernel : (0 : Nat) ≠ 1) (congrArg Prod.snd same)
  rcases Membership.mem_cons.mp member with same | member
  · exact (by decide +kernel : (4 : Nat) ≠ 2) (congrArg Prod.fst same)
  rcases Membership.mem_cons.mp member with same | member
  · exact (by decide +kernel : (4 : Nat) ≠ 3) (congrArg Prod.fst same)
  · cases member

/-- Any two coincident-endpoint indexed sides of the example are the same occurrence. -/
private theorem endpointExample_loopsEqual (left right : IndexedSide endpointExampleLeaves)
    (leftLoop : (sourceCoordinates endpointExampleLeaves left.val).1 =
      (sourceCoordinates endpointExampleLeaves left.val).2)
    (rightLoop : (sourceCoordinates endpointExampleLeaves right.val).1 =
      (sourceCoordinates endpointExampleLeaves right.val).2) : left.val = right.val := by
  rw [left.coordinates] at leftLoop
  rw [right.coordinates] at rightLoop
  have leftIndex := endpointExample_uniqueLoop left.val.source left.val.first leftLoop
  have rightIndex := endpointExample_uniqueLoop right.val.source right.val.first rightLoop
  exact indexedSide_eq_of_indices left right (Fin.ext (leftIndex.1.trans rightIndex.1.symm))
    (Fin.ext (leftIndex.2.trans rightIndex.2.symm))

/-- An actual endpoint cut has a non-boundary loop with no distinct opposite side occurrence.

Start with the oriented triangle `(0,0), (2,0), (0,2)` and cut by `x = 1`,
then `y = 1`. The retained stagewise work produces loop side `(4, 0)`; it is
not a descendant of any of the three original boundary occurrences. Every
other indexed face side has distinct endpoints, and therefore cannot have
coordinates opposite to this zero-length side. Face and side indices remain
separate even when coordinates coincide.
-/
theorem LineSequence.endpointCut_loopObstruction :
    let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]
    let retained := work.originalIncidenceWork
    (retained.indexedSeams.2.map fun loop => (loop.side.val.source.val, loop.side.val.first.val)) = [(4, 0)] ∧
      (4, 0) ∉ (retained.boundaries.flatMap fun group =>
        group.2.map fun side => (side.val.source.val, side.val.first.val)) ∧
      (∀ (face : Fin work.leaves.length) (side : Fin 3), face.val ≠ 4 ∨ side.val ≠ 0 →
        let ends := coordinateSide (work.leaves[face.val]'face.isLt) side
        ends.1 ≠ ends.2) ∧
      ∀ (side opposite : IndexedSide work.leaves),
        (sourceCoordinates work.leaves side.val).1 = (sourceCoordinates work.leaves side.val).2 →
        sourceCoordinates work.leaves opposite.val = (sourceCoordinates work.leaves side.val).swap →
        opposite.val = side.val := by
  refine ⟨endpointExample_retainedLoop, endpointExample_loopNotBoundary, ?_, ?_⟩
  · intro face side distinct
    dsimp only
    intro same
    have unique := endpointExample_uniqueLoop face side same
    cases distinct with
    | inl different => exact different unique.1
    | inr different => exact different unique.2
  · intro side opposite loop reversed
    change (sourceCoordinates endpointExampleLeaves side.val).1 =
      (sourceCoordinates endpointExampleLeaves side.val).2 at loop
    change sourceCoordinates endpointExampleLeaves opposite.val =
      (sourceCoordinates endpointExampleLeaves side.val).swap at reversed
    have otherLoop : (sourceCoordinates endpointExampleLeaves opposite.val).1 =
        (sourceCoordinates endpointExampleLeaves opposite.val).2 := by
      rw [reversed]
      exact loop.symm
    exact endpointExample_loopsEqual opposite side otherLoop loop

/-- A selected retained endpoint loop is non-boundary and has no distinct opposite occurrence.

The witness is a bounded position in the actual loop bank of the two-cut
example. Its face and side slots are `(4, 0)`, and every side whose directed
coordinates reverse it is that same indexed side.
-/
theorem LineSequence.endpointCut_indexedLoopObstruction :
    let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]
    let retained := work.originalIncidenceWork
    ∃ index : Fin retained.indexedSeams.2.length,
      let loop := retained.indexedSeams.2[index.val]'index.isLt
      loop.side.val.source.val = 4 ∧ loop.side.val.first.val = 0 ∧
      (∀ original : Fin 3, loop.side ∉ retained.boundarySides original) ∧
      ∀ opposite : IndexedSide work.leaves,
        sourceCoordinates work.leaves opposite.val = (sourceCoordinates work.leaves loop.side.val).swap →
          opposite.val = loop.side.val := by
  let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
    [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]
  let retained := work.originalIncidenceWork
  have tagMember : (4, 0) ∈ retained.indexedSeams.2.map
      (fun loop => (loop.side.val.source.val, loop.side.val.first.val)) := by
    change (4, 0) ∈ endpointExampleRetainedLoopTags
    rw [endpointExample_retainedLoop]
    exact List.Mem.head _
  obtain ⟨loop, loopMember, tag⟩ := Map.mem_map.mp tagMember
  obtain ⟨index, bound, read⟩ := Membership.getElem_of_mem loopMember
  refine ⟨⟨index, bound⟩, ?_⟩
  rw [read]
  refine ⟨congrArg Prod.fst tag, congrArg Prod.snd tag, ?_, ?_⟩
  · intro original boundary
    exact retained.boundarySides_separate original loop.side boundary (Or.inr ⟨loop, loopMember, rfl⟩)
  · intro opposite reversed
    apply endpointCut_loopObstruction.2.2.2 loop.side opposite
    · rw [loop.coordinates]
    · exact reversed

/-- A point in the box has nonnegative inward distance to every original side. -/
theorem sideDistance_nonnegative (box : Box) (side : Fin 4) (value : Canonical)
    (inside : box.Contains value) : 0 ≤ sideDistance box side value := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
  · exact Arithmetic.sub_nonneg_direct inside.2.2.1
  · exact Arithmetic.sub_nonneg_direct inside.2.1
  · exact Arithmetic.sub_nonneg_direct inside.2.2.2
  · exact Arithmetic.sub_nonneg_direct inside.1

/-- The previous original side meets the chosen side at its starting corner. -/
@[expose] def previousSide : Fin 4 → Fin 4 :=
  Fin.cases 3 (Fin.cases 0 (Fin.cases 1 (Fin.cases 2 Fin.elim0)))

/-- Both original incident side distances vanish at the same original corner. -/
private theorem corner_distances (box : Box) (side : Fin 4) :
    sideDistance box side (Corners.sideStart box side) = 0 ∧
      sideDistance box (previousSide side) (Corners.sideStart box side) = 0 := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
  · change box.yLower - box.yLower = 0 ∧ box.xLower - box.xLower = 0
    constructor <;> ring1
  · change box.xUpper - box.xUpper = 0 ∧ box.yLower - box.yLower = 0
    constructor <;> ring1
  · change box.yUpper - box.yUpper = 0 ∧ box.xUpper - box.xUpper = 0
    constructor <;> ring1
  · change box.xLower - box.xLower = 0 ∧ box.yUpper - box.yUpper = 0
    constructor <;> ring1

/-- A zero rational difference identifies its two endpoints. -/
private theorem sub_zero_eq {x y : Rational} (zero : x - y = 0) : x = y := by
  calc
    x = (x - y) + y := by ring1
    _ = 0 + y := congrArg (fun value : Rational => value + y) zero
    _ = y := by ring1

/-- The two original incident side distances identify their common box corner. -/
private theorem corner_of_distances (box : Box) (side : Fin 4) (value : Canonical)
    (first : sideDistance box side value = 0) (second : sideDistance box (previousSide side) value = 0) :
    value = Corners.sideStart box side := by
  revert first second
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
  · change value.im - box.yLower = 0 → value.re - box.xLower = 0 → _
    intro vertical horizontal
    exact Canonical.ext (sub_zero_eq horizontal) (sub_zero_eq vertical)
  · change box.xUpper - value.re = 0 → value.im - box.yLower = 0 → _
    intro horizontal vertical
    exact Canonical.ext (sub_zero_eq horizontal).symm (sub_zero_eq vertical)
  · change box.yUpper - value.im = 0 → box.xUpper - value.re = 0 → _
    intro vertical horizontal
    exact Canonical.ext (sub_zero_eq horizontal).symm (sub_zero_eq vertical).symm
  · change value.re - box.xLower = 0 → box.yUpper - value.im = 0 → _
    intro horizontal vertical
    exact Canonical.ext (sub_zero_eq horizontal) (sub_zero_eq vertical).symm

/-- Normalized affine weights commute with an inward lower-bound distance. -/
private theorem weighted_lower (a b c x y z boundary value : Rational)
    (sum : a + b + c = 1) (reading : a * x + b * y + c * z = value) :
    value - boundary = a * (x - boundary) + b * (y - boundary) + c * (z - boundary) := by
  calc
    value - boundary = (a * x + b * y + c * z) - (a + b + c) * boundary := by
      rw [reading, sum]
      ring1
    _ = _ := by ring1

/-- Normalized affine weights commute with an inward upper-bound distance. -/
private theorem weighted_upper (a b c x y z boundary value : Rational)
    (sum : a + b + c = 1) (reading : a * x + b * y + c * z = value) :
    boundary - value = a * (boundary - x) + b * (boundary - y) + c * (boundary - z) := by
  calc
    boundary - value = (a + b + c) * boundary - (a * x + b * y + c * z) := by
      rw [reading, sum]
      ring1
    _ = _ := by ring1

/-- Side distances preserve the exact normalized weights of an original triangle point. -/
private theorem sideDistance_weights (box : Box) (side : Fin 4) (query first second third : Canonical)
    (a b c : Rational) (sum : a + b + c = 1)
    (reading : Affine.affineCombinationThree a (point first) b (point second) c (point third) = point query) :
    sideDistance box side query = a * sideDistance box side first +
      b * sideDistance box side second + c * sideDistance box side third := by
  have horizontal := congrArg Point.x reading
  have vertical := congrArg Point.y reading
  change a * first.re + b * second.re + c * third.re = query.re at horizontal
  change a * first.im + b * second.im + c * third.im = query.im at vertical
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
  · exact weighted_lower a b c first.im second.im third.im box.yLower query.im sum vertical
  · exact weighted_upper a b c first.re second.re third.re box.xUpper query.re sum horizontal
  · exact weighted_upper a b c first.im second.im third.im box.yUpper query.im sum vertical
  · exact weighted_lower a b c first.re second.re third.re box.xLower query.re sum horizontal

/-- A box-contained triangle containing an original box corner has that corner as a literal vertex.

The proof uses the original nonnegative barycentric weights and the two
incident side distances. It includes collinear and coincident vertices and
does not require a positive box or a nonzero triangle area.
-/
theorem box_corner_vertex (box : Box) (side : Fin 4) (face : CoordinateTriangle)
    (bounds : box.Contains face.first ∧ box.Contains face.second ∧ box.Contains face.third)
    (inside : FaceContains face (point (Corners.sideStart box side))) :
    VertexAt face (Corners.sideStart box side) := by
  rcases inside with ⟨a, b, c, ha, hb, hc, sum, reading⟩
  have incident := corner_distances box side
  have firstReading := sideDistance_weights box side (Corners.sideStart box side)
    face.first face.second face.third a b c sum reading
  have secondReading := sideDistance_weights box (previousSide side) (Corners.sideStart box side)
    face.first face.second face.third a b c sum reading
  rw [incident.1] at firstReading
  rw [incident.2] at secondReading
  have firstZero := weighted_zero_coordinates ha hb hc
    (sideDistance_nonnegative box side face.first bounds.1)
    (sideDistance_nonnegative box side face.second bounds.2.1)
    (sideDistance_nonnegative box side face.third bounds.2.2) firstReading.symm
  have secondZero := weighted_zero_coordinates ha hb hc
    (sideDistance_nonnegative box (previousSide side) face.first bounds.1)
    (sideDistance_nonnegative box (previousSide side) face.second bounds.2.1)
    (sideDistance_nonnegative box (previousSide side) face.third bounds.2.2) secondReading.symm
  by_cases first : a = 0
  · by_cases second : b = 0
    · have third : c ≠ 0 := by
        intro zero
        have impossible : (0 : Rational) = 1 := by
          calc
            0 = a + b + c := by rw [first, second, zero]; ring1
            _ = 1 := sum
        exact (by decide : (0 : Rational) ≠ 1) impossible
      exact .inr (.inr (corner_of_distances box side face.third
        (firstZero.2.2 third) (secondZero.2.2 third)))
    · exact .inr (.inl (corner_of_distances box side face.second
        (firstZero.2.1 second) (secondZero.2.1 second)))
  · exact .inl (corner_of_distances box side face.first
      (firstZero.1 first) (secondZero.1 first))

/-- Later line cuts preserve literal box-corner incidence on every box-contained input face.

Any final occurrence containing the corner has it as a vertex, including
degenerate occurrences. This uses the exact retained cuts and their original
closed-box bounds, without assuming that other points remain saturated.
-/
theorem LineSequence.box_corner_vertex {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    (work : LineSequence lines faces) (box : Box)
    (bounds : ∀ face ∈ faces, box.Contains face.first ∧ box.Contains face.second ∧ box.Contains face.third)
    (side : Fin 4) (face : CoordinateTriangle) (member : face ∈ work.leaves)
    (inside : FaceContains face (point (Corners.sideStart box side))) :
    VertexAt face (Corners.sideStart box side) :=
  BoxRefinement.box_corner_vertex box side face (work.preserves_box box bounds face member) inside

/-- Sum the two inward distances from the original sides incident at a box corner. -/
@[expose] def cornerGap (box : Box) (side : Fin 4) (value : Canonical) : Rational :=
  sideDistance box side value + sideDistance box (previousSide side) value

/-- Replace a nonpositive rational by one while retaining every positive value. -/
private def positiveGap (value : Rational) : Rational :=
  if 0 < value then value else 1

/-- Every retained candidate for a positive distance floor is itself positive. -/
private theorem positiveGap_pos (value : Rational) : 0 < positiveGap value := by
  unfold positiveGap
  split
  · assumption
  · decide

/-- A positive distance is unchanged by the positive-gap candidate. -/
private theorem positiveGap_eq {value : Rational} (positive : 0 < value) : positiveGap value = value := by
  unfold positiveGap
  rw [ite_eq_left positive]

/-- A positive floor for one actual ordered face occurrence. -/
private def faceCornerFloor (box : Box) (side : Fin 4) (face : CoordinateTriangle) : Rational :=
  min (positiveGap (cornerGap box side face.first))
    (min (positiveGap (cornerGap box side face.second)) (positiveGap (cornerGap box side face.third)))

/-- Compute a positive lower floor for all positive corner distances of the original ordered faces.

The finite recursion reads every actual face occurrence and its three vertices.
Zero and negative distances do not reduce the floor; no vertex is removed or
identified, and the empty input retains the positive seed one.
-/
def cornerFloor (box : Box) (side : Fin 4) : List CoordinateTriangle → Rational
  | [] => 1
  | face :: rest => min (faceCornerFloor box side face) (cornerFloor box side rest)

/-- The finite corner floor is strictly positive, including for an empty face list. -/
theorem cornerFloor_pos (box : Box) (side : Fin 4) (faces : List CoordinateTriangle) :
    0 < cornerFloor box side faces := by
  induction faces with
  | nil =>
      change (0 : Rational) < 1
      decide
  | cons face rest ih =>
      exact Basic.lt_min (Basic.lt_min (positiveGap_pos _) (Basic.lt_min (positiveGap_pos _)
        (positiveGap_pos _))) ih

/-- The finite floor bounds any positive actual vertex distance of a retained face occurrence. -/
theorem cornerFloor_le_gap (box : Box) (side : Fin 4) (faces : List CoordinateTriangle)
    (face : CoordinateTriangle) (member : face ∈ faces) (vertex : Canonical) (atFace : VertexAt face vertex)
    (positive : 0 < cornerGap box side vertex) : cornerFloor box side faces ≤ cornerGap box side vertex := by
  induction faces with
  | nil => nomatch member
  | cons head rest ih =>
      cases member with
      | head =>
          have outer := Basic.min_le_left (faceCornerFloor box side face) (cornerFloor box side rest)
          rcases atFace with first | second | third
          · have same : positiveGap (cornerGap box side face.first) = cornerGap box side vertex := by
              rw [first, positiveGap_eq positive]
            exact outer.trans ((Basic.min_le_left _ _).trans_eq same)
          · have same : positiveGap (cornerGap box side face.second) = cornerGap box side vertex := by
              rw [second, positiveGap_eq positive]
            exact outer.trans (((Basic.min_le_right _ _).trans (Basic.min_le_left _ _)).trans_eq same)
          · have same : positiveGap (cornerGap box side face.third) = cornerGap box side vertex := by
              rw [third, positiveGap_eq positive]
            exact outer.trans (((Basic.min_le_right _ _).trans (Basic.min_le_right _ _)).trans_eq same)
      | tail _ member => exact (Basic.min_le_right _ _).trans (ih member)

/-- A box-contained point distinct from the original corner has positive incident distance sum. -/
theorem cornerGap_pos (box : Box) (side : Fin 4) (value : Canonical)
    (inside : box.Contains value) (different : value ≠ Corners.sideStart box side) :
    0 < cornerGap box side value := by
  have first := sideDistance_nonnegative box side value inside
  have second := sideDistance_nonnegative box (previousSide side) value inside
  have nonnegative : 0 ≤ cornerGap box side value := by
    change 0 ≤ sideDistance box side value + sideDistance box (previousSide side) value
    calc
      0 = 0 + 0 := by ring1
      _ ≤ _ := Arithmetic.add_le_add_direct first second
  have nonzero : cornerGap box side value ≠ 0 := by
    intro zero
    have both := nonnegative_pair_zero first second zero
    exact different (corner_of_distances box side value both.1 both.2)
  exact ⟨nonnegative, fun reverse => nonzero (Basic.le_antisymm _ 0 reverse nonnegative)⟩

/-- A triangle point nearer to a corner than the finite vertex floor forces a literal corner vertex.

The original face occurrence and its three closed-box bounds are retained.
The lower bound is calculated over the same finite list; the proof uses the
actual barycentric witness and handles zero-area faces without a limit.
-/
theorem corner_vertex_of_near {box : Box} {side : Fin 4} {faces : List CoordinateTriangle}
    {face : CoordinateTriangle} (member : face ∈ faces)
    (bounds : box.Contains face.first ∧ box.Contains face.second ∧ box.Contains face.third)
    (query : Canonical) (inside : FaceContains face (point query))
    (near : cornerGap box side query < cornerFloor box side faces) :
    VertexAt face (Corners.sideStart box side) := by
  by_cases first : face.first = Corners.sideStart box side
  · exact .inl first
  by_cases second : face.second = Corners.sideStart box side
  · exact .inr (.inl second)
  by_cases third : face.third = Corners.sideStart box side
  · exact .inr (.inr third)
  have firstBound := cornerFloor_le_gap box side faces face member face.first (.inl rfl)
    (cornerGap_pos box side face.first bounds.1 first)
  have secondBound := cornerFloor_le_gap box side faces face member face.second (.inr (.inl rfl))
    (cornerGap_pos box side face.second bounds.2.1 second)
  have thirdBound := cornerFloor_le_gap box side faces face member face.third (.inr (.inr rfl))
    (cornerGap_pos box side face.third bounds.2.2 third)
  rcases inside with ⟨a, b, c, ha, hb, hc, normalized, reading⟩
  have firstReading := sideDistance_weights box side query face.first face.second face.third a b c normalized reading
  have secondReading := sideDistance_weights box (previousSide side) query face.first face.second face.third
    a b c normalized reading
  have gapReading : cornerGap box side query = a * cornerGap box side face.first +
      b * cornerGap box side face.second + c * cornerGap box side face.third := by
    dsimp only [cornerGap]
    rw [firstReading, secondReading]
    ring1
  have nonnegative : 0 ≤ a * (cornerGap box side face.first - cornerFloor box side faces) +
      b * (cornerGap box side face.second - cornerFloor box side faces) +
      c * (cornerGap box side face.third - cornerFloor box side faces) :=
    Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct ha (Arithmetic.sub_nonneg_direct firstBound))
        (Arithmetic.mul_nonneg_direct hb (Arithmetic.sub_nonneg_direct secondBound)))
      (Arithmetic.mul_nonneg_direct hc (Arithmetic.sub_nonneg_direct thirdBound))
  have lower : cornerFloor box side faces ≤ cornerGap box side query := by
    apply Arithmetic.le_of_sub_nonneg_direct
    apply nonnegative.trans_eq
    calc
      _ = (a * cornerGap box side face.first + b * cornerGap box side face.second +
          c * cornerGap box side face.third) - (a + b + c) * cornerFloor box side faces := by ring1
      _ = _ := by rw [normalized, ← gapReading]; ring1
  exact (near.2 lower).elim

/-- A shared positive scale for a corner probe and the two actual box side lengths. -/
def cornerScale (box : Box) (side : Fin 4) (faces : List CoordinateTriangle) : Rational :=
  min (cornerFloor box side faces) (min (box.xUpper - box.xLower) (box.yUpper - box.yLower))

/-- A quarter of the same finite scale gives the actual inward coordinate step. -/
def cornerStep (box : Box) (side : Fin 4) (faces : List CoordinateTriangle) : Rational :=
  cornerScale box side faces / 4

/-- The corner step is positive, smaller than each box side, and has twice its size below the vertex floor. -/
theorem cornerStep_bounds (box : Box) (proper : box.Proper) (side : Fin 4) (faces : List CoordinateTriangle) :
    0 < cornerStep box side faces ∧
      cornerStep box side faces < box.xUpper - box.xLower ∧
      cornerStep box side faces < box.yUpper - box.yLower ∧
      cornerStep box side faces + cornerStep box side faces < cornerFloor box side faces := by
  let scale := cornerScale box side faces
  let step := cornerStep box side faces
  have scalePositive : 0 < scale := Basic.lt_min (cornerFloor_pos box side faces)
    (Basic.lt_min (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct proper.2))
  have stepPositive : 0 < step := Fraction.Order.Field.div_pos_direct scalePositive (by decide)
  have four : step * 4 = scale := Fraction.Field.div_mul_cancel_of_ne scale 4 (by decide)
  have doublePositive : 0 < step + step :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct stepPositive stepPositive.le
  have doubleLess : step + step < scale := by
    calc
      step + step = 0 + (step + step) := by ring1
      _ < (step + step) + (step + step) := Arithmetic.add_lt_add_right_direct doublePositive (step + step)
      _ = step * 4 := by ring1
      _ = scale := four
  have stepLess : step < scale := by
    have first := Arithmetic.add_lt_add_right_direct stepPositive step
    calc
      step = 0 + step := by ring1
      _ < step + step := first
      _ < scale := doubleLess
  have scaleFloor : scale ≤ cornerFloor box side faces := Basic.min_le_left _ _
  have scaleX : scale ≤ box.xUpper - box.xLower :=
    (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
  have scaleY : scale ≤ box.yUpper - box.yLower :=
    (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
  exact ⟨stepPositive, stepLess.trans_le scaleX, stepLess.trans_le scaleY, doubleLess.trans_le scaleFloor⟩

/-- An inward step smaller than an interval has both strict translated endpoint bounds. -/
theorem inward_offset_bounds {lower upper step : Rational} (positive : 0 < step)
    (small : step < upper - lower) :
    lower < lower + step ∧ lower + step < upper ∧ lower < upper - step ∧ upper - step < upper := by
  have remainder := Arithmetic.sub_pos_direct small
  constructor
  · apply Arithmetic.lt_of_sub_pos_direct
    have same : lower + step - lower = step := by ring1
    rw [same]
    exact positive
  constructor
  · apply Arithmetic.lt_of_sub_pos_direct
    have same : upper - (lower + step) = (upper - lower) - step := by ring1
    rw [same]
    exact remainder
  constructor
  · apply Arithmetic.lt_of_sub_pos_direct
    have same : (upper - step) - lower = (upper - lower) - step := by ring1
    rw [same]
    exact remainder
  · apply Arithmetic.lt_of_sub_pos_direct
    have same : upper - (upper - step) = step := by ring1
    rw [same]
    exact positive

/-- The actual rational sample reached by moving the same step inward from both incident sides. -/
@[expose] def cornerSample (box : Box) (side : Fin 4) (faces : List CoordinateTriangle) : Canonical :=
  let step := cornerStep box side faces
  Fin.cases ⟨box.xLower + step, box.yLower + step⟩
    (Fin.cases ⟨box.xUpper - step, box.yLower + step⟩
      (Fin.cases ⟨box.xUpper - step, box.yUpper - step⟩
        (Fin.cases ⟨box.xLower + step, box.yUpper - step⟩ Fin.elim0))) side

/-- A strictly bounded common inward step gives a strict point at every original corner. -/
private theorem corner_offsets_strict (box : Box) (side : Fin 4) (step : Rational)
    (positive : 0 < step) (horizontalBound : step < box.xUpper - box.xLower)
    (verticalBound : step < box.yUpper - box.yLower) :
    box.StrictContains (Fin.cases ⟨box.xLower + step, box.yLower + step⟩
      (Fin.cases ⟨box.xUpper - step, box.yLower + step⟩
        (Fin.cases ⟨box.xUpper - step, box.yUpper - step⟩
          (Fin.cases ⟨box.xLower + step, box.yUpper - step⟩ Fin.elim0))) side) := by
  have horizontal := inward_offset_bounds positive horizontalBound
  have vertical := inward_offset_bounds positive verticalBound
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
  · exact ⟨horizontal.1, horizontal.2.1, vertical.1, vertical.2.1⟩
  · exact ⟨horizontal.2.2.1, horizontal.2.2.2, vertical.1, vertical.2.1⟩
  · exact ⟨horizontal.2.2.1, horizontal.2.2.2, vertical.2.2.1, vertical.2.2.2⟩
  · exact ⟨horizontal.1, horizontal.2.1, vertical.2.2.1, vertical.2.2.2⟩

/-- The original-corner sample lies strictly inside the same proper box. -/
theorem cornerSample_strict (box : Box) (proper : box.Proper) (side : Fin 4)
    (faces : List CoordinateTriangle) : box.StrictContains (cornerSample box side faces) := by
  have step := cornerStep_bounds box proper side faces
  exact corner_offsets_strict box side _ step.1 step.2.1 step.2.2.1

/-- The original-corner sample has exactly two retained inward steps of incident distance. -/
theorem cornerSample_gap (box : Box) (side : Fin 4) (faces : List CoordinateTriangle) :
    cornerGap box side (cornerSample box side faces) = cornerStep box side faces + cornerStep box side faces := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
  · change (box.yLower + cornerStep box 0 faces - box.yLower) +
      (box.xLower + cornerStep box 0 faces - box.xLower) = cornerStep box 0 faces + cornerStep box 0 faces
    ring1
  · change (box.xUpper - (box.xUpper - cornerStep box 1 faces)) +
      (box.yLower + cornerStep box 1 faces - box.yLower) = cornerStep box 1 faces + cornerStep box 1 faces
    ring1
  · change (box.yUpper - (box.yUpper - cornerStep box 2 faces)) +
      (box.xUpper - (box.xUpper - cornerStep box 2 faces)) = cornerStep box 2 faces + cornerStep box 2 faces
    ring1
  · change (box.xLower + cornerStep box 3 faces - box.xLower) +
      (box.yUpper - (box.yUpper - cornerStep box 3 faces)) = cornerStep box 3 faces + cornerStep box 3 faces
    ring1

/-- The same sample lies strictly below the actual retained finite corner-distance floor. -/
theorem cornerSample_near (box : Box) (proper : box.Proper) (side : Fin 4)
    (faces : List CoordinateTriangle) : cornerGap box side (cornerSample box side faces) <
      cornerFloor box side faces := by
  rw [cornerSample_gap]
  exact (cornerStep_bounds box proper side faces).2.2.2

/-- Locate an actual box-contained cut occurrence incident to the original box corner.

The computed rational sample is strictly inside the same box and closer to
the corner than the finite floor of the exact final cut leaves. The returned
location retains the original ordered prefix, selected face, suffix and
the sample's computed barycentric weights. Its selected face has the same
original corner as a literal vertex, including for degenerate occurrences.
-/
def LineSequence.locate_corner (box : Box) (proper : box.Proper) {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (previous : Refinement original faces)
    (work : LineSequence (boxLines box) faces)
    (corners : ∀ i : Fin 4, FaceContains original (point (Corners.sideStart box i))) (side : Fin 4) :
    {selected : Location (cornerSample box side work.leaves) work.leaves //
      (box.Contains selected.parent.first ∧ box.Contains selected.parent.second ∧
        box.Contains selected.parent.third) ∧ VertexAt selected.parent (Corners.sideStart box side)} := by
  let sample := cornerSample box side work.leaves
  let found := work.locate_strict box proper previous corners sample (cornerSample_strict box proper side work.leaves)
  have member : found.val.parent ∈ work.leaves :=
    Eq.mpr (congrArg (fun list => found.val.parent ∈ list) found.val.split_eq)
      (Membership.mem_append.mpr (.inr (List.Mem.head _)))
  refine ⟨found.val, found.property, ?_⟩
  exact corner_vertex_of_near member found.property sample found.val.weights.contains
    (cornerSample_near box proper side work.leaves)

/-- The proper corner window formed from a common positive inward coordinate step. -/
@[expose] def windowAtSide (box : Box) (step : Rational) (positive : 0 < step)
    (smallX : step < box.xUpper - box.xLower) (smallY : step < box.yUpper - box.yLower) :
    Fin 4 → {window : Box // window.Proper} := by
  have horizontal := inward_offset_bounds positive smallX
  have vertical := inward_offset_bounds positive smallY
  exact Fin.cases
    ⟨⟨box.xLower, box.xLower + step, box.yLower, box.yLower + step, horizontal.1.le, vertical.1.le⟩,
      horizontal.1, vertical.1⟩
    (Fin.cases
      ⟨⟨box.xUpper - step, box.xUpper, box.yLower, box.yLower + step,
        horizontal.2.2.2.le, vertical.1.le⟩, horizontal.2.2.2, vertical.1⟩
      (Fin.cases
        ⟨⟨box.xUpper - step, box.xUpper, box.yUpper - step, box.yUpper,
          horizontal.2.2.2.le, vertical.2.2.2.le⟩, horizontal.2.2.2, vertical.2.2.2⟩
        (Fin.cases
          ⟨⟨box.xLower, box.xLower + step, box.yUpper - step, box.yUpper,
            horizontal.1.le, vertical.2.2.2.le⟩, horizontal.1, vertical.2.2.2⟩ Fin.elim0)))

/-- The proper actual box adjoining the original corner using the retained finite corner step. -/
@[expose] def cornerWindow (box : Box) (proper : box.Proper) (side : Fin 4) (faces : List CoordinateTriangle) :
    {window : Box // window.Proper} := by
  have bounds := cornerStep_bounds box proper side faces
  exact windowAtSide box (cornerStep box side faces) bounds.1 bounds.2.1 bounds.2.2.1 side

/-- An upper bound from a lower endpoint bounds the associated positive displacement. -/
private theorem lower_offset_lt {lower step value : Rational} (bound : value < lower + step) :
    value - lower < step := by
  calc
    value - lower < (lower + step) - lower := Arithmetic.sub_lt_sub_right_direct bound lower
    _ = step := by ring1

/-- A lower bound from an upper endpoint bounds the associated positive displacement. -/
private theorem upper_offset_lt {upper step value : Rational} (bound : upper - step < value) :
    upper - value < step := by
  calc
    upper - value < upper - (upper - step) := Arithmetic.sub_lt_sub_left_direct bound upper
    _ = step := by ring1

/-- Every strict corner-window point is strict in the parent and lies below twice its inward step. -/
private theorem windowAtSide_bounds (box : Box) (step : Rational) (positive : 0 < step)
    (smallX : step < box.xUpper - box.xLower) (smallY : step < box.yUpper - box.yLower)
    (side : Fin 4) (value : Canonical) :
    (windowAtSide box step positive smallX smallY side).val.StrictContains value →
      box.StrictContains value ∧ cornerGap box side value < step + step := by
  have horizontal := inward_offset_bounds positive smallX
  have vertical := inward_offset_bounds positive smallY
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
  · intro inside
    change box.xLower < value.re ∧ value.re < box.xLower + step ∧
      box.yLower < value.im ∧ value.im < box.yLower + step at inside
    refine ⟨⟨inside.1, inside.2.1.trans horizontal.2.1, inside.2.2.1,
      inside.2.2.2.trans vertical.2.1⟩, ?_⟩
    change (value.im - box.yLower) + (value.re - box.xLower) < step + step
    exact Arithmetic.add_lt_add_direct (lower_offset_lt inside.2.2.2) (lower_offset_lt inside.2.1)
  · intro inside
    change box.xUpper - step < value.re ∧ value.re < box.xUpper ∧
      box.yLower < value.im ∧ value.im < box.yLower + step at inside
    refine ⟨⟨horizontal.2.2.1.trans inside.1, inside.2.1, inside.2.2.1,
      inside.2.2.2.trans vertical.2.1⟩, ?_⟩
    change (box.xUpper - value.re) + (value.im - box.yLower) < step + step
    exact Arithmetic.add_lt_add_direct (upper_offset_lt inside.1) (lower_offset_lt inside.2.2.2)
  · intro inside
    change box.xUpper - step < value.re ∧ value.re < box.xUpper ∧
      box.yUpper - step < value.im ∧ value.im < box.yUpper at inside
    refine ⟨⟨horizontal.2.2.1.trans inside.1, inside.2.1, vertical.2.2.1.trans inside.2.2.1,
      inside.2.2.2⟩, ?_⟩
    change (box.yUpper - value.im) + (box.xUpper - value.re) < step + step
    exact Arithmetic.add_lt_add_direct (upper_offset_lt inside.2.2.1) (upper_offset_lt inside.1)
  · intro inside
    change box.xLower < value.re ∧ value.re < box.xLower + step ∧
      box.yUpper - step < value.im ∧ value.im < box.yUpper at inside
    refine ⟨⟨inside.1, inside.2.1.trans horizontal.2.1, vertical.2.2.1.trans inside.2.2.1,
      inside.2.2.2⟩, ?_⟩
    change (value.re - box.xLower) + (box.yUpper - value.im) < step + step
    exact Arithmetic.add_lt_add_direct (lower_offset_lt inside.2.1) (upper_offset_lt inside.2.2.1)

/-- Every strict point of the actual corner window is a strict parent point below the same finite floor. -/
theorem cornerWindow_bounds (box : Box) (proper : box.Proper) (side : Fin 4)
    (faces : List CoordinateTriangle) (value : Canonical)
    (inside : (cornerWindow box proper side faces).val.StrictContains value) :
    box.StrictContains value ∧ cornerGap box side value < cornerFloor box side faces := by
  have step := cornerStep_bounds box proper side faces
  have retained := windowAtSide_bounds box (cornerStep box side faces) step.1 step.2.1 step.2.2.1 side value inside
  exact ⟨retained.1, retained.2.trans step.2.2.2⟩

/-- The affine line through two actual rational vertices as a Hermitian form. -/
def edgeLineForm (first last : Canonical) : HermitianForm :=
  ⟨0, first.im - last.im, last.re - first.re, first.re * last.im - first.im * last.re⟩

/-- Evaluation of the actual edge form is its oriented determinant at the same point. -/
theorem edgeLineForm_eval (first last query : Canonical) :
    (edgeLineForm first last).eval query =
      positionDeterminant (displacement (point first) (point last)) (displacement (point first) (point query)) := by
  dsimp only [edgeLineForm, HermitianForm.eval, displacement, positionDeterminant, point]
  ring1

/-- A line form is nonzero whenever its two actual endpoints differ. -/
theorem edgeLineForm_nonzero {first last : Canonical} (different : first ≠ last) :
    ¬(edgeLineForm first last).IsZero := by
  intro zero
  have horizontal : last.re - first.re = 0 := zero.2.2.1
  have vertical : first.im - last.im = 0 := zero.2.1
  exact different (Canonical.ext (sub_zero_eq horizontal).symm (sub_zero_eq vertical))

/-- Select one actual supporting line, or the vertex-distance form for an entirely coincident face. -/
def faceBarrier (face : CoordinateTriangle) : HermitianForm :=
  if face.first = face.second then
    if face.first = face.third then distanceSqForm face.first else edgeLineForm face.first face.third
  else edgeLineForm face.first face.second

/-- Every retained face barrier is nonzero, including the entirely coincident face. -/
theorem faceBarrier_nonzero (face : CoordinateTriangle) : ¬(faceBarrier face).IsZero := by
  by_cases firstSecond : face.first = face.second
  · by_cases firstThird : face.first = face.third
    · rw [faceBarrier, ite_eq_left firstSecond, ite_eq_left firstThird]
      exact Purelib.Geometry.Projective.Hermitian.distanceSqForm_nonzero face.first
    · rw [faceBarrier, ite_eq_left firstSecond, ite_eq_right firstThird]
      exact edgeLineForm_nonzero firstThird
  · rw [faceBarrier, ite_eq_right firstSecond]
    exact edgeLineForm_nonzero firstSecond

/-- A retained barycentric point evaluates an edge line by its opposite coordinate weight. -/
private theorem edgeLineForm_eval_weights {query first second third : Canonical}
    (weights : LiesOnTriangle.Weights (point query) (point first) (point second) (point third)) :
    (edgeLineForm first second).eval query = weights.thirdWeight *
      positionDeterminant (displacement (point first) (point second)) (displacement (point first) (point third)) := by
  have horizontal := congrArg Point.x weights.readback
  have vertical := congrArg Point.y weights.readback
  change weights.firstWeight * first.re + weights.secondWeight * second.re + weights.thirdWeight * third.re =
    query.re at horizontal
  change weights.firstWeight * first.im + weights.secondWeight * second.im + weights.thirdWeight * third.im =
    query.im at vertical
  have firstWeight : weights.firstWeight = 1 - weights.secondWeight - weights.thirdWeight := by
    calc
      _ = (weights.firstWeight + weights.secondWeight + weights.thirdWeight) -
          weights.secondWeight - weights.thirdWeight := by ring1
      _ = _ := by rw [weights.normalized]
  rw [edgeLineForm_eval]
  dsimp only [displacement, positionDeterminant, point]
  calc
    _ = (second.re - first.re) *
          (weights.firstWeight * first.im + weights.secondWeight * second.im + weights.thirdWeight * third.im -
            first.im) -
        (weights.firstWeight * first.re + weights.secondWeight * second.re + weights.thirdWeight * third.re -
          first.re) * (second.im - first.im) :=
      congrArg₂ (fun x y : Rational => (second.re - first.re) * (x - first.im) -
        (y - first.re) * (second.im - first.im)) vertical.symm horizontal.symm
    _ = _ := by rw [firstWeight]; ring1

/-- Zero signed area gives the zero determinant of the same three ordered coordinates. -/
theorem determinant_zero_of_signed_area_zero (first second third : Canonical)
    (zero : coordinateTriangleArea first second third = 0) :
    positionDeterminant (displacement (point first) (point second)) (displacement (point first) (point third)) = 0 := by
  have area := signed_determinant first second third
  rw [zero] at area
  have scaled := congrArg (fun value : Rational => value * 2) area
  rw [Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)] at scaled
  calc
    _ = 0 * 2 := scaled.symm
    _ = 0 := by ring1

/-- A barycentric point of a triply coincident face is that same original coordinate. -/
private theorem weights_of_coincident {query vertex : Canonical}
    (weights : LiesOnTriangle.Weights (point query) (point vertex) (point vertex) (point vertex)) :
    query = vertex := by
  have horizontal := congrArg Point.x weights.readback
  have vertical := congrArg Point.y weights.readback
  change weights.firstWeight * vertex.re + weights.secondWeight * vertex.re + weights.thirdWeight * vertex.re =
    query.re at horizontal
  change weights.firstWeight * vertex.im + weights.secondWeight * vertex.im + weights.thirdWeight * vertex.im =
    query.im at vertical
  apply Canonical.ext
  · calc
      query.re = weights.firstWeight * vertex.re + weights.secondWeight * vertex.re +
          weights.thirdWeight * vertex.re := horizontal.symm
      _ = (weights.firstWeight + weights.secondWeight + weights.thirdWeight) * vertex.re := by ring1
      _ = vertex.re := by rw [weights.normalized]; ring1
  · calc
      query.im = weights.firstWeight * vertex.im + weights.secondWeight * vertex.im +
          weights.thirdWeight * vertex.im := vertical.symm
      _ = (weights.firstWeight + weights.secondWeight + weights.thirdWeight) * vertex.im := by ring1
      _ = vertex.im := by rw [weights.normalized]; ring1

/-- A point of a zero-area face lies on that face's actual nonzero barrier. -/
theorem faceBarrier_zero_of_area_zero {query : Canonical} (face : CoordinateTriangle)
    (weights : LiesOnTriangle.Weights (point query) (point face.first) (point face.second) (point face.third))
    (zero : coordinateTriangleArea face.first face.second face.third = 0) : (faceBarrier face).eval query = 0 := by
  by_cases firstSecond : face.first = face.second
  · by_cases firstThird : face.first = face.third
    · have sameWeights : LiesOnTriangle.Weights (point query) (point face.first)
          (point face.first) (point face.first) := by
        simpa only [← firstSecond, ← firstThird] using weights
      have querySame := weights_of_coincident sameWeights
      rw [faceBarrier, ite_eq_left firstSecond, ite_eq_left firstThird,
        Purelib.Geometry.Projective.Hermitian.eval_distanceSqForm, querySame,
        Purelib.Data.Gaussian.Basic.sub_self, Purelib.Data.Gaussian.Norm.Basic.normSq_zero]
    · have swapped : LiesOnTriangle.Weights (point query) (point face.first)
          (point face.third) (point face.second) :=
        ⟨weights.firstWeight, weights.thirdWeight, weights.secondWeight,
          weights.firstNonnegative, weights.thirdNonnegative, weights.secondNonnegative,
          (show weights.firstWeight + weights.thirdWeight + weights.secondWeight =
            weights.firstWeight + weights.secondWeight + weights.thirdWeight by ring1).trans weights.normalized,
          (show Affine.affineCombinationThree weights.firstWeight (point face.first)
              weights.thirdWeight (point face.third) weights.secondWeight (point face.second) =
            Affine.affineCombinationThree weights.firstWeight (point face.first)
              weights.secondWeight (point face.second) weights.thirdWeight (point face.third) by
            apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1).trans weights.readback⟩
      have determinantZero : positionDeterminant (displacement (point face.first) (point face.third))
          (displacement (point face.first) (point face.second)) = 0 := by
        rw [← firstSecond]
        dsimp only [displacement, positionDeterminant, point]
        ring1
      rw [faceBarrier, ite_eq_left firstSecond, ite_eq_right firstThird,
        edgeLineForm_eval_weights swapped, determinantZero]
      ring1
  · have determinantZero := determinant_zero_of_signed_area_zero face.first face.second face.third zero
    rw [faceBarrier, ite_eq_right firstSecond, edgeLineForm_eval_weights weights, determinantZero]
    ring1

/-- Locate a nonzero-area inside cut face incident to the original corner.

The actual finite barrier list and proper corner window feed the existing
cached avoidance search. Its retained sample avoids each actual face's
nonzero barrier, including the distance guard for coincident faces. The
selected original cut occurrence keeps the search cache, list split, and
sample weights; no adjacency or edge-recovery claim is made.
-/
def LineSequence.locate_corner_nondegenerate (box : Box) (proper : box.Proper)
    {original : CoordinateTriangle} {faces : List CoordinateTriangle} (previous : Refinement original faces)
    (work : LineSequence (boxLines box) faces)
    (corners : ∀ i : Fin 4, FaceContains original (point (Corners.sideStart box i))) (side : Fin 4) :
    (Σ sample : Purelib.Geometry.Projective.Hermitian.Box.Sample (work.leaves.map faceBarrier)
        (cornerWindow box proper side work.leaves).val,
      {selected : Location sample.point work.leaves //
        (box.Contains selected.parent.first ∧ box.Contains selected.parent.second ∧
          box.Contains selected.parent.third) ∧ VertexAt selected.parent (Corners.sideStart box side) ∧
        coordinateTriangleArea selected.parent.first selected.parent.second selected.parent.third ≠ 0}) := by
  let window := cornerWindow box proper side work.leaves
  let barriers := work.leaves.map faceBarrier
  let sample := Purelib.Geometry.Projective.Hermitian.Box.sampleAvoidingForms barriers window.val window.property
  have sampleBounds := cornerWindow_bounds box proper side work.leaves sample.point sample.inside
  let found := work.locate_strict box proper previous corners sample.point sampleBounds.1
  have member : found.val.parent ∈ work.leaves :=
    Eq.mpr (congrArg (fun list => found.val.parent ∈ list) found.val.split_eq)
      (Membership.mem_append.mpr (.inr (List.Mem.head _)))
  have corner := corner_vertex_of_near member found.property sample.point found.val.weights.contains sampleBounds.2
  have barrierMember : faceBarrier found.val.parent ∈ barriers :=
    Map.mem_map_of_mem (f := faceBarrier) member
  have avoided := sample.regular (faceBarrier found.val.parent) barrierMember (faceBarrier_nonzero found.val.parent)
  have nonzero : coordinateTriangleArea found.val.parent.first found.val.parent.second found.val.parent.third ≠ 0 := by
    intro zero
    exact avoided (faceBarrier_zero_of_area_zero found.val.parent found.val.weights zero)
  exact ⟨sample, found.val, found.property, corner, nonzero⟩

/-- Choose the two original cyclic neighbours of a literal face vertex.

The decision inspects the face's three actual coordinates in order and
returns a cyclic presentation of the same face. Repeated coordinates and
ties use the first matching occurrence.
-/
def CyclicFace.fromVertex (face : CoordinateTriangle) (vertex : Canonical) (atFace : VertexAt face vertex) :
    {neighbors : Canonical × Canonical // CyclicFace face vertex neighbors.1 neighbors.2} := by
  cases face with
  | mk first second third =>
      if h : first = vertex then
        exact ⟨(second, third), .inl (by cases h; rfl)⟩
      else if h' : second = vertex then
        exact ⟨(third, first), .inr (.inr (by cases h'; rfl))⟩
      else if h'' : third = vertex then
        exact ⟨(first, second), .inr (.inl (by cases h''; rfl))⟩
      else
        change first = vertex ∨ second = vertex ∨ third = vertex at atFace
        exact (atFace.elim h (fun rest => rest.elim h' h'')).elim

/-- Nonzero area makes all three original cyclic vertex coordinates distinct. -/
theorem CyclicFace.nonzero_distinct {face : CoordinateTriangle} {a b c : Canonical}
    (cycle : CyclicFace face a b c)
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  constructor
  · intro equal
    apply nonzero
    rw [cycle.area, equal]
    dsimp only [coordinateTriangleArea]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  constructor
  · intro equal
    apply nonzero
    rw [cycle.area, equal]
    dsimp only [coordinateTriangleArea]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · intro equal
    apply nonzero
    rw [cycle.area, equal]
    dsimp only [coordinateTriangleArea]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- Retain both directed corner-edge occurrences of one actual selected face.

Both edge locations reuse the selected occurrence's exact prefix, face and
suffix. They are the outgoing and incoming cyclic edges of the same literal
corner; no opposite neighbouring occurrence is asserted.
-/
def Location.cornerEdges {query : Canonical} {faces : List CoordinateTriangle}
    (selected : Location query faces) (vertex : Canonical) (atFace : VertexAt selected.parent vertex) :
    (Σ neighbors : {pair : Canonical × Canonical // CyclicFace selected.parent vertex pair.1 pair.2},
      EdgeLocation vertex neighbors.val.1 faces × EdgeLocation neighbors.val.2 vertex faces) := by
  let neighbors := CyclicFace.fromVertex selected.parent vertex atFace
  exact ⟨neighbors,
    ⟨selected.before, selected.parent, selected.after, selected.split_eq, neighbors.val.2, neighbors.property⟩,
    ⟨selected.before, selected.parent, selected.after, selected.split_eq, neighbors.val.1,
      neighbors.property.rotate.rotate⟩⟩

/-- Both retained corner edges preserve the same selected face, prefix and suffix. -/
theorem Location.cornerEdges_same {query : Canonical} {faces : List CoordinateTriangle}
    (selected : Location query faces) (vertex : Canonical) (atFace : VertexAt selected.parent vertex) :
    let edges := selected.cornerEdges vertex atFace
    edges.2.1.face = selected.parent ∧ edges.2.2.face = selected.parent ∧
      edges.2.1.before = selected.before ∧ edges.2.2.before = selected.before ∧
      edges.2.1.after = selected.after ∧ edges.2.2.after = selected.after := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option genInjectivity false in
/-- Search results for the opposite of one particular original directed edge occurrence.

An earlier match is indexed by the selected occurrence's actual prefix;
a later match is indexed by its actual suffix and retains the prefix's
rejection. Absence records both finite rejections and does not assert any
geometric boundary or global impossibility.
-/
inductive EdgeLocation.OppositeSearch {first last : Canonical} {faces : List CoordinateTriangle}
    (selected : EdgeLocation first last faces) where
  /-- The first opposite occurrence is in the original prefix. -/
  | earlier (other : EdgeLocation last first selected.before)
  /-- No prefix occurrence matches, and the first suffix occurrence does. -/
  | later (noBefore : ∀ face ∈ selected.before, ∀ opposite, ¬ CyclicFace face last first opposite)
      (other : EdgeLocation last first selected.after)
  /-- Neither the original prefix nor suffix has an opposite occurrence. -/
  | absent (noBefore : ∀ face ∈ selected.before, ∀ opposite, ¬ CyclicFace face last first opposite)
      (noAfter : ∀ face ∈ selected.after, ∀ opposite, ¬ CyclicFace face last first opposite)

constructive_injectivity EdgeLocation.OppositeSearch

/-- Search the selected occurrence's original prefix and then its original suffix once each. -/
def EdgeLocation.searchOpposite {first last : Canonical} {faces : List CoordinateTriangle}
    (selected : EdgeLocation first last faces) : selected.OppositeSearch :=
  match locateEdge last first selected.before with
  | .found other => .earlier other
  | .absent noBefore =>
      match locateEdge last first selected.after with
      | .found other => .later noBefore other
      | .absent noAfter => .absent noBefore noAfter

/-- An earlier opposite occurrence and the same selected edge form an actual ordered edge pair. -/
def EdgeLocation.earlierPair {first last : Canonical} {faces : List CoordinateTriangle}
    (selected : EdgeLocation first last faces) (other : EdgeLocation last first selected.before) :
    EdgePair first last faces := by
  have split : faces = other.before ++ (other.face :: (other.after ++ selected.face :: selected.after)) := by
    calc
      faces = selected.before ++ selected.face :: selected.after := selected.split_eq
      _ = (other.before ++ other.face :: other.after) ++ selected.face :: selected.after :=
        congrArg (fun front => front ++ selected.face :: selected.after) other.split_eq
      _ = _ := List.append_assoc other.before (other.face :: other.after)
        (selected.face :: selected.after)
  let left : EdgeLocation last first faces :=
    ⟨other.before, other.face, other.after ++ selected.face :: selected.after, split, other.opposite, other.cycle⟩
  let right : EdgeLocation first last left.after :=
    ⟨other.after, selected.face, selected.after, rfl, selected.opposite, selected.cycle⟩
  exact ⟨left, right⟩

/-- A later opposite occurrence and the same selected edge form an actual ordered edge pair. -/
def EdgeLocation.laterPair {first last : Canonical} {faces : List CoordinateTriangle}
    (selected : EdgeLocation first last faces) (other : EdgeLocation last first selected.after) :
    EdgePair last first faces := ⟨selected, other⟩

end Purelib.Geometry.Triangles.BoxRefinement
