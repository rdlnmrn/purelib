module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Winding.Affine.Surface
import Purelib.Geometry.Surfaces.Triangulation.Turning.Winding.Affine.Corner
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.Directions
import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
import Purelib.Topology.Surface.Triangulation.Boundary
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Data.List.Filter
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation

/-! # Exterior turns on the subdivided sides of an affine triangle -/

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.AffineRays

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Gaussian.Path.Segment
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {points : Fin vertexCount → Point Rational} {saved : AffineRays points 1 owner}
  {surface : Manifold gluing orders}

/-- The displacement from the start to the finish of an original directed boundary occurrence. -/
@[expose] public def boundaryVelocity (points : Fin vertexCount → Point Rational) (cell : Fin owner.boundary.length) :
    Pair Rational 1 :=
  edgeVelocity points (owner.boundary[cell.val]'cell.isLt).start (owner.boundary[cell.val]'cell.isLt).finish

/-- The exact incidence corner of a boundary occurrence reads that same directed displacement. -/
public theorem boundaryVelocity_corner (points : Fin vertexCount → Point Rational) (checked : Incidence gluing)
    (cell : Fin owner.boundary.length) :
    let corner := checked.corner (.boundary cell)
    boundaryVelocity points cell = edgeVelocity points corner.vertex corner.next.vertex :=
  (congrArg (fun edge : Stokes.OrientedEdge vertexCount => edgeVelocity (parameter := 1) points edge.start edge.finish)
    (checked.corner_edge (.boundary cell))).symm

namespace LinkReadings

/-- The end of a boundary occurrence and the start of its successor are the same checked boundary vertex. -/
private theorem exteriorVertex (surface : Manifold gluing orders) (cell : Fin owner.boundary.length) :
    surface.boundaryStart (surface.nextBoundary cell) = surface.boundaryFinish cell :=
  surface.boundaryStart_outgoing (surface.boundaryFinish cell)

/-- The actual exterior scan uses the displacement of its original incoming boundary occurrence. -/
public theorem incomingVelocity_exteriorLink (points : Fin vertexCount → Point Rational)
    (surface : Manifold gluing orders) (cell : Fin owner.boundary.length) :
    incomingVelocity points (exteriorLink surface cell) = boundaryVelocity points cell := by
  change -edgeVelocity points (surface.links (surface.boundaryStart (surface.nextBoundary cell)).val).first.vertex
    (surface.links (surface.boundaryStart (surface.nextBoundary cell)).val).first.previous.vertex = _
  rw [exteriorVertex surface cell, surface.boundaryFinish_first, Corner.previous_next]
  let corner := surface.incidence.corner (.boundary cell)
  let velocity := fun edge : Stokes.OrientedEdge vertexCount =>
    edgeVelocity (parameter := 1) points edge.start edge.finish
  have reversible : -edgeVelocity (parameter := 1) points corner.next.vertex corner.vertex = velocity corner.edge := by
    apply Pair.ext
    · change -((points corner.vertex).x - (points corner.next.vertex).x) =
        (points corner.next.vertex).x - (points corner.vertex).x
      ring1
    · change -((points corner.vertex).y - (points corner.next.vertex).y) =
        (points corner.next.vertex).y - (points corner.vertex).y
      ring1
  exact reversible.trans (boundaryVelocity_corner points surface.incidence cell).symm

/-- The actual exterior scan uses the displacement of the original checked successor occurrence. -/
public theorem outgoingVelocity_exteriorLink (points : Fin vertexCount → Point Rational)
    (surface : Manifold gluing orders) (cell : Fin owner.boundary.length) :
    outgoingVelocity points (exteriorLink surface cell) = boundaryVelocity points (surface.nextBoundary cell) := by
  change edgeVelocity points (surface.links (surface.boundaryStart (surface.nextBoundary cell)).val).last.vertex
    (surface.links (surface.boundaryStart (surface.nextBoundary cell)).val).last.next.vertex = _
  rw [exteriorVertex surface cell, surface.boundaryFinish_last]
  exact (boundaryVelocity_corner points surface.incidence (surface.nextBoundary cell)).symm

/-- A positive multiple of the original raw ray has that same normalized direction in the scan. -/
private theorem scaled_direction (actual reference : Pair Rational 1) (factor : Rational) (positive : 0 < factor)
    (nonzero : reference ≠ 0) (scale : actual = Pair.scale factor reference) :
    ∃ actualNonzero : actual ≠ 0, Direction.ofPair actual actualNonzero = Direction.ofPair reference nonzero := by
  cases scale
  exact ⟨Direction.scale_nonzero factor positive reference nonzero,
    Direction.ofPair_scale factor positive reference nonzero⟩

/-- A retained step between two fragments of one directed side has zero exterior turn.

The two original boundary occurrences may have different lengths. Their
positive scale readbacks identify both endpoints of the actual affine
connector with the same normalized reference ray.
-/
public theorem exteriorTurn_same_side (readings : LinkReadings saved surface) (accepted : readings.Accepted)
    (positive : (0 : Rational) < 1) (cell : Fin owner.boundary.length)
    (reference : Pair Rational 1) (nonzero : reference ≠ 0)
    (firstScale lastScale : Rational) (firstPositive : 0 < firstScale) (lastPositive : 0 < lastScale)
    (first_eq : boundaryVelocity points cell = Pair.scale firstScale reference)
    (last_eq : boundaryVelocity points (surface.nextBoundary cell) = Pair.scale lastScale reference) :
    readings.exteriorTurn positive cell = Lifted.zero positive := by
  let first : Pair Rational 1 := incomingVelocity points (exteriorLink surface cell)
  let last : Pair Rational 1 := outgoingVelocity points (exteriorLink surface cell)
  let scan := readings.exteriorScan accepted positive cell
  have firstRead := (incomingVelocity_exteriorLink points surface cell).trans first_eq
  have lastRead := (outgoingVelocity_exteriorLink points surface cell).trans last_eq
  rcases scaled_direction first reference firstScale firstPositive nonzero firstRead with ⟨firstNonzero, firstDir⟩
  rcases scaled_direction last reference lastScale lastPositive nonzero lastRead with ⟨lastNonzero, lastDir⟩
  have endpoints := Comparison.raySegment_directions first last firstNonzero lastNonzero scan
  let start : Canonical := ⟨first.re, first.im⟩
  let finish : Canonical := ⟨last.re, last.im⟩
  exact (readings.exteriorTurn_eq_scan accepted positive cell).trans
    (Comparison.turn_of_affine_straight start finish (coordinate_real start finish) (coordinate_imaginary start finish)
      (coordinate_parameters start finish).1 (coordinate_parameters start finish).2 scan
      (endpoints.2.trans (lastDir.trans (firstDir.symm.trans endpoints.1.symm))))

/-- A retained step between positively oriented reference sides has their exact normalized corner turn.

The signed determinant selects the strictly positive affine scan. The
two positive factors cancel independently in the direction readbacks, so
the result is the full lifted turn between the original reference rays.
-/
public theorem exteriorTurn_of_positive_corner (readings : LinkReadings saved surface) (accepted : readings.Accepted)
    (positive : (0 : Rational) < 1) (cell : Fin owner.boundary.length)
    (firstRay lastRay : Pair Rational 1) (firstNonzero : firstRay ≠ 0) (lastNonzero : lastRay ≠ 0)
    (oriented : 0 < firstRay.re * lastRay.im - firstRay.im * lastRay.re)
    (firstScale lastScale : Rational) (firstPositive : 0 < firstScale) (lastPositive : 0 < lastScale)
    (first_eq : boundaryVelocity points cell = Pair.scale firstScale firstRay)
    (last_eq : boundaryVelocity points (surface.nextBoundary cell) = Pair.scale lastScale lastRay) :
    readings.exteriorTurn positive cell = Lifted.positiveTurn positive
      (Direction.multiply positive (Direction.ofPair firstRay firstNonzero).conjugate
        (Direction.ofPair lastRay lastNonzero)) := by
  let first : Pair Rational 1 := incomingVelocity points (exteriorLink surface cell)
  let last : Pair Rational 1 := outgoingVelocity points (exteriorLink surface cell)
  let scan := readings.exteriorScan accepted positive cell
  have firstRead := (incomingVelocity_exteriorLink points surface cell).trans first_eq
  have lastRead := (outgoingVelocity_exteriorLink points surface cell).trans last_eq
  rcases scaled_direction first firstRay firstScale firstPositive firstNonzero firstRead with ⟨firstActual, firstDir⟩
  rcases scaled_direction last lastRay lastScale lastPositive lastNonzero lastRead with ⟨lastActual, lastDir⟩
  have proper : 0 < first.re * last.im - first.im * last.re := by
    rw [show first = Pair.scale firstScale firstRay from firstRead,
      show last = Pair.scale lastScale lastRay from lastRead]
    dsimp only [Pair.scale]
    rw [show firstScale * firstRay.re * (lastScale * lastRay.im) -
        firstScale * firstRay.im * (lastScale * lastRay.re) =
        (firstScale * lastScale) * (firstRay.re * lastRay.im - firstRay.im * lastRay.re) by ring1]
    exact Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct firstPositive lastPositive) oriented
  have endpoints := Comparison.raySegment_directions first last firstActual lastActual scan
  let start : Canonical := ⟨first.re, first.im⟩
  let finish : Canonical := ⟨last.re, last.im⟩
  have turn := Comparison.turn_of_affine _ start finish (coordinate_real start finish)
    (coordinate_imaginary start finish) (coordinate_parameters start finish).1
    (coordinate_parameters start finish).2 scan proper
  apply (readings.exteriorTurn_eq_scan accepted positive cell).trans (turn.trans ?_)
  rw [endpoints.1.trans firstDir, endpoints.2.trans lastDir]

end LinkReadings

/-- The three original counterclockwise vertices of the affine unit triangle. -/
@[expose] public def unitTriangleVertex (position : Fin 3) : Point Rational :=
  ⟨if position = 1 then 1 else 0, if position = 2 then 1 else 0⟩

/-- The actual directed side from a unit triangle vertex to its original cyclic successor. -/
@[expose] public def unitTriangleSide (position : Fin 3) : Pair Rational 1 :=
  edgeVelocity unitTriangleVertex position (Corner.nextPosition position)

/-- Each original directed unit triangle side is nonzero. -/
public theorem unitTriangleSide_nonzero : ∀ position, unitTriangleSide position ≠ 0 := by decide +kernel

/-- Each original directed unit triangle side turns strictly positively onto its cyclic successor. -/
public theorem unitTriangleSide_oriented : ∀ position,
    let first := unitTriangleSide position
    let last := unitTriangleSide (Corner.nextPosition position)
    0 < first.re * last.im - first.im * last.re := by decide +kernel

/-- The exact exterior lift from one unit triangle side to its cyclic successor. -/
public def unitTriangleTurn (positive : (0 : Rational) < 1) (position : Fin 3) : Lifted 1 :=
  let first := Direction.ofPair (unitTriangleSide position) (unitTriangleSide_nonzero position)
  let next := Corner.nextPosition position
  let last := Direction.ofPair (unitTriangleSide next) (unitTriangleSide_nonzero next)
  Lifted.positiveTurn positive (Direction.multiply positive first.conjugate last)

/-- The three original unit triangle corners give one full turn, including the signed branch carry. -/
public theorem unitTriangleTurn_sum (positive : (0 : Rational) < 1) :
    Lifted.sum positive (unitTriangleTurn positive) [0, 1, 2] = Lifted.fullTurn positive := by
  change Lifted.sum (by decide +kernel : (0 : Rational) < 1)
    (unitTriangleTurn (by decide +kernel)) [0, 1, 2] = Lifted.fullTurn (by decide +kernel)
  apply Lifted.ext
  · apply Direction.ext
    apply Pair.ext <;> decide +kernel
  · decide +kernel

namespace LinkReadings

/-- A retained positive side change pays the exact original unit triangle corner. -/
public theorem exteriorTurn_unitTriangle (readings : LinkReadings saved surface) (accepted : readings.Accepted)
    (positive : (0 : Rational) < 1) (cell : Fin owner.boundary.length) (side : Fin 3)
    (firstScale lastScale : Rational) (firstPositive : 0 < firstScale) (lastPositive : 0 < lastScale)
    (first_eq : boundaryVelocity points cell = Pair.scale firstScale (unitTriangleSide side))
    (last_eq : boundaryVelocity points (surface.nextBoundary cell) =
      Pair.scale lastScale (unitTriangleSide (Corner.nextPosition side))) :
    readings.exteriorTurn positive cell = unitTriangleTurn positive side :=
  readings.exteriorTurn_of_positive_corner accepted positive cell (unitTriangleSide side)
    (unitTriangleSide (Corner.nextPosition side)) (unitTriangleSide_nonzero side)
    (unitTriangleSide_nonzero (Corner.nextPosition side)) (unitTriangleSide_oriented side)
    firstScale lastScale firstPositive lastPositive first_eq last_eq

/-- Decide membership using the exact bounded position of each retained boundary occurrence. -/
private def decideCornerMember (cell : Fin owner.boundary.length) :
    (cells : List (Fin owner.boundary.length)) → Decidable (cell ∈ cells)
  | [] => .isFalse List.not_mem_nil
  | head :: tail =>
    match Nat.decEq cell.val head.val, decideCornerMember cell tail with
    | .isTrue same, _ => .isTrue ((Fin.ext same).symm ▸ List.Mem.head tail)
    | .isFalse _, .isTrue member => .isTrue (List.Mem.tail head member)
    | .isFalse different, .isFalse absent => .isFalse (fun member => by
        cases member with
        | head => exact different rfl
        | tail _ found => exact absent found)

/-- One paid occurrence at each unit triangle corner and straight remaining steps give Euler one.

The original retained boundary components exhaust every boundary
occurrence once. The three distinct selected occurrences contribute
their full exact lifts. Every other retained occurrence contributes zero.
-/
public theorem euler_of_unitTriangle_boundary (readings : LinkReadings saved surface)
    (accepted : readings.Accepted) (positive : (0 : Rational) < 1)
    (boundary : BoundaryComponents surface) (corner : Fin 3 → Fin owner.boundary.length)
    (distinct : Function.Injective corner)
    (corners : ∀ side, readings.exteriorTurn positive (corner side) = unitTriangleTurn positive side)
    (straight : ∀ cell, (∀ side, corner side ≠ cell) → readings.exteriorTurn positive cell = Lifted.zero positive) :
    owner.eulerCharacteristic = 1 := by
  let all := boundary.decomposition.components.flatMap fun component => component.nodes
  let kept := List.ofFn corner
  let membership (cell : Fin owner.boundary.length) : Decidable (cell ∈ kept) := decideCornerMember cell kept
  let remaining := all.filter fun cell => decide (cell ∉ kept)
  let turn := readings.exteriorTurn positive
  have unique : (kept ++ remaining).Nodup :=
    Nodup.nodup_append (OfFn.Nodup.nodup_ofFn_of_injective distinct) (Nodup.filter _ boundary.unique) (by
      intro first firstMember last lastMember same
      exact (of_decide_eq_true (Filter.mem_filter.mp lastMember).2 : last ∉ kept) (same ▸ firstMember))
  have order : List.Perm all (kept ++ remaining) := Permutation.of_nodup_mem_iff boundary.unique unique (by
    intro cell
    constructor
    · intro member
      by_cases selected : cell ∈ kept
      · exact Membership.mem_append.mpr (.inl selected)
      · exact Membership.mem_append.mpr (.inr (Filter.mem_filter.mpr ⟨member, decide_eq_true selected⟩))
    · intro _
      exact boundary.exhaustive cell)
  have onlyCorners : Lifted.sum positive turn kept = Lifted.fullTurn positive := by
    have values : kept = ([0, 1, 2] : List (Fin 3)).map corner := by rfl
    rw [values, Lifted.sum_map]
    exact (Lifted.sum_congr positive _ _ _ (fun side _ => corners side)).trans (unitTriangleTurn_sum positive)
  have noOther : Lifted.sum positive turn remaining = Lifted.zero positive :=
    (Lifted.sum_congr positive remaining turn (fun _ => Lifted.zero positive) (by
      intro cell member
      have unselected : cell ∉ kept := of_decide_eq_true (Filter.mem_filter.mp member).2
      exact straight cell (fun side same => unselected (OfFn.Basic.mem_ofFn.mpr ⟨side, same⟩)))).trans
        (Lifted.sum_zero positive _)
  have full : Lifted.sum positive turn all = Lifted.fullTurn positive := by
    apply (Lifted.sum_permutation positive turn order).trans
    rw [Lifted.sum_append, onlyCorners, noOther, Lifted.compose_zero]
  exact congrArg Lifted.winding ((readings.exteriorWinding accepted positive boundary).symm.trans full)

end LinkReadings

end Purelib.Geometry.Surfaces.Triangulation.Turning.AffineRays
