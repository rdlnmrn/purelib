module

public import Purelib.Examples.Geometry.Polytope.Cube.Diagonal
-- Reduce the exact original and alternate fan certificates and the selected diagonal indices.
import Purelib.Examples.Geometry.Polytope.Cube
-- Reduce the finite selected corner banks and their generated occurrence matching.
import Purelib.Geometry.Space.Polytope.Boundary
import Purelib.Geometry.Surfaces.Triangulation.EdgeSplit.Interior.Diagonal
import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Diagonal
-- Reduce the computed exact diagonal requests in the finite cube comparison.
import Purelib.Geometry.Space.Polytope.Diagonal.Crossing

/-! # Common subdivision of the cube's two lower-square diagonals -/

namespace Purelib.Examples.Geometry.Polytope.Cube.Diagonal

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space.Polytope
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.EdgeSplit (Interior)
open Purelib.Geometry.Plane (Point)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
  (childFace children diagonalChildOrder diagonal_children faces_child ofEdge orders)
open Purelib.Topology.Surface.Triangulation.Insertion (newVertex)
open Purelib.Geometry.Surfaces.Triangulation.Turning (Expression)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon

/-- Compute the shared strict crossing from the checked original lower square. -/
private def crossing :=
  (Cube.body.facets 0).diagonalSegments (positions := Cube.body.positions)
    (source := Cube.body.triangulation) (target := body.triangulation)
    (Cube.valid 0) 1 (by decide +kernel) Cube.prepared.charts prepared.charts
    (Cube.prepared.surface.incidence.corner (.interior sourceDiagonal false))
    (prepared.surface.incidence.corner (.interior targetDiagonal false))
    ((Cube.prepared.surface.incidence.corner_edge (.interior sourceDiagonal false)).trans (by rfl))
    ((prepared.surface.incidence.corner_edge (.interior targetDiagonal false)).trans (by rfl))

/-- Retain the computed interior request in the original diagonal's forward chart. -/
private def sourceMidpoint : Interior.Segment (Spatial.inputs Cube.prepared.charts)
    Cube.prepared.surface.incidence sourceDiagonal :=
  crossing.val.1

/-- Retain the computed interior request in the alternate diagonal's forward chart. -/
private def targetMidpoint : Interior.Segment (Spatial.inputs prepared.charts)
    prepared.surface.incidence targetDiagonal :=
  crossing.val.2

/-- Subdivide both actual incident triangles at the original diagonal's midpoint. -/
private def sourceSplit := Interior.ofSegment Cube.prepared.realization.bank
  Cube.prepared.surface.incidence sourceDiagonal sourceMidpoint

/-- Subdivide both actual incident triangles at the alternate diagonal's midpoint. -/
private def targetSplit := Interior.ofSegment prepared.realization.bank
  prepared.surface.incidence targetDiagonal targetMidpoint

/-- Evaluate the original split's actual ordered contribution in its inherited cube metric. -/
private def sourceContribution (vertex : Fin 9) : Lifted 1 :=
  (Expression.vertexContribution (realization := (sourceSplit.realization Cube.prepared.realization).bank)
    (orders := orders Cube.prepared.surface.incidence Cube.prepared.orders sourceDiagonal) vertex).evaluate
    (sourceSplit.commonParameter Cube.common)

/-- Evaluate the alternate split's actual ordered contribution in its inherited cube metric. -/
private def targetContribution (vertex : Fin 9) : Lifted 1 :=
  (Expression.vertexContribution (realization := (targetSplit.realization prepared.realization).bank)
    (orders := orders prepared.surface.incidence prepared.orders targetDiagonal) vertex).evaluate
    (targetSplit.commonParameter common)

/-- The actual ordered lifted turns at the shared center from both subdivided cube banks. -/
public def centerTurns : Lifted 1 × Lifted 1 :=
  ⟨sourceContribution (newVertex 8), targetContribution (newVertex 8)⟩

/-- The face tables produced by the two actual indexed midpoint subdivisions. -/
public def subdivisionFaces : (Fin 14 → Stokes.OrientedTriangle 9) × (Fin 14 → Stokes.OrientedTriangle 9) :=
  ⟨(ofEdge Cube.prepared.surface.incidence sourceDiagonal).faces,
    (ofEdge prepared.surface.incidence targetDiagonal).faces⟩

/-- Rotate the four subdivided lower faces and retain the ten untouched face indices. -/
private def faceMatch : Bijection 14 14 where
  forward face := if child : face.val < 4 then
    let position := diagonalChildOrder.forward ⟨face.val, child⟩
    ⟨position.val, Nat.lt_trans position.isLt (by decide)⟩
    else face
  backward face := if child : face.val < 4 then
    let position := diagonalChildOrder.backward ⟨face.val, child⟩
    ⟨position.val, Nat.lt_trans position.isLt (by decide)⟩
    else face
  forward_backward := by decide +kernel
  backward_forward := by decide +kernel

/-- Compare the exact label triples of the original and cyclically shifted common children. -/
private theorem triangle_eq_of_labels {source target : Stokes.OrientedTriangle 9}
    (labels : [source.first, source.second, source.third] = [target.first, target.second, target.third]) :
    source = target := by
  cases source
  cases target
  obtain ⟨first, tail⟩ := List.cons.inj labels
  obtain ⟨second, last⟩ := List.cons.inj tail
  have third := (List.cons.inj last).1
  cases first
  cases second
  cases third
  rfl

/-- The source child records the same target triangle with the original cyclic starting corner. -/
private theorem subdivisionFace_eq (face : Fin 14) :
    let target := subdivisionFaces.2 (faceMatch.forward face)
    subdivisionFaces.1 face =
      if face.val < 4 then
        if face.val % 2 = 0 then target.cycle.cycle else target.cycle
      else target := by
  dsimp only
  let source := Cube.prepared.surface.incidence
  let target := prepared.surface.incidence
  by_cases child : face.val < 4
  · rewrite [ite_eq_left child]
    let position : Fin 4 := ⟨face.val, child⟩
    have sourceIndex : childFace source sourceDiagonal position = face := Fin.ext rfl
    have targetIndex : childFace target targetDiagonal (diagonalChildOrder.forward position) =
        faceMatch.forward face := by
      dsimp only [faceMatch]
      rewrite [dite_eq_left child]
      exact Fin.ext rfl
    have sourceRead : subdivisionFaces.1 face = children source sourceDiagonal position :=
      (congrArg subdivisionFaces.1 sourceIndex.symm).trans (faces_child source sourceDiagonal position)
    have targetRead : subdivisionFaces.2 (faceMatch.forward face) =
        children target targetDiagonal (diagonalChildOrder.forward position) :=
      (congrArg subdivisionFaces.2 targetIndex.symm).trans
        (faces_child target targetDiagonal (diagonalChildOrder.forward position))
    rewrite [sourceRead, targetRead]
    have first := target.corner_edge (.interior targetDiagonal false)
    have second := source.corner_edge (.interior sourceDiagonal false)
    have targetStart : (target.corner (.interior targetDiagonal false)).vertex = 1 :=
      congrArg Stokes.OrientedEdge.start first
    have targetFinish : (target.corner (.interior targetDiagonal false)).next.vertex = 2 :=
      congrArg Stokes.OrientedEdge.finish first
    have sourceStart : (source.corner (.interior sourceDiagonal false)).vertex = 3 :=
      congrArg Stokes.OrientedEdge.start second
    have sourceFinish : (source.corner (.interior sourceDiagonal false)).next.vertex = 0 :=
      congrArg Stokes.OrientedEdge.finish second
    have targetFirst : (target.corner (.interior targetDiagonal true)).previous.vertex = 0 := Fin.ext rfl
    have sourceSecond : (source.corner (.interior sourceDiagonal false)).previous.vertex = 2 := Fin.ext rfl
    have targetThird : (target.corner (.interior targetDiagonal false)).previous.vertex = 3 := Fin.ext rfl
    have sourceFourth : (source.corner (.interior sourceDiagonal true)).previous.vertex = 1 := Fin.ext rfl
    have matched := diagonal_children source target sourceDiagonal targetDiagonal
      (targetFirst.trans sourceFinish.symm) (targetFinish.trans sourceSecond.symm)
      (targetThird.trans sourceStart.symm) (targetStart.trans sourceFourth.symm) position
    exact matched
  · rewrite [ite_eq_right child]
    apply triangle_eq_of_labels
    have retained : ∀ index : Fin 14, 4 ≤ index.val →
        let source := subdivisionFaces.1 index
        let target := subdivisionFaces.2 (faceMatch.forward index)
        [source.first, source.second, source.third] = [target.first, target.second, target.third] := by decide +kernel
    exact retained face (Nat.le_of_not_lt child)

/-- Both actual subdivisions have the same oriented triangles up to face and corner reindexing.

The matching rotates the four leaves on the flipped square. The other ten
original triangles retain their same indices in both subdivided banks.
-/
public theorem subdivision_faces :
    ∃ pairing : Bijection 14 14, ∀ face,
      let source := subdivisionFaces.1 face
      let target := subdivisionFaces.2 (pairing.forward face)
      let vertices := [source.first, source.second, source.third]
      vertices = [target.first, target.second, target.third] ∨
        vertices = [target.second, target.third, target.first] ∨
        vertices = [target.third, target.first, target.second] := by
  refine ⟨faceMatch, fun face => ?_⟩
  dsimp only
  rewrite [subdivisionFace_eq face]
  by_cases child : face.val < 4
  · rewrite [ite_eq_left child]
    by_cases twice : face.val % 2 = 0
    · rewrite [ite_eq_left twice]
      exact .inr (.inr rfl)
    · rewrite [ite_eq_right twice]
      exact .inr (.inl rfl)
  · rewrite [ite_eq_right child]
    exact .inl rfl

/-- The actual corner indices of the enlarged original diagonal bank. -/
private abbrev SourceCorner := Corner (ofEdge Cube.prepared.surface.incidence sourceDiagonal)

/-- The actual corner indices of the enlarged alternate diagonal bank. -/
private abbrev TargetCorner := Corner (ofEdge prepared.surface.incidence targetDiagonal)

/-- Move the original corner position to its corresponding target position. -/
private def targetPosition (face : Fin 14) (position : Fin 3) : Fin 3 :=
  if face.val < 4 then
    if face.val % 2 = 0 then Corner.previousPosition position else Corner.nextPosition position
  else position

/-- Recover the original corner position on the same source face. -/
private def sourcePosition (face : Fin 14) (position : Fin 3) : Fin 3 :=
  if face.val < 4 then
    if face.val % 2 = 0 then Corner.nextPosition position else Corner.previousPosition position
  else position

/-- Taking a target position back along the same face returns the original position. -/
private theorem source_target_position (face : Fin 14) (position : Fin 3) :
    sourcePosition face (targetPosition face position) = position := by
  by_cases child : face.val < 4
  · by_cases even : face.val % 2 = 0
    · simp only [-eq_self, -iff_self, sourcePosition, targetPosition, ite_eq_left child, ite_eq_left even,
        Corner.next_previous_position]
      rfl
    · simp only [-eq_self, -iff_self, sourcePosition, targetPosition, ite_eq_left child, ite_eq_right even,
        Corner.previous_next_position]
      rfl
  · simp only [-eq_self, -iff_self, sourcePosition, targetPosition, ite_eq_right child]
    rfl

/-- Moving a recovered position forward on the same face returns the target position. -/
private theorem target_source_position (face : Fin 14) (position : Fin 3) :
    targetPosition face (sourcePosition face position) = position := by
  by_cases child : face.val < 4
  · by_cases even : face.val % 2 = 0
    · simp only [-eq_self, -iff_self, targetPosition, sourcePosition, ite_eq_left child, ite_eq_left even,
        Corner.previous_next_position]
      rfl
    · simp only [-eq_self, -iff_self, targetPosition, sourcePosition, ite_eq_left child, ite_eq_right even,
        Corner.next_previous_position]
      rfl
  · simp only [-eq_self, -iff_self, targetPosition, sourcePosition, ite_eq_right child]
    rfl

/-- Map each actual source corner using the common face pairing and its cyclic orientation. -/
private def targetCorner (corner : SourceCorner) : TargetCorner :=
  ⟨faceMatch.forward corner.face, targetPosition corner.face corner.position⟩

/-- Reverse the same actual face pairing and each of its individual cyclic shifts. -/
private def sourceCorner (corner : TargetCorner) : SourceCorner :=
  let face := faceMatch.backward corner.face
  ⟨face, sourcePosition face corner.position⟩

/-- Return every actual original expanded corner from its paired target. -/
private theorem restoreSource (corner : SourceCorner) : sourceCorner (targetCorner corner) = corner := by
  have face := faceMatch.backward_forward corner.face
  have position := congrArg (fun index : Fin 14 =>
    sourcePosition index (targetPosition corner.face corner.position)) face
  exact Corner.ext face (position.trans (source_target_position corner.face corner.position))

/-- Return every actual alternate expanded corner from its paired source. -/
private theorem restoreTarget (corner : TargetCorner) : targetCorner (sourceCorner corner) = corner :=
  Corner.ext (faceMatch.forward_backward corner.face)
    (target_source_position (faceMatch.backward corner.face) corner.position)

/-- The cyclic shift of a retained face reads the same original vertex through its shifted slot. -/
private theorem corner_shift (triangle : Stokes.OrientedTriangle 9) (position : Fin 3) :
    SewnPrimitiveFaces.corner triangle (Corner.nextPosition position) =
      SewnPrimitiveFaces.corner triangle.cycle position ∧
    SewnPrimitiveFaces.corner triangle (Corner.previousPosition position) =
      SewnPrimitiveFaces.corner triangle.cycle.cycle position := by
  have positions : ∀ value : Fin 3, value = 0 ∨ value = 1 ∨ value = 2 := by decide
  rcases positions position with equal | equal | equal <;> cases equal <;> exact ⟨rfl, rfl⟩

/-- The paired actual corners preserve the original global vertex label. -/
private theorem targetCorner_vertex (corner : SourceCorner) : (targetCorner corner).vertex = corner.vertex := by
  change SewnPrimitiveFaces.corner (subdivisionFaces.2 (faceMatch.forward corner.face))
      (targetCorner corner).position = SewnPrimitiveFaces.corner (subdivisionFaces.1 corner.face) corner.position
  rewrite [subdivisionFace_eq corner.face]
  dsimp only [targetCorner, targetPosition]
  by_cases child : corner.face.val < 4
  · rewrite [ite_eq_left child, ite_eq_left child]
    by_cases twice : corner.face.val % 2 = 0
    · rewrite [ite_eq_left twice, ite_eq_left twice]
      exact (corner_shift _ _).2
    · rewrite [ite_eq_right twice, ite_eq_right twice]
      exact (corner_shift _ _).1
  · rewrite [ite_eq_right child, ite_eq_right child]
    rfl

/-- The paired actual corners preserve each face's next cyclic position. -/
private theorem targetCorner_next (corner : SourceCorner) :
    targetCorner corner.next = (targetCorner corner).next := by
  obtain ⟨face, position⟩ := corner
  exact (by decide +kernel : ∀ (f : Fin 14) (p : Fin 3), targetCorner (⟨f, p⟩ : SourceCorner).next =
    (targetCorner ⟨f, p⟩).next) face position

/-- The two original spatial Gram metrics give the same actual paired outgoing squared edge lengths. -/
private theorem targetCorner_quadrance (corner : SourceCorner) :
    Realization.edgeQuadrance (sourceSplit.realization Cube.prepared.realization).bank corner =
      Realization.edgeQuadrance (targetSplit.realization prepared.realization).bank (targetCorner corner) := by
  obtain ⟨face, position⟩ := corner
  exact (by decide +kernel : ∀ (f : Fin 14) (p : Fin 3),
    Realization.edgeQuadrance (sourceSplit.realization Cube.prepared.realization).bank ⟨f, p⟩ =
      Realization.edgeQuadrance (targetSplit.realization prepared.realization).bank (targetCorner ⟨f, p⟩))
    face position

/-- The actual closed links on the two cube fans retain their boundary convention. -/
private theorem closed_links : ∀ vertex, (Cube.prepared.orders vertex).closed = (prepared.orders vertex).closed := by
  decide +kernel

/-- The two actual spatial diagonal computations preserve the original defects and have flat inserted centers. -/
private theorem compared :
    (∀ vertex : Fin 8,
      (Expression.vertexContribution (realization := Cube.prepared.realization.bank)
        (orders := Cube.prepared.orders) vertex).evaluate Cube.common =
      (Expression.vertexContribution (realization := prepared.realization.bank)
        (orders := prepared.orders) vertex).evaluate common) ∧
    centerTurns.1 = Lifted.zero Cube.common.positive ∧ centerTurns.2 = Lifted.zero common.positive :=
  Interior.diagonalContributions sourceSplit targetSplit Cube.common common targetCorner sourceCorner
    restoreSource restoreTarget targetCorner_vertex targetCorner_next targetCorner_quadrance closed_links

/-- The original vertex reads the same lifted defect on either lower-square diagonal.

Both actual indexed diagonals are subdivided at their midpoints. The two
resulting ordered stars have the same signed contribution, and the interior
edge split laws carry those contributions back to the original stars.
-/
public theorem vertex_defect (vertex : Fin 8) :
    (Expression.vertexContribution (realization := Cube.prepared.realization.bank)
      (orders := Cube.prepared.orders) vertex).evaluate Cube.common =
    (Expression.vertexContribution (realization := prepared.realization.bank)
      (orders := prepared.orders) vertex).evaluate common :=
  compared.1 vertex

/-- Both actual diagonal subdivisions have zero defect at their new center. -/
public theorem center_defect :
    centerTurns.1 = Lifted.zero Cube.common.positive ∧ centerTurns.2 = Lifted.zero common.positive :=
  compared.2

/-- Read both retained split points in their actual spatial parent charts. -/
public def subdivisionCenters : Vector3 Rational × Vector3 Rational :=
  let left := Cube.prepared.surface.incidence.corner (.interior sourceDiagonal false)
  let right := prepared.surface.incidence.corner (.interior targetDiagonal false)
  ⟨trianglePoint Cube.body.positions (Cube.body.triangulation.faces left.face)
      sourceMidpoint.point.x sourceMidpoint.point.y,
    trianglePoint body.positions (body.triangulation.faces right.face)
      targetMidpoint.point.x targetMidpoint.point.y⟩

/-- Both appended labels represent the original lower square's rational center. -/
public theorem subdivision_center :
    subdivisionCenters.1 = ⟨1 / 2, 1 / 2, 0⟩ ∧ subdivisionCenters.2 = ⟨1 / 2, 1 / 2, 0⟩ := by
  let source := Cube.prepared.surface.incidence.corner (.interior sourceDiagonal false)
  have sourceEdge := Cube.prepared.surface.incidence.corner_edge (.interior sourceDiagonal false)
  have sourceStart : source.vertex = 3 := congrArg Stokes.OrientedEdge.start sourceEdge
  have sourceFinish : source.next.vertex = 0 := congrArg Stokes.OrientedEdge.finish sourceEdge
  have sourceRead : subdivisionCenters.1 =
      Vector3.add (Cube.body.positions source.vertex)
        (Vector3.scale sourceMidpoint.fraction (Spatial.edge Cube.body.positions source)) :=
    trianglePoint_segment (owner := Cube.body.triangulation) (positions := Cube.body.positions)
      Cube.prepared.charts source sourceMidpoint
  have center : subdivisionCenters.1 = ⟨1 / 2, 1 / 2, 0⟩ := by
    rewrite [sourceRead]
    unfold Spatial.edge
    rewrite [sourceStart, sourceFinish]
    apply Vector3.ext <;> decide +kernel
  have commonPoint : subdivisionCenters.1 = subdivisionCenters.2 := crossing.property
  exact ⟨center, commonPoint.symm.trans center⟩

end Purelib.Examples.Geometry.Polytope.Cube.Diagonal
