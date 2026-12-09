module

public import Purelib.Examples.Geometry.Polytope.Cube.Diagonal
-- Reduce the exact original and alternate fan certificates and the selected diagonal indices.
import Purelib.Examples.Geometry.Polytope.Cube
-- Reduce the finite selected corner banks and their generated occurrence matching.
import Purelib.Geometry.Space.Polytope.Boundary
import Purelib.Geometry.Space.Face.Chart
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Geometry.Surfaces.Triangulation.Face.Spatial
import Purelib.Geometry.Surfaces.Triangulation.Spatial
import Purelib.Geometry.Surfaces.Triangulation.EdgeSplit.Interior
import Purelib.Geometry.Surfaces.Triangulation.EdgeSplit.Interior.Diagonal
import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Incidence
import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Diagonal
import Purelib.Data.Fin.Bijection.Transposition
import Purelib.Data.Vector.Basic
-- Reduce the computed exact diagonal requests in the finite cube comparison.
import Purelib.Geometry.Space.Polytope.Diagonal.Crossing
import Purelib.Tactic.QuotientFreeOmega

/-! # Common subdivision of the cube's two lower-square diagonals -/

namespace Purelib.Examples.Geometry.Polytope.Cube.Diagonal

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection.Transposition (swapIndices transposition)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Geometry.Space.Face (Chart)
open Purelib.Geometry.Space.Polytope
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.EdgeSplit (Interior)
open Purelib.Geometry.Plane (Point)
open Purelib.Topology.Surface.Triangulation (Corner Gluing Incidence LinkOrder Manifold)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
  (childFace children diagonalChildOrder diagonal_children edgeCorner_next
    edgeCorner_previous faceOrder faces_child oldFace oldFace_readback ofEdge orders)
open Purelib.Topology.Surface.Triangulation.Insertion (newVertex oldVertex)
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

/-- The forward corner of the original lower-square diagonal sits at face 0, position 2. -/
private theorem sourceCorner_false :
    Cube.prepared.surface.incidence.corner (.interior sourceDiagonal false) = ⟨(0 : Fin 12), 2⟩ := by
  have edgeEq : (Cube.prepared.surface.incidence.corner (.interior sourceDiagonal false)).edge = ⟨3, 0⟩ :=
    (Cube.prepared.surface.incidence.corner_edge (.interior sourceDiagonal false)).trans (by decide)
  have unique : ∀ (f : Fin 12) (p : Fin 3),
      (⟨f, p⟩ : Corner Cube.body.triangulation).edge = ⟨3, 0⟩ → f = 0 ∧ p = 2 := by decide
  obtain ⟨hf, hp⟩ := unique _ _ edgeEq
  exact Corner.ext hf hp

/-- The reversed corner of the original lower-square diagonal sits at face 1, position 0. -/
private theorem sourceCorner_true :
    Cube.prepared.surface.incidence.corner (.interior sourceDiagonal true) = ⟨(1 : Fin 12), 0⟩ := by
  have edgeEq : (Cube.prepared.surface.incidence.corner (.interior sourceDiagonal true)).edge = ⟨0, 3⟩ :=
    (Cube.prepared.surface.incidence.corner_edge (.interior sourceDiagonal true)).trans (by decide)
  have unique : ∀ (f : Fin 12) (p : Fin 3),
      (⟨f, p⟩ : Corner Cube.body.triangulation).edge = ⟨0, 3⟩ → f = 1 ∧ p = 0 := by decide
  obtain ⟨hf, hp⟩ := unique _ _ edgeEq
  exact Corner.ext hf hp

/-- The forward corner of the alternate lower-square diagonal sits at face 0, position 2. -/
private theorem targetCorner_false :
    prepared.surface.incidence.corner (.interior targetDiagonal false) = ⟨(0 : Fin 12), 2⟩ := by
  have edgeEq : (prepared.surface.incidence.corner (.interior targetDiagonal false)).edge = ⟨1, 2⟩ :=
    (prepared.surface.incidence.corner_edge (.interior targetDiagonal false)).trans (by decide)
  have unique : ∀ (f : Fin 12) (p : Fin 3),
      (⟨f, p⟩ : Corner body.triangulation).edge = ⟨1, 2⟩ → f = 0 ∧ p = 2 := by decide
  obtain ⟨hf, hp⟩ := unique _ _ edgeEq
  exact Corner.ext hf hp

/-- The reversed corner of the alternate lower-square diagonal sits at face 1, position 0. -/
private theorem targetCorner_true :
    prepared.surface.incidence.corner (.interior targetDiagonal true) = ⟨(1 : Fin 12), 0⟩ := by
  have edgeEq : (prepared.surface.incidence.corner (.interior targetDiagonal true)).edge = ⟨2, 1⟩ :=
    (prepared.surface.incidence.corner_edge (.interior targetDiagonal true)).trans (by decide)
  have unique : ∀ (f : Fin 12) (p : Fin 3),
      (⟨f, p⟩ : Corner body.triangulation).edge = ⟨2, 1⟩ → f = 1 ∧ p = 0 := by decide
  obtain ⟨hf, hp⟩ := unique _ _ edgeEq
  exact Corner.ext hf hp

/-- When the two split faces are indices 0 and 1, every untouched face shifts up by 2. -/
private theorem oldFace_eq {owner : Stokes.Triangulation 8 12} {gluing : Gluing owner}
    (checked : Incidence gluing) (selected : Fin owner.internalEdges.length)
    (firstFace : (checked.corner (.interior selected false)).face = 0)
    (secondFace : (checked.corner (.interior selected true)).face = 1)
    (index : Fin 12) :
    oldFace checked selected index = ⟨index.val + 2, by have bound := index.isLt; omega0⟩ := by
  apply Fin.ext
  change ((faceOrder checked selected).backward index).val + 2 = index.val + 2
  dsimp only [faceOrder, Bijection.comp, transposition]
  rewrite [firstFace, secondFace]
  have secEq : Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.secondIndex checked selected = 1 :=
    Fin.ext rfl
  rewrite [secEq]
  have fix : ∀ x : Fin 12,
      swapIndices 1 (swapIndices 0 0 1) (swapIndices 0 0 x) = x := by
    decide
  exact congrArg (fun x : Fin 12 => x.val + 2) (fix index)

/-- Both triangulations share all ten faces outside the flipped lower square. -/
private theorem upper_faces_eq (index : Fin 12) (geTwo : 2 ≤ index.val) :
    Cube.body.triangulation.faces index = body.triangulation.faces index := by
  have labels :
      ∀ k : Fin 12, 2 ≤ k.val →
        let a := Cube.body.triangulation.faces k
        let b := body.triangulation.faces k
        a.first = b.first ∧ a.second = b.second ∧ a.third = b.third := by
    decide
  obtain ⟨h1, h2, h3⟩ := labels index geTwo
  cases a : Cube.body.triangulation.faces index
  cases b : body.triangulation.faces index
  rewrite [a, b] at h1 h2 h3
  cases h1
  cases h2
  cases h3
  rfl

/-- The original diagonal request splits the lower diagonal exactly at its midpoint. -/
private theorem sourceMidpoint_fraction : sourceMidpoint.fraction = 1 / 2 := by
  change (Facet.diagonalFractions Cube.body.positions (Cube.body.facets 0) 1).1 = 1 / 2
  decide

/-- The alternate diagonal request splits the alternate lower diagonal exactly at its midpoint. -/
private theorem targetMidpoint_fraction : targetMidpoint.fraction = 1 / 2 := by
  change (Facet.diagonalFractions Cube.body.positions (Cube.body.facets 0) 1).2 = 1 / 2
  decide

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
    have targetStart : (target.corner (.interior targetDiagonal false)).vertex = 1 := by
      rewrite [targetCorner_false]; decide
    have targetFinish : (target.corner (.interior targetDiagonal false)).next.vertex = 2 := by
      rewrite [targetCorner_false]; decide
    have sourceStart : (source.corner (.interior sourceDiagonal false)).vertex = 3 := by
      rewrite [sourceCorner_false]; decide
    have sourceFinish : (source.corner (.interior sourceDiagonal false)).next.vertex = 0 := by
      rewrite [sourceCorner_false]; decide
    have targetFirst : (target.corner (.interior targetDiagonal true)).previous.vertex = 0 := by
      rewrite [targetCorner_true]; decide
    have sourceSecond : (source.corner (.interior sourceDiagonal false)).previous.vertex = 2 := by
      rewrite [sourceCorner_false]; decide
    have targetThird : (target.corner (.interior targetDiagonal false)).previous.vertex = 3 := by
      rewrite [targetCorner_false]; decide
    have sourceFourth : (source.corner (.interior sourceDiagonal true)).previous.vertex = 1 := by
      rewrite [sourceCorner_true]; decide
    have matched := diagonal_children source target sourceDiagonal targetDiagonal
      (targetFirst.trans sourceFinish.symm) (targetFinish.trans sourceSecond.symm)
      (targetThird.trans sourceStart.symm) (targetStart.trans sourceFourth.symm) position
    exact matched
  · rewrite [ite_eq_right child]
    have keptMatch : faceMatch.forward face = face := by
      dsimp only [faceMatch]
      exact dite_eq_right child
    rewrite [keptMatch]
    let original : Fin 12 := ⟨face.val - 2, by have bound := face.isLt; omega0⟩
    have geTwo : 2 ≤ original.val := by change 2 ≤ face.val - 2; omega0
    have sFirst : (source.corner (.interior sourceDiagonal false)).face = (0 : Fin 12) :=
      congrArg Corner.face sourceCorner_false
    have sSecond : (source.corner (.interior sourceDiagonal true)).face = (1 : Fin 12) :=
      congrArg Corner.face sourceCorner_true
    have tFirst : (target.corner (.interior targetDiagonal false)).face = (0 : Fin 12) :=
      congrArg Corner.face targetCorner_false
    have tSecond : (target.corner (.interior targetDiagonal true)).face = (1 : Fin 12) :=
      congrArg Corner.face targetCorner_true
    have sOld : oldFace source sourceDiagonal original = face :=
      (oldFace_eq source sourceDiagonal sFirst sSecond original).trans
        (Fin.ext (by change face.val - 2 + 2 = face.val; omega0))
    have tOld : oldFace target targetDiagonal original = face :=
      (oldFace_eq target targetDiagonal tFirst tSecond original).trans
        (Fin.ext (by change face.val - 2 + 2 = face.val; omega0))
    have sNot0 : original ≠ (source.corner (.interior sourceDiagonal false)).face := by
      rewrite [sFirst]; intro h; have := congrArg Fin.val h; omega0
    have sNot1 : original ≠ (source.corner (.interior sourceDiagonal true)).face := by
      rewrite [sSecond]; intro h; have := congrArg Fin.val h; omega0
    have tNot0 : original ≠ (target.corner (.interior targetDiagonal false)).face := by
      rewrite [tFirst]; intro h; have := congrArg Fin.val h; omega0
    have tNot1 : original ≠ (target.corner (.interior targetDiagonal true)).face := by
      rewrite [tSecond]; intro h; have := congrArg Fin.val h; omega0
    have sRead : subdivisionFaces.1 face = (Cube.body.triangulation.faces original).map oldVertex :=
      (congrArg subdivisionFaces.1 sOld.symm).trans (oldFace_readback source sourceDiagonal original sNot0 sNot1)
    have tRead : subdivisionFaces.2 face = (body.triangulation.faces original).map oldVertex :=
      (congrArg subdivisionFaces.2 tOld.symm).trans (oldFace_readback target targetDiagonal original tNot0 tNot1)
    rewrite [sRead, tRead, upper_faces_eq original geTwo]
    rfl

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
  refine Corner.ext rfl ?_
  dsimp only [Corner.next, targetCorner, targetPosition]
  by_cases child : corner.face.val < 4
  · rewrite [ite_eq_left child, ite_eq_left child]
    by_cases even : corner.face.val % 2 = 0
    · rewrite [ite_eq_left even, ite_eq_left even]
      exact (by decide : ∀ p : Fin 3, Corner.previousPosition (Corner.nextPosition p) =
        Corner.nextPosition (Corner.previousPosition p)) corner.position
    · rewrite [ite_eq_right even, ite_eq_right even]
      rfl
  · rewrite [ite_eq_right child, ite_eq_right child]
    rfl

/-- Standard unit-triangle local coordinates used by every spatial face chart. -/
private def unitPoint (position : Fin 3) : Point Rational :=
  if position.val = 0 then ⟨0, 0⟩ else if position.val = 1 then ⟨1, 0⟩ else ⟨0, 1⟩

/-- Read any spatial chart's local vertex directly as its chart-independent unit coordinate. -/
private theorem spatial_inputs_points {owner : Stokes.Triangulation 8 12}
    {positions : Purelib.Data.Vector (Vector3 Rational) 8}
    (charts : Spatial.Charts owner positions) (face : Fin 12) (position : Fin 3) :
    (Spatial.inputs charts face).points position = unitPoint position := by
  rewrite [Spatial.inputs_eq]
  exact vectorOfFn_apply unitPoint position

/-- Read a spatial realization edge quadrance directly from its global vertex positions. -/
private theorem spatial_edgeQuadrance {owner : Stokes.Triangulation 8 12} {gluing : Gluing owner}
    {orders : Purelib.Data.Vector (LinkOrder owner) 8} {surface : Manifold gluing orders}
    {positions : Purelib.Data.Vector (Vector3 Rational) 8} {charts : Spatial.Charts owner positions}
    (real : Realization surface (Spatial.inputs charts))
    (real_eq : real = Realization.ofSpatial surface positions charts)
    (corner : Corner owner) :
    Realization.edgeQuadrance real.bank corner = (Spatial.edge positions corner).quadrance := by
  unfold Realization.edgeQuadrance
  rewrite [real_eq]
  exact Realization.ofSpatial_quadrance surface positions charts corner.face corner.position

/-- Read a midpoint-split radial quadrance directly from the spatial chart's edge vectors. -/
private theorem radialQuadrance_eq {owner : Stokes.Triangulation 8 12}
    {positions : Purelib.Data.Vector (Vector3 Rational) 8}
    (charts : Spatial.Charts owner positions)
    {face : Fin 12} {pos : Fin 3}
    {edge : Point.SegmentPoint ((Spatial.inputs charts face).points pos)
      ((Spatial.inputs charts face).points (Corner.nextPosition pos))}
    (half : edge.fraction = 1 / 2)
    {original : Face owner face (Spatial.inputs charts face)}
    (split : Face.EdgeSplit original pos edge) :
    split.radialQuadrance =
      (Chart.coordinates (Spatial.firstEdge owner positions face) (Spatial.secondEdge owner positions face)
        (Point.Vector.displacement
          (Point.Affine.affineCombination (1 - 1 / 2) (unitPoint pos) (1 / 2)
            (unitPoint (Corner.nextPosition pos)))
          (unitPoint (Corner.previousPosition pos)))).quadrance := by
  have pEq : edge.point = Point.Affine.affineCombination (1 - 1 / 2) (unitPoint pos)
      (1 / 2) (unitPoint (Corner.nextPosition pos)) := by
    rewrite [edge.point_eq, half, spatial_inputs_points, spatial_inputs_points]
    rfl
  have prevEq : (Spatial.inputs charts face).points (Corner.previousPosition pos) =
      unitPoint (Corner.previousPosition pos) :=
    spatial_inputs_points charts face (Corner.previousPosition pos)
  rewrite [split.radial_eq, pEq, prevEq, Spatial.inputs_eq]
  exact (charts.get face).quadrance_readback _

/-- Uniform quadrance table for all four child faces of either lower-square midpoint subdivision. -/
private theorem child_quadrance_eq {owner : Stokes.Triangulation 8 12} {gluing : Gluing owner}
    {orders : Purelib.Data.Vector (LinkOrder owner) 8} {surface : Manifold gluing orders}
    {positions : Purelib.Data.Vector (Vector3 Rational) 8} {charts : Spatial.Charts owner positions}
    (real : Realization surface (Spatial.inputs charts))
    (real_eq : real = Realization.ofSpatial surface positions charts)
    (selected : Fin owner.internalEdges.length)
    (edge : Interior.Segment (Spatial.inputs charts) surface.incidence selected)
    (firstCorner : surface.incidence.corner (.interior selected false) = ⟨0, 2⟩)
    (secondCorner : surface.incidence.corner (.interior selected true) = ⟨1, 0⟩)
    (half : edge.fraction = 1 / 2)
    (diagQ : (Spatial.edge positions (⟨0, 2⟩ : Corner owner)).quadrance = 2 ∧
      (Spatial.edge positions (⟨1, 0⟩ : Corner owner)).quadrance = 2)
    (sideQ : (Spatial.edge positions (⟨0, 1⟩ : Corner owner)).quadrance = 1 ∧
      (Spatial.edge positions (⟨0, 0⟩ : Corner owner)).quadrance = 1 ∧
      (Spatial.edge positions (⟨1, 2⟩ : Corner owner)).quadrance = 1 ∧
      (Spatial.edge positions (⟨1, 1⟩ : Corner owner)).quadrance = 1)
    (radQ :
      (Chart.coordinates (Spatial.firstEdge owner positions 0)
        (Spatial.secondEdge owner positions 0)
        (Point.Vector.displacement
          (Point.Affine.affineCombination (1 - 1 / 2) (unitPoint 2) (1 / 2) (unitPoint 0))
          (unitPoint 1))).quadrance = 1 / 2 ∧
      (Chart.coordinates (Spatial.firstEdge owner positions 1)
        (Spatial.secondEdge owner positions 1)
        (Point.Vector.displacement
          (Point.Affine.affineCombination (1 - 1 / 2) (unitPoint 0) (1 / 2) (unitPoint 1))
          (unitPoint 2))).quadrance = 1 / 2)
    (face : Fin 4) (position : Fin 3) :
    Realization.edgeQuadrance
        (Interior.ofSegment real.bank surface.incidence selected edge).bank
        ⟨⟨face.val, Nat.lt_trans face.isLt (by decide)⟩, position⟩ =
      if (face.val % 2 = 0 ∧ position = 2) ∨ (face.val % 2 = 1 ∧ position = 1) then 1 else 1 / 2 := by
  let split := Interior.ofSegment real.bank surface.incidence selected edge
  have half0 : split.halfFactor 0 = 1 / 2 := by
    rewrite [split.halfFactor_readback]; exact half
  have half1 : split.halfFactor 1 = 1 / 2 := by
    rewrite [split.halfFactor_readback]; change 1 - edge.fraction = 1 / 2; rewrite [half]; decide
  have oppHalf : split.opposite.fraction = 1 / 2 := by
    rewrite [split.opposite_eq]; change 1 - edge.fraction = 1 / 2; rewrite [half]; decide
  have rad0 : split.firstChildren.radialQuadrance = 1 / 2 := by
    have h := radialQuadrance_eq charts half split.firstChildren
    have faceEq : (surface.incidence.corner (.interior selected false)).face = 0 :=
      congrArg Corner.face firstCorner
    have posEq : (surface.incidence.corner (.interior selected false)).position = 2 :=
      congrArg Corner.position firstCorner
    exact h.trans (by rewrite [faceEq, posEq]; exact radQ.1)
  have rad1 : split.secondChildren.radialQuadrance = 1 / 2 := by
    have h := radialQuadrance_eq charts oppHalf split.secondChildren
    have faceEq : (surface.incidence.corner (.interior selected true)).face = 1 :=
      congrArg Corner.face secondCorner
    have posEq : (surface.incidence.corner (.interior selected true)).position = 0 :=
      congrArg Corner.position secondCorner
    exact h.trans (by rewrite [faceEq, posEq]; exact radQ.2)
  have faceCases : face = 0 ∨ face = 1 ∨ face = 2 ∨ face = 3 :=
    (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) face
  have posCases : position = 0 ∨ position = 1 ∨ position = 2 :=
    (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) position
  rcases faceCases with rfl | rfl | rfl | rfl <;> rcases posCases with rfl | rfl | rfl
  · -- (0, 0): halfCorner 0 false
    have h := split.edgeQuadrance_halfCorner_factor 0 false
    rewrite [half0, spatial_edgeQuadrance real real_eq, firstCorner, diagQ.1] at h
    exact h.trans (by decide)
  · -- (0, 1): radialCorner false false
    have h := split.edgeQuadrance_radialCorner false false
    exact h.trans rad0
  · -- (0, 2): edgeCorner first.previous
    have neParent : ∀ parent, (surface.incidence.corner (.interior selected false)).previous ≠
        surface.incidence.corner (.interior selected parent) := by
      intro parent; cases parent <;> rewrite [firstCorner]
      · intro h; exact (by decide : (1 : Fin 3) ≠ 2) (congrArg Corner.position h)
      · rewrite [secondCorner]; intro h; exact (by decide : (0 : Fin 12) ≠ 1) (congrArg Corner.face h)
    have h := split.edgeQuadrance_edgeCorner _ neParent
    rewrite [edgeCorner_previous _ _, spatial_edgeQuadrance real real_eq, firstCorner] at h
    exact h.trans sideQ.1
  · -- (1, 0): halfCorner 1 false
    have h := split.edgeQuadrance_halfCorner_factor 1 false
    rewrite [half1, spatial_edgeQuadrance real real_eq, firstCorner, diagQ.1] at h
    exact h.trans (by decide)
  · -- (1, 1): edgeCorner first.next
    have neParent : ∀ parent, (surface.incidence.corner (.interior selected false)).next ≠
        surface.incidence.corner (.interior selected parent) := by
      intro parent; cases parent <;> rewrite [firstCorner]
      · intro h; exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Corner.position h)
      · rewrite [secondCorner]; intro h; exact (by decide : (0 : Fin 12) ≠ 1) (congrArg Corner.face h)
    have h := split.edgeQuadrance_edgeCorner _ neParent
    rewrite [edgeCorner_next _ _, spatial_edgeQuadrance real real_eq, firstCorner] at h
    exact h.trans sideQ.2.1
  · -- (1, 2): radialCorner false true
    have h := split.edgeQuadrance_radialCorner false true
    exact h.trans rad0
  · -- (2, 0): halfCorner 1 true
    have h := split.edgeQuadrance_halfCorner_factor 1 true
    rewrite [half1, spatial_edgeQuadrance real real_eq, secondCorner, diagQ.2] at h
    exact h.trans (by decide)
  · -- (2, 1): radialCorner true false
    have h := split.edgeQuadrance_radialCorner true false
    exact h.trans rad1
  · -- (2, 2): edgeCorner second.previous
    have neParent : ∀ parent, (surface.incidence.corner (.interior selected true)).previous ≠
        surface.incidence.corner (.interior selected parent) := by
      intro parent; cases parent <;> rewrite [secondCorner]
      · rewrite [firstCorner]; intro h; exact (by decide : (1 : Fin 12) ≠ 0) (congrArg Corner.face h)
      · intro h; exact (by decide : (2 : Fin 3) ≠ 0) (congrArg Corner.position h)
    have h := split.edgeQuadrance_edgeCorner _ neParent
    rewrite [edgeCorner_previous _ _, spatial_edgeQuadrance real real_eq, secondCorner] at h
    exact h.trans sideQ.2.2.1
  · -- (3, 0): halfCorner 0 true
    have h := split.edgeQuadrance_halfCorner_factor 0 true
    rewrite [half0, spatial_edgeQuadrance real real_eq, secondCorner, diagQ.2] at h
    exact h.trans (by decide)
  · -- (3, 1): edgeCorner second.next
    have neParent : ∀ parent, (surface.incidence.corner (.interior selected true)).next ≠
        surface.incidence.corner (.interior selected parent) := by
      intro parent; cases parent <;> rewrite [secondCorner]
      · rewrite [firstCorner]; intro h; exact (by decide : (1 : Fin 12) ≠ 0) (congrArg Corner.face h)
      · intro h; exact (by decide : (1 : Fin 3) ≠ 0) (congrArg Corner.position h)
    have h := split.edgeQuadrance_edgeCorner _ neParent
    rewrite [edgeCorner_next _ _, spatial_edgeQuadrance real real_eq, secondCorner] at h
    exact h.trans sideQ.2.2.2
  · -- (3, 2): radialCorner true true
    have h := split.edgeQuadrance_radialCorner true true
    exact h.trans rad1

/-- The two original spatial Gram metrics give the same actual paired outgoing squared edge lengths. -/
private theorem targetCorner_quadrance (corner : SourceCorner) :
    Realization.edgeQuadrance (sourceSplit.realization Cube.prepared.realization).bank corner =
      Realization.edgeQuadrance (targetSplit.realization prepared.realization).bank (targetCorner corner) := by
  by_cases child : corner.face.val < 4
  · let face4 : Fin 4 := ⟨corner.face.val, child⟩
    let target4 : Fin 4 := diagonalChildOrder.forward face4
    have srcEq : Realization.edgeQuadrance sourceSplit.bank
        ⟨⟨face4.val, Nat.lt_trans face4.isLt (by decide)⟩, corner.position⟩ =
        if (face4.val % 2 = 0 ∧ corner.position = 2) ∨ (face4.val % 2 = 1 ∧ corner.position = 1)
        then 1 else 1 / 2 :=
      child_quadrance_eq (owner := Cube.body.triangulation)
        Cube.prepared.realization Cube.prepared.realization_eq sourceDiagonal sourceMidpoint
        sourceCorner_false sourceCorner_true sourceMidpoint_fraction
        (by decide) (by decide) (by decide) face4 corner.position
    have tgtEq : Realization.edgeQuadrance targetSplit.bank
        ⟨⟨target4.val, Nat.lt_trans target4.isLt (by decide)⟩, targetPosition corner.face corner.position⟩ =
        if (target4.val % 2 = 0 ∧ targetPosition corner.face corner.position = 2) ∨
            (target4.val % 2 = 1 ∧ targetPosition corner.face corner.position = 1)
        then 1 else 1 / 2 :=
      child_quadrance_eq (owner := body.triangulation)
        prepared.realization prepared.realization_eq targetDiagonal targetMidpoint
        targetCorner_false targetCorner_true targetMidpoint_fraction
        (by decide) (by decide) (by decide) target4 (targetPosition corner.face corner.position)
    have tgtFace : (targetCorner corner).face = ⟨target4.val, Nat.lt_trans target4.isLt (by decide)⟩ := by
      dsimp only [targetCorner, faceMatch]
      exact dite_eq_left child
    have lhsEq : Realization.edgeQuadrance (sourceSplit.realization Cube.prepared.realization).bank corner =
        Realization.edgeQuadrance sourceSplit.bank
          ⟨⟨face4.val, Nat.lt_trans face4.isLt (by decide)⟩, corner.position⟩ :=
      rfl
    have rhsEq : Realization.edgeQuadrance (targetSplit.realization prepared.realization).bank (targetCorner corner) =
        Realization.edgeQuadrance targetSplit.bank
          ⟨⟨target4.val, Nat.lt_trans target4.isLt (by decide)⟩, targetPosition corner.face corner.position⟩ := by
      change Realization.edgeQuadrance targetSplit.bank (targetCorner corner) = _
      exact congrArg (Realization.edgeQuadrance targetSplit.bank) (Corner.ext tgtFace rfl)
    rewrite [lhsEq, rhsEq, srcEq, tgtEq]
    have posMatch : targetPosition corner.face corner.position =
        if face4.val % 2 = 0 then Corner.previousPosition corner.position
        else Corner.nextPosition corner.position := by
      dsimp only [targetPosition]
      exact ite_eq_left child
    rewrite [posMatch]
    exact (by decide : ∀ (f : Fin 4) (p : Fin 3),
      (if (f.val % 2 = 0 ∧ p = 2) ∨ (f.val % 2 = 1 ∧ p = 1) then (1 : Rational) else 1 / 2) =
      if ((diagonalChildOrder.forward f).val % 2 = 0 ∧
            (if f.val % 2 = 0 then Corner.previousPosition p else Corner.nextPosition p) = 2) ∨
          ((diagonalChildOrder.forward f).val % 2 = 1 ∧
            (if f.val % 2 = 0 then Corner.previousPosition p else Corner.nextPosition p) = 1)
      then 1 else 1 / 2) face4 corner.position
  · have faceBound : corner.face.val < 14 := corner.face.isLt
    let original : Fin 12 := ⟨corner.face.val - 2, by omega0⟩
    have geTwo : 2 ≤ original.val := by change 2 ≤ corner.face.val - 2; omega0
    have sFirst : (Cube.prepared.surface.incidence.corner (.interior sourceDiagonal false)).face = (0 : Fin 12) :=
      congrArg Corner.face sourceCorner_false
    have sSecond : (Cube.prepared.surface.incidence.corner (.interior sourceDiagonal true)).face = (1 : Fin 12) :=
      congrArg Corner.face sourceCorner_true
    have tFirst : (prepared.surface.incidence.corner (.interior targetDiagonal false)).face = (0 : Fin 12) :=
      congrArg Corner.face targetCorner_false
    have tSecond : (prepared.surface.incidence.corner (.interior targetDiagonal true)).face = (1 : Fin 12) :=
      congrArg Corner.face targetCorner_true
    have sOld : oldFace Cube.prepared.surface.incidence sourceDiagonal original = corner.face :=
      (oldFace_eq Cube.prepared.surface.incidence sourceDiagonal sFirst sSecond original).trans
        (Fin.ext (by change corner.face.val - 2 + 2 = corner.face.val; omega0))
    have tOld : oldFace prepared.surface.incidence targetDiagonal original = (targetCorner corner).face := by
      have kept : (targetCorner corner).face = corner.face := by
        dsimp only [targetCorner, faceMatch]
        exact dite_eq_right child
      rewrite [kept]
      exact (oldFace_eq prepared.surface.incidence targetDiagonal tFirst tSecond original).trans
        (Fin.ext (by change corner.face.val - 2 + 2 = corner.face.val; omega0))
    have posKept : (targetCorner corner).position = corner.position := by
      dsimp only [targetCorner, targetPosition]
      exact ite_eq_right child
    have sNot0 : original ≠ (Cube.prepared.surface.incidence.corner (.interior sourceDiagonal false)).face := by
      rewrite [sFirst]; intro h; have := congrArg Fin.val h; omega0
    have sNot1 : original ≠ (Cube.prepared.surface.incidence.corner (.interior sourceDiagonal true)).face := by
      rewrite [sSecond]; intro h; have := congrArg Fin.val h; omega0
    have tNot0 : original ≠ (prepared.surface.incidence.corner (.interior targetDiagonal false)).face := by
      rewrite [tFirst]; intro h; have := congrArg Fin.val h; omega0
    have tNot1 : original ≠ (prepared.surface.incidence.corner (.interior targetDiagonal true)).face := by
      rewrite [tSecond]; intro h; have := congrArg Fin.val h; omega0
    have lhsEq : Realization.edgeQuadrance (sourceSplit.realization Cube.prepared.realization).bank corner =
        (Spatial.edge Cube.body.positions
          (⟨original, corner.position⟩ : Corner Cube.body.triangulation)).quadrance := by
      change (sourceSplit.bank.get corner.face).quadrances corner.position = _
      rewrite [← sOld, sourceSplit.bank_oldFace_quadrances original sNot0 sNot1]
      exact spatial_edgeQuadrance (owner := Cube.body.triangulation)
        Cube.prepared.realization Cube.prepared.realization_eq ⟨original, corner.position⟩
    have rhsEq : Realization.edgeQuadrance (targetSplit.realization prepared.realization).bank (targetCorner corner) =
        (Spatial.edge body.positions (⟨original, corner.position⟩ : Corner body.triangulation)).quadrance := by
      change (targetSplit.bank.get (targetCorner corner).face).quadrances (targetCorner corner).position = _
      rewrite [← tOld, posKept, targetSplit.bank_oldFace_quadrances original tNot0 tNot1]
      exact spatial_edgeQuadrance (owner := body.triangulation)
        prepared.realization prepared.realization_eq ⟨original, corner.position⟩
    rewrite [lhsEq, rhsEq]
    change (Vector3.displacement
        (Cube.body.positions (SewnPrimitiveFaces.corner (Cube.body.triangulation.faces original) corner.position))
        (Cube.body.positions (SewnPrimitiveFaces.corner (Cube.body.triangulation.faces original)
          (Corner.nextPosition corner.position)))).quadrance =
      (Vector3.displacement
        (Cube.body.positions (SewnPrimitiveFaces.corner (body.triangulation.faces original) corner.position))
        (Cube.body.positions (SewnPrimitiveFaces.corner (body.triangulation.faces original)
          (Corner.nextPosition corner.position)))).quadrance
    rewrite [upper_faces_eq original geTwo]
    rfl

/-- The actual closed links on the two cube fans retain their boundary convention. -/
private theorem closed_links : ∀ vertex, (Cube.prepared.orders vertex).closed = (prepared.orders vertex).closed :=
  fun vertex => (Cube.prepared.link_closed vertex).trans (prepared.link_closed vertex).symm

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
    rewrite [sourceRead, sourceMidpoint_fraction]
    unfold Spatial.edge
    rewrite [sourceStart, sourceFinish]
    apply Vector3.ext <;> decide
  have commonPoint : subdivisionCenters.1 = subdivisionCenters.2 := crossing.property
  exact ⟨center, commonPoint.symm.trans center⟩

end Purelib.Examples.Geometry.Polytope.Cube.Diagonal
