module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Coverage
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Embedding
import Purelib.Geometry.Surfaces.Triangulation.AffineCut
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Edge
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Topology.Surface.Triangulation.Link
import Purelib.Tactic.Ring

/-! # Exact vertex and edge incidence of admitted coordinates on original section faces -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (Coordinates rise_ne sum_cyclic)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)

set_option genInjectivity false in
/-- The exact support of the original convex row on its ordered triangle.

An edge carries its original outgoing corner and a strictly interior
clock. A vertex carries its original cyclic corner and its exact unit row.
-/
public inductive FaceSupport (weights : Fin 3 → Rational) where
  /-- All three original coefficients are positive. -/
  | interior (positive : ∀ slot, 0 < weights slot)
  /-- The original row uses only the two ends of this original directed edge. -/
  | edge (start : Fin 3) (clock : Rational) (inside : 0 < clock ∧ clock < 1)
      (exactWeights : ∀ slot, weights slot = edgeWeights start clock slot)
  /-- The original row is concentrated on the indicated original vertex. -/
  | vertex (position : Fin 3) (unit : weights position = 1)
      (zero : ∀ slot, slot ≠ position → weights slot = 0)

namespace FaceSupport

variable {weights : Fin 3 → Rational}

/-- A zero opposite coefficient recovers the exact row at the original directed edge clock. -/
private theorem edgeOfZero (start : Fin 3) (total : sumFin weights = 1)
    (zero : weights (Corner.previousPosition start) = 0) :
    ∀ slot, weights slot = edgeWeights start (weights (Corner.nextPosition start)) slot := by
  have normalized := (sum_cyclic weights start).symm.trans total
  rw [zero, add_zero] at normalized
  have first : weights start = 1 - weights (Corner.nextPosition start) := by
    calc
      _ = (weights start + weights (Corner.nextPosition start)) - weights (Corner.nextPosition start) := by ring1
      _ = _ := congrArg (fun value => value - weights (Corner.nextPosition start)) normalized
  intro slot
  rcases Corner.cyclic_positions start slot with selected | next | previous
  · rw [selected, edgeWeights_apply]
    rw [ite_eq_left rfl, ite_eq_right (Corner.next_position_ne start).symm, add_zero]
    exact first
  · rw [next, edgeWeights_apply]
    rw [ite_eq_right (Corner.next_position_ne start), ite_eq_left rfl, zero_add]
  · rw [previous, edgeWeights_apply]
    have distinct := Corner.previous_position_ne start
    rw [ite_eq_right distinct.1, ite_eq_right distinct.2, add_zero]
    exact zero

/-- If the other two cyclic slots vanish, the retained vertex has the exact unit row. -/
private def vertexOfZeros (position : Fin 3) (total : sumFin weights = 1)
    (nextZero : weights (Corner.nextPosition position) = 0)
    (previousZero : weights (Corner.previousPosition position) = 0) : FaceSupport weights :=
  .vertex position (by simpa only [nextZero, previousZero, add_zero] using
    (sum_cyclic weights position).symm.trans total) (fun slot different => by
      rcases Corner.cyclic_positions position slot with same | next | previous
      · exact (different same).elim
      · exact next.symm ▸ nextZero
      · exact previous.symm ▸ previousZero)

/-- Classify the exact support of a nonnegative normalized input row. -/
public def inspect (weights : Fin 3 → Rational) (nonnegative : ∀ slot, 0 ≤ weights slot)
    (total : sumFin weights = 1) : FaceSupport weights := by
  match Check.check (fun slot => 0 < weights slot) with
  | .valid positive => exact .interior positive
  | .invalid omitted failed =>
    have zero : weights omitted = 0 :=
      Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct failed) (nonnegative omitted)
    let start := Corner.nextPosition omitted
    let finish := Corner.nextPosition start
    have omitted_eq : Corner.previousPosition start = omitted := Corner.previous_next_position omitted
    have nextFinish : Corner.nextPosition finish = omitted := Corner.next_position_cycle omitted
    have previousFinish : Corner.previousPosition finish = start := Corner.previous_next_position start
    if startZero : weights start = 0 then
      exact vertexOfZeros finish total ((congrArg weights nextFinish).trans zero)
        ((congrArg weights previousFinish).trans startZero)
    else if finishZero : weights finish = 0 then
      exact vertexOfZeros start total finishZero ((congrArg weights omitted_eq).trans zero)
    else
      have positive (slot : Fin 3) (nonzero : weights slot ≠ 0) : 0 < weights slot :=
        ⟨nonnegative slot, fun weak => nonzero (Basic.le_antisymm _ _ weak (nonnegative slot))⟩
      have exactWeights := edgeOfZero start total ((congrArg weights omitted_eq).trans zero)
      have first : weights start = 1 - weights finish := by
        have exactFirst := exactWeights start
        rw [edgeWeights_apply] at exactFirst
        rw [ite_eq_left rfl, ite_eq_right (Corner.next_position_ne start).symm, add_zero] at exactFirst
        exact exactFirst
      have upper : weights finish < 1 := Arithmetic.lt_of_sub_pos_direct (first ▸ positive start startZero)
      exact .edge start (weights finish) ⟨positive finish finishZero, upper⟩ exactWeights

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {right : Prepared input equation} {proposal : MeshProposal right.flat.source}
  {firstFace lastFace : Fin right.flat.faceCount} {firstWeights lastWeights : Fin 3 → Rational}

/-- A vertex row reads the global indexed vertex of the exact original corner occurrence. -/
public theorem vertex_position (right : Prepared input equation) {proposal : MeshProposal right.flat.source}
    (mesh : SectionMesh proposal) (face : Fin right.flat.faceCount) (position : Fin 3)
    (unit : weights position = 1) (zero : ∀ slot, slot ≠ position → weights slot = 0) :
    right.linearPosition face weights =
      right.meshVertexPosition proposal (Corner.mk face position : Corner mesh.owner).vertex := by
  let corner : Corner mesh.owner := ⟨face, position⟩
  let vertices := rightFaceCorners right face
  have each (axis : Vector3 Rational → Rational) :
      sumFin (fun slot => weights slot * axis (vertices slot)) = axis (vertices position) := by
    refine (sumFin_congr (right := fun slot => if slot = position then axis (vertices slot) else 0)
      (fun slot => ?_)).trans (sumFin_ite_eq position (fun slot => axis (vertices slot)))
    by_cases same : slot = position
    · cases same
      rw [ite_eq_left rfl, unit, one_mul]
    · rw [ite_eq_right same, zero slot same, zero_mul]
  rw [right.linearPosition_coordinates]
  exact (Vector3.ext (each Vector3.t) (each Vector3.r) (each Vector3.s)).trans
    (right.meshVertexPosition_of_corner mesh corner).symm

/-- A certified edge row reads the directed segment at its exact retained clock. -/
public theorem edge_position (right : Prepared input equation) (face : Fin right.flat.faceCount)
    (start : Fin 3) (clock : Rational) (exactWeights : ∀ slot, weights slot = edgeWeights start clock slot) :
    right.linearPosition face weights = right.linearPosition face (edgeWeights start clock) := by
  rw [right.linearPosition_coordinates, right.linearPosition_coordinates]
  let vertices := rightFaceCorners right face
  have each (axis : Vector3 Rational → Rational) :=
    sumFin_congr (fun slot => congrArg (fun value => value * axis (vertices slot)) (exactWeights slot))
  exact Vector3.ext (each Vector3.t) (each Vector3.r) (each Vector3.s)

/-- Two oriented clocks reading the same physical point on an actual mesh edge are equal. -/
public theorem edgeClock_eq (right : Prepared input equation) {proposal : MeshProposal right.flat.source}
    (mesh : SectionMesh proposal) (corner : Corner mesh.owner) (first last : Rational)
    (same : right.linearPosition corner.face (edgeWeights corner.position first) =
      right.linearPosition corner.face (edgeWeights corner.position last)) : first = last := by
  let start := right.meshVertexPosition proposal corner.vertex
  let finish := right.meshVertexPosition proposal corner.next.vertex
  have distinct : start ≠ finish := fun equal =>
    Corner.edge_nonloop mesh.manifold.incidence.distinctFaces corner (right.meshVertexPosition_injective mesh equal)
  have read (clock : Rational) : right.linearPosition corner.face (edgeWeights corner.position clock) =
      Vector3.add (start.scale (1 - clock)) (finish.scale clock) := by
    rw [right.linearPosition_edge]
    have first := right.meshVertexPosition_of_corner mesh corner
    have last := right.meshVertexPosition_of_corner mesh corner.next
    change start = rightFaceCorners right corner.face corner.position at first
    change finish = rightFaceCorners right corner.face (Corner.nextPosition corner.position) at last
    change Vector3.add ((rightFaceCorners right corner.face corner.position).scale (1 - clock))
      ((rightFaceCorners right corner.face (Corner.nextPosition corner.position)).scale clock) = _
    rw [← first, ← last]
  have mixed := (read first).symm.trans (same.trans (read last))
  have clock (a b : Rational) (different : a ≠ b)
      (equal : (1 - first) * a + first * b = (1 - last) * a + last * b) : first = last := by
    apply Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne (c := b - a) (rise_ne different)
    calc
      _ = ((1 - first) * a + first * b) - a := by ring1
      _ = ((1 - last) * a + last * b) - a := congrArg (fun position => position - a) equal
      _ = _ := by ring1
  if t : start.t = finish.t then
    if r : start.r = finish.r then
      if s : start.s = finish.s then
        exact (distinct (Vector3.ext t r s)).elim
      else exact clock _ _ s (congrArg Vector3.s mixed)
    else exact clock _ _ r (congrArg Vector3.r mixed)
  else exact clock _ _ t (congrArg Vector3.t mixed)

/-- Coincident vertex rows on different original faces identify the same original indexed vertex. -/
public theorem vertexOfCoincidence (mesh : SectionMesh proposal) (firstFace lastFace : Fin right.flat.faceCount)
    (first last : Fin 3) (firstUnit : firstWeights first = 1) (lastUnit : lastWeights last = 1)
    (firstZero : ∀ slot, slot ≠ first → firstWeights slot = 0)
    (lastZero : ∀ slot, slot ≠ last → lastWeights slot = 0)
    (same : right.linearPosition firstFace firstWeights = right.linearPosition lastFace lastWeights) :
    (Corner.mk firstFace first : Corner mesh.owner).vertex = (Corner.mk lastFace last : Corner mesh.owner).vertex :=
  right.meshVertexPosition_injective mesh
    ((vertex_position right mesh firstFace first firstUnit firstZero).symm.trans
      (same.trans (vertex_position right mesh lastFace last lastUnit lastZero)))

/-- Coincident points on actual mate occurrences have reversed original edge clocks. -/
public theorem clockOfCoincidence (mesh : SectionMesh proposal) (first last : Corner mesh.owner)
    (mate : mesh.manifold.incidence.mate first = some last) (firstClock lastClock : Rational)
    (same : right.linearPosition first.face (edgeWeights first.position firstClock) =
      right.linearPosition last.face (edgeWeights last.position lastClock)) : lastClock = 1 - firstClock :=
  edgeClock_eq right mesh last lastClock (1 - firstClock)
    (same.symm.trans (right.linearPosition_mate mesh first last mate firstClock))

/-- Original supports can be identified globally by an indexed vertex or by a checked internal mate.

The edge case uses the actual oriented slots of the given checked mesh.
Its two oriented clocks are related by reversal.
-/
@[expose] public def Compatible (mesh : SectionMesh proposal) (firstFace lastFace : Fin right.flat.faceCount) :
    FaceSupport firstWeights → FaceSupport lastWeights → Prop
  | .vertex first .., .vertex last .. =>
    (Corner.mk firstFace first : Corner mesh.owner).vertex = (Corner.mk lastFace last : Corner mesh.owner).vertex
  | .edge first firstClock .., .edge last lastClock .. =>
    mesh.manifold.incidence.mate ⟨firstFace, first⟩ = some ⟨lastFace, last⟩ ∧ lastClock = 1 - firstClock
  | _, _ => False

/-- Decide the actual indexed-vertex or reversed-edge relation from the retained supports. -/
public def check (mesh : SectionMesh proposal) (firstFace lastFace : Fin right.flat.faceCount)
    (first : FaceSupport firstWeights) (last : FaceSupport lastWeights) :
    Decidable (Compatible mesh firstFace lastFace first last) := by
  cases first <;> cases last <;> unfold Compatible <;> infer_instance

/-- Checked right mesh incidence identifies the same spatial point for the two exact original rows. -/
public theorem linearPosition_eq (mesh : SectionMesh proposal) (firstFace lastFace : Fin right.flat.faceCount)
    (first : FaceSupport firstWeights) (last : FaceSupport lastWeights)
    (checked : Compatible mesh firstFace lastFace first last) :
    right.linearPosition firstFace firstWeights = right.linearPosition lastFace lastWeights := by
  cases first <;> cases last
  all_goals try exact False.elim (show False from checked)
  case edge.edge first firstClock firstInside firstRead last lastClock lastInside lastRead =>
    have mate := right.linearPosition_mate mesh ⟨firstFace, first⟩ ⟨lastFace, last⟩ checked.1 firstClock
    exact (edge_position right firstFace first firstClock firstRead).trans
      (mate.trans ((congrArg (fun clock => right.linearPosition lastFace (edgeWeights last clock))
      checked.2).symm.trans (edge_position right lastFace last lastClock lastRead).symm))
  case vertex.vertex first firstUnit firstZero last lastUnit lastZero =>
    exact (vertex_position right mesh firstFace first firstUnit firstZero).trans
      ((congrArg (right.meshVertexPosition proposal) checked).trans
        (vertex_position right mesh lastFace last lastUnit lastZero).symm)

/-- The original checked relation identifies the spatial points named by the two admitted coordinate receipts. -/
public theorem point_eq {firstPoint lastPoint : Vector3 Rational} (mesh : SectionMesh proposal)
    (firstFace lastFace : Fin right.flat.faceCount)
    (first : Coordinates (rightFaceCorners right firstFace) firstPoint)
    (last : Coordinates (rightFaceCorners right lastFace) lastPoint)
    (firstSupport : FaceSupport first.val.val) (lastSupport : FaceSupport last.val.val)
    (checked : Compatible mesh firstFace lastFace firstSupport lastSupport) : firstPoint = lastPoint := by
  have firstRead : right.linearPosition firstFace first.val.val = firstPoint :=
    (right.linearPosition_coordinates firstFace first.val.val).trans first.property
  have lastRead : right.linearPosition lastFace last.val.val = lastPoint :=
    (right.linearPosition_coordinates lastFace last.val.val).trans last.property
  exact firstRead.symm.trans ((linearPosition_eq mesh firstFace lastFace firstSupport lastSupport checked).trans
    lastRead)

/-- Read the support of one original admitted target coordinate row without solving for any new coordinates. -/
public def ofRow {face : Fin right.flat.faceCount} {point : Vector3 Rational}
    (row : Coordinates (rightFaceCorners right face) point) : FaceSupport row.val.val :=
  inspect row.val.val row.val.property.1 row.val.property.2

end FaceSupport
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
