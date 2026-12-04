module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Coverage
public import Purelib.Geometry.Space.Face.Chart
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Surfaces.Triangulation.AffineCut

/-! # The actual child vertices above original target vertices -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetFaceRows.Coverage

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order (entry_le_sumFin)
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Face (Chart)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open AffineCut (Coordinates triangleEdge trianglePosition_weight_eq sum_cyclic)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {right : Prepared input equation} {index : Fin right.flat.faceCount}
  {count : Nat} {children : Fin count → Fin 3 → Vector3 Rational}
  {rows : ∀ child, TargetFaceRows right index (children child)}

/-- A convex normalized row has a first actual coordinate with strictly positive weight. -/
private def positiveSlot (weights : Fin 3 → Rational) (nonnegative : ∀ slot, 0 ≤ weights slot)
    (total : sumFin weights = 1) : {slot : Fin 3 // 0 < weights slot} := by
  match Check.check (fun slot => ¬ 0 < weights slot) with
  | .valid nonpositive =>
    have zero (slot : Fin 3) : weights slot = 0 :=
      Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct (nonpositive slot)) (nonnegative slot)
    have empty : sumFin weights = (0 : Rational) := (sumFin_congr zero).trans sumFin_zero
    exact ((by decide +kernel : (1 : Rational) ≠ 0) (total.symm.trans empty)).elim
  | .invalid slot found =>
    if positive : 0 < weights slot then exact ⟨slot, positive⟩
    else exact (found positive).elim

/-- Every original target vertex is the exact position of an actual retained child corner.

Locate the original vertex in the checked cover and retain one child
corner with positive weight in that location. In all other original
target coordinates the convex sum vanishes, which forces those
coordinates of the selected child corner itself to vanish.
-/
public def locateVertex (cover : Coverage rows)
    (chart : Chart (triangleEdge (rightFaceCorners right index) 1) (triangleEdge (rightFaceCorners right index) 2))
    (vertex : Fin 3) :
    (child : Fin count) × {slot : Fin 3 // children child slot = rightFaceCorners right index vertex} := by
  let unit := fun slot : Fin 3 => if slot = vertex then (1 : Rational) else 0
  have nonnegative (slot : Fin 3) : 0 ≤ unit slot := by
    unfold unit
    by_cases same : slot = vertex
    · rw [ite_eq_left same]
      decide +kernel
    · rw [ite_eq_right same]
  have total : sumFin unit = 1 := sumFin_ite_eq vertex (fun _ => 1)
  let found := cover.locate unit nonnegative total
  let picked := positiveSlot found.2.val.val found.2.val.property.1 found.2.val.property.2
  let combined := Coordinates.compose (rows found.1) found.2
  have reads (slot : Fin 3) : combined.val.val slot = unit slot :=
    trianglePosition_weight_eq chart combined.val.property.2 total
      (combined.property.trans (right.linearPosition_coordinates index unit)) slot
  have vanishes (slot : Fin 3) (different : slot ≠ vertex) :
      (rows found.1 picked.val).val.val slot = 0 := by
    let summands := fun child : Fin 3 => found.2.val.val child * (rows found.1 child).val.val slot
    have zero : sumFin summands = 0 :=
      (Coordinates.compose_weight (rows found.1) found.2 slot).symm.trans
        ((reads slot).trans (ite_eq_right different))
    have nonneg (child : Fin 3) : 0 ≤ summands child :=
      Arithmetic.mul_nonneg_direct (found.2.val.property.1 child) ((rows found.1 child).val.property.1 slot)
    have bound := (entry_le_sumFin summands nonneg picked.val).trans_eq zero
    apply Basic.le_antisymm _ _ ?_ ((rows found.1 picked.val).val.property.1 slot)
    exact Arithmetic.le_of_not_gt_direct (fun positive =>
      ((Arithmetic.mul_pos_direct picked.property positive).trans_le bound).false)
  let last := rows found.1 picked.val
  have vertexOne : last.val.val vertex = 1 := by
    have full := (sum_cyclic last.val.val vertex).symm.trans last.val.property.2
    rw [vanishes _ (Purelib.Topology.Surface.Triangulation.Corner.next_position_ne vertex),
      vanishes _ (Purelib.Topology.Surface.Triangulation.Corner.previous_position_ne vertex).1,
      add_zero, add_zero] at full
    exact full
  have rowEq (slot : Fin 3) : last.val.val slot = unit slot := by
    by_cases same : slot = vertex
    · rw [same]
      exact vertexOne.trans (ite_eq_left rfl).symm
    · exact (vanishes slot same).trans (ite_eq_right same).symm
  have readCoordinate (get : Vector3 Rational → Rational) :
      sumFin (fun slot => last.val.val slot * get (rightFaceCorners right index slot)) =
        get (rightFaceCorners right index vertex) := by
    refine (sumFin_congr (right := fun slot => if slot = vertex then get (rightFaceCorners right index slot) else 0)
      (fun slot => ?_)).trans (sumFin_ite_eq vertex (fun slot => get (rightFaceCorners right index slot)))
    rw [rowEq, show unit slot = (if slot = vertex then 1 else 0) from rfl]
    by_cases same : slot = vertex
    · rw [ite_eq_left same, ite_eq_left same, one_mul]
    · rw [ite_eq_right same, ite_eq_right same, zero_mul]
  exact ⟨found.1, picked.val, last.property.symm.trans
    (Vector3.ext (readCoordinate Vector3.t) (readCoordinate Vector3.r) (readCoordinate Vector3.s))⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetFaceRows.Coverage
