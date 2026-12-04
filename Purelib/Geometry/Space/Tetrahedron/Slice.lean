module

public import Purelib.Geometry.Space.Tetrahedron.Fiber
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Radial coordinates on a triangular tetrahedron slice

Fixing the first original barycentric weight leaves a triangle. One clock
runs from the next original vertex towards the opposite edge, and the other
selects the point on that edge. The inverse retains the original four weights.
-/

namespace Purelib.Geometry.Space.Tetrahedron.Barycentric

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- An affine coordinate repeated at three original corners depends only on the first weight. -/
public theorem affine_first (point : Barycentric) (first last : Rational) :
    point.affine (Fin.cases first (fun _ => last)) =
      point.weight 0 * first + (1 - point.weight 0) * last := by
  change sumFin (fun index => point.weight index * Fin.cases first (fun _ => last) index) = _
  rw [sumFin_succ]
  change point.weight 0 * first + sumFin (fun index : Fin 3 => point.weight index.succ * last) = _
  rw [sumFin_mul_right]
  have total := point.total
  rw [sumFin_succ] at total
  have tail : sumFin (fun index : Fin 3 => point.weight index.succ) = 1 - point.weight 0 := by
    calc
      _ = (point.weight 0 + sumFin (fun index : Fin 3 => point.weight index.succ)) - point.weight 0 := by ring1
      _ = _ := by rw [total]
  rw [tail]

/-- The original tetrahedral weights of a slice at fixed outgoing mass and two affine radial parameters. -/
@[expose] public def sliceWeights (mass edge time : Rational) : Fin 4 → Rational :=
  Fin.cases (1 - mass) (Fin.cases (mass * (1 - time))
    (Fin.cases (mass * time * (1 - edge)) (fun _ => mass * time * edge)))

/-- The two unit clocks give an exact point of the triangular slice in the original tetrahedron.

The first weight is one minus the retained mass. The second carries the
remaining apex weight, and the third and fourth split the opposite edge.
-/
@[expose] public def slicePoint (mass edge time : Rational) (massWithin : 0 ≤ mass ∧ mass ≤ 1)
    (edgeWithin : 0 ≤ edge ∧ edge ≤ 1) (timeWithin : 0 ≤ time ∧ time ≤ 1) : Barycentric where
  weight := sliceWeights mass edge time
  nonnegative := by
    intro slot
    have choices : ∀ slot : Fin 4, slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by decide +kernel
    rcases choices slot with rfl | rfl | rfl | rfl
    · exact Arithmetic.sub_nonneg_direct massWithin.2
    · exact Arithmetic.mul_nonneg_direct massWithin.1 (Arithmetic.sub_nonneg_direct timeWithin.2)
    · exact Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct massWithin.1 timeWithin.1)
        (Arithmetic.sub_nonneg_direct edgeWithin.2)
    · exact Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct massWithin.1 timeWithin.1) edgeWithin.1
  total := by
    repeat rw [sumFin_succ]
    change (1 - mass) + (mass * (1 - time) + (mass * time * (1 - edge) + (mass * time * edge + 0))) = 1
    ring1

/-- Equal original indexed weights give the same physical point in the same tetrahedron. -/
public theorem position_of_weights (first last : Barycentric) (vertices : Fin 4 → Vector3 Rational)
    (same : ∀ slot, first.weight slot = last.weight slot) : first.position vertices = last.position vertices :=
  let read := fun (coordinate : Vector3 Rational → Rational) =>
    sumFin_congr (fun slot => congrArg (fun weight => weight * coordinate (vertices slot)) (same slot))
  Vector3.ext (read Vector3.t) (read Vector3.r) (read Vector3.s)

/-- Read an affine scalar directly from the four original bounded vertex values. -/
public theorem affine_four (point : Barycentric) (values : Fin 4 → Rational) :
    point.affine values = point.weight 0 * values 0 + point.weight 1 * values 1 +
      point.weight 2 * values 2 + point.weight 3 * values 3 := by
  unfold affine
  repeat rw [sumFin_succ]
  change point.weight 0 * values 0 + (point.weight 1 * values 1 +
    (point.weight 2 * values 2 + (point.weight 3 * values 3 + 0))) = _
  ring1

/-- The same affine scalar is linear in the radial clock at a fixed opposite-edge parameter. -/
public theorem slicePoint_affine (mass edge time : Rational) (massWithin : 0 ≤ mass ∧ mass ≤ 1)
    (edgeWithin : 0 ≤ edge ∧ edge ≤ 1) (timeWithin : 0 ≤ time ∧ time ≤ 1) (values : Fin 4 → Rational) :
    (slicePoint mass edge time massWithin edgeWithin timeWithin).affine values =
      ((1 - mass) * values 0 + mass * values 1) +
        (mass * (values 2 - values 1) + mass * (values 3 - values 2) * edge) * time := by
  rw [affine_four]
  change (1 - mass) * values 0 + mass * (1 - time) * values 1 +
    mass * time * (1 - edge) * values 2 + mass * time * edge * values 3 = _
  ring1

set_option genInjectivity false in
/-- Two retained clocks recover the original four weights of a point in the slice. -/
public structure SliceCoordinates (point : Barycentric) (mass : Rational) where
  /-- The exact parameter along the original opposite edge. -/
  edge : Rational
  /-- The exact parameter from the original slice apex. -/
  time : Rational
  /-- The original opposite-edge parameter lies in the closed unit interval. -/
  edgeWithin : 0 ≤ edge ∧ edge ≤ 1
  /-- The original apex-to-edge parameter lies in the closed unit interval. -/
  timeWithin : 0 ≤ time ∧ time ≤ 1
  /-- The actual clocks recover every original coordinate of the input point. -/
  weights_eq : ∀ slot, sliceWeights mass edge time slot = point.weight slot

/-- Recover both original radial parameters away from the apex of the triangular slice.

The last two positive total weights determine the radius, and their ratio
selects the opposite-edge parameter. The returned identities preserve the
original four indexed weights exactly.
-/
public def sliceCoordinates (point : Barycentric) (mass : Rational) (positive : 0 < mass)
    (onPlane : point.weight 0 = 1 - mass) (offApex : 0 < point.weight 2 + point.weight 3) :
    SliceCoordinates point mass := by
  let outer := point.weight 2 + point.weight 3
  let time := outer / mass
  let edge := point.weight 3 / outer
  have total := point.total
  repeat rw [sumFin_succ] at total
  change point.weight 0 + (point.weight 1 + (point.weight 2 + (point.weight 3 + 0))) = 1 at total
  have rest : point.weight 1 + outer = mass := by
    calc
      _ = point.weight 0 + (point.weight 1 + (point.weight 2 + (point.weight 3 + 0))) - (1 - mass) := by
        rw [onPlane]
        dsimp only [outer]
        ring1
      _ = _ := by rw [total]; ring1
  have outer_le : outer ≤ mass := by
    have added := Arithmetic.add_le_add_direct (point.nonnegative 1) (le_refl outer)
    rw [zero_add, rest] at added
    exact added
  have last_le : point.weight 3 ≤ outer := by
    have added := Arithmetic.add_le_add_direct (point.nonnegative 2) (le_refl (point.weight 3))
    rw [zero_add] at added
    exact added
  have edgeWithin : 0 ≤ edge ∧ edge ≤ 1 :=
    ⟨Field.div_nonneg_direct (point.nonnegative 3) offApex.le,
      (Field.div_le_iff_pos offApex).2 ((one_mul outer).symm ▸ last_le)⟩
  have timeWithin : 0 ≤ time ∧ time ≤ 1 :=
    ⟨Field.div_nonneg_direct offApex.le positive.le,
      (Field.div_le_iff_pos positive).2 ((one_mul mass).symm ▸ outer_le)⟩
  have time_eq : mass * time = outer := by
    rw [mul_comm, Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
  have edge_eq : outer * edge = point.weight 3 := by
    rw [mul_comm, Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ offApex.ne']
  refine ⟨edge, time, edgeWithin, timeWithin, ?_⟩
  intro slot
  have choices : ∀ slot : Fin 4, slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by decide +kernel
  rcases choices slot with rfl | rfl | rfl | rfl
  · exact onPlane.symm
  · change mass * (1 - time) = point.weight 1
    calc
      _ = mass - mass * time := by ring1
      _ = point.weight 1 := by rw [time_eq, ← rest]; ring1
  · change mass * time * (1 - edge) = point.weight 2
    rw [time_eq]
    calc
      _ = outer - outer * edge := by ring1
      _ = _ := by rw [edge_eq]; dsimp only [outer]; ring1
  · change mass * time * edge = point.weight 3
    rw [time_eq, edge_eq]

end Purelib.Geometry.Space.Tetrahedron.Barycentric
