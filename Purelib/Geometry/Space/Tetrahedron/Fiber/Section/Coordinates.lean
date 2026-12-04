module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Quadrilateral
public import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Data.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Exact coordinates in the generated section triangles

A vertex permutation transports tetrahedral weights and the resulting
affine readings. A diagonal triangle reads the original four section
weights after removing its zero off-diagonal entry.
-/

namespace Purelib.Geometry.Space.Tetrahedron

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin (Bijection lastCases lastCases_castSucc lastCases_last)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

namespace Barycentric

/-- Read the original barycentric weights in the order supplied by the retained bijection. -/
public def reindex (point : Barycentric) (order : Bijection 4 4) : Barycentric where
  weight := fun index => point.weight (order.forward index)
  nonnegative := fun index => point.nonnegative (order.forward index)
  total := (sumFin_bijection order point.weight).trans point.total

/-- The reindexed point reads the original weight at the same original vertex. -/
public theorem reindex_weight (point : Barycentric) (order : Bijection 4 4) (index : Fin 4) :
    (point.reindex order).weight index = point.weight (order.forward index) := (rfl)

/-- Reindexing both affine inputs leaves the original signed scalar reading unchanged. -/
public theorem affine_reindex (point : Barycentric) (order : Bijection 4 4) (values : Fin 4 → Rational) :
    (point.reindex order).affine (fun index => values (order.forward index)) = point.affine values :=
  sumFin_bijection order (fun index => point.weight index * values index)

/-- Restore an affine reading from the reordered tetrahedron to its original vertex order. -/
public theorem affine_restore (point : Barycentric) (order : Bijection 4 4) (values : Fin 4 → Rational) :
    (point.reindex order.reverse).affine values = point.affine (fun index => values (order.forward index)) := by
  calc
    _ = (point.reindex order.reverse).affine
        (fun index => values (order.forward (order.reverse.forward index))) := by
      apply sumFin_congr
      intro index
      have original := (congrArg order.forward (order.reverse_forward index)).trans (order.forward_backward index)
      exact congrArg (fun source => (point.reindex order.reverse).weight index * values source) original.symm
    _ = _ := point.affine_reindex order.reverse (fun index => values (order.forward index))

/-- Restore the same spatial point from the reordered tetrahedron to its original vertex order. -/
public theorem position_restore (point : Barycentric) (order : Bijection 4 4) (vertices : Fin 4 → Vector3 Rational) :
    (point.reindex order.reverse).position vertices = point.position (fun index => vertices (order.forward index)) :=
  Vector3.ext (point.affine_restore order (fun index => (vertices index).t))
    (point.affine_restore order (fun index => (vertices index).r))
    (point.affine_restore order (fun index => (vertices index).s))

/-- Negating the vertex bank negates the original affine scalar reading. -/
public theorem affine_neg_value (point : Barycentric) (values : Fin 4 → Rational) :
    point.affine (fun index => -values index) = -point.affine values := by
  change sumFin (fun index => point.weight index * -values index) = _
  calc
    _ = sumFin (fun index => -(point.weight index * values index)) :=
      sumFin_congr (fun _ => mul_neg _ _)
    _ = _ := sumFin_neg _

/-- Strictly positive vertex values give a strictly positive affine reading everywhere. -/
public theorem affine_positive_of_all (point : Barycentric) (values : Fin 4 → Rational)
    (positive : ∀ index, 0 < values index) : 0 < point.affine values := by
  let floor := min (min (values 0) (values 1)) (min (values 2) (values 3))
  have strict : 0 < floor := Basic.lt_min (Basic.lt_min (positive 0) (positive 1))
    (Basic.lt_min (positive 2) (positive 3))
  have lower (index : Fin 4) : floor ≤ values index := by
    have members : ∀ slot : Fin 4, slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by decide +kernel
    rcases members index with rfl | rfl | rfl | rfl
    · exact (Basic.min_le_left _ _).trans (Basic.min_le_left _ _)
    · exact (Basic.min_le_left _ _).trans (Basic.min_le_right _ _)
    · exact (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
    · exact (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
  have comparable := sumFin_le (fun index => Arithmetic.mul_le_mul_of_nonneg_left_direct
    (lower index) (point.nonnegative index))
  rewrite [sumFin_mul_right, point.total, one_mul] at comparable
  exact strict.trans_le comparable

/-- Strictly negative vertex values give a strictly negative affine reading everywhere. -/
public theorem affine_negative_of_all (point : Barycentric) (values : Fin 4 → Rational)
    (negative : ∀ index, values index < 0) : point.affine values < 0 := by
  have sign := point.affine_positive_of_all (fun index => -values index) (fun index => by
    have positive := Arithmetic.neg_lt_neg_direct (negative index)
    rewrite [neg_zero] at positive
    exact positive)
  rewrite [point.affine_neg_value] at sign
  have original := Arithmetic.neg_lt_neg_direct sign
  rewrite [neg_neg, neg_zero] at original
  exact original

end Barycentric

/-- The actual nonnegative weights of an original point on three specified section corners. -/
public abbrev SectionCoordinates (point : Barycentric) (corners : Fin 3 → Barycentric) : Type :=
  { weights : Fin 3 → Rational // (∀ index, 0 ≤ weights index) ∧ sumFin weights = 1 ∧
    ∀ index : Fin 4, sumFin (fun corner => weights corner * (corners corner).weight index) = point.weight index }

namespace SectionCoordinates

/-- Changing the cyclic order of the section also permutes its actual coordinate weights. -/
public def reindex {point : Barycentric} {corners : Fin 3 → Barycentric}
    (coordinates : SectionCoordinates point corners) (order : Bijection 3 3) :
    SectionCoordinates point (fun index => corners (order.forward index)) :=
  ⟨fun index => coordinates.val (order.forward index), fun index => coordinates.property.1 (order.forward index),
    (sumFin_bijection order coordinates.val).trans coordinates.property.2.1,
    fun index => (sumFin_bijection order (fun corner => coordinates.val corner * (corners corner).weight index)).trans
      (coordinates.property.2.2 index)⟩

/-- Remove the final indexed entry of a four-entry scalar sum. -/
private theorem sum_four_split (entries : Fin 4 → Rational) :
    sumFin entries = sumFin (fun index : Fin 3 => entries index.castSucc) + entries 3 := by
  repeat rewrite [sumFin_succ]
  change entries 0 + (entries 1 + (entries 2 + (entries 3 + 0))) =
    entries 0 + (entries 1 + (entries 2 + 0)) + entries 3
  ring1

/-- Read one diagonal triangle's coordinates from the quadrilateral's actual weights. -/
public def ofQuadrilateral {values : Fin 4 → Rational} {cut : Quadrilateral values} {point : Barycentric}
    (coordinates : cut.Coordinates point) (order : Bijection 4 4)
    (omitted : coordinates.val.weight (order.forward 3) = 0) :
    SectionCoordinates point (fun slot => cut.corner (order.forward slot.castSucc)) := by
  let weights := fun index : Fin 3 => coordinates.val.weight (order.forward index.castSucc)
  have total : sumFin weights = 1 := by
    have same := sumFin_bijection order coordinates.val.weight
    rewrite [sum_four_split, omitted, add_zero] at same
    exact same.trans coordinates.val.total
  refine ⟨weights, fun index => coordinates.val.nonnegative (order.forward index.castSucc), total, fun index => ?_⟩
  let contribution := fun corner => coordinates.val.weight corner * (cut.corner corner).weight index
  have sum := sumFin_bijection order contribution
  rewrite [sum_four_split] at sum
  have removed : contribution (order.forward 3) = 0 := by
    dsimp only [contribution]
    rewrite [omitted]
    exact zero_mul _
  rewrite [removed, add_zero] at sum
  exact sum.trans (coordinates.property.2 index)

/-- Restore a diagonal triangle's exact original quadrilateral coefficients, padding the omitted slot by zero.

The supplied order keeps the displayed triangle's three slots. Its last
slot names one of the original off-diagonal corners, and the returned
readback preserves each displayed coefficient and that exact zero.
-/
public def toQuadrilateral {values : Fin 4 → Rational} {cut : Quadrilateral values} {point : Barycentric}
    (order : Bijection 4 4) (omitted : order.forward 3 = 1 ∨ order.forward 3 = 2)
    (coordinates : SectionCoordinates point (fun slot => cut.corner (order.forward slot.castSucc))) :
    {restored : cut.Coordinates point //
      (∀ slot : Fin 3, restored.val.weight (order.forward slot.castSucc) = coordinates.val slot) ∧
        restored.val.weight (order.forward 3) = 0} := by
  let padded := lastCases (0 : Rational) coordinates.val
  have pads (slot : Fin 3) : padded slot.castSucc = coordinates.val slot :=
    lastCases_castSucc 0 coordinates.val slot
  have last : padded 3 = 0 := lastCases_last 0 coordinates.val
  have total : sumFin padded = 1 := by
    rw [sum_four_split, last, add_zero]
    exact (sumFin_congr pads).trans coordinates.property.2.1
  have nonnegative (slot : Fin 4) : 0 ≤ padded slot := by
    by_cases earlier : slot.val < 3
    · let original : Fin 3 := ⟨slot.val, earlier⟩
      have same : original.castSucc = slot := Fin.ext rfl
      exact (coordinates.property.1 original).trans_eq ((pads original).symm.trans (congrArg padded same))
    · have selected : slot = 3 := Fin.ext
        (Nat.le_antisymm (Nat.le_of_lt_succ slot.isLt) (Nat.le_of_not_lt earlier))
      exact (le_rfl : (0 : Rational) ≤ 0).trans_eq (last.symm.trans (congrArg padded selected.symm))
  let arranged : Barycentric := ⟨padded, nonnegative, total⟩
  let restored := arranged.reindex order.reverse
  have read (slot : Fin 4) : restored.weight (order.forward slot) = padded slot := by
    rw [Barycentric.reindex_weight, order.reverse_forward, order.backward_forward]
  have missing : restored.weight (order.forward 3) = 0 := (read 3).trans last
  have chosen : restored.weight 1 = 0 ∨ restored.weight 2 = 0 :=
    omitted.elim (fun first => .inl ((congrArg restored.weight first).symm.trans missing))
      (fun second => .inr ((congrArg restored.weight second).symm.trans missing))
  have actual (index : Fin 4) :
      restored.affine (fun corner => (cut.corner corner).weight index) = point.weight index := by
    let contribution (corner : Fin 4) := restored.weight corner * (cut.corner corner).weight index
    change sumFin contribution = _
    rw [← sumFin_bijection order contribution, sum_four_split]
    have zero : contribution (order.forward 3) = 0 := by
      change restored.weight (order.forward 3) * (cut.corner (order.forward 3)).weight index = 0
      rw [missing, zero_mul]
    rw [zero, add_zero]
    refine (sumFin_congr (fun slot => ?_)).trans (coordinates.property.2.2 index)
    exact congrArg (fun value => value * (cut.corner (order.forward slot.castSucc)).weight index)
      ((read slot.castSucc).trans (pads slot))
  exact ⟨⟨restored, chosen, actual⟩, fun slot => (read slot.castSucc).trans (pads slot), missing⟩

/-- Read an affine value of the original point as the same combination of the three corner readings. -/
public theorem affine {point : Barycentric} {corners : Fin 3 → Barycentric}
    (coordinates : SectionCoordinates point corners) (values : Fin 4 → Rational) :
    point.affine values = sumFin (fun corner => coordinates.val corner * (corners corner).affine values) := by
  change sumFin (fun index => point.weight index * values index) = _
  calc
    _ = sumFin (fun index =>
        sumFin (fun corner => coordinates.val corner * (corners corner).weight index) * values index) :=
      sumFin_congr (fun index =>
        congrArg (fun weight : Rational => weight * values index) (coordinates.property.2.2 index).symm)
    _ = sumFin (fun index => sumFin (fun corner =>
        coordinates.val corner * ((corners corner).weight index * values index))) := by
      apply sumFin_congr
      intro index
      rewrite [← sumFin_mul_right]
      exact sumFin_congr (fun _ => mul_assoc _ _ _)
    _ = sumFin (fun corner => sumFin (fun index =>
        coordinates.val corner * ((corners corner).weight index * values index))) :=
      sumFin_swap _
    _ = _ := by
      apply sumFin_congr
      intro corner
      rewrite [sumFin_mul_left]
      rfl

/-- A convex combination of zero section corners has zero affine reading. -/
public theorem affine_zero {point : Barycentric} {corners : Fin 3 → Barycentric}
    (coordinates : SectionCoordinates point corners) (values : Fin 4 → Rational)
    (zero : ∀ corner, (corners corner).affine values = 0) : point.affine values = 0 := by
  rewrite [coordinates.affine values]
  exact (sumFin_congr (fun corner => (congrArg (fun value : Rational => coordinates.val corner * value)
    (zero corner)).trans (mul_zero _))).trans sumFin_zero

/-- The original affine combination of the three displayed points gives tetrahedral weights. -/
public def point (corners : Fin 3 → Barycentric) (weights : Fin 3 → Rational)
    (nonnegative : ∀ corner, 0 ≤ weights corner) (total : sumFin weights = 1) : Barycentric where
  weight index := sumFin (fun corner => weights corner * (corners corner).weight index)
  nonnegative index := weight_sum_nonnegative _ (fun corner =>
    Arithmetic.mul_nonneg_direct (nonnegative corner) ((corners corner).nonnegative index))
  total := by
    rewrite [sumFin_swap]
    calc
      _ = sumFin weights := by
        apply sumFin_congr
        intro corner
        rewrite [sumFin_mul_left, (corners corner).total]
        exact mul_one _
      _ = _ := total

/-- The same supplied weights give exact section coordinates at their convex combination. -/
public def ofWeights (corners : Fin 3 → Barycentric) (weights : Fin 3 → Rational)
    (nonnegative : ∀ corner, 0 ≤ weights corner) (total : sumFin weights = 1) :
    SectionCoordinates (point corners weights nonnegative total) corners :=
  ⟨weights, nonnegative, total, fun _ => rfl⟩

/-- An explicit coordinate combination retains every supplied weight in its original slot. -/
public theorem ofWeights_val (corners : Fin 3 → Barycentric) (weights : Fin 3 → Rational)
    (nonnegative : ∀ corner, 0 ≤ weights corner) (total : sumFin weights = 1) (slot : Fin 3) :
    (ofWeights corners weights nonnegative total).val slot = weights slot := (rfl)

end SectionCoordinates

end Purelib.Geometry.Space.Tetrahedron
