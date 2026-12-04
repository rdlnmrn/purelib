module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent.Frame
public import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Stability of convex reweighting on the same original lifted face

The six complementary masses at the original three vertices give a
single positive floor on the entire original face. A change in the
three convex weights bounds the induced change in the original four
tetrahedral weights.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct abs_of_nonnegative)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric SectionCoordinates abs_sumFin_le)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}

/-- A convex coefficient family for the three exact original face vertices. -/
public abbrev ConvexWeights :=
  { weights : Fin 3 → Rational // (∀ index, 0 ≤ weights index) ∧ sumFin weights = 1 }

/-- Reweight this original lift using the given checked convex coordinates. -/
public abbrev withWeights (seed : FaceLift prepared index weights) (coordinates : ConvexWeights) :
    FaceLift prepared index coordinates.val :=
  seed.reweight coordinates.val coordinates.property.1 coordinates.property.2

/-- The smallest original vertex mass on this complementary face. -/
private def sideMassFloor (seed : FaceLift prepared index weights) (side : Bool) : Rational :=
  let reading := fun slot => (seed.corners slot).mass seed.readings.label side
  min (reading 0) (min (reading 1) (reading 2))

/-- One lower bound on both retained normalization denominators throughout the original triangle. -/
public def massFloor (seed : FaceLift prepared index weights) : Rational :=
  min (sideMassFloor seed false) (sideMassFloor seed true)

/-- The positivity of all six original corner masses pays the same finite minimum. -/
public theorem massFloor_pos (seed : FaceLift prepared index weights) : 0 < seed.massFloor := by
  have positive (slot : Fin 3) : (seed.corners slot).Mixed seed.readings.label :=
    seed.admitted.faceSigns.mixed_of_linear_zero _ (seed.corner_affine_zero slot)
  exact Basic.lt_min (Basic.lt_min (positive 0).1 (Basic.lt_min (positive 1).1 (positive 2).1))
    (Basic.lt_min (positive 0).2 (Basic.lt_min (positive 1).2 (positive 2).2))

/-- The same minimum bounds the selected original corner on either complementary face. -/
private theorem massFloor_le_corner (seed : FaceLift prepared index weights) (side : Bool) (slot : Fin 3) :
    seed.massFloor ≤ (seed.corners slot).mass seed.readings.label side := by
  have sideFloor : seed.massFloor ≤ sideMassFloor seed side := by
    cases side
    · exact Basic.min_le_left _ _
    · exact Basic.min_le_right _ _
  apply sideFloor.trans
  have members : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide +kernel
  rcases members slot with rfl | rfl | rfl
  · exact Basic.min_le_left _ _
  · exact (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
  · exact (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)

/-- Masked mass is the affine reading of the exact original indicator values. -/
private theorem mass_eq_affine (point : Barycentric) (labels : Fin 4 → Bool) (side : Bool) :
    point.mass labels side = point.affine (fun vertex => if labels vertex = side then 1 else 0) := by
  apply sumFin_congr
  intro vertex
  change (if labels vertex = side then point.weight vertex else 0) =
    point.weight vertex * (if labels vertex = side then 1 else 0)
  by_cases member : labels vertex = side
  · rw [ite_eq_left member, ite_eq_left member, mul_one]
  · rw [ite_eq_right member, ite_eq_right member, mul_zero]

/-- Convex coordinates in the same original triangle preserve the common normalization floor. -/
public theorem massFloor_le (seed : FaceLift prepared index weights) {point : Barycentric}
    (coordinates : SectionCoordinates point seed.corners) (side : Bool) :
    seed.massFloor ≤ point.mass seed.readings.label side := by
  let values := fun vertex : Fin 4 => if seed.readings.label vertex = side then (1 : Rational) else 0
  have corner (slot : Fin 3) : seed.massFloor ≤ (seed.corners slot).affine values :=
    (seed.massFloor_le_corner side slot).trans_eq (mass_eq_affine (seed.corners slot) seed.readings.label side)
  rw [mass_eq_affine, coordinates.affine values]
  calc
    _ = sumFin (fun slot => coordinates.val slot * seed.massFloor) := by
      rw [sumFin_mul_right, coordinates.property.2.1, one_mul]
    _ ≤ _ := sumFin_le (fun slot =>
      Arithmetic.mul_le_mul_of_nonneg_left_direct (corner slot) (coordinates.property.1 slot))

/-- The total absolute change of three original face coordinates. -/
public def weightGap (first last : ConvexWeights) : Rational :=
  sumFin (fun slot => Fraction.abs (first.val slot - last.val slot))

/-- Read the original three absolute convex-weight gaps in their finite index order. -/
public theorem weightGap_eq (first last : ConvexWeights) :
    weightGap first last = sumFin (fun slot => Fraction.abs (first.val slot - last.val slot)) :=
  (rfl)

/-- Two original convex parameter vectors have total absolute weight gap at most two. -/
public theorem weightGap_le_two (first last : ConvexWeights) : weightGap first last ≤ 2 := by
  rw [weightGap_eq]
  calc
    _ ≤ sumFin (fun slot => first.val slot + last.val slot) := by
      apply sumFin_le
      intro slot
      rw [sub_eq_add_neg]
      have bound := abs_add_le_direct (first.val slot) (-(last.val slot))
      rw [abs_neg_direct, abs_of_nonnegative (first.property.1 slot), abs_of_nonnegative (last.property.1 slot)]
        at bound
      exact bound
    _ = 2 := by
      rw [sumFin_add, first.property.2, last.property.2]
      decide +kernel

/-- Convex reweighting does not enlarge the original total absolute coefficient change. -/
public theorem reweight_weightDistance_le (seed : FaceLift prepared index weights) (first last : ConvexWeights) :
    (seed.withWeights first).point.weightDistance (seed.withWeights last).point ≤ weightGap first last := by
  let left := seed.withWeights first
  let right := seed.withWeights last
  let change := fun slot => first.val slot - last.val slot
  have gap (vertex : Fin 4) :
      left.point.weight vertex - right.point.weight vertex =
        sumFin (fun slot => change slot * (seed.corners slot).weight vertex) := by
    rw [← left.coordinates.property.2.2 vertex, ← right.coordinates.property.2.2 vertex, ← sumFin_sub]
    apply sumFin_congr
    intro slot
    rw [left.weights_eq slot, right.weights_eq slot]
    exact (sub_mul _ _ _).symm
  have bounded (vertex : Fin 4) :
      Fraction.abs (left.point.weight vertex - right.point.weight vertex) ≤
        sumFin (fun slot => Fraction.abs (change slot) * (seed.corners slot).weight vertex) := by
    rw [gap vertex]
    refine (abs_sumFin_le _).trans_eq (sumFin_congr (fun slot => ?_))
    rw [abs_mul_direct, abs_of_nonnegative ((seed.corners slot).nonnegative vertex)]
  rw [left.point.weightDistance_eq]
  calc
    _ ≤ sumFin (fun vertex : Fin 4 => sumFin
        (fun slot => Fraction.abs (change slot) * (seed.corners slot).weight vertex)) := sumFin_le bounded
    _ = sumFin (fun slot => sumFin (fun vertex : Fin 4 =>
        Fraction.abs (change slot) * (seed.corners slot).weight vertex)) := sumFin_swap _
    _ = _ := by
      apply sumFin_congr
      intro slot
      rw [sumFin_mul_left, (seed.corners slot).total, mul_one]

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
