module

public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Facet
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
public import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Exact rational central projection and affine facet pullbacks -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat.Fraction (Rational mul_left_cancel_of_nonzero)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct div_mul_cancel_of_ne mul_inv_cancel)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The signed slope of the affine plane along the ray from the fixed centre to a source point. -/
@[expose] public def centralSlope (plane : Plane3 Rational) (center point : Vector3 Rational) : Rational :=
  plane.normal.dot (Vector3.displacement center point)

/-- The finite signed step along the ray from the fixed centre to the source point. -/
@[expose] public def centralStep (plane : Plane3 Rational) (center point : Vector3 Rational) : Rational :=
  -level plane center / centralSlope plane center point

/-- The rational projection of a point to an affine plane along the ray through the fixed centre. -/
@[expose] public def centralPoint (plane : Plane3 Rational) (center point : Vector3 Rational) : Vector3 Rational :=
  center.add ((Vector3.displacement center point).scale (centralStep plane center point))

/-- A negative centre level and strictly positive oriented ray slope give a positive projection step. -/
public theorem centralStep_pos (plane : Plane3 Rational) (center point : Vector3 Rational)
    (below : level plane center < 0) (slope : 0 < centralSlope plane center point) :
    0 < centralStep plane center point := by
  have negative : 0 - level plane center = -level plane center := by ring1
  exact Field.div_pos_direct ((Arithmetic.sub_pos_direct below).trans_eq negative) slope

/-- Multiplying by the retained nonzero slope recovers the original negative centre level. -/
public theorem centralStep_mul_slope (plane : Plane3 Rational) (center point : Vector3 Rational)
    (transverse : centralSlope plane center point ≠ 0) :
    centralStep plane center point * centralSlope plane center point = -level plane center :=
  div_mul_cancel_of_ne _ _ transverse

/-- An affine level changes along this same centre-to-point ray by its exact signed slope. -/
public theorem level_onRay (plane : Plane3 Rational) (center point : Vector3 Rational) (step : Rational) :
    level plane (center.add ((Vector3.displacement center point).scale step)) =
      level plane center + step * centralSlope plane center point := by
  unfold level centralSlope Vector3.add Vector3.dot Vector3.scale Vector3.displacement
  dsimp only
  ring1

/-- A transverse central projection is an exact zero of the original target affine plane. -/
public theorem centralPoint_zero (plane : Plane3 Rational) (center point : Vector3 Rational)
    (transverse : centralSlope plane center point ≠ 0) :
    level plane (centralPoint plane center point) = 0 := by
  unfold centralPoint
  rw [level_onRay, centralStep_mul_slope plane center point transverse]
  ring1

/-- Pull back an affine target facet through the same central ray after clearing its oriented slope. -/
public def centralPullback (plane facet : Plane3 Rational) (center : Vector3 Rational) : Plane3 Rational :=
  let normal := (plane.normal.scale (level facet center)).sub (facet.normal.scale (level plane center))
  ⟨normal, -(normal.dot center)⟩

/-- The pulled-back affine level reads the original projected facet level times the original ray slope. -/
public theorem centralPullback_read (plane facet : Plane3 Rational) (center point : Vector3 Rational)
    (transverse : centralSlope plane center point ≠ 0) :
    level (centralPullback plane facet center) point =
      centralSlope plane center point * level facet (centralPoint plane center point) := by
  calc
    _ = centralSlope plane center point * level facet center -
          level plane center * centralSlope facet center point := by
      unfold centralPullback centralSlope level Vector3.dot Vector3.displacement Vector3.scale Vector3.sub
      dsimp only
      ring1
    _ = centralSlope plane center point *
        (level facet center + centralStep plane center point * centralSlope facet center point) := by
      calc
        _ = centralSlope plane center point * level facet center +
            (centralStep plane center point * centralSlope plane center point) *
              centralSlope facet center point := by
          rw [centralStep_mul_slope plane center point transverse]
          ring1
        _ = _ := by ring1
    _ = _ := by unfold centralPoint; rw [level_onRay]

/-- A convex combination of strictly positive ray slopes is strictly positive. -/
private theorem weightedMass_pos (weights factors : Fin 3 → Rational) (nonnegative : ∀ slot, 0 ≤ weights slot)
    (total : sumFin weights = 1) (positive : ∀ slot, 0 < factors slot) :
    0 < sumFin (fun slot => weights slot * factors slot) := by
  let floor := min (factors 0) (min (factors 1) (factors 2))
  have positiveFloor : 0 < floor := Basic.lt_min (positive 0) (Basic.lt_min (positive 1) (positive 2))
  have floor_le (slot : Fin 3) : floor ≤ factors slot := by
    have choices : ∀ slot : Fin 3, slot = 0 ∨ slot = 1 ∨ slot = 2 := by decide +kernel
    rcases choices slot with rfl | rfl | rfl
    · exact Basic.min_le_left _ _
    · exact (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
    · exact (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
  have bound := sumFin_le (fun slot => Arithmetic.mul_le_mul_of_nonneg_left_direct (floor_le slot)
    (nonnegative slot))
  change sumFin (fun slot => weights slot * floor) ≤ _ at bound
  rw [sumFin_mul_right, total, one_mul] at bound
  exact positiveFloor.trans_le bound

/-- Rescale each original convex coefficient by a positive finite factor, then normalize their sum to one. -/
public def scaleWeights (weights factors : Fin 3 → Rational) (nonnegative : ∀ slot, 0 ≤ weights slot)
    (total : sumFin weights = 1) (positive : ∀ slot, 0 < factors slot) :
    { result : Fin 3 → Rational // (∀ slot, 0 ≤ result slot) ∧ sumFin result = 1 } := by
  let mass := sumFin (fun slot => weights slot * factors slot)
  have massPositive : 0 < mass := weightedMass_pos weights factors nonnegative total positive
  let result (slot : Fin 3) := weights slot * factors slot / mass
  refine ⟨result, fun slot => Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct (nonnegative slot) (positive slot).le) massPositive.le, ?_⟩
  unfold result
  simp only [div_eq_mul_inv_direct]
  rw [sumFin_mul_right, mul_inv_cancel _ massPositive.ne']

/-- The normalized coefficient keeps the original slot's positive scaling factor. -/
public theorem scaleWeights_read (weights factors : Fin 3 → Rational) (nonnegative : ∀ slot, 0 ≤ weights slot)
    (total : sumFin weights = 1) (positive : ∀ slot, 0 < factors slot) (slot : Fin 3) :
    (scaleWeights weights factors nonnegative total positive).val slot =
      weights slot * factors slot / sumFin (fun column => weights column * factors column) := (rfl)

/-- Every prescribed target weight family has inverse source weights using the reciprocal factors. -/
public theorem scaleWeights_inverse (weights factors : Fin 3 → Rational) (nonnegative : ∀ slot, 0 ≤ weights slot)
    (total : sumFin weights = 1) (positive : ∀ slot, 0 < factors slot) :
    let inverse := scaleWeights weights (fun slot => (factors slot)⁻¹) nonnegative total
      (fun slot => Field.inv_pos_direct (positive slot))
    let forward := scaleWeights inverse.val factors inverse.property.1 inverse.property.2 positive
    ∀ slot, forward.val slot = weights slot := by
  dsimp only
  let inverseMap := fun slot => (factors slot)⁻¹
  let inversePositive (slot : Fin 3) := Field.inv_pos_direct (positive slot)
  let inverse := scaleWeights weights inverseMap nonnegative total inversePositive
  let mass := sumFin (fun slot => weights slot * inverseMap slot)
  let weighted := fun slot => inverse.val slot * factors slot
  let scale := sumFin weighted
  have scalePos : 0 < scale := weightedMass_pos _ factors inverse.property.1 inverse.property.2 positive
  have product (slot : Fin 3) : weighted slot = weights slot / mass := by
    unfold weighted
    rw [scaleWeights_read]
    change weights slot * (factors slot)⁻¹ / mass * factors slot = weights slot / mass
    simp only [div_eq_mul_inv_direct]
    calc
      _ = weights slot * (factors slot * (factors slot)⁻¹) * mass⁻¹ := by ring1
      _ = _ := by rw [mul_inv_cancel _ (positive slot).ne', mul_one]
  have scaleRead : scale = mass⁻¹ := by
    unfold scale
    rw [sumFin_congr product]
    simp only [div_eq_mul_inv_direct]
    rw [sumFin_mul_right, total, one_mul]
  intro slot
  rw [scaleWeights_read]
  change weighted slot / scale = weights slot
  apply mul_left_cancel_of_nonzero scalePos.ne'
  calc
    _ = (weighted slot / scale) * scale := by ring1
    _ = weighted slot := div_mul_cancel_of_ne _ _ scalePos.ne'
    _ = weights slot / mass := product slot
    _ = _ := by rw [scaleRead, div_eq_mul_inv_direct]; ring1

/-- The slope at an original convex point is the same convex combination of the source corner slopes. -/
public theorem centralSlope_trianglePosition (plane : Plane3 Rational) (center : Vector3 Rational)
    (source : Fin 3 → Vector3 Rational) (weights : Fin 3 → Rational) (total : sumFin weights = 1) :
    centralSlope plane center (trianglePosition source weights) =
      sumFin (fun slot => weights slot * centralSlope plane center (source slot)) := by
  have slope_eq (point : Vector3 Rational) :
      centralSlope plane center point = level plane point - level plane center := by
    unfold centralSlope level Vector3.dot Vector3.displacement
    dsimp only
    ring1
  rw [slope_eq, level_trianglePosition _ _ _ total]
  calc
    _ = sumFin (fun slot => weights slot * level plane (source slot)) -
        sumFin (fun slot => weights slot * level plane center) := by rw [sumFin_mul_right, total, one_mul]
    _ = _ := by
      rw [← sumFin_sub]
      exact sumFin_congr fun slot => by rw [slope_eq]; ring1

/-- The scaled target convex coordinates reconstruct a central projection coordinate. -/
private theorem projectedCoordinate (source weights targetWeights steps : Fin 3 → Rational)
    (center step : Rational) (sourceTotal : sumFin weights = 1) (targetTotal : sumFin targetWeights = 1)
    (scaled : ∀ slot, targetWeights slot * steps slot = weights slot * step) :
    sumFin (fun slot => targetWeights slot * (center + steps slot * (source slot - center))) =
      center + step * (sumFin (fun slot => weights slot * source slot) - center) := by
  calc
    _ = sumFin (fun slot => targetWeights slot * center +
        (weights slot * step) * (source slot - center)) := by
      exact sumFin_congr fun slot => by rw [← scaled]; ring1
    _ = center + step * sumFin (fun slot => weights slot * (source slot - center)) := by
      rw [sumFin_add, sumFin_mul_right, targetTotal, one_mul]
      apply congrArg (fun value : Rational => center + value)
      rw [← sumFin_mul_left]
      exact sumFin_congr fun slot => by ring1
    _ = _ := by
      apply congrArg (fun value : Rational => center + step * value)
      calc
        _ = sumFin (fun slot => weights slot * source slot - weights slot * center) := by
          exact sumFin_congr fun slot => by ring1
        _ = _ := by rw [sumFin_sub, sumFin_mul_right, sourceTotal, one_mul]

/-- Central projection of a closed source triangle reweights its original projected corners exactly. -/
public theorem centralPoint_trianglePosition (plane : Plane3 Rational) (center : Vector3 Rational)
    (source : Fin 3 → Vector3 Rational) (weights : Fin 3 → Rational) (nonnegative : ∀ slot, 0 ≤ weights slot)
    (total : sumFin weights = 1) (positive : ∀ slot, 0 < centralSlope plane center (source slot)) :
    let reweight := scaleWeights weights (fun slot => centralSlope plane center (source slot))
      nonnegative total positive
    trianglePosition (fun slot => centralPoint plane center (source slot)) reweight.val =
      centralPoint plane center (trianglePosition source weights) := by
  let slope := fun slot => centralSlope plane center (source slot)
  let mass := sumFin (fun slot => weights slot * slope slot)
  let reweight := scaleWeights weights slope nonnegative total positive
  have massRead : centralSlope plane center (trianglePosition source weights) = mass :=
    centralSlope_trianglePosition plane center source weights total
  have product (slot : Fin 3) : reweight.val slot * centralStep plane center (source slot) =
      weights slot * centralStep plane center (trianglePosition source weights) := by
    rw [scaleWeights_read]
    unfold centralStep
    rw [massRead]
    change weights slot * slope slot / mass * (-level plane center / slope slot) =
      weights slot * (-level plane center / mass)
    simp only [div_eq_mul_inv_direct]
    calc
      _ = weights slot * (-level plane center * mass⁻¹) * (slope slot * (slope slot)⁻¹) := by ring1
      _ = _ := by rw [mul_inv_cancel _ (positive slot).ne', mul_one]
  change trianglePosition (fun slot => centralPoint plane center (source slot)) reweight.val =
    centralPoint plane center (trianglePosition source weights)
  apply Vector3.ext
  · exact projectedCoordinate (fun slot => (source slot).t) weights reweight.val
      (fun slot => centralStep plane center (source slot)) center.t
      (centralStep plane center (trianglePosition source weights)) total reweight.property.2 product
  · exact projectedCoordinate (fun slot => (source slot).r) weights reweight.val
      (fun slot => centralStep plane center (source slot)) center.r
      (centralStep plane center (trianglePosition source weights)) total reweight.property.2 product
  · exact projectedCoordinate (fun slot => (source slot).s) weights reweight.val
      (fun slot => centralStep plane center (source slot)) center.s
      (centralStep plane center (trianglePosition source weights)) total reweight.property.2 product

/-- Every point in the original convex triangle has a strictly positive common ray denominator. -/
public theorem centralSlope_trianglePosition_pos (plane : Plane3 Rational) (center : Vector3 Rational)
    (source : Fin 3 → Vector3 Rational) (weights : Fin 3 → Rational) (nonnegative : ∀ slot, 0 ≤ weights slot)
    (total : sumFin weights = 1) (positive : ∀ slot, 0 < centralSlope plane center (source slot)) :
    0 < centralSlope plane center (trianglePosition source weights) := by
  rw [centralSlope_trianglePosition plane center source weights total]
  exact weightedMass_pos weights _ nonnegative total positive

/-- Every closed target triangle point has centered inverse weights in the original source triangle.

Reciprocal positive slope factors recover the corresponding original convex
point exactly, and all three source slots retain their original support.
-/
public def centralInverseCoordinates (plane : Plane3 Rational) (center : Vector3 Rational)
    (source : Fin 3 → Vector3 Rational) {projected : Vector3 Rational}
    (positive : ∀ slot, 0 < centralSlope plane center (source slot))
    (target : Coordinates (fun slot => centralPoint plane center (source slot)) projected) :
    { original : Fin 3 → Rational // (∀ slot, 0 ≤ original slot) ∧ sumFin original = 1 ∧
      centralPoint plane center (trianglePosition source original) = projected } := by
  let factors (slot : Fin 3) := centralSlope plane center (source slot)
  let inverse := scaleWeights target.val.val (fun slot => (factors slot)⁻¹) target.val.property.1
    target.val.property.2 (fun slot => Field.inv_pos_direct (positive slot))
  refine ⟨inverse.val, inverse.property.1, inverse.property.2, ?_⟩
  have roundTrip := scaleWeights_inverse target.val.val factors target.val.property.1 target.val.property.2 positive
  have direct := centralPoint_trianglePosition plane center source inverse.val inverse.property.1
    inverse.property.2 positive
  refine direct.symm.trans (?_ : _ = projected)
  refine (Vector3.ext ?_ ?_ ?_).trans target.property
  · exact sumFin_congr fun slot => congrArg (fun value =>
      value * (centralPoint plane center (source slot)).t) (roundTrip slot)
  · exact sumFin_congr fun slot => congrArg (fun value =>
      value * (centralPoint plane center (source slot)).r) (roundTrip slot)
  · exact sumFin_congr fun slot => congrArg (fun value =>
      value * (centralPoint plane center (source slot)).s) (roundTrip slot)

/-- A zero coefficient remains zero and a positive coefficient retains its sign under central reweighting. -/
public theorem scaleWeights_zero_iff (weights factors : Fin 3 → Rational) (nonnegative : ∀ slot, 0 ≤ weights slot)
    (total : sumFin weights = 1) (positive : ∀ slot, 0 < factors slot) (slot : Fin 3) :
    (scaleWeights weights factors nonnegative total positive).val slot = 0 ↔ weights slot = 0 := by
  rw [scaleWeights_read]
  constructor
  · intro zero
    have massPositive := weightedMass_pos weights factors nonnegative total positive
    have cleared := congrArg (fun value : Rational => value * sumFin (fun index => weights index * factors index)) zero
    rw [div_mul_cancel_of_ne _ _ massPositive.ne', zero_mul] at cleared
    apply mul_left_cancel_of_nonzero (positive slot).ne'
    rw [mul_comm (factors slot) (weights slot), cleared, mul_zero]
  · intro zero
    rw [zero, zero_mul]
    rw [div_eq_mul_inv_direct, zero_mul]

end Purelib.Geometry.Surfaces.Triangulation.AffineCut
