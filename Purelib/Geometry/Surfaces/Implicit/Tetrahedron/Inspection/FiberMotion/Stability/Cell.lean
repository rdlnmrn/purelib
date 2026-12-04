module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion.Stability
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion.Stability.Clock
-- The two readings of one original mixed inspection compute exactly the same root margin.
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion.Inverse.Modulus
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # A linear finite motion comparison throughout the mixed part of one original tetrahedron -/

namespace Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.Inspection.CrossingAt

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open MixedAttempt.Admitted (endpointSecantCost endpointSecantCost_nonneg)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
  {inspection : Inspection equation box index} {firstPoint lastPoint : Barycentric}

/-- The smaller original affine and polynomial split clearance is shared by both finite motions. -/
public def stabilityFloor (saved : inspection.CrossingAt firstPoint) : Rational :=
  min (saved.attempt.affineMassFloor 0) saved.rootMargin

/-- The common original split clearance is positive. -/
public theorem stabilityFloor_pos (saved : inspection.CrossingAt firstPoint) : 0 < saved.stabilityFloor :=
  Basic.lt_min saved.affineMassFloor_zero_pos saved.rootMargin_pos

/-- The affine split length on each side covers the same original floor. -/
public theorem stabilityFloor_affine (saved : inspection.CrossingAt firstPoint) :
    saved.stabilityFloor ≤ saved.affineClock ∧ saved.stabilityFloor ≤ 1 - saved.affineClock :=
  let paid := Basic.min_le_left (saved.attempt.affineMassFloor 0) saved.rootMargin
  ⟨paid.trans saved.affineClock_room.1, paid.trans saved.affineClock_room.2⟩

/-- Every retained root midpoint length on each side covers the same original floor. -/
public theorem stabilityFloor_root (saved : inspection.CrossingAt firstPoint) (depth : Nat) :
    saved.stabilityFloor ≤ saved.rootClock depth ∧ saved.stabilityFloor ≤ 1 - saved.rootClock depth :=
  let paid := Basic.min_le_right (saved.attempt.affineMassFloor 0) saved.rootMargin
  let walls := saved.rootMargin_bounds depth
  ⟨paid.trans walls.1, paid.trans walls.2⟩

/-- The stability floor depends on the original mixed inspection alone. -/
public theorem stabilityFloor_eq (first : inspection.CrossingAt firstPoint)
    (last : inspection.CrossingAt lastPoint) : first.stabilityFloor = last.stabilityFloor := by
  unfold stabilityFloor rootMargin
  rw [first.attempt_eq last]

/-- The original normalized root comparison contributes this weight variation rate. -/
private def rootWeightRate (saved : inspection.CrossingAt firstPoint) : Rational :=
  2 * endpointSecantCost saved.attempt / saved.attempt.clockFloor

/-- The original signed affine span contributes this weight variation rate. -/
private def affineWeightRate (_saved : inspection.CrossingAt firstPoint) (vertexCap : Rational) : Rational :=
  2 * vertexCap / (2 * inspection.clearance)

/-- The original root brackets contribute this finite depth allowance before conversion to spatial units. -/
private def rootDepthRate (saved : inspection.CrossingAt firstPoint) : Rational :=
  1 + saved.attempt.slopeMagnitude / saved.attempt.clockFloor

/-- The same scalar variation rate pays both motions of one original affine coordinate. -/
public def weightMotionRate (saved : inspection.CrossingAt firstPoint) (vertexCap valueCap : Rational) : Rational :=
  let floor := saved.stabilityFloor
  valueCap + 4 * valueCap / floor +
    ((saved.affineWeightRate vertexCap + saved.rootWeightRate) / floor ^ 3 + (1 / floor + 1)) * (2 * valueCap)

/-- The same finite depth rate pays both motions of one original affine coordinate. -/
public def depthMotionRate (saved : inspection.CrossingAt firstPoint) (valueCap : Rational) : Rational :=
  saved.rootDepthRate / saved.stabilityFloor ^ 3 * (2 * valueCap)

/-- Compare both actual motions linearly in the input weights, allowing one retained finite depth error.

The two points must use the same original mixed inspection. The bounds
on the original scalar readings are finite vertex bounds, and the
split floors are computed from the original inspection.
-/
public theorem affine_motion_weight_gap (first : inspection.CrossingAt firstPoint)
    (last : inspection.CrossingAt lastPoint) (values : Fin 4 → Rational) (depth : Nat)
    {vertexCap valueCap : Rational} (vertexNonnegative : 0 ≤ vertexCap) (valueNonnegative : 0 ≤ valueCap)
    (vertexBound : ∀ slot, Fraction.abs (inspection.readings.value slot) ≤ vertexCap)
    (valueBound : ∀ slot, Fraction.abs (values slot) ≤ valueCap) :
    let budget := firstPoint.weightDistance lastPoint * first.weightMotionRate vertexCap valueCap +
      (1 / 2 : Rational) ^ depth * first.depthMotionRate valueCap
    Fraction.abs ((first.move depth).affine values - (last.move depth).affine values) ≤ budget ∧
      Fraction.abs ((first.unmove depth).affine values - (last.unmove depth).affine values) ≤ budget := by
  let floor := first.stabilityFloor
  let near := min first.time (1 - first.time)
  let distance := firstPoint.weightDistance lastPoint
  let stage := (1 / 2 : Rational) ^ depth
  let u₁ := first.fiber.first.affine values
  let v₁ := first.fiber.last.affine values
  let u₂ := last.fiber.first.affine values
  let v₂ := last.fiber.last.affine values
  let a := Fraction.abs (first.affineClock - last.affineClock)
  let b := Fraction.abs (first.rootClock depth - last.rootClock depth)
  let t := Fraction.abs (first.time - last.time)
  let base := Fraction.abs (firstPoint.affine values - lastPoint.affine values)
  let affineRate := first.affineWeightRate vertexCap
  let rootRate := first.rootWeightRate
  let finiteRate := first.rootDepthRate
  have positive := first.stabilityFloor_pos
  have cubePositive := Arithmetic.pow_pos_direct positive 3
  have floorOne : floor ≤ 1 := first.stabilityFloor_affine.1.trans first.affineClock_inside.2.le
  have cube_le : floor ^ 3 ≤ floor := by
    have power := (Arithmetic.pow_le_pow_direct positive.le floorOne 2).trans_eq
      (by decide +kernel : (1 : Rational) ^ 2 = 1)
    rw [pow_succ]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct power positive.le).trans_eq (Fraction.Field.one_mul _)
  have wallNonnegative : 0 ≤ near := Basic.le_min first.mixed.2.le
    (Arithmetic.sub_nonneg_direct first.mixed.clock_lt_one.le)
  have wallOne : near ≤ 1 := (Basic.min_le_left _ _).trans first.mixed.clock_lt_one.le
  have stageNonnegative : 0 ≤ stage := Arithmetic.pow_nonneg_direct (by decide +kernel) depth
  have tPaid : t ≤ distance := firstPoint.mass_distance lastPoint inspection.readings.label true
  have basePaid : base ≤ distance * valueCap := firstPoint.affine_distance lastPoint values valueCap valueBound
  have endpoint := first.affineEndpoint_weighted_gap last values valueNonnegative valueBound
  have ends : (near / floor) * (Fraction.abs (v₁ - v₂) + Fraction.abs (u₁ - u₂)) ≤
      distance * (4 * valueCap / floor) := by
    have together := Arithmetic.add_le_add_direct endpoint.2 endpoint.1
    apply (show _ = (Fraction.abs (v₁ - v₂) * near + Fraction.abs (u₁ - u₂) * near) / floor by
      simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1).trans_le
    exact (Field.divide_mono together positive).trans_eq (by
      simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1)
  have affine : a * near ≤ distance * affineRate :=
    (first.affineClock_weighted_gap last vertexNonnegative vertexBound).trans_eq (by
      unfold affineRate affineWeightRate
      simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1)
  have root : b * near ≤ distance * rootRate + stage * finiteRate := by
    have magnitude := first.attempt.slopeMagnitude_nonnegative
    have clock := last.admitted.clockPositive
    have tail : stage * near ≤ stage :=
      (Arithmetic.mul_le_mul_of_nonneg_left_direct wallOne stageNonnegative).trans_eq (Fraction.Field.mul_one_direct _)
    have span : (stage * first.attempt.slopeMagnitude) * near ≤ stage * first.attempt.slopeMagnitude :=
      (Arithmetic.mul_le_mul_of_nonneg_left_direct wallOne
        (Arithmetic.mul_nonneg_direct stageNonnegative magnitude)).trans_eq (Fraction.Field.mul_one_direct _)
    calc
      _ ≤ _ := first.rootClock_weighted_gap last depth depth
      _ ≤ stage +
          (stage * first.attempt.slopeMagnitude + 2 * distance * endpointSecantCost first.attempt) /
            last.attempt.clockFloor :=
        Arithmetic.add_le_add_direct tail (Field.divide_mono
          (Arithmetic.add_le_add_direct span (Basic.le_refl _)) clock)
      _ = _ := by
        unfold rootRate rootWeightRate finiteRate rootDepthRate
        rw [← first.attempt_eq last]
        simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1
  have near_a : 0 ≤ near * a := Arithmetic.mul_nonneg_direct wallNonnegative (Arithmetic.abs_nonneg_direct _)
  have near_b : 0 ≤ near * b := Arithmetic.mul_nonneg_direct wallNonnegative (Arithmetic.abs_nonneg_direct _)
  have clockBudget (α β : Rational) (βNonnegative : 0 ≤ near * β)
      (paired : near * α + near * β ≤ distance * (affineRate + rootRate) + stage * finiteRate) :
      near * α / floor ^ 3 + near * β / floor + t / floor + t ≤
        distance * ((affineRate + rootRate) / floor ^ 3 + (1 / floor + 1)) + stage * (finiteRate / floor ^ 3) := by
    have coarser := Field.div_le_div_of_nonneg_left_direct βNonnegative cubePositive cube_le
    have split := (Arithmetic.add_le_add_direct (Basic.le_refl (near * α / floor ^ 3)) coarser).trans_eq
      (by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1 :
        near * α / floor ^ 3 + near * β / floor ^ 3 = (near * α + near * β) / floor ^ 3)
    calc
      _ ≤ _ := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct
        (split.trans (Field.divide_mono paired cubePositive)) (Field.divide_mono tPaid positive)) tPaid
      _ = _ := by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1
  have together : near * a + near * b ≤ distance * (affineRate + rootRate) + stage * finiteRate :=
    (show near * a + near * b = a * near + b * near by ring1).trans_le
      ((Arithmetic.add_le_add_direct affine root).trans_eq (by ring1))
  have reversed : near * b + near * a ≤ distance * (affineRate + rootRate) + stage * finiteRate :=
    (show near * b + near * a = near * a + near * b by ring1).trans_le together
  have lastFirst := last.fiber.first.affine_abs_le values valueCap valueBound
  have lastLast := last.fiber.last.affine_abs_le values valueCap valueBound
  have span : Fraction.abs (v₂ - u₂) ≤ 2 * valueCap := by
    have add := Bounds.Abs.abs_add_le_direct v₂ (-u₂)
    rw [show v₂ + -u₂ = v₂ - u₂ by ring1, Bounds.Abs.abs_neg_direct] at add
    exact (add.trans (Arithmetic.add_le_add_direct lastLast lastFirst)).trans_eq (by ring1)
  have combine {reading α β : Rational} (αNonnegative : 0 ≤ near * α) (βNonnegative : 0 ≤ near * β)
      (paid : near * α + near * β ≤ distance * (affineRate + rootRate) + stage * finiteRate)
      (gap : reading ≤ base + (near / floor) * (Fraction.abs (v₁ - v₂) + Fraction.abs (u₁ - u₂)) +
        (near * α / floor ^ 3 + near * β / floor + t / floor + t) * Fraction.abs (v₂ - u₂)) :
      reading ≤ distance * first.weightMotionRate vertexCap valueCap + stage * first.depthMotionRate valueCap := by
    have clocks := clockBudget α β βNonnegative paid
    have tNonnegative : 0 ≤ t := Arithmetic.abs_nonneg_direct (first.time - last.time)
    have nonnegative := Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Field.div_nonneg_direct αNonnegative cubePositive.le)
          (Field.div_nonneg_direct βNonnegative positive.le))
        (Field.div_nonneg_direct tNonnegative positive.le)) tNonnegative
    rw [show (0 : Rational) + 0 + 0 + 0 = 0 by decide +kernel] at nonnegative
    have tail := Arithmetic.mul_le_mul_direct clocks span (Arithmetic.abs_nonneg_direct _) (nonnegative.trans clocks)
    refine (gap.trans (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct basePaid ends) tail)).trans_eq ?_
    unfold weightMotionRate depthMotionRate
    change _ = distance * (valueCap + 4 * valueCap / floor +
      ((affineRate + rootRate) / floor ^ 3 + (1 / floor + 1)) * (2 * valueCap)) + stage *
        (finiteRate / floor ^ 3 * (2 * valueCap))
    ring1
  have same : first.stabilityFloor = last.stabilityFloor := first.stabilityFloor_eq last
  have lastAffine : floor ≤ last.affineClock ∧ floor ≤ 1 - last.affineClock :=
    ⟨same.trans_le last.stabilityFloor_affine.1, same.trans_le last.stabilityFloor_affine.2⟩
  have lastRoot : floor ≤ last.rootClock depth ∧ floor ≤ 1 - last.rootClock depth :=
    ⟨same.trans_le (last.stabilityFloor_root depth).1, same.trans_le (last.stabilityFloor_root depth).2⟩
  exact ⟨combine near_a near_b together
    (first.move_affine_distance last values depth depth positive first.stabilityFloor_affine lastAffine
      (first.stabilityFloor_root depth) lastRoot),
    combine near_b near_a reversed
      (first.unmove_affine_distance last values depth depth positive first.stabilityFloor_affine lastAffine
        (first.stabilityFloor_root depth) lastRoot)⟩

/-- The clock and scalar weight rate is independent of the original mixed point. -/
public theorem weightMotionRate_eq (first : inspection.CrossingAt firstPoint)
    (last : inspection.CrossingAt lastPoint) (vertexCap valueCap : Rational) :
    first.weightMotionRate vertexCap valueCap = last.weightMotionRate vertexCap valueCap := by
  unfold weightMotionRate affineWeightRate rootWeightRate
  dsimp only
  rw [first.stabilityFloor_eq last, first.attempt_eq last]

/-- The finite depth rate is independent of the original mixed point. -/
public theorem depthMotionRate_eq (first : inspection.CrossingAt firstPoint)
    (last : inspection.CrossingAt lastPoint) (valueCap : Rational) :
    first.depthMotionRate valueCap = last.depthMotionRate valueCap := by
  unfold depthMotionRate rootDepthRate
  rw [first.stabilityFloor_eq last, first.attempt_eq last]

/-- The original finite depth allowance is always nonnegative. -/
public theorem depthMotionRate_nonneg (saved : inspection.CrossingAt firstPoint)
    {valueCap : Rational} (nonnegative : 0 ≤ valueCap) : 0 ≤ saved.depthMotionRate valueCap := by
  have denominator := Arithmetic.pow_pos_direct saved.stabilityFloor_pos 3
  have ratio := Field.div_nonneg_direct saved.attempt.slopeMagnitude_nonnegative saved.admitted.clockPositive.le
  have together := Arithmetic.add_le_add_direct (by decide +kernel : (0 : Rational) ≤ 1) ratio
  rw [show (0 : Rational) + 0 = 0 by decide +kernel] at together
  exact Arithmetic.mul_nonneg_direct (Field.div_nonneg_direct together denominator.le)
    (Arithmetic.mul_nonneg_direct (by decide +kernel) nonnegative)

/-- The mixed-region weight rate covers the original coordinate and its displacement against a fixed face. -/
public theorem weightMotionRate_wall_le (saved : inspection.CrossingAt firstPoint) {vertexCap valueCap : Rational}
    (vertexNonnegative : 0 ≤ vertexCap) (valueNonnegative : 0 ≤ valueCap) :
    valueCap + 2 * valueCap / saved.stabilityFloor ≤ saved.weightMotionRate vertexCap valueCap := by
  let floor := saved.stabilityFloor
  have positive := saved.stabilityFloor_pos
  have ready : inspection.Resolved := by rw [saved.original]; exact saved.admitted
  have margin := inspection.clearance_pos ready
  have first := Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2)
    vertexNonnegative)
    (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 2) margin).le
  have last := Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2)
    (endpointSecantCost_nonneg saved.attempt)) saved.admitted.clockPositive.le
  have clock := Field.div_nonneg_direct
    (((show (0 : Rational) = 0 + 0 by ring1).trans_le (Arithmetic.add_le_add_direct first last)))
    (Arithmetic.pow_pos_direct positive 3).le
  have unit := Field.div_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1) positive.le
  have span := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) valueNonnegative
  have extra : 0 ≤ ((saved.affineWeightRate vertexCap + saved.rootWeightRate) / floor ^ 3 + (1 / floor + 1)) *
      (2 * valueCap) :=
    Arithmetic.mul_nonneg_direct ((show (0 : Rational) = 0 + (0 + 0) by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct clock (Arithmetic.add_le_add_direct unit (by decide +kernel)))) span
  have coarse : 2 * valueCap / floor ≤ 4 * valueCap / floor :=
    Field.divide_mono (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel) valueNonnegative) positive
  unfold weightMotionRate
  exact (show _ = valueCap + 2 * valueCap / floor + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (Basic.le_refl _) coarse) extra)

/-- The smaller original face mass is no larger than the weight distance to an unmixed point. -/
private theorem wall_le_weightDistance (saved : inspection.CrossingAt firstPoint) (other : Barycentric)
    (unmixed : ¬ other.Mixed inspection.readings.label) :
    min saved.time (1 - saved.time) ≤ firstPoint.weightDistance other := by
  let labels := inspection.readings.label
  have paid (side : Bool) (zero : other.mass labels side = 0) :
      firstPoint.mass labels side ≤ firstPoint.weightDistance other := by
    have difference := firstPoint.mass_distance other labels side
    rw [zero, show firstPoint.mass labels side - 0 = firstPoint.mass labels side by ring1] at difference
    exact (Basic.le_max_left _ _).trans difference
  have falseMass : firstPoint.mass labels false = 1 - saved.time := by
    calc
      _ = (firstPoint.mass labels false + saved.time) - saved.time := by ring1
      _ = _ := congrArg (fun total : Rational => total - saved.time) (firstPoint.mass_add labels)
  by_cases hasTrue : 0 < other.mass labels true
  · have hasFalse : ¬ 0 < other.mass labels false := fun positive => unmixed ⟨positive, hasTrue⟩
    have zero := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct hasFalse) (other.mass_nonnegative labels false)
    exact ((Basic.min_le_right _ _).trans_eq falseMass.symm).trans (paid false zero)
  · have zero := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct hasTrue) (other.mass_nonnegative labels true)
    exact (Basic.min_le_left _ _).trans (paid true zero)

/-- The same linear weight rate compares both motions with a point fixed on a complementary face.

The normalization loss is canceled by the actual face mass. The proof
uses the original point on the complementary face, including its
boundary edges and vertices.
-/
public theorem affine_motion_unmixed_gap (saved : inspection.CrossingAt firstPoint) (other : Barycentric)
    (unmixed : ¬ other.Mixed inspection.readings.label) (values : Fin 4 → Rational) (depth : Nat)
    {vertexCap valueCap : Rational} (vertexNonnegative : 0 ≤ vertexCap) (valueNonnegative : 0 ≤ valueCap)
    (valueBound : ∀ slot, Fraction.abs (values slot) ≤ valueCap) :
    let budget := firstPoint.weightDistance other * saved.weightMotionRate vertexCap valueCap
    Fraction.abs ((saved.move depth).affine values - other.affine values) ≤ budget ∧
      Fraction.abs ((saved.unmove depth).affine values - other.affine values) ≤ budget := by
  let floor := saved.stabilityFloor
  let near := min saved.time (1 - saved.time)
  let u := saved.fiber.first.affine values
  let v := saved.fiber.last.affine values
  let distance := firstPoint.weightDistance other
  have positive := saved.stabilityFloor_pos
  have wall := saved.affine_motion_wall_gap values depth positive saved.stabilityFloor_affine
    (saved.stabilityFloor_root depth)
  have wallPaid : near ≤ distance := wall_le_weightDistance saved other unmixed
  have first := saved.fiber.first.affine_abs_le values valueCap valueBound
  have last := saved.fiber.last.affine_abs_le values valueCap valueBound
  have span : Fraction.abs (v - u) ≤ 2 * valueCap := by
    have add := Bounds.Abs.abs_add_le_direct v (-u)
    rw [show v + -u = v - u by ring1, Bounds.Abs.abs_neg_direct] at add
    exact (add.trans (Arithmetic.add_le_add_direct last first)).trans_eq (by ring1)
  have moveCap : near / floor * Fraction.abs (v - u) ≤ distance * (2 * valueCap / floor) := by
    have normalized := Field.divide_mono wallPaid positive
    have multiplied := Arithmetic.mul_le_mul_direct normalized span (Arithmetic.abs_nonneg_direct _)
      (Field.div_nonneg_direct (firstPoint.weightDistance_nonnegative other) positive.le)
    exact multiplied.trans_eq (by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1)
  have input := firstPoint.affine_distance other values valueCap valueBound
  have payment (sample : Rational)
      (gap : Fraction.abs (sample - firstPoint.affine values) ≤ near / floor * Fraction.abs (v - u)) :
      Fraction.abs (sample - other.affine values) ≤ distance * saved.weightMotionRate vertexCap valueCap := by
    have total := Bounds.Abs.abs_add_le_direct (sample - firstPoint.affine values)
      (firstPoint.affine values - other.affine values)
    rw [show sample - firstPoint.affine values + (firstPoint.affine values - other.affine values) =
      sample - other.affine values by ring1] at total
    calc
      _ ≤ _ := total.trans (Arithmetic.add_le_add_direct (gap.trans moveCap) input)
      _ = distance * (valueCap + 2 * valueCap / floor) := by ring1
      _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct
        (saved.weightMotionRate_wall_le vertexNonnegative valueNonnegative)
        (firstPoint.weightDistance_nonnegative other)
  exact ⟨payment _ wall.1, payment _ wall.2⟩

end Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.Inspection.CrossingAt
