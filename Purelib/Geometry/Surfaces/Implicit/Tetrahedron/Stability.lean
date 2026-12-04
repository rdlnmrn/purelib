module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Rational stability of the projected linear section

The same retained rational tetrahedron is used in both projections.
The face mass floor pays normalization, the affine slope floor pays
the resulting clock movement, and the second fiber's coordinate span
converts that clock movement into the desired affine reading error.
-/

namespace Purelib.Geometry.Surfaces.Implicit.FaceSigns

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space.Tetrahedron (Barycentric Fiber)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

variable {vertices : Fin 4 → Vector3 Rational} {labels : Fin 4 → Bool}
  {level : Vector3 Rational → Rational}

/-- Bound any affine reading of two actual linear projections in the same tetrahedron.

The paired normalized endpoints cost twice the original weight distance
divided by the face mass floor. The original level magnitude bounds
their level error. The positive lower slope of the affine interpolant
pays the resulting change of clock, and the actual observed span pays
its effect on the projected observation.
-/
public theorem linearPointFromReadings_affine_distance (signs : FaceSigns vertices labels level)
    (left right : Barycentric) (leftMixed : left.Mixed labels) (rightMixed : right.Mixed labels)
    (readings : Fin 4 → Rational) (original : ∀ index, readings index = level (vertices index))
    {massFloor slopeFloor levelCap observationCap span : Rational}
    (massPositive : 0 < massFloor)
    (firstMass : massFloor ≤ left.mass labels false) (lastMass : massFloor ≤ left.mass labels true)
    (slopePositive : 0 < slopeFloor)
    (slopeBound : let fiber := left.fiber labels leftMixed
      slopeFloor ≤ fiber.last.affine readings - fiber.first.affine readings)
    (levelBound : ∀ index, Fraction.abs (readings index) ≤ levelCap)
    (observation : Fin 4 → Rational) (observationBound : ∀ index, Fraction.abs (observation index) ≤ observationCap)
    (spanBound : let fiber := right.fiber labels rightMixed
      Fraction.abs (fiber.last.affine observation - fiber.first.affine observation) ≤ span) :
    let endpointBudget := 2 * left.weightDistance right / massFloor
    Fraction.abs ((signs.linearPointFromReadings left leftMixed readings original).val.affine observation -
      (signs.linearPointFromReadings right rightMixed readings original).val.affine observation) ≤
        endpointBudget * observationCap + (endpointBudget * levelCap / slopeFloor) * span := by
  let first := left.fiber labels leftMixed
  let last := right.fiber labels rightMixed
  let endpointBudget := 2 * left.weightDistance right / massFloor
  have budget := left.fiber_distance right labels leftMixed rightMixed massPositive firstMass lastMass
  have scalar (values : Fin 4 → Rational) (ceiling : Rational)
      (bounded : ∀ index, Fraction.abs (values index) ≤ ceiling) :
      Fraction.abs (first.first.affine values - last.first.affine values) ≤ endpointBudget * ceiling ∧
        Fraction.abs (first.last.affine values - last.last.affine values) ≤ endpointBudget * ceiling := by
    have nonnegative := (Arithmetic.abs_nonneg_direct _).trans (bounded 0)
    exact ⟨(first.first.affine_distance last.first values ceiling bounded).trans
        (Arithmetic.mul_le_mul_of_nonneg_right_direct budget.1 nonnegative),
      (first.last.affine_distance last.last values ceiling bounded).trans
        (Arithmetic.mul_le_mul_of_nonneg_right_direct budget.2 nonnegative)⟩
  have valueReadback (point : Barycentric) :
      point.affine readings = point.affine (fun index => level (vertices index)) :=
    sumFin_congr (fun index => congrArg (fun value => point.weight index * value) (original index))
  have signed (fiber : Fiber labels) :
      fiber.first.affine readings < 0 ∧ 0 < fiber.last.affine readings :=
    ⟨(valueReadback fiber.first).symm ▸ signs.affine_negative fiber,
      (valueReadback fiber.last).symm ▸ signs.affine_positive_last fiber⟩
  have levelError := scalar readings levelCap levelBound
  have clock := first.affineZero_distance last readings (signed first).1 (signed first).2
    (signed last).1 (signed last).2 slopePositive slopeBound levelError.1 levelError.2
  have firstInside := first.affineZero_inside readings (signed first).1 (signed first).2
  have lastInside := last.affineZero_inside readings (signed last).1 (signed last).2
  have observed := scalar observation observationCap observationBound
  have paid := first.atTime_affine_distance last observation (first.affineZero readings)
    (last.affineZero readings) firstInside.1.le firstInside.2.le lastInside.1.le lastInside.2.le observed.1 observed.2
  rw [signs.linearPointFromReadings_eq_atTime left leftMixed readings original (signed first).1 (signed first).2,
    signs.linearPointFromReadings_eq_atTime right rightMixed readings original (signed last).1 (signed last).2]
  have clockNonnegative := (Arithmetic.abs_nonneg_direct _).trans clock
  exact paid.trans (Arithmetic.add_le_add_direct (Basic.le_refl _)
    ((Arithmetic.mul_le_mul_of_nonneg_right_direct clock (Arithmetic.abs_nonneg_direct _)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct spanBound clockNonnegative)))

end Purelib.Geometry.Surfaces.Implicit.FaceSigns
