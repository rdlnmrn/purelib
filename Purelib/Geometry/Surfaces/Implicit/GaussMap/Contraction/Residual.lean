module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Contraction
import Purelib.Data.Fin.Cases
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Rat.SmallWidth
import Purelib.Tactic.Ring

/-! # Residual and boundary payments for an original normal-preimage enclosure -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Fraction.Order.Arithmetic
  (add_le_add_direct add_lt_add_right_direct mul_le_mul_of_nonneg_left_direct sub_le_sub_direct sub_pos_direct)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_neg_direct abs_of_nonnegative)
open Purelib.Data.Rat.List.Minimum (positiveMinimum positiveMinimum_pos positiveMinimum_le_of_mem)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open PolynomialSystem (evaluate)
open PolynomialSystem.Contraction (Certificate)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
variable {system : NormalEquations equation ray}

/-- Every original cleared-equation residual lies within the same displayed absolute budget. -/
public abbrev NormalEquations.ResidualWithin (system : NormalEquations equation ray) (point : Vector3 Rational)
    (budget : Rational) : Prop :=
  ∀ axis, Fraction.abs (spatialCoordinate (evaluate system.rows point) axis) ≤ budget

namespace NormalEquations

/-- Exact common zeros pay the original residual test even at a zero budget. -/
public theorem residualWithin_of_zero {point : Vector3 Rational}
    (zero : evaluate system.rows point = Vector3.zero) : system.ResidualWithin point 0 := by
  intro axis
  rw [zero]
  have zeroCoordinate : spatialCoordinate (Vector3.zero : Vector3 Rational) axis = 0 := by
    rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl <;> rfl
  rw [zeroCoordinate, abs_of_nonnegative (le_rfl : (0 : Rational) ≤ 0)]

/-- The two actual point budgets bound their original componentwise residual difference. -/
public theorem abs_sub_residual_le {first last : Vector3 Rational} {oldBudget newBudget : Rational}
    (old : system.ResidualWithin first oldBudget) (new : system.ResidualWithin last newBudget) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (evaluate system.rows last) axis -
      spatialCoordinate (evaluate system.rows first) axis) ≤ newBudget + oldBudget := by
  let a := spatialCoordinate (evaluate system.rows first) axis
  let b := spatialCoordinate (evaluate system.rows last) axis
  change Fraction.abs (b - a) ≤ _
  calc
    _ = Fraction.abs (b + -a) := congrArg Fraction.abs (by ring1)
    _ ≤ Fraction.abs b + Fraction.abs (-a) := abs_add_le_direct _ _
    _ = Fraction.abs b + Fraction.abs a := by rw [abs_neg_direct]
    _ ≤ _ := add_le_add_direct (new axis) (old axis)

end NormalEquations

namespace NamedPreimage

/-- The smaller of the two original inward image gaps on the selected axis. -/
private def axisClearance (saved : NamedPreimage system box) (axis : Fin 3) : Rational :=
  min ((saved.attempt.image axis).lower - (box.axis axis).lower)
    ((box.axis axis).upper - (saved.attempt.image axis).upper)

/-- The retained minimum distance of the whole original step image from the boundary. -/
public def clearance (saved : NamedPreimage system box) : Rational :=
  positiveMinimum (List.ofFn saved.axisClearance)

/-- Strict invariance gives a strictly positive common boundary clearance. -/
public theorem clearance_pos (saved : NamedPreimage system box) : 0 < saved.clearance := by
  apply positiveMinimum_pos
  intro value member
  obtain ⟨axis, rfl⟩ := mem_ofFn.mp member
  exact Basic.lt_min (sub_pos_direct (saved.interior axis).1) (sub_pos_direct (saved.interior axis).2)

/-- A candidate closer than the fixed margin to an original image point belongs to the strict source interior. -/
public theorem strict_of_close_to_image (saved : NamedPreimage system box) {point reference : Vector3 Rational}
    (image : ∀ axis, (saved.attempt.image axis).Contains (spatialCoordinate reference axis))
    (close : ∀ axis, Fraction.abs (spatialCoordinate point axis - spatialCoordinate reference axis) < saved.clearance) :
    box.StrictContains (spatialCoordinate point) := by
  intro axis
  let p := spatialCoordinate point axis
  let r := spatialCoordinate reference axis
  let lower := (box.axis axis).lower
  let upper := (box.axis axis).upper
  have common : saved.clearance ≤ saved.axisClearance axis :=
    positiveMinimum_le_of_mem (mem_ofFn.mpr ⟨axis, rfl⟩)
  have left : saved.clearance ≤ r - lower := (common.trans (Basic.min_le_left _ _)).trans
    (sub_le_sub_direct (image axis).1 le_rfl)
  have right : saved.clearance ≤ upper - r := (common.trans (Basic.min_le_right _ _)).trans
    (sub_le_sub_direct le_rfl (image axis).2)
  have forward : p - r < upper - r := ((Basic.le_max_left (p - r) _).trans_lt (close axis)).trans_le right
  have backward : r - p < r - lower := (show r - p = -(p - r) by ring1).trans_lt
    (((Basic.le_max_right (p - r) _).trans_lt (close axis)).trans_le left)
  have translated := add_lt_add_right_direct forward r
  have leftDifference : (r - lower) - (r - p) = p - lower := by ring1
  exact ⟨Arithmetic.lt_of_sub_pos_direct ((sub_pos_direct backward).trans_eq leftDifference),
    (show p = (p - r) + r by ring1).trans_lt (translated.trans_eq (by ring1))⟩

/-- One positive residual cutoff makes the actual original point stay off all source boundary faces. -/
public def residualCutoff (saved : NamedPreimage system box) : Rational :=
  SmallWidth.shrinkingWidth (Certificate.correctionMagnitude saved.attempt) saved.clearance

/-- The source boundary cutoff is positive for every accepted original root name. -/
public theorem residualCutoff_pos (saved : NamedPreimage system box) : 0 < saved.residualCutoff :=
  SmallWidth.shrinkingWidth_pos (Certificate.correctionMagnitude_nonneg saved.attempt) saved.clearance_pos

/-- Every sufficiently accurate residual in the original closed box belongs to its strict interior. -/
public theorem strict_of_residual (saved : NamedPreimage system box) {point : Vector3 Rational} {budget : Rational}
    (inside : box.Contains (spatialCoordinate point)) (nonnegative : 0 ≤ budget)
    (small : budget ≤ saved.residualCutoff) (residual : system.ResidualWithin point budget) :
    box.StrictContains (spatialCoordinate point) := by
  apply saved.strict_of_close_to_image (saved.attempt.image_contains inside)
  intro axis
  have magnitude := Certificate.correctionMagnitude_nonneg saved.attempt
  exact (Certificate.step_gap_le saved.attempt point nonnegative residual axis).trans_lt
    ((mul_le_mul_of_nonneg_left_direct small magnitude).trans_lt
      (SmallWidth.coefficient_mul_shrinkingWidth_lt magnitude saved.clearance_pos))

end NamedPreimage

end Purelib.Geometry.Surfaces.Implicit.GaussMap
