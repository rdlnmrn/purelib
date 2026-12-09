module

public import Purelib.Geometry.Rational.Polygon.Collar.Strip.Parameters.Refinement
public import Purelib.Data.Fin
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Three unit-clock segments from an inner side to an outer fan -/

namespace Purelib.Geometry.Rational.Polygon.Collar

open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Fin (cases)

/-- Read the two native triangle clocks of the chosen strip segment.

The first segment follows the original inner side back to its source corner.
The second follows the selected fan's closing radial side to its right
endpoint. The third follows that fan's positively oriented outer side.
-/
@[expose] public def innerToOuterClocks (inward outward : Fraction.Rational) (part : Fin 3)
    (time : Fraction.Rational) : Fraction.Rational × Fraction.Rational :=
  cases (1, (1 - time) * inward) (cases (1 - time, 1) (fun _ => (time * outward, 0))) part

/-- A complementary unit clock stays in the original unit interval. -/
private theorem complement_unit {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
  ⟨Arithmetic.sub_nonneg_direct unit.2,
    (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩

/-- A product of two unit clocks remains unit. -/
private theorem product_unit {first last : Fraction.Rational}
    (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1) :
    0 ≤ first * last ∧ first * last ≤ 1 :=
  ⟨Arithmetic.mul_nonneg_direct firstUnit.1 lastUnit.1,
    (Arithmetic.mul_le_mul_direct firstUnit.2 lastUnit.2 lastUnit.1 (by decide)).trans_eq (by ring1)⟩

/-- Every clock of the three segments stays in the original nested unit parameters. -/
public theorem innerToOuterClocks_unit {inward outward time : Fraction.Rational}
    (inwardUnit : 0 ≤ inward ∧ inward ≤ 1) (outwardUnit : 0 ≤ outward ∧ outward ≤ 1)
    (part : Fin 3) (unit : 0 ≤ time ∧ time ≤ 1) :
    let clocks := innerToOuterClocks inward outward part time
    (0 ≤ clocks.1 ∧ clocks.1 ≤ 1) ∧ (0 ≤ clocks.2 ∧ clocks.2 ≤ 1) := by
  rcases Purelib.Data.Fin.Cases.three part with rfl | rfl | rfl
  · exact ⟨(by decide : (0 : Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1),
      product_unit (complement_unit unit) inwardUnit⟩
  · exact ⟨complement_unit unit, (by decide : (0 : Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1)⟩
  · exact ⟨product_unit unit outwardUnit, (by decide : (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1)⟩

/-- The three clock segments begin on the original inner side at the original clock. -/
public theorem innerToOuterClocks_start (inward outward : Fraction.Rational) :
    innerToOuterClocks inward outward 0 0 = (1, inward) := by
  apply Prod.ext
  · rfl
  · change (1 - 0) * inward = inward
    ring1

/-- The original inward side ends at its first inner corner. -/
public theorem innerToOuterClocks_inner_finish (inward outward : Fraction.Rational) :
    innerToOuterClocks inward outward 0 1 = (1, 0) := by
  apply Prod.ext
  · rfl
  · change (1 - 1) * inward = 0
    ring1

/-- The fan's radial piece begins at its original inner corner. -/
public theorem innerToOuterClocks_radial_start (inward outward : Fraction.Rational) :
    innerToOuterClocks inward outward 1 0 = (1, 1) := by
  change ((1 : Fraction.Rational) - 0, 1) = (1, 1)
  rfl

/-- The fan's radial piece reaches that fan's right outer endpoint. -/
public theorem innerToOuterClocks_radial_finish (inward outward : Fraction.Rational) :
    innerToOuterClocks inward outward 1 1 = (0, 1) := by
  change ((1 : Fraction.Rational) - 1, 1) = (0, 1)
  rfl

/-- The fan's final piece starts at the same right endpoint of its outside edge. -/
public theorem innerToOuterClocks_outer_start (inward outward : Fraction.Rational) :
    innerToOuterClocks inward outward 2 0 = (0, 0) := by
  apply Prod.ext
  · change 0 * outward = 0
    ring1
  · rfl

/-- The fan's final piece ends at the requested clock of its outside edge. -/
public theorem innerToOuterClocks_finish (inward outward : Fraction.Rational) :
    innerToOuterClocks inward outward 2 1 = (outward, 0) := by
  apply Prod.ext
  · change 1 * outward = outward
    ring1
  · rfl

/-- The unchanged face's first inner corner and the selected fan's inner corner agree in the same strip. -/
public theorem innerToOuter_inner_join (left right : Fraction.Rational) :
    stripParameters 1 1 0 = outerTriangleParameters left right 1 1 :=
  (stripParameters_inner 0).trans (outerTriangleParameters_anchor left right).symm

/-- Both native fan sides read its original right outer corner at their join. -/
public theorem innerToOuter_outer_join (left right : Fraction.Rational) :
    outerTriangleParameters left right 0 1 = outerTriangleParameters left right 0 0 := by
  have radial : outerTriangleParameters left right 0 1 = (right, 1) :=
    (outerTriangleParameters_right left right 1).trans (Prod.ext (by ring1) rfl)
  have outer : outerTriangleParameters left right 0 0 = (right, 1) :=
    (outerTriangleParameters_outer left right 0).trans (Prod.ext (by ring1) rfl)
  exact radial.trans outer.symm

end Purelib.Geometry.Rational.Polygon.Collar
