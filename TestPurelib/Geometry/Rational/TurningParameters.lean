module

import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Mathlib.Data.Nat.Cast.Defs

/-!
# Exact square-factor transport of signed turns

The regular tetrahedron's factor four carries parameter forty-eight to three.
Actual rational pair coordinates change before normalization, while cut
crossings and signed complete windings remain unchanged. The reciprocal map
recovers the original direction and parameter.
-/

namespace TestPurelib.Geometry.Rational.TurningParameters

open Purelib.Algebra.Quadratic
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast (fromInt natCast_eq_fromInt)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)

/-- Read the large original parameter through its owned exact integer cast. -/
private theorem cast48 : (48 : Rational) = fromInt 48 := by
  simpa only [Nat.cast_ofNat] using natCast_eq_fromInt 48

/-- The displayed factor four gives the original forty-eight to three parameter map. -/
private def four : Pair.ParameterMap Rational 48 3 where
  factor := 4
  nonzero := by decide
  parameter_eq := by
    rewrite [cast48]
    decide

/-- Positivity of the large original parameter is checked after its exact cast readback. -/
private theorem source_positive : (0 : Rational) < 48 := by
  rewrite [cast48]
  decide

/-- A direction from its retained nonzero original pair in parameter forty-eight. -/
private def direction : Direction (48 : Rational) := Direction.ofPair ⟨1, 1⟩ (by
  intro zero
  exact (by decide : (1 : Rational) ≠ 0) (congrArg Pair.re zero))

/-- The original pair map changes the imaginary coordinate by the actual retained factor. -/
theorem original_pair_image : (four.apply (⟨1, 1⟩ : Pair Rational 48)).re = 1 ∧
    (four.apply (⟨1, 1⟩ : Pair Rational 48)).im = 4 := by
  constructor <;> decide

/-- The target direction normalizes the actual pair image to the two rational fifths. -/
theorem normalized_image : (Direction.transport four direction).value.re = 1 / 5 ∧
    (Direction.transport four direction).value.im = 4 / 5 := by
  constructor <;> decide

/-- The reciprocal retained factor recovers this actual original direction in parameter forty-eight. -/
theorem reciprocal_direction : Direction.transport four.inverse (Direction.transport four direction) = direction :=
  Direction.transport_inverse four direction

/-- The source half-turn pair transports to the same canonical half turn in target parameter three. -/
theorem half_turn : Lifted.transport four (by decide) (by decide) (Lifted.halfTurn source_positive) =
    Lifted.halfTurn (by decide) := Lifted.transport_halfTurn four (by decide) source_positive (by decide)

/-- A negative count of complete turns keeps its original signed winding under parameter transport. -/
theorem negative_winding :
    (Lifted.transport four (by decide) (by decide) (Lifted.integerTurns source_positive (-7))).winding = -7 := rfl

/-- A source positive direction followed by its conjugate crosses the cut once in the target parameter. -/
theorem actual_cut_crossing :
    Direction.carry (by decide) (Direction.transport four direction)
      (Direction.transport four direction.conjugate) = 1 := by
  rewrite [Direction.carry_transport four (by decide) source_positive (by decide) direction direction.conjugate]
  have different : direction ≠ Direction.one := by
    intro same
    have imaginary := congrArg (fun value : Direction (48 : Rational) => value.value.im) same
    change (1 / 2 : Rational) = 0 at imaginary
    exact (by decide : (1 / 2 : Rational) ≠ 0) imaginary
  unfold Direction.carry
  rewrite [Direction.multiply_conjugate source_positive direction]
  exact Direction.branchCarry_of_before direction Direction.one ((Direction.one_before_iff direction).mpr different)

end TestPurelib.Geometry.Rational.TurningParameters
