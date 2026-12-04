module

-- Exposed powers retain the same natural operations with structural monoid laws.
public import Purelib.Algebra.Semiring.Nat
-- The exposed root builder retains the original quotient/remainder certificate.
public import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Multiplication
import Purelib.Tactic.Ring
public import Batteries.Data.Nat.Basic
public import Mathlib.Algebra.Group.Nat.Defs
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Natural square root

This module computes an integer square root by a displayed base-four
recursion.  Dividing the input by four recursively supplies a root `q`; the
only remaining decision is whether `2q + 1` still fits.  The recursion is
logarithmic in the input and returns both defining inequalities as cached
data.  It deliberately does not use Mathlib or Lean core square-root
correctness theorems, whose current proof closure introduces quotient
soundness and choice.
-/

public section

namespace Purelib.Data.Nat.SquareRoot

set_option genInjectivity false in
/-- The floor of a natural square root together with its two defining inequalities.

The retained root has square at most value, while the square of its successor is
strictly greater than value. -/
structure Output (value : Nat) where
  /-- The computed natural floor square root. -/ root : Nat
  /-- The square of the retained root does not exceed the input. -/ square_le : root ^ 2 ≤ value
  /-- The input is strictly below the square of the successor of the retained root. -/ lt_succ_square : value < (root +
    1) ^ 2

constructive_injectivity Output

/-- Compute a certified natural square-root floor by base-four recursion.

The original value bounds structural fuel. At each nonzero step the original
quotient by four is smaller, so its certified root fits the preceding fuel.
The original odd candidate is tested using its square. -/
@[expose] def compute (value : Nat) : Output value :=
  loop value value (Nat.le_refl value)
where
  /-- Combine the certified root of one quarter with the original odd candidate. -/
  fromQuarter (value : Nat) (previous : Output (value / 4)) : Output value := by
    let quarter := value / 4
    have quarterEquation : value % 4 + 4 * quarter = value := Division.mod_add_div value 4
    have quarterCleared : 4 * quarter ≤ value :=
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq quarterEquation)
    let evenRoot := 2 * previous.root
    have evenRootSquareLe : evenRoot ^ 2 ≤ value := by
      calc
        evenRoot ^ 2 = 4 * previous.root ^ 2 := by
          unfold evenRoot
          ring1
        _ ≤ 4 * quarter :=
          Nat.mul_le_mul_left 4 previous.square_le
        _ ≤ value := quarterCleared
    have valueLtNextEvenSquare : value < (evenRoot + 2) ^ 2 := by
      have valueLtQuarterSuccessor : value < 4 * (quarter + 1) := by
        calc
          value = value % 4 + 4 * quarter := quarterEquation.symm
          _ < 4 + 4 * quarter :=
            Nat.add_lt_add_right (Nat.mod_lt value (by decide : 0 < (4 : Nat))) _
          _ = 4 * (quarter + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      have quarterSuccessorLe :
          quarter + 1 ≤ (previous.root + 1) ^ 2 := by
        exact Nat.succ_le_of_lt previous.lt_succ_square
      calc
        value < 4 * (quarter + 1) := valueLtQuarterSuccessor
        _ ≤ 4 * (previous.root + 1) ^ 2 :=
          Nat.mul_le_mul_left 4 quarterSuccessorLe
        _ = (evenRoot + 2) ^ 2 := by
          unfold evenRoot
          ring1
    let oddRoot := evenRoot + 1
    by_cases nextFits : oddRoot * oddRoot ≤ value
    · have oddSquareLe : oddRoot ^ 2 ≤ value := by
        rw [Multiplication.pow_two]
        exact nextFits
      exact
        { root := oddRoot
          square_le := oddSquareLe
          lt_succ_square := by
            simpa only [Nat.add_assoc] using valueLtNextEvenSquare }
    · have oddSquareAbove : ¬oddRoot ^ 2 ≤ value := by
        rw [Multiplication.pow_two]
        exact nextFits
      exact
        { root := evenRoot
          square_le := evenRootSquareLe
          lt_succ_square := Nat.lt_of_not_ge oddSquareAbove }

  /-- The certified floor at zero. -/
  zeroOutput : Output 0 :=
    { root := 0
      square_le := by decide
      lt_succ_square := by decide }

  /-- One unit of structural fuel covers each nonzero base-four step. -/
  loop : (fuel value : Nat) → value ≤ fuel → Output value
    | 0, value, covered =>
      (Nat.eq_zero_of_le_zero covered).symm ▸ zeroOutput
    | fuel + 1, value, covered =>
      if zero : value = 0 then zero.symm ▸ zeroOutput
      else
        have quarterBelow := Division.div_lt_self (Nat.zero_lt_of_ne_zero zero) (by decide : 1 < 4)
        have quarterCovered : value / 4 ≤ fuel :=
          Nat.le_of_lt_succ (Nat.lt_of_lt_of_le quarterBelow covered)
        fromQuarter value (loop fuel (value / 4) quarterCovered)

/-- The executable floor projection. -/
@[expose] def floor (value : Nat) : Nat := (compute value).root

/-- The computed floor's square lies beneath its input. -/
theorem floor_square_le (value : Nat) : floor value ^ 2 ≤ value :=
  (compute value).square_le

/-- The input lies strictly beneath the square after the computed floor. -/
theorem lt_floor_succ_square (value : Nat) :
    value < (floor value + 1) ^ 2 :=
  (compute value).lt_succ_square

end Purelib.Data.Nat.SquareRoot
