module

public import Purelib.Approximation.Gaussian.Affine
public import Purelib.Approximation.Gaussian.Equivalence.Observation
import Purelib.Approximation.Gaussian.Process.Coherence.Multiplication
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Reading affine rows from one retained input observation -/

public section

namespace Purelib.Approximation.Gaussian.Affine

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Name.Coherent (CoherentNamed)
open Name.Coherent.CoherentNamed
open Equivalence.Observation (Reading)
open Process.Coherence.Basic.Coherent

/-- Evaluate an affine row on a saved reading. Its product and sum use the original value and radius. -/
@[expose] def reading (constant slope : Canonical) {input : CoherentNamed} (x : Reading input) :
    Reading (row constant slope input) :=
  (Reading.retain (Coherence.exact constant) (Coherence.exact constant).name.state constant rfl).add (x.exact_mul slope)

/-- The row's retained value is the exact affine expression in the saved input value. -/
theorem reading_value (constant slope : Canonical) {input : CoherentNamed} (x : Reading input) :
    (reading constant slope x).value = constant + slope * x.value := by
  exact congrArg (constant + ·) (x.exact_mul_value slope)

/-- A single semantic input request sufficient to pay the affine row at the output target. -/
@[expose] def readingTarget (slope : Canonical) (input : CoherentNamed) (target : Rational) : Rational :=
  productInputTarget (Coherence.exact slope).name.process input.name.process (target / 2)

/-- A positive output request gives a positive affine input request. -/
theorem readingTarget_pos (slope : Canonical) (input : CoherentNamed) {target : Rational} (pos : 0 < target) :
    0 < readingTarget slope input target :=
  productInputTarget_pos _ _ (Field.div_pos_direct pos (by decide))

/-- The same saved input state pays the semantic allowance of the evaluated row. -/
theorem reading_paid (constant slope : Canonical) {input : CoherentNamed} (x : Reading input)
    {target : Rational} (pos : 0 < target)
    (paid : input.coherent.allowance x.state < readingTarget slope input target) :
    (row constant slope input).coherent.allowance (reading constant slope x).state < target := by
  have half := Field.div_pos_direct pos (by decide : (0 : Rational) < 2)
  have product := mul_allowances_lt_target (left := (Coherence.exact slope).name.process)
    (right := input.name.process) (Fraction.Order.Basic.le_refl 0) (input.coherent.allowance_nonneg x.state)
    half (readingTarget_pos slope input pos) paid
  unfold row reading
  rw [Reading.add_allowance, Reading.exact_mul_state]
  change 2 * (0 + productAllowance (Coherence.exact slope).name.process.centerBound input.name.process.centerBound
    0 (input.coherent.allowance x.state)) < target
  rw [_root_.zero_add]
  exact (Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 2) product).trans_eq
    ((Fraction.Field.mul_comm 2 (target / 2)).trans (Fraction.Field.div_mul_cancel_of_ne target 2 (by decide)))

end Purelib.Approximation.Gaussian.Affine
