module

public import Purelib.Calculus.Analytic.ComplexVal
public import Purelib.Calculus.Analytic.ComplexVal.Reading
import Purelib.Data.Rat.Fraction.Order.Field

/-! Sharp finite-tolerance complex values read from productive CCL cursor histories. -/

public section
namespace Purelib.Calculus.Analytic.ComplexVal

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

/-- A sharp analytic value from the actual projective reading of each finite bit request. -/
@[expose] def ofChannel (channel : CoherentNamed) (bits : Nat) : ComplexVal where
  approx eps positive := (cursorReading channel eps positive bits).val
  cauchy := fun a b ha hb => readings_close (channel := channel) (Arithmetic.mul_nonneg_direct ha.le hb.le)
    (cursorReading channel a ha bits).property (cursorReading channel b hb bits).property
    (cursorState channel a ha).property.le (cursorState channel b hb).property.le
  source := .cursor channel bits (fun _ _ => rfl)

/-- A norm bound on the original possible readings is also a sharp bound on every finite-bit cursor value. -/
theorem normLe_ofChannel_of_possible (channel : CoherentNamed) (bits : Nat) {r : Rational} (nonneg : 0 ≤ r)
    (bounded : ∀ q, channel.name.process.Possible channel.name.state q → Norm.Basic.normSq q ≤ r ^ 2) :
    NormLe (ofChannel channel bits) r := by
  refine ⟨nonneg, fun e he => ?_⟩
  let read := cursorReading channel e he bits
  have original := cursorState_persists channel e he read.property
  exact (bounded read.val original).trans
    (Arithmetic.pow_le_pow_direct nonneg (le_add_of_nonneg_right he.le) 2)

/-- A possible value at any state with a paid allowance approximates the sharp reading of the original channel.

The estimate holds for every bit count and uses only the displayed state's semantic allowance. -/
theorem normLe_ofChannel_sub_reading (channel : CoherentNamed) (bits : Nat) {s : channel.name.process.State}
    {q : Basic.Canonical} (possible : channel.name.process.Possible s q) {r : Rational} (nonneg : 0 ≤ r)
    (paid : channel.coherent.allowance s ≤ r ^ 2 / 4) :
    NormLe (sub (ofChannel channel bits) (ofGaussian q)) r := by
  refine ⟨nonneg, fun e he => ?_⟩
  rw [sub_approx]
  have hh : 0 < e / 2 := Field.div_pos_direct he (by decide)
  have close := readings_close (channel := channel) (Arithmetic.mul_nonneg_direct hh.le nonneg)
    (cursorReading channel _ hh bits).property possible
    (cursorState channel _ hh).property.le paid
  exact close.trans (Arithmetic.pow_le_pow_direct (add_nonneg hh.le nonneg)
    ((Arithmetic.add_le_add_right_direct (Field.half_lt_self he).le r).trans_eq (_root_.add_comm e r)) 2)

/-- A paid sample of a Gaussian approximation sequence bounds its distance to any finite-bit cursor reading. -/
theorem normLe_ofChannel_sub_sample (a : Sequence.ApproximationData) (bits j : Nat) {r : Rational} (nonneg : 0 ≤ r)
    (paid : a.radiusSq j ≤ r ^ 2 / 4) :
    NormLe (sub (ofChannel (CoherentNamed.ofApproximation a) bits) (ofGaussian (a.sample j))) r :=
  normLe_ofChannel_sub_reading (CoherentNamed.ofApproximation a) bits (s := j) ⟨j, le_rfl, rfl⟩ nonneg paid

end Purelib.Calculus.Analytic.ComplexVal
