module

public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.CCL.Transducer.Machine.History
import Purelib.Approximation.Gaussian.Name.Coherent.Request
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! Sharp finite-tolerance Gaussian readings of a productive cursor history. -/

public section
namespace Purelib.Calculus.Analytic.ComplexVal

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.CCL.Transducer
open Purelib.Data.CCL.Progressive.Cursor.Image
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

/-- The original state at which a sharp tolerance request starts its productive cursor. -/
def cursorState (channel : CoherentNamed) (eps : Rational) (positive : 0 < eps) :
    {s : channel.name.process.State // channel.coherent.allowance s < eps ^ 2 / 4} := by
  let target := eps ^ 2 / 4
  have pos : 0 < target := Field.div_pos_direct (Arithmetic.pow_pos_direct positive 2) (by decide)
  let tolerance := Name.Coherent.Request.channelTarget channel target
  have hp := Name.Coherent.Request.channelTarget_pos channel pos
  exact ⟨channel.name.process.refine channel.name.state tolerance hp, channel.coherent.refine_accurate _ _ pos _ hp
    (Name.Coherent.Request.channelTarget_lt_allowanceRequest channel pos)⟩

/-- Every candidate possible at the paid cursor state persists from the original channel state. -/
theorem cursorState_persists (channel : CoherentNamed) (eps : Rational) (positive : 0 < eps)
    {z : Basic.Canonical} (possible : channel.name.process.Possible (cursorState channel eps positive).val z) :
    channel.name.process.Possible channel.name.state z :=
  channel.name.process.refine_persists channel.name.state _ _ possible

/-- Read all the committed bits through the final cached projective image.

The initial state supplies the original possible-reading certificate even after cursor refinement or bit emission. -/
private def readHistory {channel : CoherentNamed} {s : channel.name.process.State} {initial : Machine.Snapshot}
    (cursor : Machine.Semantics.Basic.ExactCursor channel.name.process s initial.machine)
    (history : Machine.History initial) : {z : Basic.Canonical // channel.name.process.Possible s z} :=
  let reading := history.survive.read cursor
  ⟨reading.value, reading.originalPossible⟩

/-- Read a finite prefix from the paid state at the requested sharp tolerance. -/
def cursorReading (channel : CoherentNamed) (eps : Rational) (positive : 0 < eps) (bits : Nat) :
    {z : Basic.Canonical // channel.name.process.Possible (cursorState channel eps positive).val z} :=
  let state := (cursorState channel eps positive).val
  let machine := Machine.initial channel.name.process state
  let snapshot := Machine.Snapshot.ofFrame (Machine.Frame.ofMachine machine) (Machine.Grammar.initial_invariant _ _)
  readHistory (channel := channel) (Machine.Semantics.Basic.ExactCursor.initial channel.name.process state)
    ((Machine.History.start snapshot).advance bits)

/-- The squared distance between two possible readings is bounded by the sum of their squared tolerances.
Both payments depend only on squares, so either tolerance may have any sign. -/
theorem readings_normSq_le {channel : CoherentNamed} {a b : Rational}
    {s t : channel.name.process.State} {z w : Basic.Canonical}
    (zs : channel.name.process.Possible s z) (wt : channel.name.process.Possible t w)
    (paid : channel.coherent.allowance s ≤ a ^ 2 / 4) (other : channel.coherent.allowance t ≤ b ^ 2 / 4) :
    Norm.Basic.normSq (z - w) ≤ a ^ 2 + b ^ 2 := by
  calc
    _ ≤ 4 * (a ^ 2 / 4 + b ^ 2 / 4) := (channel.coherent.possible_close zs wt).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct paid other) (by decide))
    _ = (a ^ 2 / 4) * 4 + (b ^ 2 / 4) * 4 := by ring1
    _ = a ^ 2 + b ^ 2 := congrArg₂ (· + ·) (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
      (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))

/-- Two paid readings satisfy the additive tolerance bound whenever the tolerance product is nonnegative. -/
theorem readings_close {channel : CoherentNamed} {a b : Rational} (sameSign : 0 ≤ a * b)
    {s t : channel.name.process.State} {z w : Basic.Canonical}
    (zs : channel.name.process.Possible s z) (wt : channel.name.process.Possible t w)
    (paid : channel.coherent.allowance s ≤ a ^ 2 / 4) (other : channel.coherent.allowance t ≤ b ^ 2 / 4) :
    Norm.Basic.normSq (z - w) ≤ (a + b) ^ 2 := by
  calc
    _ ≤ a ^ 2 + b ^ 2 := readings_normSq_le (channel := channel) zs wt paid other
    _ ≤ a ^ 2 + b ^ 2 + 2 * (a * b) := le_add_of_nonneg_right (Arithmetic.mul_nonneg_direct (by decide) sameSign)
    _ = _ := by ring1

/-- The source of a sharp approximation, retaining the original process when it is a native cursor reading. -/
inductive Source (approx : (eps : Rational) → 0 < eps → Basic.Canonical) where
  /-- A directly supplied rational-tolerance approximator. -/
  | samples
  /-- The approximation reads this very channel at the given bit count and tolerance. -/
  | cursor (channel : CoherentNamed) (bits : Nat)
      (reading : ∀ eps positive, approx eps positive = (cursorReading channel eps positive bits).val)

end Purelib.Calculus.Analytic.ComplexVal
end
