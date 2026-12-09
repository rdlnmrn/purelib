module

public import Purelib.Curves.Legendre.Acquisition.Words
public import Purelib.Approximation.Gaussian.Observation.Cursor.SourceBall
import Purelib.Approximation.Gaussian.Process.Imaginary.Separation.Signed
import Purelib.Approximation.Gaussian.FractionalAction.Integral.Preparation.Separated
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Signed Legendre word acquisition at an already observed productive CCL cursor. -/

public section
namespace Purelib.Curves.Legendre.Acquisition.Words

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Observation.Cursor.Source (Recording)
open Purelib.Data.CCL.Transducer
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Projective.Line
open Purelib.Approximation.Gaussian.FractionalAction.Integral.Preparation

private theorem imaginary_reading (z : Canonical) :
    0 * (Gaussian.Proj.affineReading (Proj.affine z)).re + 1 * (Gaussian.Proj.affineReading (Proj.affine z)).im =
      z.im := by
  rw [Gaussian.Proj.affineReading_affine, zero_mul, one_mul, zero_add]

/-- Prepare a word using the retained cursor's imaginary interval before requesting a fresh source refinement.

The two outside cases provide a uniform separation at the original state. The inside case retains
the near-boundary certificate there. Only an unpaid endpoint needs the usual numerical inspection. -/
def acquireWithCursor {tau : CoherentNamed} (input : State.Input tau) (word : SeparatedWords.Word)
    (delta : Rational) (positive : 0 < delta) {initial : Machine.Snapshot}
    {origin : Observation.Cursor.Source.State initial} (recording : Recording origin)
    (exactCursor : Machine.Semantics.Basic.ExactCursor tau.name.process input.state.retained.source initial.machine) :
    Report input word delta :=
  acquireWithNumerical input word delta fun _ =>
    let disk := recording.sourceBallEnclosure exactCursor input.state.ball input.state.ball_eq
    have lower := Purelib.Data.Rat.Fraction.Order.Arithmetic.neg_le_neg_direct positive.le
    let range : Purelib.Data.Rat.Interval := ⟨-delta, delta, (lower.trans_eq (by decide : -(0 : Rational) = 0)).trans
      positive.le⟩
    have contains {z : Canonical} (possible : tau.name.process.Possible input.state.retained.source z) :
        input.state.ball.Contains z := input.state.ball_eq.symm ▸ tau.name.process.possible_inside possible
    match disk.readInterval 0 1 range with
    | .unresolved .. => numerical input word delta positive
    | .inside bounds =>
      ⟨State.Step.unchanged input .near, .near ⟨by
        intro z possible
        have limits := (bounds ⟨z, contains possible, rfl⟩).2
        exact ⟨limits.1.trans_eq (imaginary_reading z), (imaginary_reading z).symm.trans_lt limits.2⟩⟩⟩
    | .above high =>
      let separated := Process.Imaginary.Separation.ofGap input.state delta positive (by
        intro z possible
        exact Or.inr ((high ⟨z, contains possible, rfl⟩).2.trans_eq (imaginary_reading z)).le)
      prepare (State.Step.unchanged input .positive) (Separated.provider separated) word delta
    | .below low =>
      let separated := Process.Imaginary.Separation.ofGap input.state delta positive (by
        intro z possible
        exact Or.inl (((imaginary_reading z).symm.trans_lt (low ⟨z, contains possible, rfl⟩).2).le))
      prepare (State.Step.unchanged input .negative) (Separated.provider separated) word delta

end Purelib.Curves.Legendre.Acquisition.Words
