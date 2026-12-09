module

public import Purelib.Data.CCL.Name.Boxed.Low
public import Purelib.Data.CCL.Name.Boxed.Loop
import Purelib.Data.CCL.Encoding.Parser.Header
meta import Purelib.Elab.ConstructiveInjectivity

/-! Box acquisition from the two contracting unary phases of an original raw prefix. -/

public section
namespace Purelib.Data.CCL.Name.Boxed.Unary

open Encoding.Prefix (Cursor)
open Purelib.Geometry.Rational (Box)

/-- The observed phase or unpaid geometric comparison for the original cursor and target. -/
inductive Debt (s : Cursor) (box : Box) where
  /-- Inspection outside the initial low phase retains the original loop observation. -/
  | loop (observed : Loop.Debt s box)
  /-- The low disk is centred at zero, outside the strict target interior. -/
  | center (count : Nat) (phase : s.state.phase = .lowUnary count) (outside : ¬ box.StrictContains 0)
  /-- The strict target contains zero but its nearest side is too close to the low disk centre. -/
  | radius (count : Nat) (phase : s.state.phase = .lowUnary count)
      (center : box.StrictContains 0) (unpaid : Box.Interior.strictCoordinateGap box 0 ^ 2 < Low.radiusSq count)

constructive_injectivity Debt

/-- Test the cached low counter or the loop decoder before issuing another canonical bit. -/
def check (s : Cursor) (valid : s.Valid) (box : Box) (inside : box.StrictContains s.point) :
    Except (Debt s box) (Cover s.word box) := by
  match phase : s.state.phase with
  | .lowUnary count =>
    letI : Decidable (box.StrictContains 0) := by unfold Box.StrictContains; infer_instance
    if center : box.StrictContains 0 then
      if paid : Low.radiusSq count ≤ Box.Interior.strictCoordinateGap box 0 ^ 2 then
        have word := Encoding.Parser.State.word_of_lowUnary ((congrArg (·.phase) valid.stateSpec.symm).trans phase)
        exact .ok ⟨(Low.certificate count).witness, (Low.certificate count).witness_nonzero,
          word.symm ▸ Low.witness_represented count,
          fun represented => Low.contains_of_radiusSq center paid (word ▸ represented)⟩
      else exact .error (.radius count phase center (lt_of_not_ge paid))
    else exact .error (.center count phase center)
  | _ =>
    match Loop.check s valid box inside with
    | .ok cover => exact .ok cover
    | .error debt => exact .error (.loop debt)

end Purelib.Data.CCL.Name.Boxed.Unary
end
