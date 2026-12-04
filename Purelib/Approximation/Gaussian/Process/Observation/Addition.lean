module

public import Purelib.Approximation.Gaussian.Process.Observation
public import Purelib.Approximation.Gaussian.Process.Addition
import Purelib.Approximation.Gaussian.Enclosure.Ball.Add

/-! # Addition on original cached process observations -/

public section

namespace Purelib.Approximation.Gaussian.Process.Observation

open Purelib.Data.Gaussian
open Purelib.Approximation.Gaussian.Enclosure (Ball)

/-- Add two original cached observations at their paired process state.

The derived observation uses the original cached balls and possible
witnesses of both operands without calling either process again.
-/
@[expose] def add {left right : Process} {leftState : left.State} {rightState : right.State}
    (first : Observation left leftState) (second : Observation right rightState) :
    Observation (Process.add left right) (leftState, rightState) := by
  let ball := first.ball.add second.ball
  let witness : { value : Basic.Canonical // (Process.add left right).Possible (leftState, rightState) value } :=
    ⟨first.witness.val + second.witness.val, first.witness.val, second.witness.val,
      first.witness.property, second.witness.property, rfl⟩
  have ballEq : ball = (Process.add left right).ball (leftState, rightState) :=
    congrArg₂ Ball.add first.ballEq second.ballEq
  have witnessEq : witness = (Process.add left right).witness (leftState, rightState) := by
    apply Subtype.ext
    exact congrArg₂ (fun x y : Basic.Canonical => x + y)
      (congrArg Subtype.val first.witnessEq) (congrArg Subtype.val second.witnessEq)
  exact ofReadings _ _ ball ballEq witness witnessEq

end Purelib.Approximation.Gaussian.Process.Observation
