module

public import Purelib.RootIsolation.Power.Grid.EdgeBank.Frame
public import Purelib.Riemann.Paths.PreparedPathWinding
import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk.Cycle
import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk.Loop.Winding
import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk.Iteration
import Purelib.Polynomial.Geometry.Grid.Winding
import Purelib.Data.Int.Divisibility
import Purelib.Data.Nat.Divisibility
import Purelib.Tactic.Ring

/-! # The winding action on one retained grid root frame -/

namespace Purelib.RootIsolation.Power.Grid.EdgeBank

open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial.Geometry.Grid
open Purelib.Riemann.Paths.PreparedPathWinding

variable {polynomial : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree} {frames : FrameBank grid degree}
  {start : Gaussian.Basic.Canonical}

/-- The original returned walk has raw winding divisible by four times the sheet count. -/
private theorem winding_multiple_of_return (bank : EdgeBank frames) (walk : Walks.Walk grid start start)
    (sheet : Fin degree.value) (returned : (bank.along walk).forward sheet = sheet) :
    ∃ turns : Int, ClearPath.rawWinding walk.path = (degree.value : Int) * (4 * turns) := by
  cases walk with
  | nil =>
    exact ⟨0, by
      change (0 : Int) = (degree.value : Int) * (4 * 0)
      ring1⟩
  | cons edge tail =>
    let retained := Lift.ofWalk bank edge tail sheet
    exact retained.returned_winding_multiple (retained.target_eq.trans returned)

/-- A bounded unsigned orbit position vanishes when its negative raw turn is a degree multiple. -/
private theorem orbit_position_zero {count : Nat} (position : Fin count) (turns : Int)
    (multiple : -((position.val : Int) * 4) = (count : Int) * (4 * turns)) : position.val = 0 := by
  have scaled : (4 : Int) * (position.val : Int) = 4 * ((count : Int) * -turns) :=
    (show (4 : Int) * (position.val : Int) = -(-((position.val : Int) * 4)) by ring1).trans
      ((congrArg Neg.neg multiple).trans (by ring1))
  have equal := Int.Arithmetic.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) scaled
  have divides : count ∣ position.val := Int.Divisibility.to_nat ⟨-turns, equal⟩
  exact Nat.eq_zero_of_not_pos (fun positive => Nat.not_le_of_gt position.isLt
    (Nat.Divisibility.le_of_dvd positive divides))

/-- A zero-winding based walk fixes every original grid sheet in the presence of a winding-one based walk.

The winding-one walk reaches the endpoint of the zero-winding lift at a
bounded number of turns. Reversing those same turns closes the actual
lift. Its original winding divisibility forces that bounded number to
vanish, at the same starting frame and original sheet.
-/
public theorem along_winding_zero (bank : EdgeBank frames) (generator walk : Walks.Walk grid start start)
    (positive : 0 < generator.edgeCount) (one : ClearPath.rawWinding generator.path = 4)
    (zero : ClearPath.rawWinding walk.path = 0) (sheet : Fin degree.value) :
    (bank.along walk).forward sheet = sheet := by
  have cycle := bank.singleCycle_of_winding_one generator positive one
  let target := (bank.along walk).forward sheet
  obtain ⟨position, reaches⟩ := cycle.reaches sheet target
  let correction := generator.repeat position.val
  have forward : (bank.along correction).forward sheet = target :=
    (bank.along_repeat generator position.val sheet).trans reaches
  have backward : (bank.along correction.reverse).forward target = sheet :=
    (bank.along_reverse correction target).trans
      ((congrArg (bank.along correction).backward forward.symm).trans
        ((bank.along correction).backward_forward sheet))
  let returned := walk.append correction.reverse
  have fixed : (bank.along returned).forward sheet = sheet :=
    (bank.along_append walk correction.reverse sheet).trans backward
  obtain ⟨turns, multiple⟩ := winding_multiple_of_return bank returned sheet fixed
  have repeated : ClearPath.rawWinding correction.path = (position.val : Int) * 4 :=
    (Winding.Walk.repeat_winding generator position.val).trans
      (congrArg (fun value => (position.val : Int) * value) one)
  have evaluated : ClearPath.rawWinding returned.path = -((position.val : Int) * 4) :=
    (Winding.Walk.append_winding walk correction.reverse).trans
      ((congrArg₂ (fun a b : Int => a + b) zero
        ((Winding.Walk.reverse_winding correction).trans (congrArg Neg.neg repeated))).trans
        (Int.Arithmetic.zero_add _))
  have atStart := orbit_position_zero position turns (evaluated.symm.trans multiple)
  exact reaches.symm.trans ((congrArg
    (fun steps => Fin.Bijection.iterateForward (bank.along generator) steps sheet) atStart).trans rfl)

/-- Equal-winding based walks have the same actual retained grid root matching.

The original winding-one loop supplies a shared orbit at the actual
starting frame. Appending a reversed walk proves equality on every
original sheet before any reindexing of the frame.
-/
public theorem along_winding_eq (bank : EdgeBank frames) (generator first last : Walks.Walk grid start start)
    (positive : 0 < generator.edgeCount) (one : ClearPath.rawWinding generator.path = 4)
    (same : ClearPath.rawWinding first.path = ClearPath.rawWinding last.path) (sheet : Fin degree.value) :
    (bank.along first).forward sheet = (bank.along last).forward sheet := by
  let round := first.append last.reverse
  have zero : ClearPath.rawWinding round.path = 0 :=
    (Winding.Walk.append_winding first last.reverse).trans
      ((congrArg₂ (fun a b : Int => a + b) same (Winding.Walk.reverse_winding last)).trans (by ring1))
  have reached := bank.along_winding_zero generator round positive one zero sheet
  have through : (bank.along last).backward ((bank.along first).forward sheet) = sheet :=
    ((bank.along_append first last.reverse sheet).trans
      (bank.along_reverse last ((bank.along first).forward sheet))).symm.trans reached
  exact ((bank.along last).forward_backward _).symm.trans (congrArg (bank.along last).forward through)

end Purelib.RootIsolation.Power.Grid.EdgeBank
