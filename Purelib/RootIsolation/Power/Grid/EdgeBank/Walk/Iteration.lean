module

public import Purelib.RootIsolation.Power.Grid.EdgeBank
public import Purelib.Polynomial.Geometry.Grid.Walks.Iteration
public import Purelib.Data.Fin.Bijection.Iteration

/-! The original cached grid-edge action respects concatenation and finite
repetition pointwise on the same original sheet labels.
-/

public section

namespace Purelib.RootIsolation.Power.Grid.EdgeBank

open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree} {frames : FrameBank grid degree}

/-- Concatenated original walks apply their same cached sheet actions consecutively. -/
theorem along_append (bank : EdgeBank frames) : {start middle finish : Gaussian.Basic.Canonical} →
    (first : Walks.Walk grid start middle) → (second : Walks.Walk grid middle finish) →
    (sheet : Fin degree.value) →
    (bank.along (first.append second)).forward sheet =
      (bank.along second).forward ((bank.along first).forward sheet)
  | _, _, _, .nil _, _, _ => rfl
  | _, _, _, .cons edge tail, second, sheet =>
      along_append bank tail second ((bank.edge edge).matching.forward sheet)

/-- Repeating the original loop agrees with iterating its original cached sheet action. -/
theorem along_repeat (bank : EdgeBank frames) {start : Gaussian.Basic.Canonical}
    (loop : Walks.Walk grid start start) (copies : Nat) (sheet : Fin degree.value) :
    (bank.along (loop.repeat copies)).forward sheet =
      Fin.Bijection.iterateForward (bank.along loop) copies sheet := by
  induction copies generalizing sheet with
  | zero => rfl
  | succ copies ih =>
      rewrite [Walks.Walk.repeat_succ, along_append, ih]
      exact Fin.Bijection.Iteration.iterateForward_commutes_forward (bank.along loop) copies sheet

end Purelib.RootIsolation.Power.Grid.EdgeBank
