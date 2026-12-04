module

public import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparison
import Purelib.Approximation.Gaussian.Enclosure.Ball.Imaginary.Positive
import Purelib.Data.Gaussian.Constants
import Purelib.Tactic.Ring

/-!
# Original operand bounds from real comparison

The inspected rotation retains the actual paired states of the original
difference. Its imaginary sign gives a rational inequality between every
pair of candidates at those same original operand states.
-/

public section

namespace Purelib.Approximation.Gaussian.Provenance.Algebraic.Sidecar.RotationResult

open Purelib
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Enclosure.Ball.Imaginary
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Constants (imaginaryUnit)
open Purelib.Data.Rat.Fraction (Rational)

variable {first second : CoherentNamed}
variable {firstReal : NamedEquivalent first.name first.conj.name}
variable {secondReal : NamedEquivalent second.name second.conj.name}
variable {prepared : Division.Prepared (Difference.difference first second)}

/-- The original first input state retained by the inspected difference. -/
abbrev firstState (result : RotationResult (differenceReal firstReal secondReal) prepared) :
    first.name.process.State := result.sign.1.retained.retained.source.source.2.2

/-- The original second input state retained by the inspected difference. -/
abbrev secondState (result : RotationResult (differenceReal firstReal secondReal) prepared) :
    second.name.process.State := result.sign.1.retained.retained.source.source.2.1

/-- The inspected first operand state preserves candidates from the original first input state.

The inspection refines the retained separation state, whose stored source
request itself refines the original rotation. Both steps retain the actual
first operand's state and refinement operation.
-/
theorem firstPersists (result : RotationResult (differenceReal firstReal secondReal) prepared)
    {x : Canonical} (possible : first.name.process.Possible result.firstState x) :
    first.name.process.Possible first.name.state x := by
  have inspected := congrArg
    (fun state : result.retained.2.1.based.name.process.State => state.source) result.sign.1.1.source_eq
  change first.name.process.Possible result.sign.1.1.retained.source.source.2.2 x at possible
  rewrite [inspected] at possible
  have atSeparation := first.name.process.refine_persists _ _ _ possible
  change first.name.process.Possible result.retained.2.1.state.2.2 x at atSeparation
  have separationState := congrArg
    (fun separation : Process.Imaginary.Separation (Difference.difference first second).rotate => separation.state)
    result.retained.2.2
  rewrite [separationState] at atSeparation
  have sourceState := congrArg
    (fun state : (Difference.difference first second).rotate.name.process.State => state.2.2)
    result.retained.1.source.state_eq
  rewrite [Process.Imaginary.Separation.ConjugateObservations.separation_state] at atSeparation
  rewrite [sourceState] at atSeparation
  exact first.name.process.refine_persists _ _ _ atSeparation

/-- The inspected second operand state preserves candidates from the original second input state.

The retained rotation request and signed inspection each refine the same
second operand process; their exact source equalities provide both steps.
-/
theorem secondPersists (result : RotationResult (differenceReal firstReal secondReal) prepared)
    {y : Canonical} (possible : second.name.process.Possible result.secondState y) :
    second.name.process.Possible second.name.state y := by
  have inspected := congrArg
    (fun state : result.retained.2.1.based.name.process.State => state.source) result.sign.1.1.source_eq
  change second.name.process.Possible result.sign.1.1.retained.source.source.2.1 y at possible
  rewrite [inspected] at possible
  have atSeparation := second.name.process.refine_persists _ _ _ possible
  change second.name.process.Possible result.retained.2.1.state.2.1 y at atSeparation
  have separationState := congrArg
    (fun separation : Process.Imaginary.Separation (Difference.difference first second).rotate => separation.state)
    result.retained.2.2
  rewrite [separationState] at atSeparation
  have sourceState := congrArg
    (fun state : (Difference.difference first second).rotate.name.process.State => state.2.1)
    result.retained.1.source.state_eq
  rewrite [Process.Imaginary.Separation.ConjugateObservations.separation_state] at atSeparation
  rewrite [sourceState] at atSeparation
  exact second.name.process.refine_persists _ _ _ atSeparation

/-- The actual rotated candidate uses the two supplied original candidates. -/
theorem rotatedPossible (result : RotationResult (differenceReal firstReal secondReal) prepared)
    {x y : Canonical} (firstPossible : first.name.process.Possible result.firstState x)
    (secondPossible : second.name.process.Possible result.secondState y) :
    result.retained.2.1.based.name.process.Possible result.sign.1.retained.retained.source
      (imaginaryUnit * (y + -x)) := by
  exact ⟨imaginaryUnit, y + -x, rfl,
    ⟨y, -x, secondPossible, ⟨x, firstPossible, rfl⟩, rfl⟩, rfl⟩

/-- Rotation reads the real displacement of the same two Gaussian candidates. -/
theorem rotated_im (x y : Canonical) : (imaginaryUnit * (y + -x)).im = y.re - x.re := by
  change (0 : Rational) * (y.im + -x.im) + 1 * (y.re + -x.re) = y.re - x.re
  ring1

/-- Positive signed inspection bounds all original candidates by the retained half-centre gap. -/
theorem positiveBound (result : RotationResult (differenceReal firstReal secondReal) prepared)
    (test : Positive.PositiveTest result.sign.1.retained.ball)
    {x y : Canonical} (firstPossible : first.name.process.Possible result.firstState x)
    (secondPossible : second.name.process.Possible result.secondState y) :
    result.sign.1.retained.ball.center.im / 2 ≤ y.re - x.re := by
  have possible := result.rotatedPossible firstPossible secondPossible
  have inside : result.sign.1.retained.ball.Contains (imaginaryUnit * (y + -x)) := by
    rewrite [result.sign.1.retained.ball_eq]
    exact result.retained.2.1.based.name.process.possible_inside possible
  have bound := Positive.positiveTest_sound test inside
  rewrite [rotated_im] at bound
  exact bound

/-- Negative signed inspection bounds all original candidates by the retained quarter gap. -/
theorem negativeBound (result : RotationResult (differenceReal firstReal secondReal) prepared)
    (certificate : Acquisition.Signed.Certificate.Negative result.retained.2.1.based
      result.sign.1.retained result.retained.2.1.gap)
    {x y : Canonical} (firstPossible : first.name.process.Possible result.firstState x)
    (secondPossible : second.name.process.Possible result.secondState y) :
    y.re - x.re ≤ -(result.retained.2.1.gap / 4) := by
  have bound := certificate.upper (result.rotatedPossible firstPossible secondPossible)
  rewrite [rotated_im] at bound
  exact bound

end Purelib.Approximation.Gaussian.Provenance.Algebraic.Sidecar.RotationResult

end
