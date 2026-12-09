module

import Purelib.Approximation.Gaussian.Equivalence.Observation

/-! Regression for a paid request and the observation retained by its producer. -/

namespace TestPurelib.Approximation.Gaussian.EquivalenceObservation

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence.Observation
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction

/-- An exact process whose refinement state records the actual request. -/
private def process : Process where
  State := Rational
  ball _ := { center := 1, radiusSq := 0, radiusSq_nonneg := le_rfl }
  Possible _ value := value = 1
  witness _ := ⟨1, rfl⟩
  refine _ target _ := target
  centerBound := Norm.Basic.normSq 1
  laws :=
    { possible_inside := by
        intro state value equal
        subst value
        change Norm.Basic.normSq (1 - 1) ≤ 0
        rw [Basic.sub_self, Norm.Basic.normSq_zero]
      refine_persists := by
        intro state target positive value possible
        exact possible
      accurate := by
        intro state target positive
        exact positive
      centerBound_nonneg := Norm.Basic.normSq_nonneg 1
      center_bounded := fun _ => le_rfl }

/-- The same request-recording process with its exact coherence certificate. -/
private def original : CoherentNamed where
  name := ⟨process, by change Rational; exact 0⟩
  coherent :=
    { allowance := fun _ => 0
      allowance_nonneg := fun _ => le_rfl
      ball_radius_le := fun _ => le_rfl
      possible_close := by
        intro leftState rightState leftValue rightValue leftEqual rightEqual
        subst leftValue
        subst rightValue
        rw [Basic.sub_self, Norm.Basic.normSq_zero]
        exact le_rfl
      accuracyRequest := fun target => target
      accuracyRequest_pos := fun positive => positive
      refine_accurate := by
        intro state target positive request requestPositive requestSmall
        exact positive }

/-- The first original request and its retained observation. -/
private def first := Request.buildObserved original 1 (by decide)

/-- A second positive request to the same original process. -/
private def second := Request.buildObserved original 2 (by decide)

example : first.1.reading.state = (1 / 2 : Rational) := by
  exact first.1.state_eq.trans (first.1.tolerance_eq.trans (by decide))

example : second.1.reading.state = (1 : Rational) := by
  exact second.1.state_eq.trans (second.1.tolerance_eq.trans (by decide))

example : first.1.reading = Reading.ofObservation original first.1.reading.state first.2.val := first.2.property

example : second.1.reading = Reading.ofObservation original second.1.reading.state second.2.val := second.2.property

example : first.2.val = Process.Observation.build original.name.process first.1.reading.state :=
  Process.Observation.unique _ _

example : second.2.val = Process.Observation.build original.name.process second.1.reading.state :=
  Process.Observation.unique _ _

example : first.1.reading.value = first.2.val.witness.val := by
  exact congrArg (fun (reading : Reading original) => reading.value) first.2.property

example : second.1.reading.value = second.2.val.witness.val := by
  exact congrArg (fun (reading : Reading original) => reading.value) second.2.property

example : first.1.reading.radius = first.2.val.ball.radiusSq := by
  exact congrArg (fun (reading : Reading original) => reading.radius) first.2.property

example : second.1.reading.radius = second.2.val.ball.radiusSq := by
  exact congrArg (fun (reading : Reading original) => reading.radius) second.2.property

example : first.2.val.witness.val = 1 := congrArg Subtype.val first.2.val.witnessEq
example : second.2.val.witness.val = 1 := congrArg Subtype.val second.2.val.witnessEq
example : first.2.val.ball.radiusSq = 0 := congrArg Enclosure.Ball.radiusSq first.2.val.ballEq
example : second.2.val.ball.radiusSq = 0 := congrArg Enclosure.Ball.radiusSq second.2.val.ballEq

example : first.1.reading.radius < 1 := first.1.radius_lt
example : second.1.reading.radius < 2 := second.1.radius_lt
example : original.coherent.allowance first.1.reading.state < 1 := first.1.allowance_lt
example : original.coherent.allowance second.1.reading.state < 2 := second.1.allowance_lt

end TestPurelib.Approximation.Gaussian.EquivalenceObservation
