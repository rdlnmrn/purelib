module

import Purelib.Approximation.Gaussian.Process.Observation.Operations

/-! # Cached negation of original Gaussian process observations -/

namespace TestPurelib.Approximation.Gaussian.Observation.Negation

open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian

/-- Every original observation supplies the exact negated cached ball at its own state. -/
theorem arbitrary_ball {process : Process} {state : process.State}
    (observation : Process.Observation process state) :
    observation.neg.ball = observation.ball.neg :=
  Process.Observation.neg_ball observation

/-- Every original observation supplies the exact negated cached witness at its own state. -/
theorem arbitrary_witness {process : Process} {state : process.State}
    (observation : Process.Observation process state) :
    observation.neg.witness.val = -observation.witness.val :=
  Process.Observation.neg_witness observation

/-- A sum of two distinct Gaussian readings with its original paired state. -/
private def source : Process := Process.add (Process.exact ⟨1, 2⟩) (Process.exact ⟨2, 1⟩)

/-- Cache the actual sum process at its paired source state. -/
private def observed : Process.Observation source ((), ()) :=
  Process.Observation.build source ((), ())

/-- The cached sum ball is negated without replacing it with a fresh observation. -/
theorem concrete_ball : observed.neg.ball = observed.ball.neg :=
  Process.Observation.neg_ball observed

/-- The actual negated sum ball has the expected centre and squared radius. -/
theorem concrete_ball_readings :
    observed.neg.ball.center = (⟨-3, -3⟩ : Basic.Canonical) ∧
      observed.neg.ball.radiusSq = 0 := by
  constructor <;> decide

/-- The concrete negated sum witness has both nonzero components. -/
theorem concrete_witness : observed.neg.witness.val = (⟨-3, -3⟩ : Basic.Canonical) := by
  decide

end TestPurelib.Approximation.Gaussian.Observation.Negation
