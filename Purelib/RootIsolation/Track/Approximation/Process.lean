module
public import Purelib.Approximation.Gaussian.Enclosure.Ball.Box
public import Purelib.Approximation.Gaussian.Process.Basic
public import Purelib.Approximation.Gaussian.Process.Based
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.RootIsolation.State.WindingOne.Basic
public import Purelib.RootIsolation.Track.Basic
import Purelib.Approximation.Gaussian.Enclosure.Ball.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Sample

open Purelib.Approximation.Gaussian

open Purelib

open Purelib.Geometry.Rational

open Purelib.Polynomial

open Purelib.RootIsolation

section
@[expose] public section

/-!
# Winding-one tracks as progressive arithmetic processes

Paper I supplies independently shrinking rational boxes without asserting a
completed root.  This module exposes each such finite track directly through
the CCL-2 squared-error process interface.  The possibility predicate is
the current box predicate itself; no point is selected from an intersection.
-/

namespace Purelib.RootIsolation.Track.Approximation.Process

/-- Convert one Paper-I winding-one track into an arbitrarily accurate finite
ball process. -/
def toProcess {p :
  Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {ambient : Box}
    (track : Basic.WindingOneTrack p ambient) : Process where
  State := State.WindingOne.Basic.WindingOneState p ambient
  ball state := Enclosure.Ball.ofBox state.box
  Possible state value := state.box.Contains value
  witness state := ⟨state.box.anchor, state.box.contains_anchor⟩
  refine := track.refineSquared
  centerBound := ambient.normSqBound
  laws := by
    exact
      { possible_inside := by
          intro state value inside
          exact Enclosure.Ball.contains_ofBox inside
        refine_persists := by
          intro state target positive value inside
          exact (track.refineSquared_nested state target positive).contains inside
        accurate := track.refineSquared_accurate
        centerBound_nonneg := ambient.normSqBound_nonneg
        center_bounded := by
          intro state
          exact ambient.normSq_le_normSqBound
            (state.refinesAmbient.contains state.box.contains_anchor) }

/-- The process enclosure of a retained state is exactly the ball obtained from its original box. -/
@[simp] theorem toProcess_ball
    {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
    (track : Basic.WindingOneTrack p ambient) (state : State.WindingOne.Basic.WindingOneState p ambient) :
    (toProcess track).ball state =
      Enclosure.Ball.ofBox state.box := rfl

variable {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}

/-- The original track process restricted to states whose possible points persist to its initial box. -/
def toRefiningProcess (track : Basic.WindingOneTrack p ambient) : Purelib.Approximation.Gaussian.Process :=
  Process.Based.based (toProcess track) track.initial

/-- Every based state's entire box refines the original initial box. -/
theorem refines_initial (track : Basic.WindingOneTrack p ambient) (state : (toRefiningProcess track).State) :
    state.source.box.Refines track.initial.box :=
  Box.Refines.of_contains fun inside => state.persists inside

end Purelib.RootIsolation.Track.Approximation.Process

end
