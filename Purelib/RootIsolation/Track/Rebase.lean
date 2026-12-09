module

public import Purelib.RootIsolation.Track.Basic

/-!
# Starting original winding tracks at retained states

A retained winding-one state can replace the starting state of the same
polynomial track. The complete original refinement operation and all its
certificates remain unchanged; no elimination or root selection is repeated.
-/

public section

namespace Purelib.RootIsolation.Track.Basic.WindingOneTrack

open Purelib
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}

/-- Start the original winding track at a retained state of the same polynomial and ambient box. -/
@[expose] def startingAt (track : WindingOneTrack polynomial ambient)
    (initial : State.WindingOne.Basic.WindingOneState polynomial ambient) : WindingOneTrack polynomial ambient :=
  { track with initial := initial }

/-- The new starting state is the supplied original retained state in its entirety. -/
theorem startingAt_initial (track : WindingOneTrack polynomial ambient)
    (initial : State.WindingOne.Basic.WindingOneState polynomial ambient) :
    (track.startingAt initial).initial = initial := rfl

/-- Starting at another retained state preserves the complete original refinement function. -/
theorem startingAt_refine (track : WindingOneTrack polynomial ambient)
    (initial : State.WindingOne.Basic.WindingOneState polynomial ambient) :
    (track.startingAt initial).refine = track.refine := rfl

end Purelib.RootIsolation.Track.Basic.WindingOneTrack
