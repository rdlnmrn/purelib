module

public import Purelib.Riemann.RootContinuation.PowerSubdivision.StationaryNames

/-! # Compose the carried names of two retained stationary phases -/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior.AnchoredProductPayment

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Read the robust terminal name back through the saved rebase and robust phases to the moving terminal.

Each handoff retains its own original request and observations. The two
within-phase comparisons use the actual endpoint programs of their
stationary bridges. All shared product values remain the indices of
the corresponding saved handoff.
-/
public def reverseStationaryNames
    {moveEnd rebaseStart rebaseEnd robustStart robustEnd : CoherentNamed}
    {moveTargetStart moveSourceStart robustTargetStart robustSourceStart : Nat}
    {moveTolerance robustTolerance : Rational}
    {movePositive : 0 < moveTolerance} {robustPositive : 0 < robustTolerance}
    (moveRebase : AnchoredProductPayment moveEnd rebaseStart moveTargetStart moveSourceStart
      moveTolerance movePositive)
    (rebaseRobust : AnchoredProductPayment rebaseEnd robustStart robustTargetStart robustSourceStart
      robustTolerance robustPositive)
    (rebaseNames : NamedEquivalent rebaseEnd.name rebaseStart.name)
    (robustNames : NamedEquivalent robustEnd.name robustStart.name) :
    NamedEquivalent robustEnd.name moveEnd.name :=
  robustNames.trans (rebaseRobust.namedEquivalent.trans (rebaseNames.trans moveRebase.namedEquivalent))

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior.AnchoredProductPayment
