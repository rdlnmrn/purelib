module

public import Purelib.RootIsolation.Power.Unit.Chain.Vertices

/-! # Selection of the final native edge or its original retained tail -/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)

/-- Use the preceding move for an empty tail and the retained tail otherwise.

The branching uses the two original constructors of the supplied tail. A
nonempty tail keeps its exact sender, target and selected result.
-/
public def selectTerminal
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (Answer : ∀ {source finish : UnitVertex}, UnitChain degree degreeTwo source finish → Type u)
    (single : ∀ {source finish : UnitVertex} (move : UnitMoveSmall source.unit finish.unit degree degreeTwo),
      Answer (.cons move (.nil finish)))
    (nonempty : ∀ {source target finish : UnitVertex} (move : UnitMoveSmall source.unit target.unit degree degreeTwo)
      (remaining : UnitChain degree degreeTwo target finish),
      0 < remaining.sourceVertices.length → Answer remaining → Answer (.cons move remaining))
    {source target finish : UnitVertex} (move : UnitMoveSmall source.unit target.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo target finish) (result : Answer remaining) :
    Answer (.cons move remaining) :=
  UnitChain.casesOn
    (motive := fun origin _ tail =>
      (before : UnitMoveSmall source.unit origin.unit degree degreeTwo) →
        Answer tail → Answer (.cons before tail))
    remaining
    (fun _ before _ => single before)
    (fun next rest before compared => nonempty before (.cons next rest) (Nat.zero_lt_succ _) compared)
    move result

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain
