module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Payload
import Purelib.RootIsolation.Progressive.Power.Traversal.Builder
import Purelib.RootIsolation.Progressive.Power.Traversal.Cross.Head

/-!
# Point traversals along the retained unit-chain phases

The chain's actual heads and original tail form an ordered path that retains
its move, rebase, and robust points together with their requested payments.
-/

public section

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)

/-- Prepare the ordered point traversal using the original saved chain spines.

Every head and its successor are prepared once. The same actual target word
feeds both phase continuations, and a nonempty tail supplies its own first
move point for the adjacent paid handoff.
-/
def preparePointTraversal {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (phases : Phases chain entries terminal edges)
    (aligned : Phases.FromPreparation chain entries terminal edges phases)
    (label : Fin degree.value) (denominator : CoherentNamed) (apart : Named.Apart denominator.name)
    (anchor : CoherentNamed) (requests : PointRequests chain)
    (word : {value : List UnitVertex // value = chain.sourceVertices})
    (finishValue : {value : UnitVertex // value = finish}) :
    PointTraversal chain entries terminal edges roots phases label denominator apart anchor requests :=
  @preparePointTraversalWithCross degree degreeTwo
    (@PointTraversalPhaseFields.payCrossing degree degreeTwo) start finish chain entries terminal edges roots phases
    aligned label denominator apart anchor requests word finishValue

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
