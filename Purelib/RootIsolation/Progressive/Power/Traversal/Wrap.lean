module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Payload

/-!
# Pair a unit-chain traversal with its initial product

The payload carries the original chain and the initial-product equality for each branch.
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

/-- Pair an actual traversal payload with its original first product. -/
def PointTraversal.ofPayload
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start finish : UnitVertex}
    (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (phases : Phases chain entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requests : PointRequests chain) (first : Option CoherentNamed)
    (payload : PointTraversalPayload chain entries terminal edges roots phases label denominator apart anchor requests
      first) : PointTraversal chain entries terminal edges roots phases label denominator apart anchor requests :=
  ⟨first, payload⟩

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
