module

public import Purelib.RootIsolation.Progressive.Power.Traversal.PhaseReadback
import Purelib.RootIsolation.Progressive.Power.Traversal.PhaseFields.Names
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.List.DependentProduct

/-! # Carried names of the retained original move and its stationary continuations -/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)

/-- Read the terminal product at clock one of the retained moving point path. -/
@[expose] public def PointMoveFields.terminalProduct
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle finish : UnitVertex}
    (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations (.cons small remaining)) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small remaining) entries terminal)
    (roots : RootEntries (.cons small remaining) entries terminal edges)
    (phases : Phases (.cons small remaining) entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (request : PointRequest) (positive : 0 < (UnitChain.cons small remaining).sourceVertices.length)
    (moveFields : PointMoveFields (.cons small remaining) positive entries terminal edges roots phases label
      denominator apart anchor request) : CoherentNamed :=
  moveFields.2.2.terminalPoint.val.2.2.2.2.val

/-- Read the original moving terminal name through both retained stationary continuations.

The move supplies its own phase identity. The paired rebase and robust fields
provide the original names and their incoming handoff payments.
-/
public def PointTraversalPhaseFields.reverseTerminalName
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle finish : UnitVertex}
    (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations (.cons small remaining)) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small remaining) entries terminal)
    (roots : RootEntries (.cons small remaining) entries terminal edges)
    (phases : Phases (.cons small remaining) entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (request : PointRequest) (positive : 0 < (UnitChain.cons small remaining).sourceVertices.length)
    (moveFields : PointMoveFields (.cons small remaining) positive entries terminal edges roots phases label
      denominator apart anchor request)
    (phaseFields : PointTraversalPhaseFields small remaining entries terminal edges roots phases label
      denominator apart anchor request positive moveFields) :
    NamedEquivalent
      (PointTraversalPhaseFields.terminalProduct small remaining entries terminal edges roots phases label
        denominator apart anchor request positive moveFields phaseFields).name
      (PointMoveFields.terminalProduct small remaining entries terminal edges roots phases label
        denominator apart anchor request positive moveFields).name :=
  let target := startPreparation remaining entries.2 terminal
  let move := moveFields.1
  let movePath := moveFields.2.2
  @PointPhaseFields.reverseTerminalName source middle degree degreeTwo small request entries.1 target edges.1
    roots.1 move.2.2.1.val label move.2.2.2.val denominator apart anchor movePath.terminalPoint
    movePath.targets.val phaseFields
    move.2.2.1.property.2

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
