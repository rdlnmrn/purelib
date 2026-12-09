module

public import Purelib.RootIsolation.Progressive.Power.Traversal.PhaseFields
import Purelib.Data.List.DependentProduct

/-!
# Terminal products and selected labels of unit-chain phases

Read the actual phase pair and use the original target preparation to index its selected label.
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

/-- Read the robust terminal product of one retained move and phase field. -/
@[expose] def PointTraversalPhaseFields.terminalProduct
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
      denominator apart anchor request positive moveFields) : CoherentNamed :=
  let target := startPreparation remaining entries.2 terminal
  let move := moveFields.1
  let movePath := moveFields.2.2
  @PointPhaseFields.terminalProduct source middle degree degreeTwo small request entries.1 target edges.1 roots.1
    move.2.2.1.val label move.2.2.2.val denominator apart anchor movePath.terminalPoint movePath.targets.val phaseFields

/-- The original rebase-selected occurrence in the target preparation's degree indexing. -/
@[expose] def PointRebaseLabel
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle : UnitVertex}
    {small : UnitMoveSmall source.unit middle.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo) (last : UnitVertex.Prepared middle degree degreeTwo)
    (edge : Preparation.Prepared source.unit middle.unit degree degreeTwo small first.frame last.canonical last.frame)
    (phase : edge.Phases) (sourceIndex : first.frame.val.Index) : Fin degree.value :=
  Fin.cast ((congrArg ChamberFrame.degree last.canonical.frame_eq).trans
    (Frame.Basic.chamberFrame_degree (nonzero_of_normSq_eq_one middle.unit) degree degreeTwo))
    (phase.rebaseIndex sourceIndex)

/-- The degree label selected by the same original phase from the supplied move. -/
@[expose] def PointTraversalSelectedLabel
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
      denominator apart anchor request) : Fin degree.value :=
  let target := startPreparation remaining entries.2 terminal
  let phase := moveFields.1.2.2.1.val
  PointRebaseLabel entries.1 target edges.1 phase (Fin.cast entries.1.frame_degree.symm label)

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
