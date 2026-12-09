module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Payload
import Purelib.Data.List.DependentProduct
import Purelib.RootIsolation.Power.Unit.Move.Budget

/-!
# The terminal product of one retained robust phase

The move and phase fields supply the same certified terminal point,
and the reference retains the selected original root's normalization.
-/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Progressive.Power.Unit.Move
open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)

/-- Read and compare the same supplied robust terminal point. -/
private def compareRobustTerminalPoint
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases) (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (robust : Interior.EdgeRobustEndpoints first last edge phases sourceIndex leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (point : Interior.RobustTerminalPoint first last edge phases sourceIndex leftStart rightStart robust
      denominator apart anchor)
    (normalized : {value : CoherentNamed // value = CoherentNamed.div
      (CoherentNamed.ofApproximation (last.robustRoots.get
        (Interior.EdgeRobustEndpoints.targetIndex first last edge phases sourceIndex)).output.val.toApproximation)
      denominator apart})
    (reference : {value : CoherentNamed // value = CoherentNamed.mul anchor normalized.val}) :
    (product : CoherentNamed) × Equivalence.NamedEquivalent product.name reference.val.name :=
  let product := Interior.RobustTerminalPoint.product first last edge phases sourceIndex leftStart rightStart
    robust denominator apart anchor point
  ⟨product, Interior.RobustTerminalPoint.product_equivalent first last edge phases sourceIndex leftStart rightStart
    robust denominator apart anchor point normalized reference⟩

/-- Compare the robust product at the terminal point of the supplied phase fields. -/
private def PointPhaseFields.compareTerminalProduct
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (request : PointRequest)
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    (phase : edge.Phases) (label : Fin degree.value)
    (move : Interior.EdgeMoveEndpoints first last edge roots label request.moveLeft request.moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (moveTerminal : {value : Interior.AnchoredPoint move.actualBridge.val move.actualInputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = Interior.AnchoredPoint.ofProgram move.lastPoint move.lastProgram denominator apart anchor})
    (targets : List Subdivision.Endpoint)
    (phaseFields : @PointPhaseFields source target degree degreeTwo small request first last edge roots phase
      label move denominator apart anchor moveTerminal targets)
    (normalized : {value : CoherentNamed // value = CoherentNamed.div
      (CoherentNamed.ofApproximation (last.robustRoots.get
        (Interior.EdgeRobustEndpoints.targetIndex first last edge phase
          (Fin.cast first.frame_degree.symm label))).output.val.toApproximation) denominator apart})
    (reference : {value : CoherentNamed // value = CoherentNamed.mul anchor normalized.val}) :
    (product : CoherentNamed) × Equivalence.NamedEquivalent product.name reference.val.name :=
  let sourceIndex := Fin.cast first.frame_degree.symm label
  compareRobustTerminalPoint first last edge phase sourceIndex request.robustLeft request.robustRight
    phaseFields.2.1 denominator apart anchor
    (@PointPhaseFields.terminalPoint source target degree degreeTwo small request first last edge
      roots phase label move denominator apart anchor moveTerminal targets phaseFields) normalized reference

/-- Compare the saved terminal point of the supplied move and robust phase. -/
public def PointTraversal.compareSingleMovePhase
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source finish : UnitVertex}
    (small : UnitMoveSmall source.unit finish.unit degree degreeTwo)
    (entries : SourcePreparations (.cons small (.nil finish))) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small (.nil finish)) entries terminal)
    (roots : RootEntries (.cons small (.nil finish)) entries terminal edges)
    (phases : Phases (.cons small (.nil finish)) entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requests : PointRequests (.cons small (.nil finish)))
    (moveFields : PointMoveFields (.cons small (.nil finish)) (Nat.zero_lt_succ _) entries terminal edges
      roots phases label denominator apart anchor requests.1)
    (fields : PointTraversalPhaseFields small (.nil finish) entries terminal edges roots phases label
      denominator apart anchor requests.1 (Nat.zero_lt_succ _) moveFields)
    (normalized :
      let phase := moveFields.1.2.2.1.val
      let sourceIndex := Fin.cast entries.1.frame_degree.symm label
      let selectedIndex := Interior.EdgeRobustEndpoints.targetIndex entries.1 terminal edges.1 phase sourceIndex
      {value : CoherentNamed // value = CoherentNamed.div
        (CoherentNamed.ofApproximation (terminal.robustRoots.get selectedIndex).output.val.toApproximation)
        denominator apart})
    (reference : {value : CoherentNamed // value = CoherentNamed.mul anchor normalized.val}) :
    (product : CoherentNamed) × Equivalence.NamedEquivalent product.name reference.val.name := by
  let move := moveFields.1
  let movePath := moveFields.2.2
  exact @PointPhaseFields.compareTerminalProduct source finish degree degreeTwo small requests.1 entries.1
    terminal edges.1 roots.1 move.2.2.1.val label move.2.2.2.val denominator apart anchor movePath.terminalPoint
    movePath.targets.val fields normalized reference

/-- Read the original product returned by the phase comparison at its saved robust point. -/
public theorem PointTraversal.compareSingleMovePhase_product
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source finish : UnitVertex}
    (small : UnitMoveSmall source.unit finish.unit degree degreeTwo)
    (entries : SourcePreparations (.cons small (.nil finish))) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small (.nil finish)) entries terminal)
    (roots : RootEntries (.cons small (.nil finish)) entries terminal edges)
    (phases : Phases (.cons small (.nil finish)) entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requests : PointRequests (.cons small (.nil finish)))
    (moveFields : PointMoveFields (.cons small (.nil finish)) (Nat.zero_lt_succ _) entries terminal edges
      roots phases label denominator apart anchor requests.1)
    (fields : PointTraversalPhaseFields small (.nil finish) entries terminal edges roots phases label
      denominator apart anchor requests.1 (Nat.zero_lt_succ _) moveFields)
    (normalized :
      let phase := moveFields.1.2.2.1.val
      let sourceIndex := Fin.cast entries.1.frame_degree.symm label
      let selectedIndex := Interior.EdgeRobustEndpoints.targetIndex entries.1 terminal edges.1 phase sourceIndex
      {value : CoherentNamed // value = CoherentNamed.div
        (CoherentNamed.ofApproximation (terminal.robustRoots.get selectedIndex).output.val.toApproximation)
        denominator apart})
    (reference : {value : CoherentNamed // value = CoherentNamed.mul anchor normalized.val}) :
    (PointTraversal.compareSingleMovePhase small entries terminal edges roots phases label denominator apart anchor
        requests moveFields fields normalized reference).1 =
      PointTraversalPhaseFields.terminalProduct small (.nil finish) entries terminal edges roots phases label
        denominator apart anchor requests.1 (Nat.zero_lt_succ _) moveFields fields := by
  rfl

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
