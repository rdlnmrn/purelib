module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.MovesTrace.AtProgram
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.MovesTrace.Name
import Purelib.Riemann.RootContinuation.PowerTraversal.ReversedClocks.Trace.Refinement.Endpoints
public import Purelib.Riemann.RootContinuation.PowerTraversal.ReversedClocks.Polynomial

/-! # The retained numerical row matching on an original reverse move -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
namespace PuncturedFaces.CellMeshes.Refinement.Exteriors
namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences
namespace ReciprocalChordSampling.HomotopyPayment.FibreGrid.Moves.RowTrace

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Power (PowerIdentity)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior.MovePointPath (reverseParameter)

variable {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
  {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
  {first : UnitVertex.Prepared source degree degreeTwo} {last : UnitVertex.Prepared target degree degreeTwo}
  {move : Unit.Move.Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
    first.frame last.canonical last.frame}
  {roots : Unit.Move.Path.Preparation.Prepared.Roots move last.roots}
  {label : Fin degree.value} {leftStart rightStart : Nat}
  {packet : EdgeMoveEndpoints first last move roots label leftStart rightStart}
  {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
  {requested : Rational} {initial rootTargetStart rootSourceStart targetStart sourceStart : Nat}
  {clocks : EdgeMoveClocks first last move roots label leftStart rightStart packet
    denominator apart anchor requested initial}

/-- The actual fine row matching carries the original reverse move's selected incoming label to its outgoing label.

The row uses the same degree and exact affine coefficient as the
retained paid move. The selections concern the same prepared endpoint
fibres. The comparison uses the original move's width and tolerance
together with the fine row's original dyadic depth.
-/
public theorem reverse_matching
    {floor ceiling : Rational} {fineDegree : RootDegree}
    {budget : ParameterBudget floor ceiling fineDegree} {depth : Nat}
    {parameters : Subdivision.Endpoint → Subdivision.Endpoint → Canonical}
    {firstColumn : Column budget depth (parameters Subdivision.Endpoint.first)}
    {lastColumn : Column budget depth (parameters Subdivision.Endpoint.last)}
    {grid : FibreGrid budget depth parameters firstColumn lastColumn} {moves : Moves grid}
    {mix : Fin moves.original.word.val.length} {program : Rational → Canonical}
    (row : RowTrace moves mix program)
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks)
    (degreeRead : fineDegree = degree) (anchorParameter : Canonical)
    (pointwise : ∀ time, program time = reverseParameter source target anchorParameter time)
    (upper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (reverseParameter source target anchorParameter time) ≤ budget.upper)
    (denominatorUnit : PowerIdentity denominator degree.value 1)
    (anchorEquation : PowerIdentity anchor degree.value anchorParameter)
    (width : quarterRadius (normSq (source.value * anchorParameter - target.value * anchorParameter))
      clocks.2.1.stage < budget.bound)
    (within : requested ≤ budget.radius ^ 2 / 16)
    (later : clocks.2.1.stage ≤ depth)
    (incoming outgoing : Fin fineDegree.value)
    (incomingName : NamedEquivalent path.terminalPoint.val.2.2.2.2.val.name (row.atProgramFirstName incoming))
    (outgoingName : row.TerminalName outgoing path.initialPoint.val.2.2.2.2.val.name) :
    (moves.row mix).forward incoming = outgoing := by
  subst fineDegree
  let placed := row.withProgram (reverseParameter source target anchorParameter) pointwise
  let firstName := NamedEquivalent.transport rfl (row.withProgram_firstName _ pointwise incoming).symm incomingName
  let lastName := row.atProgramLast_selected outgoing _ outgoingName
  let terminalName := NamedEquivalent.transport rfl (row.withProgram_lastName _ pointwise outgoing).symm lastName
  have matching := path.refined_matching_of_cached_endpoints budget anchorParameter placed.atProgram_lower upper
    denominatorUnit anchorEquation width within placed.atProgram moves.original.word later placed.atProgram_targets
    placed.atProgram_endpoint
    ⟨incoming, NamedEquivalent.transport rfl (placed.atProgramFirstName_eq incoming) firstName⟩
    ⟨outgoing, terminalName⟩
  exact (placed.atProgram_matching incoming).symm.trans matching

end ReciprocalChordSampling.HomotopyPayment.FibreGrid.Moves.RowTrace
end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences
end PuncturedFaces.CellMeshes.Refinement.Exteriors
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
