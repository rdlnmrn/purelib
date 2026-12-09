module

import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordMove
public import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordTerminal
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.MovesTrace.AtProgram
import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStartColumn.ReverseLine
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.MovesTrace.ReverseMatching
import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.ChordSource

/-! # Numerical matching on the exact first original reverse chord -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection

open Purelib.Data
open Purelib.Data.Nat.Coprime.Basic (CoprimeCertificate)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Geometry.Rational
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior.MovePointPath (reverseParameter)
open BoundaryGrid.SourcePayments.Radial (lowerSuffixEdges)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain (EdgeEntries)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences.ReciprocalChordSampling.HomotopyPayment

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested} {sheet : Fin sheets} {index : Fin curve.rootDegree.value}
  {samplerStart bankStart comparisonStart : Nat}

variable (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
  (reference : clocked.radial.HeldSuffixReference clocked.lower clocked.cache)
  (requests : EdgeEntries.PointRequests clocked.cache.chain)
  (traversal : clocked.lower.ToEndPointTraversal clocked.cache index clocked.normalization
    clocked.selection.anchorProgram requests)

/-- Read the comparison bounds on the original first reverse chord's width, request and clock. -/
private def firstChordPaymentReader (depth : Nat) :
    EdgeEntries.PointTraversal.MoveReader (degree := curve.rootDegree) (degreeTwo := curve.sheetsAtLeastTwo)
      clocked.normalization.denominator.1 clocked.normalization.denominator.2 clocked.selection.anchorProgram
      ((lowerSuffixEdges clocked.lower clocked.cache).get clocked.firstChordOrdinal.rev) Prop :=
  fun a b _ _ _ _ _ _ request _ clocks _ _ =>
    quarterRadius (normSq (a.value * reference.inverse.val - b.value * reference.inverse.val))
      clocks.2.1.stage < clocked.radial.budget.bound ∧
    request.moveRequested ≤ clocked.radial.budget.radius ^ 2 / 16 ∧ clocks.2.1.stage ≤ depth

/-- Retain the original first reverse chord's matching inputs and their numerical action.

The single original moving-phase reader supplies the same paid request,
cached endpoint names and exact directed edge. Its matching law consumes
the supplied numerical row and the two selected labels in their retained
endpoint fibres.
-/
public def prepareFirstChordMatching
    (coprime : CoprimeCertificate sheets curve.polynomial.natDegree) {depth : Nat}
    {parameters : Subdivision.Endpoint → Subdivision.Endpoint → Canonical}
    {firstColumn : Column clocked.radial.budget depth (parameters Subdivision.Endpoint.first)}
    {lastColumn : Column clocked.radial.budget depth (parameters Subdivision.Endpoint.last)}
    {grid : FibreGrid clocked.radial.budget depth parameters firstColumn lastColumn}
    (moves : FibreGrid.Moves grid)
    (actual : let edge := (lowerSuffixEdges clocked.lower clocked.cache).get clocked.firstChordOrdinal.rev
      let inverse := reference.inverse.val
      FibreGrid.Moves.RowTrace moves moves.original.word.last
        (Affine.line (edge.2 * inverse) (edge.1 * inverse - edge.2 * inverse)))
    (incoming outgoing : Fin payments.bank.degree.val.value) :
    {operands : Prop × CoherentNamed × CoherentNamed //
      operands.1 →
      NamedEquivalent operands.2.1.name (actual.atProgramFirstName incoming) →
      actual.TerminalName outgoing operands.2.2.name →
      (moves.row moves.original.word.last).forward incoming = outgoing} := by
  have degreeValue : payments.bank.degree.val.value = curve.rootDegree.value :=
    payments.bank.degree.property.trans (CoprimeCurve.infinityBasePower_eq ⟨curve, coprime⟩)
  have degreeRead : payments.bank.degree.val = curve.rootDegree :=
    (RootDegree.mk.injEq payments.bank.degree.val.value payments.bank.degree.val.positive
      curve.rootDegree.value curve.rootDegree.positive).mpr degreeValue
  apply clocked.readFirstChordMove requests traversal
  intro a b small first last move roots label request packet clocks path endpoints
  refine ⟨⟨firstChordPaymentReader clocked reference depth a b small first last move roots label request packet
    clocks path endpoints, path.terminalPoint.val.2.2.2.2.val, path.initialPoint.val.2.2.2.2.val⟩, ?_⟩
  intro localPaid localIncoming localOutgoing
  let inverse := reference.inverse.val
  have programRead (time : Rational) :
      let edge := (lowerSuffixEdges clocked.lower clocked.cache).get clocked.firstChordOrdinal.rev
      Affine.line (edge.2 * inverse) (edge.1 * inverse - edge.2 * inverse) time =
        reverseParameter a b inverse time :=
    congrArg (fun edge : Canonical × Canonical =>
      Affine.line (edge.2 * inverse) (edge.1 * inverse - edge.2 * inverse) time) endpoints
  have upper (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      normSq (reverseParameter a b inverse time) ≤ clocked.radial.budget.upper := by
    let row := clocked.selection.row.val
    have actualRead := reference.suffixParameter_reverseLine row clocked.firstChordOrdinal ⟨time, inside⟩
    have bounded := (reference.suffixParameter_bounds row clocked.firstChordOrdinal ⟨time, inside⟩
      Subdivision.Endpoint.last).2
    exact (congrArg normSq (actualRead.trans (programRead time))).symm.trans_le bounded
  exact actual.reverse_matching path degreeRead inverse programRead upper clocked.normalization.denominator_unit
    (anchorPower clocked reference coprime) localPaid.1 localPaid.2.1 localPaid.2.2
    incoming outgoing localIncoming localOutgoing

end SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
