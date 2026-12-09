module

import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStartParameter.Stationary
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStart.Parameter
import Purelib.RootIsolation.Progressive.Power.LiftEdges
import Purelib.RootIsolation.Progressive.Power.LoopTraversal.TerminalProduct
import Purelib.Tactic.QuotientFreeOmega

/-! # The original rebase connector immediately after the first reversed robust connector -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.HeldSuffixReference

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Geometry.Rational
open Purelib.Tactic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences.ReciprocalChordSampling.HomotopyPayment

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested} {radial : Radial payments}
  {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
  {suffix : Prepared.SourceOutputs.ToEnd lower}

/-- The actual second reversed occurrence is bounded by the complete final three-phase block. -/
public def followingConnectorIndex
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (suffix : Prepared.SourceOutputs.ToEnd lower) : Fin (lowerSuffixEdges lower suffix).length := by
  have lengths : (lowerSuffixEdges lower suffix).length = 3 * suffix.chain.sourceVertices.length :=
    suffix.chain.liftParameterEdges_length.trans
      (congrArg (3 * ·) suffix.chain.originalParameterEdges_length)
  have block : 3 ≤ 3 * suffix.chain.sourceVertices.length :=
    Nat.mul_le_mul_left 3 (lower.toEnd_lower_moves_positive suffix)
  exact ⟨1, (show 1 < 3 by decide).trans_le (block.trans_eq lengths.symm)⟩

/-- The following original reversed occurrence retains native reverse ordinal one. -/
public theorem followingConnectorIndex_val
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (suffix : Prepared.SourceOutputs.ToEnd lower) : (followingConnectorIndex lower suffix).val = 1 :=
  (rfl)

/-- The retained following rebase occurrence reads the same original endpoint pair as the robust occurrence. -/
public theorem followingConnector_edge (reference : radial.HeldSuffixReference lower suffix) :
    (lowerSuffixEdges lower suffix).get (followingConnectorIndex lower suffix).rev = reference.edge.val := by
  let edges := lowerSuffixEdges lower suffix
  let first := reference.index.val
  let second := followingConnectorIndex lower suffix
  have firstRead : first.val = 0 := reference.index.property
  have secondRead : second.val = 1 := followingConnectorIndex_val lower suffix
  have firstBound : first.val + 1 ≤ edges.length := Nat.succ_le_of_lt first.isLt
  have secondBound : second.val + 1 ≤ edges.length := Nat.succ_le_of_lt second.isLt
  have last : first.rev.val + 1 = edges.length := by
    change edges.length - (first.val + 1) + 1 = edges.length
    omega0
  have adjacent : second.rev.val + 1 = first.rev.val := by
    change edges.length - (second.val + 1) + 1 = edges.length - (first.val + 1)
    omega0
  exact (suffix.chain.liftParameterEdges_final_connectors_eq second.rev first.rev adjacent last).trans
    reference.edge.property.symm

/-- Compare the same native finishing row with the actual following reversed rebase connector. -/
@[expose] public def followingConnectorParameter (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) : Subdivision.Endpoint → Subdivision.Endpoint → Canonical :=
  let edge := (lowerSuffixEdges lower suffix).get (followingConnectorIndex lower suffix).rev
  (radial.perimeter.rows.get (bottomRightIndex row)).comparisonParameterWithClocks edge.2
    reference.inverse.val (edge.1 - edge.2)
    ⟨Subdivision.Endpoint.last, Subdivision.Endpoint.last⟩
    ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩

/-- The actual rebase connector uses the same complete mixing programme as the retained first moving column. -/
public theorem followingConnector_parameter_eq (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (clock mix : Subdivision.Endpoint) :
    reference.followingConnectorParameter row clock mix =
      reference.movingParameterAt row Subdivision.Endpoint.first mix := by
  let source := radial.perimeter.rows.get (bottomRightIndex row)
  let native : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.last, Subdivision.Endpoint.last⟩
  let moving : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let compare (edge : Canonical × Canonical) (delta : Canonical) :=
    source.comparisonParameterWithClocks edge.2 reference.inverse.val delta native moving clock mix
  have endpoints := reference.followingConnector_edge
  have direction := (congrArg (fun edge : Canonical × Canonical => edge.1 - edge.2) endpoints).trans
    reference.delta.property.symm
  exact (congrArg₂ compare endpoints direction).trans (reference.movingParameter_stationary row clock mix)

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
