module

public import Purelib.Topology.Surface.Sewing.Bilinear.Samples.ClosedWord.Accuracy
public import Purelib.Topology.Surface.Cut.ClosedCycles.Primitive.AreaBounds
public import Purelib.Topology.Surface.Sewing.Bilinear.Coverage
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Tactic.Ring

/-! # The signed handle area paid by the two original sewn differential samples -/

namespace Purelib.Topology.Surface.Sewing.Bilinear.Samples

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Topology.Surface.Boundary.WeightedRowBudgets (CoefficientRows)
open Purelib.Approximation.Rational.Budget
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_lt_of_quarter_bounds)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
open Purelib.Topology.Polygon.Stokes (OrientedTriangle PrimitivePoint triangleWedgeArea)
open Purelib.Topology.Surface.Boundary
open BoundaryContactErrors (BoundaryContactRequest)
open BoundaryContactSources (BoundaryContactBank)
open HandleAreaBudgets (HandleAreaBudget)
open Purelib.Topology.Surface.Cut
open BoundaryWord (ClosedCutWord)
open WordAreaBounds.CutWordArea (areaWeight areaWeight_nonnegative)
open Purelib.Topology.Surface.Sewing

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewingTree.SewnPatch faces}
  {leftLocal rightLocal : Fin faceCount → PrimitiveSewing.PrimitiveValues 3}
  {left : SewnPrimitiveSamples.CachedSample patch leftLocal}
  {right : SewnPrimitiveSamples.CachedSample patch rightLocal}

/-- The exposed pair must meet the boundary correction and the signed chord-row tolerances. -/
public def handlePairTarget
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (profile : CoefficientRows prepared.2.2.2.val) {magnitude target : AreaCoordinate}
    (budget : HandleAreaBudget magnitude prepared.2.1.2.pivots.length target) : AreaCoordinate :=
  min
    (Aggregate.perTerm (Weighted.allowance budget.boundaryTarget
      (areaWeight magnitude patch.cut.boundary.length)) patch.cut.boundary.length)
    (prepared.2.2.wordErrorTarget profile budget.rowTarget)

/-- Both retained bounds give a positive common exposed-pair tolerance. -/
public theorem handlePairTarget_positive
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (profile : CoefficientRows prepared.2.2.2.val) {magnitude target : AreaCoordinate}
    (budget : HandleAreaBudget magnitude prepared.2.1.2.pivots.length target) :
    0 < handlePairTarget prepared profile budget :=
  Basic.lt_min
    (Aggregate.perTerm_positive (Weighted.allowance_positive budget.boundary_positive
      (areaWeight_nonnegative budget.magnitude_nonnegative _)) _)
    (prepared.2.2.wordErrorTarget_positive profile budget.row_positive)

/-- Allocate both cut requests for one desired zero reading of the named pairing.

The supplied magnitude bounds the original sample. The boundary and
signed handle estimates each use one quarter of the request, and the
exposed-pair request shares the profile of the original area request.
-/
public def preparePairingCutRequests
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (profile : CoefficientRows prepared.2.2.2.val)
    (magnitude target : AreaCoordinate) (nonnegative : 0 ≤ magnitude) (positive : 0 < target) :
    (budget : HandleAreaBudget magnitude prepared.2.1.2.pivots.length (target / 4)) ×
      Requests.AreaRequest patch magnitude ((target / 4) / 4) ×
      BoundaryContactRequest patch.assembly (handlePairTarget prepared profile budget) :=
  let quarterPositive := Purelib.Data.Rat.Bounds.Quarter.quarter_pos positive
  let budget := HandleAreaBudget.build magnitude nonnegative prepared.2.1.2.pivots.length (target / 4) quarterPositive
  let sewing := Requests.AreaRequest.build patch magnitude ((target / 4) / 4) nonnegative
    (Purelib.Data.Rat.Bounds.Quarter.quarter_pos quarterPositive)
  let word := BoundaryContactRequest.ofProfile sewing.profile sewing.profile_eq
    (handlePairTarget prepared profile budget) (handlePairTarget_positive prepared profile budget)
  ⟨budget, sewing, word⟩

/-- One original contact payment bounds the doubled signed handle reading.

The same exposed pairs pay the closed-word correction and the transported
chord-row errors. Both terms compare the two cached original differential
samples to the same retained normal-form area.
-/
public theorem boundary_signed_handles_accurate (sample : Samples left right)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (reading : prepared.2.2.PrimitiveSample sample.values) (rows : prepared.2.2.IncrementRows reading)
    (profile : CoefficientRows prepared.2.2.2.val)
    {magnitude target : AreaCoordinate} (budget : HandleAreaBudget magnitude prepared.2.1.2.pivots.length target)
    (contacts : BoundaryContactBank patch.cut prepared.1.pairing)
    (bank : SewnPrimitiveContacts.ContactBank patch.assembly)
    (request : BoundaryContactRequest patch.assembly (handlePairTarget prepared profile budget))
    (leftPaid : bank.totalMismatch leftLocal ≤ request.tolerance)
    (rightPaid : bank.totalMismatch rightLocal ≤ request.tolerance)
    (leftMatched : ∀ index, (contacts.entries.get index).contact.mismatch leftLocal ≤ request.tolerance)
    (rightMatched : ∀ index, (contacts.entries.get index).contact.mismatch rightLocal ≤ request.tolerance)
    (bounded : ∀ vertex, PrimitivePoint.Bounded ((sample.values vertex).sub (sample.values patch.cut.anchor)) magnitude)
    (handleBounded : ∀ index, PrimitivePoint.Bounded (reading.normalArea.points index) magnitude) :
    normSq (sample.boundaryArea - 2 * rows.area prepared.2.1) < target := by
  have paid := sample.pairedMismatches_le_of_contactTotals contacts bank request
    leftPaid rightPaid leftMatched rightMatched
  have correction := reading.wordArea.closedCorrection_accurate_of_pairing_relative patch.cut.closed
    budget.boundary_positive budget.magnitude_nonnegative bounded
    (fun pair member => WordErrors.PrimitivePoint.Bounded.mono (paid pair member) (Basic.min_le_left _ _))
  have readback := sample.boundary_eq_closed_handles prepared.2.1 reading.wordArea reading.normalArea
  have difference : sample.boundaryArea - 2 * reading.normalArea.area = reading.wordArea.closedCorrection :=
    (congrArg (fun value => value - 2 * reading.normalArea.area) readback).trans (by ring1)
  have closed := (congrArg normSq difference).trans_lt correction
  have handle := rows.area_accurate_of_pairs profile budget handleBounded
    (fun pair member => WordErrors.PrimitivePoint.Bounded.mono (paid pair member) (Basic.min_le_right _ _))
  simpa only [add_zero, -eq_self, -iff_self] using
    budget.combine sample.boundaryArea reading.normalArea.area (rows.area prepared.2.1) 0
      (by simpa only [add_zero, -eq_self, -iff_self] using closed) handle

/-- The actual paired cut boundary is small when the original wedge sum and sewing transfer both pay their requests.

The wedge sum ranges over the original complete surface. The paid sewings
transfer its smallness to the two centered readings in their shared cut.
-/
public theorem boundaryArea_small_of_contactTotals
    {forest : SewingForest faces} (polygon : SewingConnected.SewingForest.SinglePolygon forest)
    {firstValues lastValues : Fin faceCount → PrimitiveSewing.PrimitiveValues 3}
    {firstSample : SewnPrimitiveSamples.CachedSample polygon.patch firstValues}
    {lastSample : SewnPrimitiveSamples.CachedSample polygon.patch lastValues}
    (sample : Samples firstSample lastSample) (bank : SewnPrimitiveContacts.ContactBank polygon.patch.assembly)
    {magnitude target : AreaCoordinate} (request : Requests.AreaRequest polygon.patch magnitude (target / 4))
    (firstPaid : bank.totalMismatch firstValues ≤ request.tolerance)
    (lastPaid : bank.totalMismatch lastValues ≤ request.tolerance)
    (bounded : ∀ source (index : Fin 3), PrimitivePoint.Bounded
      ⟨firstValues source index - firstValues source 0, lastValues source index - lastValues source 0⟩ magnitude)
    (sourceSmall : normSq (sumFin (fun source => triangleWedgeArea
      ⟨firstValues source 0, lastValues source 0⟩
      ⟨firstValues source 1, lastValues source 1⟩
      ⟨firstValues source 2, lastValues source 2⟩)) < target / 4) :
    normSq sample.boundaryArea < target := by
  have transferred := Coverage.AreaRequest.accurate_sources_of_contactTotals polygon request bank
    sample firstPaid lastPaid bounded
  let wedge := sumFin (fun source => triangleWedgeArea
    ⟨firstValues source 0, lastValues source 0⟩
    ⟨firstValues source 1, lastValues source 1⟩
    ⟨firstValues source 2, lastValues source 2⟩)
  have sourcePaid : normSq (wedge - 0) < target / 4 :=
    (congrArg normSq (Purelib.Data.Gaussian.Basic.sub_zero wedge)).trans_lt sourceSmall
  have estimate := normSq_sub_lt_of_quarter_bounds (last := 0) transferred sourcePaid
  exact (congrArg normSq (Purelib.Data.Gaussian.Basic.sub_zero sample.boundaryArea)).symm.trans_lt estimate

end Purelib.Topology.Surface.Sewing.Bilinear.Samples
