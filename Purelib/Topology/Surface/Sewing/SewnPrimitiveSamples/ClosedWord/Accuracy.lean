module

public import Purelib.Topology.Surface.Boundary.NormalFormArea.ClosedCut
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.BoundaryContact
public import Purelib.Topology.Surface.Cut.WordAreaBounds.ClosedCut.Relative
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison.Complete.Energy
import Purelib.Tactic.Ring

/-! # Pay the closed-cut correction in the original signed energy sample -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample

open Purelib.Approximation.Rational.Budget
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Data.Gaussian.Norm.Coordinates (im_sub_sq_le_basic_normSq)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_pos_direct pow_pos_direct sub_lt_sub_right_direct)
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
open Purelib.Topology.Polygon.Stokes (OrientedTriangle PrimitivePoint)
open Purelib.Topology.Surface.Boundary (NormalFormArea)
open Purelib.Topology.Surface.Boundary.BoundaryContactErrors (BoundaryContactRequest)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison (quarter_lower_of_sub_sq)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewingTree.SewnPatch faces} {localValues : Fin faceCount → PrimitiveSewing.PrimitiveValues 3}

/-- The original signed boundary area approximates twice its retained handle area.

The two components are the original conjugate/value energy readings.
All exposed and internal contact errors are paid by the same request,
including the whole correction of the original signed word.
-/
public theorem boundary_handles_accurate (sample : CachedSample patch localValues)
    {retained : BoundaryWord.ClosedCutWord patch.cut.vertexLabels patch.cut.boundary}
    (normal : retained.Normalization)
    (area : WordArea.CutBoundaryWord.AreaSample retained.word sample.energyValues
      (sample.energyValues patch.cut.anchor))
    (evaluated : NormalFormArea normal.2.normal area.values)
    (contacts : BoundaryContactBank patch.cut retained.pairing)
    (bank : SewnPrimitiveContacts.ContactBank patch.assembly)
    {magnitude target : AreaCoordinate} (positive : 0 < target) (nonnegative : 0 ≤ magnitude)
    (request : BoundaryContactRequest patch.assembly
      (Aggregate.perTerm (Weighted.allowance target
        (WordAreaBounds.CutWordArea.areaWeight magnitude patch.cut.boundary.length)) patch.cut.boundary.length))
    (paid : bank.totalMismatch localValues ≤ request.tolerance)
    (matched : ∀ index, (contacts.entries.get index).contact.mismatch localValues ≤ request.tolerance)
    (bounded : ∀ vertex, normSq (sample.sewn.values vertex) ≤ magnitude) :
    normSq (sample.boundaryArea - 2 * evaluated.area) < target := by
  have magnitudeBound (vertex) : PrimitivePoint.Bounded (sample.energyValues vertex) magnitude := by
    have conjugate : PrimitivePoint.Conjugate (sample.energyValues vertex) := by
      rw [sample.energyValues_eq vertex]
      rfl
    have right := congrArg PrimitivePoint.right (sample.energyValues_eq vertex)
    exact PrimitivePoint.bounded_of_conjugate conjugate
      ((normSq_eq_canonical _).symm.trans_le ((congrArg normSq right).trans_le (bounded vertex)))
  have paired := sample.energyPairedMismatches_le_of_contactTotals contacts bank request paid matched
  have correction := area.closedCorrection_accurate_of_pairing patch.cut.closed positive nonnegative
    magnitudeBound paired
  have readback := sample.boundaryArea_eq.trans (area.closedCut_handleArea_eq normal evaluated patch.cut.closed)
  have difference : sample.boundaryArea - 2 * evaluated.area = area.closedCorrection :=
    (congrArg (fun value => value - 2 * evaluated.area) readback).trans (by ring1)
  exact (congrArg normSq difference).trans_lt correction

/-- Relative primitive readings at the actual cut anchor pay the retained handle-area comparison. -/
public theorem boundary_handles_accurate_relative (sample : CachedSample patch localValues)
    {retained : BoundaryWord.ClosedCutWord patch.cut.vertexLabels patch.cut.boundary}
    (normal : retained.Normalization)
    (area : WordArea.CutBoundaryWord.AreaSample retained.word sample.energyValues
      (sample.energyValues patch.cut.anchor))
    (evaluated : NormalFormArea normal.2.normal area.values)
    (contacts : BoundaryContactBank patch.cut retained.pairing)
    (bank : SewnPrimitiveContacts.ContactBank patch.assembly)
    {magnitude target : AreaCoordinate} (positive : 0 < target) (nonnegative : 0 ≤ magnitude)
    (request : BoundaryContactRequest patch.assembly
      (Aggregate.perTerm (Weighted.allowance target
        (WordAreaBounds.CutWordArea.areaWeight magnitude patch.cut.boundary.length)) patch.cut.boundary.length))
    (paid : bank.totalMismatch localValues ≤ request.tolerance)
    (matched : ∀ index, (contacts.entries.get index).contact.mismatch localValues ≤ request.tolerance)
    (bounded : ∀ vertex, normSq (sample.sewn.values vertex - sample.sewn.values patch.cut.anchor) ≤ magnitude) :
    normSq (sample.boundaryArea - 2 * evaluated.area) < target := by
  have conjugate (vertex) : PrimitivePoint.Conjugate (sample.energyValues vertex) := by
    rw [sample.energyValues_eq vertex]
    rfl
  have magnitudeBound (vertex) :
      PrimitivePoint.Bounded ((sample.energyValues vertex).sub (sample.energyValues patch.cut.anchor)) magnitude := by
    let shift (point anchor : PrimitivePoint) := (point.sub anchor).right
    have right := congrArg₂ shift (sample.energyValues_eq vertex) (sample.energyValues_eq patch.cut.anchor)
    exact PrimitivePoint.bounded_of_conjugate
      (PrimitivePoint.sub_conjugate (conjugate vertex) (conjugate patch.cut.anchor))
      ((normSq_eq_canonical _).symm.trans_le ((congrArg normSq right).trans_le (bounded vertex)))
  have paired := sample.energyPairedMismatches_le_of_contactTotals contacts bank request paid matched
  have correction := area.closedCorrection_accurate_of_pairing_relative patch.cut.closed positive nonnegative
    magnitudeBound paired
  have readback := sample.boundaryArea_eq.trans (area.closedCut_handleArea_eq normal evaluated patch.cut.closed)
  have difference : sample.boundaryArea - 2 * evaluated.area = area.closedCorrection :=
    (congrArg (fun value => value - 2 * evaluated.area) readback).trans (by ring1)
  exact (congrArg normSq difference).trans_lt correction

/-- Transfer a strict signed boundary lower bound to the same sample's handle area.

The allowance pays the closed-word correction using magnitudes relative to
the original cut anchor. This compares the imaginary quarter readings at
that same signed sample and normal-form evaluation.
-/
public theorem boundary_handles_quarterIm_lower_relative (sample : CachedSample patch localValues)
    {retained : BoundaryWord.ClosedCutWord patch.cut.vertexLabels patch.cut.boundary}
    (normal : retained.Normalization)
    (area : WordArea.CutBoundaryWord.AreaSample retained.word sample.energyValues
      (sample.energyValues patch.cut.anchor))
    (evaluated : NormalFormArea normal.2.normal area.values)
    (contacts : BoundaryContactBank patch.cut retained.pairing)
    (bank : SewnPrimitiveContacts.ContactBank patch.assembly)
    {magnitude allowance floor : AreaCoordinate} (positive : 0 < allowance) (nonnegative : 0 ≤ magnitude)
    (request : BoundaryContactRequest patch.assembly
      (Aggregate.perTerm (Weighted.allowance ((4 * allowance) ^ 2)
        (WordAreaBounds.CutWordArea.areaWeight magnitude patch.cut.boundary.length)) patch.cut.boundary.length))
    (paid : bank.totalMismatch localValues ≤ request.tolerance)
    (matched : ∀ index, (contacts.entries.get index).contact.mismatch localValues ≤ request.tolerance)
    (bounded : ∀ vertex, normSq (sample.sewn.values vertex - sample.sewn.values patch.cut.anchor) ≤ magnitude)
    (measured : floor < sample.boundaryArea.im / 4) :
    floor - allowance < (2 * evaluated.area).im / 4 := by
  have targetPositive : 0 < (4 * allowance) ^ 2 :=
    pow_pos_direct (mul_pos_direct (by decide : (0 : AreaCoordinate) < 4) positive) 2
  have close := sample.boundary_handles_accurate_relative normal area evaluated contacts bank targetPositive
    nonnegative request paid matched bounded
  have square := (im_sub_sq_le_basic_normSq sample.boundaryArea (2 * evaluated.area)).trans_lt close
  exact (sub_lt_sub_right_direct measured allowance).trans (quarter_lower_of_sub_sq positive square)

end Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample
