module

public import Purelib.Topology.Surface.Sewing.Bilinear.Samples.ClosedWord
public import Purelib.Topology.Surface.Sewing.Bilinear.Samples.BoundaryContacts
public import Purelib.Topology.Surface.Cut.WordAreaBounds.ClosedCut.Relative
import Purelib.Tactic.Ring

/-! # Pay the closed-word correction on the original paired sewn sample -/

namespace Purelib.Topology.Surface.Sewing.Bilinear.Samples

open Purelib.Approximation.Rational.Budget
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Boundary (NormalFormArea)
open Purelib.Topology.Surface.Boundary.BoundaryContactErrors (BoundaryContactRequest)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Sewing

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewingTree.SewnPatch faces}
  {leftLocal rightLocal : Fin faceCount → PrimitiveSewing.PrimitiveValues 3}
  {left : SewnPrimitiveSamples.CachedSample patch leftLocal}
  {right : SewnPrimitiveSamples.CachedSample patch rightLocal}

/-- The paid original source contacts bound the difference between the stored boundary and twice its handle area.

Both cached samples use one original assembly and all its exposed pairs.
The allocated contact tolerance pays inherited reading errors and the
original two-face mismatch on each exposed pair. The bound includes the
entire closed-word correction from those same retained increments.
-/
public theorem boundary_handles_accurate (sample : Samples left right)
    {retained : BoundaryWord.ClosedCutWord patch.cut.vertexLabels patch.cut.boundary}
    (normal : retained.Normalization)
    (area : WordArea.CutBoundaryWord.AreaSample retained.word sample.values (sample.values patch.cut.anchor))
    (evaluated : NormalFormArea normal.2.normal area.values)
    (contacts : BoundaryContactBank patch.cut retained.pairing)
    (bank : SewnPrimitiveContacts.ContactBank patch.assembly)
    {magnitude target : AreaCoordinate} (positive : 0 < target) (nonnegative : 0 ≤ magnitude)
    (request : BoundaryContactRequest patch.assembly
      (Aggregate.perTerm (Weighted.allowance target
        (WordAreaBounds.CutWordArea.areaWeight magnitude patch.cut.boundary.length)) patch.cut.boundary.length))
    (leftPaid : bank.totalMismatch leftLocal ≤ request.tolerance)
    (rightPaid : bank.totalMismatch rightLocal ≤ request.tolerance)
    (leftMatched : ∀ index, (contacts.entries.get index).contact.mismatch leftLocal ≤ request.tolerance)
    (rightMatched : ∀ index, (contacts.entries.get index).contact.mismatch rightLocal ≤ request.tolerance)
    (bounded : ∀ vertex, PrimitivePoint.Bounded (sample.values vertex) magnitude) :
    normSq (sample.boundaryArea - 2 * evaluated.area) < target := by
  have paired := sample.pairedMismatches_le_of_contactTotals contacts bank request
    leftPaid rightPaid leftMatched rightMatched
  have correction := area.closedCorrection_accurate_of_pairing patch.cut.closed positive nonnegative bounded paired
  have readback := sample.boundary_eq_closed_handles normal area evaluated
  have difference : sample.boundaryArea - 2 * evaluated.area = area.closedCorrection :=
    (congrArg (fun value => value - 2 * evaluated.area) readback).trans (by ring1)
  exact (congrArg normSq difference).trans_lt correction

/-- Relative primitive readings at the actual cut anchor pay the retained handle-area comparison. -/
public theorem boundary_handles_accurate_relative (sample : Samples left right)
    {retained : BoundaryWord.ClosedCutWord patch.cut.vertexLabels patch.cut.boundary}
    (normal : retained.Normalization)
    (area : WordArea.CutBoundaryWord.AreaSample retained.word sample.values (sample.values patch.cut.anchor))
    (evaluated : NormalFormArea normal.2.normal area.values)
    (contacts : BoundaryContactBank patch.cut retained.pairing)
    (bank : SewnPrimitiveContacts.ContactBank patch.assembly)
    {magnitude target : AreaCoordinate} (positive : 0 < target) (nonnegative : 0 ≤ magnitude)
    (request : BoundaryContactRequest patch.assembly
      (Aggregate.perTerm (Weighted.allowance target
        (WordAreaBounds.CutWordArea.areaWeight magnitude patch.cut.boundary.length)) patch.cut.boundary.length))
    (leftPaid : bank.totalMismatch leftLocal ≤ request.tolerance)
    (rightPaid : bank.totalMismatch rightLocal ≤ request.tolerance)
    (leftMatched : ∀ index, (contacts.entries.get index).contact.mismatch leftLocal ≤ request.tolerance)
    (rightMatched : ∀ index, (contacts.entries.get index).contact.mismatch rightLocal ≤ request.tolerance)
    (bounded : ∀ vertex,
      PrimitivePoint.Bounded ((sample.values vertex).sub (sample.values patch.cut.anchor)) magnitude) :
    normSq (sample.boundaryArea - 2 * evaluated.area) < target := by
  have paired := sample.pairedMismatches_le_of_contactTotals contacts bank request
    leftPaid rightPaid leftMatched rightMatched
  have correction := area.closedCorrection_accurate_of_pairing_relative patch.cut.closed positive nonnegative
    bounded paired
  have readback := sample.boundary_eq_closed_handles normal area evaluated
  have difference : sample.boundaryArea - 2 * evaluated.area = area.closedCorrection :=
    (congrArg (fun value => value - 2 * evaluated.area) readback).trans (by ring1)
  exact (congrArg normSq difference).trans_lt correction

end Purelib.Topology.Surface.Sewing.Bilinear.Samples
