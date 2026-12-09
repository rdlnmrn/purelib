module

public import Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison.Complete.Energy
public import Purelib.Topology.Surface.Boundary.BoundaryContactErrors
public import Purelib.Topology.Surface.Boundary.BoundaryContactSources
public import Purelib.Topology.Surface.Cut.WordAreaBounds
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Totals
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Allocate both signed area requests from the original assembly profile -/

namespace Purelib.Topology.Surface.Sewing.SewingTree.SewnPatch

open Purelib.Approximation.Rational.Budget
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_pos_direct pow_pos_direct sq_nonneg_direct)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Boundary.BoundaryContactErrors (BoundaryContactRequest)
open Purelib.Topology.Surface.Cut.WordAreaBounds.CutWordArea
open Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison (FaceAreaRequest)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)
open Purelib.Data.Rat.Fraction.Order

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}

/-- Allocate the sewing and relative word requests from one retained assembly profile.

The scalar span bounds one original face. The stored face count gives the
anchor-relative sewn bound before sampling. Each positive allowance retains
its own weighted target and both requests share the original profile.
-/
public def prepareRelativeHandleRequests (patch : SewnPatch faces) (span : Rational)
    (sewingAllowance wordAllowance : Rational) (sewingPositive : 0 < sewingAllowance)
    (wordPositive : 0 < wordAllowance) :
    let wordMagnitude := ((patch.faceIndices.length : Rational) * span) ^ 2
    FaceAreaRequest patch.assembly (span ^ 2) ((4 * sewingAllowance) ^ 2) ×
      BoundaryContactRequest patch.assembly
        (Aggregate.perTerm (Weighted.allowance ((4 * wordAllowance) ^ 2)
          (areaWeight wordMagnitude patch.cut.boundary.length)) patch.cut.boundary.length) := by
  intro wordMagnitude
  let sewingTarget := (4 * sewingAllowance) ^ 2
  let wordTarget := (4 * wordAllowance) ^ 2
  have sewingTargetPositive : 0 < sewingTarget :=
    pow_pos_direct (mul_pos_direct (by decide : (0 : Rational) < 4) sewingPositive) 2
  have wordTargetPositive : 0 < wordTarget :=
    pow_pos_direct (mul_pos_direct (by decide : (0 : Rational) < 4) wordPositive) 2
  let face := FaceAreaRequest.build patch.assembly (span ^ 2) sewingTarget (sq_nonneg_direct span) sewingTargetPositive
  let boundaryLength := patch.cut.boundary.length
  let weight := areaWeight wordMagnitude boundaryLength
  have nonnegative : 0 ≤ weight := areaWeight_nonnegative (sq_nonneg_direct _) boundaryLength
  let target := Aggregate.perTerm (Weighted.allowance wordTarget weight) boundaryLength
  have positive : 0 < target := Aggregate.perTerm_positive
    (Weighted.allowance_positive wordTargetPositive nonnegative) boundaryLength
  exact ⟨face, BoundaryContactRequest.ofProfile face.sewing.profile face.sewing.profile_eq target positive⟩

/-- The same local allowance pays the sewing and exposed-word error requests.

The two retained requests determine a positive total target. Each
original internal contact uses the corresponding local allowance, which
also fits the exposed-word tolerance.
-/
public theorem relativeHandleContactAllowance (patch : SewnPatch faces)
    (bank : ContactBank patch.assembly)
    {magnitude sewingTarget wordTarget : Rational}
    (sewing : FaceAreaRequest patch.assembly magnitude sewingTarget)
    (word : BoundaryContactRequest patch.assembly wordTarget) :
    let target := min sewing.sewing.tolerance word.tolerance
    0 < target ∧ 0 < bank.perContactAllowance target ∧ bank.perContactAllowance target ≤ word.tolerance := by
  intro target
  have positive : 0 < target := Basic.lt_min sewing.sewing.tolerance_positive word.tolerance_positive
  exact ⟨positive, bank.perContactAllowance_positive positive,
    (bank.perContactAllowance_le positive.le).trans (Basic.min_le_right _ _)⟩

/-- Convert the original common local contact payment into the two retained handle accuracy bounds.

The internal total and exposed pairs use the same selected corner
values. The bank's own count converts the shared request into the
allowance used by the original mixed and unmixed contact proofs.
-/
public theorem relativeHandleContacts_paid (patch : SewnPatch faces)
    (bank : ContactBank patch.assembly)
    {pairing : ProjectedEdgePairing patch.cut.vertexLabels patch.cut.boundary}
    (contacts : BoundaryContactBank patch.cut pairing)
    (values : Fin faceCount → PrimitiveValues 3)
    {magnitude sewingTarget wordTarget : Rational}
    (sewing : FaceAreaRequest patch.assembly magnitude sewingTarget)
    (word : BoundaryContactRequest patch.assembly wordTarget) :
    let target := min sewing.sewing.tolerance word.tolerance
    bank.totalMismatch values < target →
    (∀ index, (contacts.entries.get index).contact.mismatch values ≤ bank.perContactAllowance target) →
    bank.totalMismatch values ≤ target ∧
      ∀ index, (contacts.entries.get index).contact.mismatch values ≤ word.tolerance := by
  intro target paid exposed
  have allowance := (patch.relativeHandleContactAllowance bank sewing word).2.2
  exact ⟨paid.le, fun index => (exposed index).trans allowance⟩

end Purelib.Topology.Surface.Sewing.SewingTree.SewnPatch
