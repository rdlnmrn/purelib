module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Winding
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.EndpointTables.Inverses
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Sewing
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Fin.Bijection.Search
import Purelib.Data.Fin.Cardinality
import Purelib.Data.List.Flatten.Index
import Purelib.Data.List.Nodup
import Purelib.Data.Nat.Divisibility
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Return orbits of the retained source perimeter

The first physical table identifies the original anchor positions. The
supplied return orbits attach to those components in their stored order,
with exact length, coverage and uniqueness for every retained packet.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

section ReturnedOrbitAttachment

open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation
open Purelib.Data.List
open Purelib.Data.Fin.Bijection (iterateForward fin_surjective_of_injective)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

namespace SourcePayments

/-- The original first-table position at the actual saved first incoming physical sheet. -/
@[expose] public def anchorPosition (payments : SourcePayments saved initial requested)
    (sheet : Fin sheets) :
    Position prepared.components.decomposition :=
  let first : Fin saved.sources.positions.length := firstSource (saved := saved)
  sourceTablePosition payments payments.endpoints first ((payments.incoming.values first).forward sheet)

/-- Read the original physical initial sheet of a position through the same first table and incoming inverse.

The saved forward table and original incoming backward map are composed
as actual values. No position cache, root bank, orbit or decomposition is
constructed to obtain this inverse.
-/
public def anchorSheet (payments : SourcePayments saved initial requested)
    (position : Position prepared.components.decomposition) : Fin sheets := by
  let first : Fin saved.sources.positions.length := firstSource (saved := saved)
  let index := Fin.cast saved.sources.positions_length first
  have sourceRead : Fin.cast saved.sources.positions_length.symm index = first := by
    apply Fin.ext
    rfl
  let tables : EndpointTables.AtSource payments.bank.original index first :=
    Eq.mp (congrArg (EndpointTables.AtSource payments.bank.original index) sourceRead)
      (BoundaryGrid.Endpoints.get payments.endpoints index)
  exact (payments.incoming.values first).backward
    (Fibre.tableSheet (payments.bank.original.get index) first tables.firstTable position)

/-- The same actual first-table correspondence and incoming inverse recover the original initial sheet. -/
public theorem anchorSheet_position (payments : SourcePayments saved initial requested)
    (sheet : Fin sheets) :
    anchorSheet payments (anchorPosition payments sheet) = sheet := by
  let first : Fin saved.sources.positions.length := firstSource (saved := saved)
  let index := Fin.cast saved.sources.positions_length first
  have sourceRead : Fin.cast saved.sources.positions_length.symm index = first := by
    apply Fin.ext
    rfl
  let tables : EndpointTables.AtSource payments.bank.original index first :=
    Eq.mp (congrArg (EndpointTables.AtSource payments.bank.original index) sourceRead)
      (BoundaryGrid.Endpoints.get payments.endpoints index)
  exact (congrArg (payments.incoming.values first).backward
    (Fibre.tableSheet_tablePosition (payments.bank.original.get index) first tables.firstTable
      ((payments.incoming.values first).forward sheet))).trans
        ((payments.incoming.values first).backward_forward sheet)

/-- Every original component/native position is recovered through the same actual first table. -/
public theorem anchorPosition_sheet (payments : SourcePayments saved initial requested)
    (position : Position prepared.components.decomposition) :
    anchorPosition payments (anchorSheet payments position) = position := by
  let first : Fin saved.sources.positions.length := firstSource (saved := saved)
  let index := Fin.cast saved.sources.positions_length first
  have sourceRead : Fin.cast saved.sources.positions_length.symm index = first := by
    apply Fin.ext
    rfl
  let tables : EndpointTables.AtSource payments.bank.original index first :=
    Eq.mp (congrArg (EndpointTables.AtSource payments.bank.original index) sourceRead)
      (BoundaryGrid.Endpoints.get payments.endpoints index)
  let physical := Fibre.tableSheet (payments.bank.original.get index) first tables.firstTable position
  exact (congrArg (Fibre.tablePosition (payments.bank.original.get index) first tables.firstTable)
    ((payments.incoming.values first).forward_backward physical)).trans
      (Fibre.tablePosition_tableSheet (payments.bank.original.get index) first tables.firstTable position)

/-- Different original initial sheets have different actual retained infinity positions. -/
private theorem anchorPosition_injective (payments : SourcePayments saved initial requested)
    : Function.Injective (anchorPosition payments) := by
  intro first last same
  exact (anchorSheet_position payments first).symm.trans
    ((congrArg (anchorSheet payments) same).trans
      (anchorSheet_position payments last))

/-- Same component and local index in this actual correspondence identify the original physical sheet. -/
private theorem anchor_eq_of_component_index (payments : SourcePayments saved initial requested)
    (first last : Fin sheets)
    (component : (anchorPosition payments first).1 =
      (anchorPosition payments last).1)
    (localIndex : (anchorPosition payments first).2.val =
      (anchorPosition payments last).2.val) : first = last := by
  have positionEqual : ∀ (a b : Position prepared.components.decomposition),
      a.1 = b.1 → a.2.val = b.2.val → a = b := by
    intro a b same indices
    rcases a with ⟨a, firstIndex⟩
    rcases b with ⟨b, lastIndex⟩
    cases same
    exact congrArg (fun index : Fin (prepared.components.component a).2.labels.length =>
      (⟨a, index⟩ : Position prepared.components.decomposition)) (Fin.ext indices)
  exact anchorPosition_injective payments
    (positionEqual _ _ component localIndex)

/-- Every label of an actual return orbit stays in its internally proved original anchor component. -/
public theorem orbit_component_get (payments : SourcePayments saved initial requested)
    {base : Fin sheets} (orbit : (FrameSources.Prefixes.returned payments.coarse).Orbit base)
    (index : Fin orbit.labels.length) :
    (anchorPosition payments (orbit.get index)).1 =
      (anchorPosition payments base).1 := by
  have iterated : ∀ steps,
      (anchorPosition payments
        (iterateForward (FrameSources.Prefixes.returned payments.coarse) steps base)).1 =
      (anchorPosition payments base).1 := by
    intro steps
    induction steps with
    | zero => rfl
    | succ steps previous =>
      exact (returned_component payments
        (iterateForward (FrameSources.Prefixes.returned payments.coarse) steps base)).trans previous
  exact (congrArg (fun sheet : Fin sheets => (anchorPosition payments sheet).1)
    (orbit.get_eq index)).trans (iterated index.val)

/-- Read each actual retained return label's local index inside the original component bound. -/
private def orbitLocalPosition (payments : SourcePayments saved initial requested)
    {base : Fin sheets} (orbit : (FrameSources.Prefixes.returned payments.coarse).Orbit base)
    (index : Fin orbit.labels.length) : Fin curve.infinityBasePower :=
  let actual := anchorPosition payments (orbit.get index)
  ⟨actual.2.val, actual.2.isLt.trans_eq (prepared.components.component_length actual.1)⟩

/-- Distinct readings of the same original return orbit keep distinct local component indices. -/
private theorem orbitLocalPosition_injective (payments : SourcePayments saved initial requested)
    {base : Fin sheets} (orbit : (FrameSources.Prefixes.returned payments.coarse).Orbit base) :
    Function.Injective (orbitLocalPosition payments orbit) := by
  intro first last same
  have localIndices := congrArg (fun index : Fin curve.infinityBasePower => index.val) same
  have components := (orbit_component_get payments orbit first).trans
    (orbit_component_get payments orbit last).symm
  have labels := anchor_eq_of_component_index payments
    (orbit.get first) (orbit.get last) components localIndices
  exact Fin.ext (Nodup.getElem_index_injective orbit.labels_nodup first.isLt last.isLt labels)

/-- Each actual return orbit has the exact original infinity base-power length.

Actual confinement and the original orbit's no-repetition certificate
bound its length above by the original component size. Period divisibility
comes from the SAME exterior return and supplied orbit, so it gives the
reverse inequality without constructing another orbit or phase action.
-/
private theorem orbit_length (payments : SourcePayments saved initial requested)
    {base : Fin sheets} (orbit : (FrameSources.Prefixes.returned payments.coarse).Orbit base) :
    orbit.labels.length = curve.infinityBasePower := by
  have upper := Data.Fin.Cardinality.fin_card_le_of_injective_direct
    (orbitLocalPosition payments orbit)
    (orbitLocalPosition_injective payments orbit)
  have divides : curve.infinityBasePower ∣ orbit.labels.length :=
    FrameSources.Prefixes.period_dvd saved.framed payments.coarse orbit
  exact Nat.le_antisymm upper (Data.Nat.Divisibility.le_of_dvd orbit.labels_positive divides)

/-- Membership in an actual retained return orbit is exactly its original anchor component. -/
private theorem orbit_mem_iff_component (payments : SourcePayments saved initial requested)
    {base : Fin sheets} (orbit : (FrameSources.Prefixes.returned payments.coarse).Orbit base) (sheet : Fin sheets) :
    sheet ∈ orbit.labels ↔ (anchorPosition payments sheet).1 =
      (anchorPosition payments base).1 := by
  constructor
  · intro member
    obtain ⟨index, readback⟩ := orbit.mem_iff.mp member
    exact (congrArg (fun sheet : Fin sheets => (anchorPosition payments sheet).1)
      readback.symm).trans (orbit_component_get payments orbit index)
  · intro same
    have lengthRead := orbit_length payments orbit
    let map : Fin curve.infinityBasePower → Fin curve.infinityBasePower :=
      fun index => orbitLocalPosition payments orbit (Fin.cast lengthRead.symm index)
    have injective : Function.Injective map := by
      intro first last equal
      have casts := orbitLocalPosition_injective payments orbit equal
      exact Fin.ext (congrArg (fun index : Fin orbit.labels.length => index.val) casts)
    let actual : Position prepared.components.decomposition := anchorPosition payments sheet
    let target : Fin curve.infinityBasePower :=
      ⟨actual.2.val, actual.2.isLt.trans_eq (prepared.components.component_length actual.1)⟩
    have reaches : ∃ index : Fin curve.infinityBasePower, map index = target :=
      fin_surjective_of_injective (count := curve.infinityBasePower) map injective target
    obtain ⟨index, readback⟩ := reaches
    let retained := Fin.cast lengthRead.symm index
    have localIndices := congrArg (fun index : Fin curve.infinityBasePower => index.val) readback
    have labels := anchor_eq_of_component_index payments (orbit.get retained) sheet
      ((orbit_component_get payments orbit retained).trans same.symm) localIndices
    exact Eq.mp (congrArg (fun label : Fin sheets => label ∈ orbit.labels) labels) (orbit.get_mem retained)

/-- The SAME retained return orbit reaches every original position in its exact anchor component. -/
private theorem orbit_covers_position (payments : SourcePayments saved initial requested)
    {base : Fin sheets} (orbit : (FrameSources.Prefixes.returned payments.coarse).Orbit base)
    (position : Position prepared.components.decomposition)
    (same : position.1 = (anchorPosition payments base).1) :
    ∃ index : Fin orbit.labels.length, anchorPosition payments (orbit.get index) = position := by
  let sheet : Fin sheets := anchorSheet payments position
  have positionRead : anchorPosition payments sheet = position := anchorPosition_sheet payments position
  have componentRead : (anchorPosition payments sheet).1 = (anchorPosition payments base).1 :=
    (congrArg (fun actual : Position prepared.components.decomposition => actual.1) positionRead).trans same
  have member : sheet ∈ orbit.labels := (orbit_mem_iff_component payments orbit sheet).mpr componentRead
  have found : ∃ index : Fin orbit.labels.length, orbit.get index = sheet := orbit.mem_iff.mp member
  obtain ⟨index, readback⟩ := found
  have retainedRead : anchorPosition payments (orbit.get index) = anchorPosition payments sheet :=
    congrArg (anchorPosition payments) readback
  exact ⟨index, retainedRead.trans positionRead⟩

/-- A packet of the same original return covers precisely its original infinity component.

The matching equality transports the supplied orbit without changing its
labels. Its first-table anchor determines the exact length, sheet
membership and coverage of the original positions of the matched component.
-/
public theorem return_orbit_attachment (payments : SourcePayments saved initial requested)
    {matching : Fin.Bijection sheets sheets} (same : matching = payments.coarse.returned)
    {base : Fin sheets} (orbit : matching.Orbit base) :
    orbit.labels.length = curve.infinityBasePower ∧
      (∀ sheet, sheet ∈ orbit.labels ↔ (anchorPosition payments sheet).1 =
        (anchorPosition payments base).1) ∧
      (∀ position : Position prepared.components.decomposition,
        position.1 = (anchorPosition payments base).1 →
          ∃ localIndex : Fin orbit.labels.length,
            anchorPosition payments (orbit.get localIndex) = position) := by
  subst matching
  exact ⟨orbit_length payments orbit, orbit_mem_iff_component payments orbit,
    orbit_covers_position payments orbit⟩

/-- Different retained return packets have different original infinity components. -/
private theorem retained_component_injective (payments : SourcePayments saved initial requested)
    (decomposition : payments.coarse.returned.CompleteDecomposition)
    (first last : Fin decomposition.components.length)
    (same : (anchorPosition payments (decomposition.components[first.val]'first.isLt).1).1 =
      (anchorPosition payments (decomposition.components[last.val]'last.isLt).1).1) : first = last := by
  let firstPacket := decomposition.components[first.val]'first.isLt
  let lastPacket := decomposition.components[last.val]'last.isLt
  have member : firstPacket.1 ∈ lastPacket.2.labels :=
    (orbit_mem_iff_component payments lastPacket.2 firstPacket.1).mpr same
  have unique := (congrArg (fun labels : List (Fin sheets) => labels.Nodup) decomposition.labels_eq).mp
    decomposition.labels_nodup
  exact Flatten.index_eq_of_common_member decomposition.components (fun packet => packet.2.labels)
    unique first last firstPacket.1 firstPacket.2.base_mem member

/-- Locate the retained return packet that reads the selected original infinity component.

The original first table recovers a sheet for that component's first
position. The supplied complete decomposition locates that exact sheet
in its retained packet list.
-/
private def componentIndex (payments : SourcePayments saved initial requested)
    (decomposition : payments.coarse.returned.CompleteDecomposition)
    (component : Fin prepared.components.components.length) :
    {index : Fin decomposition.components.length //
      (anchorPosition payments (decomposition.components[index.val]'index.isLt).1).1 = component} := by
  let target : Position prepared.components.decomposition :=
    ⟨component, ⟨0, (prepared.components.component component).2.labels_positive⟩⟩
  let sheet := anchorSheet payments target
  let located := decomposition.locate sheet
  let index := located.val.1
  let packet := decomposition.components[index.val]'index.isLt
  have labelRead : packet.2.get located.val.2 = sheet := located.property
  exact ⟨index, (orbit_component_get payments packet.2 located.val.2).symm.trans
    ((congrArg (fun label : Fin sheets => (anchorPosition payments label).1) labelRead).trans
      (congrArg (fun actual : Position prepared.components.decomposition => actual.1)
        (anchorPosition_sheet payments target)))⟩

/-- Match the retained return packets with the original infinity components.

The forward map reads each supplied return packet's original base label
through the same first source table. The inverse uses that table's
inverse at the original infinity component's first position and locates
it in the supplied complete decomposition.
-/
public def componentBijection (payments : SourcePayments saved initial requested)
    {matching : Fin.Bijection sheets sheets} (same : matching = payments.coarse.returned)
    (decomposition : matching.CompleteDecomposition) :
    Fin.Bijection decomposition.components.length prepared.components.components.length := by
  subst matching
  exact
    { forward := fun index => (anchorPosition payments (decomposition.components[index.val]'index.isLt).1).1
      backward := fun component => (componentIndex payments decomposition component).val
      backward_forward := fun index => retained_component_injective payments decomposition _ index
        (componentIndex payments decomposition
          (anchorPosition payments (decomposition.components[index.val]'index.isLt).1).1).property
      forward_backward := fun component => (componentIndex payments decomposition component).property }

/-- The matched infinity component is the original first-table reading of the supplied packet's base label. -/
public theorem componentBijection_forward (payments : SourcePayments saved initial requested)
    {matching : Fin.Bijection sheets sheets} (same : matching = payments.coarse.returned)
    (decomposition : matching.CompleteDecomposition) (index : Fin decomposition.components.length) :
    (componentBijection payments same decomposition).forward index =
      (anchorPosition payments (decomposition.components[index.val]'index.isLt).1).1 := by
  subst matching
  rfl

end SourcePayments

end ReturnedOrbitAttachment

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
