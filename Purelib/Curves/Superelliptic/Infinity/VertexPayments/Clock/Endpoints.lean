module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Points
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Targets.Order
import Purelib.Data.List.Search
import Purelib.Data.List.GetD

-- Reduce the original scheduled Point lookup and its private finite clock scan.
import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock

/-! # Original Point reads at scheduled paid clocks -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat}

namespace SourceVertexPayments

variable {branch : BranchPayments retained saved.radius} {bank : Fibres.ParameterBank saved requested}

open ComponentSampling (PaidVertices)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (Endpoint)

variable (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)

set_option cleanup.letToHave false in
/-- Scheduling the zero clock reads the original saved source Point. -/
public theorem scheduled_initial_point (endpoint : Endpoint) (zero : endpoint.parameter = 0) :
    ScheduledPoint.point payments (atScheduledClock curve prepared charts rows retained payments endpoint) =
      payments.values.endpoints.val.1.atParameter zero.symm := by
  cases endpoint with
  | mk parameter inside =>
    change parameter = 0 at zero
    cases zero
    rfl

set_option cleanup.letToHave false in
/-- Scheduling the unit clock reads the separately saved terminal Point. -/
public theorem scheduled_final_point (endpoint : Endpoint) (one : endpoint.parameter = 1) :
    ScheduledPoint.point payments (atScheduledClock curve prepared charts rows retained payments endpoint) =
      payments.values.endpoints.val.2.atParameter one.symm := by
  cases endpoint with
  | mk parameter inside =>
    change parameter = 1 at one
    cases one
    rfl

/-- Equal parameters in the original paid target list identify the same bounded source index. -/
public theorem paid_target_index_eq
    (first last : Fin (PaidVertices.targets saved.radius branch payments.values).length)
    (same : ((PaidVertices.targets saved.radius branch payments.values).get first).parameter =
      ((PaidVertices.targets saved.radius branch payments.values).get last).parameter) : first = last := by
  let vertices := payments.values
  let targets := PaidVertices.targets saved.radius branch vertices
  have targetsRead : targets = Subdivision.dyadicTargets (PaidVertices.depth saved.radius branch vertices)
      .first .last := PaidVertices.targets_dyadic saved.radius branch vertices
  let reindex := Fin.cast (congrArg List.length targetsRead)
  have read (i : Fin targets.length) := congrArg Endpoint.parameter (List.at_cast targetsRead i)
  have dyadicClock := (read first).trans (same.trans (read last).symm)
  have original := Subdivision.dyadicTargets_index_eq (PaidVertices.depth saved.radius branch vertices)
    .first .last (by decide) (reindex first) (reindex last) dyadicClock
  have ordinal : (reindex first).val = (reindex last).val := congrArg Fin.val original
  exact Fin.ext ordinal

/-- Every original paid target is strictly after the saved zero clock. -/
public theorem paid_target_parameter_pos
    (index : Fin (PaidVertices.targets saved.radius branch payments.values).length) :
    0 < ((PaidVertices.targets saved.radius branch payments.values).get index).parameter := by
  let vertices := payments.values
  let depth := PaidVertices.depth saved.radius branch vertices
  have targetsRead := PaidVertices.targets_dyadic saved.radius branch vertices
  let native := Fin.cast (congrArg List.length targetsRead) index
  have read := congrArg Endpoint.parameter (List.at_cast targetsRead index)
  have positive := (Subdivision.dyadicTargets_parameter_bounds depth .first .last (by decide)
    ((Subdivision.dyadicTargets depth .first .last).get native) (List.getElem_mem native.isLt)).1
  exact read ▸ positive

set_option cleanup.letToHave false in
/-- Scheduling an interior paid clock reads its original bounded target Point.

The original first-occurrence search accepts the supplied exact clock.
Strict order of the original target word identifies the returned index,
so the scheduled Point uses that same retained cache.
-/
public theorem scheduled_target_point (endpoint : Endpoint) (notZero : endpoint.parameter ≠ 0)
    (notOne : endpoint.parameter ≠ 1)
    (index : Fin (PaidVertices.targets saved.radius branch payments.values).length)
    (atClock : ((PaidVertices.targets saved.radius branch payments.values).get index).parameter = endpoint.parameter) :
    ScheduledPoint.point payments (atScheduledClock curve prepared charts rows retained payments endpoint) =
      (PaidVertices.targetPoint saved.radius branch payments.values index).atParameter atClock := by
  let vertices := payments.values
  let targets := PaidVertices.targets saved.radius branch vertices
  let accepts := fun candidate : Endpoint => candidate.parameter = endpoint.parameter
  let decisions : (candidate : Endpoint) → Decidable (accepts candidate) :=
    fun candidate => Rat.Fraction.instDecidableEqRational candidate.parameter endpoint.parameter
  let selected := List.Search.firstAccepted accepts decisions targets
    ⟨targets.get index, List.getElem_mem index.isLt, atClock⟩
  have accepted : (targets.get selected.val.index).parameter = endpoint.parameter :=
    (congrArg Endpoint.parameter selected.val.entry_eq).symm.trans selected.val.accepted
  have sameClock := accepted.trans atClock.symm
  have indexRead : selected.val.index = index := paid_target_index_eq payments _ _ sameClock
  have owner : atScheduledClock curve prepared charts rows retained payments endpoint =
      PSum.inr (PSum.inr (PSum.inl ⟨selected.val.index, accepted⟩)) := by
    unfold atScheduledClock
    dsimp only
    erw [dite_eq_right notZero, dite_eq_right notOne]
    erw (config := {occs := .pos [1]}) [selected.property]
  rw [owner]
  change (PaidVertices.targetPoint saved.radius branch vertices selected.val.index).atParameter accepted = _
  let ReadAt := fun i : Fin targets.length => (targets.get i).parameter = endpoint.parameter
  let first : Subtype ReadAt := ⟨selected.val.index, accepted⟩
  let last : Subtype ReadAt := ⟨index, atClock⟩
  have same : first = last := Subtype.ext indexRead
  exact congrArg (fun source : Subtype ReadAt =>
    (PaidVertices.targetPoint saved.radius branch vertices source.val).atParameter source.property) same

end SourceVertexPayments
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
