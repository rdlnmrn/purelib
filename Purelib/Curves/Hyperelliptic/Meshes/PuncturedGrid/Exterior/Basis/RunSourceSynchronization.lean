module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentSourceStages
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentRunSchedule
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RunRequestSourceStages
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SourceMagnitude
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.CommonPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Data.Nat.Order
import Mathlib.Data.Nat.Basic
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentIndices
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.NumericalSelection
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.HierarchicalTargets
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentInputs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.QuerySchedule
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedBlocks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedRuns
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceRunRefinement
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Data.List.OfFn.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

section

open Purelib.Curves

open Purelib.Curves.Hyperelliptic

@[expose] public section

/- Preserve the source magnitude when advancing the numerical input stage. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SourceMagnitudeStages

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {program : PeriodPrograms.ExteriorProgram lifted differential} {prepared :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
    regular domains program}

namespace CommonBasisRequest.Sampled

variable (retained : Preparation.CommonBasisPreparation prepared)
  {firstIndex lastIndex : Nat}
  (first : retained.Inputs firstIndex) (last : retained.Inputs lastIndex)

/-- Changing the numerical input stage preserves the finite list of original parent source slopes. -/
theorem sourceSlopes_eq :
  SourceMagnitude.CommonBasisRequest.Sampled.sourceSlopes retained
  first = SourceMagnitude.CommonBasisRequest.Sampled.sourceSlopes
  retained last := open Purelib in by
  apply congrArg List.flatten
  apply Data.List.OfFn.Basic.ofFn_congr
  intro outer
  apply Data.List.OfFn.Basic.ofFn_congr
  intro position
  exact congrArg Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds.BasisSourceCovers.primitiveSlope
    (ParentSourceStages.parentInput_sources_eq retained first last
      outer position)

/-- Changing the numerical input stage preserves the magnitude computed from the original parent source slopes. -/
theorem parentMagnitude_eq :
  SourceMagnitude.CommonBasisRequest.Sampled.parentMagnitude retained
  first = SourceMagnitude.CommonBasisRequest.Sampled.parentMagnitude
  retained last :=
  congrArg (fun slopes : List InverseRootPolynomial.Coordinate => 2 * (1 +
    PairedFragmentBlocks.maximum id slopes))
    (Sampled.sourceSlopes_eq
    retained first last)

end CommonBasisRequest.Sampled
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SourceMagnitudeStages

end

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentRunSourceStages

open Purelib.Curves

open Purelib

open Purelib.Curves.Hyperelliptic

public section

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {program : PeriodPrograms.ExteriorProgram lifted differential} {prepared :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
    regular domains program}

namespace CommonBasisPreparation

open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Data.Vector (DependentVector)

namespace ParentRunSchedule
variable {retained : Preparation.CommonBasisPreparation prepared}
  {index laterIndex : Nat} {inputs : retained.Inputs index}
  {outer : Fin prepared.occurrences.length} {capacity minimum : Nat} {requested :
    InverseRootPolynomial.Coordinate}
  (schedule :
    ParentRunSchedule
    retained inputs outer capacity requested minimum) (laterInputs : retained.Inputs laterIndex)

/-- Transport the retained parent requests to equal source data at a new numerical input stage.

The dependent vector keeps each original computed request; only its source equality witness changes. -/
@[expose] def requestsAtInputs :
  ParentRunSchedule.CommonBasisPreparation.ParentRequests retained
  laterInputs outer capacity schedule.magnitude requested minimum :=
  DependentVector.ofFn (fun position =>
    RequestedRuns.RunRequest.castSources
    (ParentSourceStages.parentInput_sources_eq retained inputs
      laterInputs outer position) (schedule.requests.get position))

/-- Transporting retained requests to new input data preserves each source-stage threshold. -/
theorem requestsAtInputs_sourceMinimum
    (position : Fin (ParentIndices.occurrenceAt prepared.occurrences
      outer).compared.entered.cache.parents.length) :
    ((requestsAtInputs schedule laterInputs).get position).blocks.queries.sourceMinimum =
      (schedule.requests.get position).blocks.queries.sourceMinimum := by
  dsimp only [requestsAtInputs]
  rw [DependentVector.ofFn_get]
  exact RequestedRuns.RunRequest.castSources_sourceMinimum _ _

/-- Transporting retained requests to new input data preserves each refinement depth. -/
theorem requestsAtInputs_depth
    (position : Fin (ParentIndices.occurrenceAt prepared.occurrences
      outer).compared.entered.cache.parents.length) :
    ((requestsAtInputs schedule laterInputs).get position).refinement.depth =
      (schedule.requests.get position).refinement.depth := by
  dsimp only [requestsAtInputs]
  rw [DependentVector.ofFn_get]
  exact RequestedRuns.RunRequest.castSources_depth _ _

/-- Transport a retained parent schedule to a certified later input stage.

The computed requests and source magnitude are reused. Equal pointwise request
thresholds preserve their maximum, so the later stage pays the same bounds and
keeps the original refinement depth. -/
@[expose] def atInputs (later : schedule.sourceIndex ≤ laterIndex) :
    ParentRunSchedule
      retained laterInputs outer capacity requested minimum := by
  let requests := requestsAtInputs schedule laterInputs
  have sourceRead := DependentVector.maximum_eq requests schedule.requests
    (fun _ request => request.blocks.queries.sourceMinimum) (fun _ request => request.blocks.queries.sourceMinimum)
    (requestsAtInputs_sourceMinimum schedule laterInputs)
  have depthRead := DependentVector.maximum_eq requests schedule.requests
    (fun _ request => request.refinement.depth) (fun _ request => request.refinement.depth)
    (requestsAtInputs_depth schedule laterInputs)
  have sourceBound : requests.maximum (fun _ request => request.blocks.queries.sourceMinimum) ≤ laterIndex :=
    sourceRead.trans_le (((Data.Nat.Order.le_max_right ..).trans_eq schedule.source_eq.symm).trans later)
  exact
    { magnitude := schedule.magnitude
      magnitude_eq := schedule.magnitude_eq.trans
        (SourceMagnitudeStages.CommonBasisRequest.Sampled.parentMagnitude_eq
        retained inputs laterInputs)
      magnitude_nonnegative := schedule.magnitude_nonnegative
      requests := requests
      sourceIndex := laterIndex
      source_eq := (Nat.le_antisymm (Data.Nat.Order.max_le (Nat.le_refl _) sourceBound)
        (Data.Nat.Order.le_max_left _ _)).symm
      depth := schedule.depth
      depth_eq := schedule.depth_eq.trans (congrArg (Nat.max minimum) depthRead.symm) }

/-- The transported schedule records the supplied later numerical input stage. -/
theorem atInputs_sourceIndex (later : schedule.sourceIndex ≤ laterIndex) :
    (atInputs schedule laterInputs later).sourceIndex = laterIndex := rfl

/-- Advancing a retained schedule to later input data preserves its refinement depth. -/
theorem atInputs_depth (later : schedule.sourceIndex ≤ laterIndex) :
    (atInputs schedule laterInputs later).depth = schedule.depth := rfl

/-- Advancing a retained schedule to later input data preserves its source magnitude. -/
theorem atInputs_magnitude (later : schedule.sourceIndex ≤ laterIndex) :
    (atInputs schedule laterInputs later).magnitude = schedule.magnitude := rfl

end ParentRunSchedule
end CommonBasisPreparation
end

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentRunSourceStages

public section

open Purelib.Curves

open Purelib

open Purelib.Curves.Hyperelliptic

/- Compute and certify one numerical source stage for every retained occurrence request. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RunSourceSynchronization

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus} {branches :
  Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Hyperelliptic.Differentials.Basic.Differential genus}
  {collar : Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {program : Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms.ExteriorProgram lifted differential} {prepared :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
    regular domains program}

namespace CommonBasisPreparation

open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Data.Vector (DependentVector)

variable (retained : Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Preparation.CommonBasisPreparation prepared)
  {index : Nat} (inputs : retained.Inputs index)
  (capacities : Fin prepared.occurrences.length → Nat) (requested : InverseRootPolynomial.Coordinate)
    (minimum : Nat)

/-- Capacities are fixed by the geometry before numerical acquisition. -/
@[expose] def ParentRunSchedules :=
  Data.Vector.DependentVector (fun outer : Fin prepared.occurrences.length =>
    ParentRunSchedule
      retained inputs outer (capacities outer) requested minimum)

variable {retained inputs capacities requested minimum}

namespace ParentRunSchedules

/-- A common numerical source stage for the entire retained dependent schedule vector.

The stage is certified to equal the maximum of the input index and all original schedule thresholds. -/
structure SourceStage (schedules :
  Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RunSourceSynchronization.CommonBasisPreparation.ParentRunSchedules
  retained inputs capacities requested minimum) where
  /-- The common numerical stage selected for the original schedule vector. -/ stage : Nat
  /-- The selected stage is exactly the maximum of the input index and schedule thresholds. -/ stage_eq : stage = max
    index (schedules.maximum (fun _ schedule => schedule.sourceIndex))

constructive_injectivity SourceStage

namespace SourceStage
variable (schedules :
  CommonBasisPreparation.ParentRunSchedules
  retained inputs capacities requested minimum)

/-- Compute the maximum stage paying the original input and every retained occurrence schedule. -/
@[expose] def build :
  ParentRunSchedules.SourceStage
  schedules :=
  ⟨max index (schedules.maximum (fun _ schedule => schedule.sourceIndex)), rfl⟩

variable {schedules} (selected :
  ParentRunSchedules.SourceStage
  schedules)

/-- The original input index is bounded by the synchronized source stage.

The selected stage retains the maximum of that index and the original
schedule thresholds, so its left maximum bound preserves the input index. -/
theorem index_le : index ≤ selected.stage := by
  rw [selected.stage_eq, Data.Nat.Order.max_eq_natMax]
  exact Data.Nat.Order.le_max_left _ _

/-- Each retained occurrence source threshold is bounded by the synchronized source stage.

The original dependent vector bounds each retained schedule by its maximum.
The selected stage retains that same maximum as its right argument. -/
theorem source_le (outer : Fin prepared.occurrences.length) : (schedules.get outer).sourceIndex ≤ selected.stage := by
  have maximumLe : schedules.maximum (fun _ schedule => schedule.sourceIndex) ≤ selected.stage := by
    rw [selected.stage_eq, Data.Nat.Order.max_eq_natMax]
    exact Data.Nat.Order.le_max_right _ _
  exact (schedules.get_le_maximum (fun _ schedule => schedule.sourceIndex) outer).trans maximumLe

/-- The acquired inputs use the computed stage. Each request is transported
without repeating its finite query or refinement calculations. -/
@[expose] def atInputs {laterIndex : Nat} (laterInputs : retained.Inputs laterIndex) (later : selected.stage ≤
  laterIndex) :
    Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RunSourceSynchronization.CommonBasisPreparation.ParentRunSchedules
      retained laterInputs capacities requested minimum :=
  DependentVector.ofFn (fun outer =>
    ParentRunSourceStages.CommonBasisPreparation.ParentRunSchedule.atInputs
    (schedules.get outer) laterInputs ((selected.source_le outer).trans later))

/-- Every transported schedule is paid at the supplied later numerical input stage. -/
theorem atInputs_source_paid {laterIndex : Nat} (laterInputs : retained.Inputs laterIndex) (later : selected.stage ≤
  laterIndex)
    (outer : Fin prepared.occurrences.length) :
    ((selected.atInputs laterInputs later).get outer).sourceIndex ≤ laterIndex := by
  dsimp only
    [atInputs]
  rw [DependentVector.ofFn_get]
  exact
    (ParentRunSourceStages.CommonBasisPreparation.ParentRunSchedule.atInputs_sourceIndex
    (schedules.get outer) laterInputs ((selected.source_le outer).trans later)).le

/-- Synchronizing numerical input data preserves each retained occurrence refinement depth. -/
theorem atInputs_depth {laterIndex : Nat} (laterInputs : retained.Inputs laterIndex) (later : selected.stage ≤
  laterIndex)
    (outer : Fin prepared.occurrences.length) :
    ((selected.atInputs laterInputs later).get outer).depth = (schedules.get outer).depth := by
  dsimp only
    [atInputs]
  rw [DependentVector.ofFn_get]
  exact
    ParentRunSourceStages.CommonBasisPreparation.ParentRunSchedule.atInputs_depth
    (schedules.get outer) laterInputs ((selected.source_le outer).trans later)

/-- Synchronizing numerical input data preserves each retained occurrence source magnitude. -/
theorem atInputs_magnitude {laterIndex : Nat} (laterInputs : retained.Inputs laterIndex) (later : selected.stage ≤
  laterIndex)
    (outer : Fin prepared.occurrences.length) :
    ((selected.atInputs laterInputs later).get outer).magnitude = (schedules.get outer).magnitude := by
  dsimp only
    [atInputs]
  rw [DependentVector.ofFn_get]
  exact
    ParentRunSourceStages.CommonBasisPreparation.ParentRunSchedule.atInputs_magnitude
    (schedules.get outer) laterInputs ((selected.source_le outer).trans later)

end SourceStage
end ParentRunSchedules
end CommonBasisPreparation
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RunSourceSynchronization

end
