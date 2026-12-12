module

import Purelib.Data.Gaussian.Norm.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentPlans
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Connection
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentQueries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentIndices
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentInputs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentPrepared
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Preparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseSourceChains
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RunTotals
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SourceChains
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CommonPreparedComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Integration.Path.ConjugatePathReadback
import Purelib.Integration.Path.PairedAreaReversal
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SelectedRuns
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SourceOrderedRuns
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OrientedReverseRuns
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonArcRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonDepthRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentJoins
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.NumericalSelection
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedAreaRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedSelection
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedWeightedPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentGrouping
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseRunTotals
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseSourceRuns
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SourceRuns
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Integration.Budget.Trace.Family
import Purelib.Geometry.Path.Gaussian.IncrementArea
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Periods.PreparedGridPeriodPrograms
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedGridRootClosure
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Polygon.Stokes
import Purelib.Integration.Path.ConjugateBlockComparison

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SelectedRuns.CommonBasisRequest

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentPrepared.CommonBasisRequest

open Purelib.Curves
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds.PrimitivePoint (Bounded)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentPlans (Readings)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds.BasisSourceCovers
  (primitiveSlope)

open Purelib.Data

open Purelib.Geometry

open Purelib.Integration

open Purelib

open Purelib.Curves.Hyperelliptic

@[expose] public section
/-! Compare source-indexed physical groups with the exact selected parent summaries. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OrderedRunComparison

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

variable {bounds : Charts.Reciprocal.ReciprocalPaddedInverse.UniformBounds regular.padded}
  {retained : Preparation.CommonBasisPreparation prepared}
  {basis : Charts.Reciprocal.ReciprocalPaddedBasisBounds.BasisBounds bounds}
  {target coefficientTarget : InverseRootPolynomial.Coordinate} {coverFloor floor index minimum stage
    energyFloor radialDepth : Nat}
  {box : Rational.Box} {capSample : Charts.Reciprocal.Cap.Primitives.Sample cap
    differential index box}
  {polynomials : CapBasisEnergy.RegularBasisPolynomials cap index box}

namespace CommonBasisRequest

variable {request : Preparation.CommonBasisRequest retained basis
  target coefficientTarget coverFloor floor}
  {plans : request.Plans capSample polynomials minimum} {inputs : retained.Inputs index}
  {readings : Readings retained.anchors retained.sources
    request.schedule.bank plans inputs stage}

variable {fans : Connection.CommonBasisRequest.FanPreparation request
  plans inputs readings energyFloor}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

namespace Sampled

variable (sample : Connection.CommonBasisRequest.Sampled fans
  coefficients radialDepth) (comparisons :
  CommonPreparedComparison.CommonBasisRequest.Sampled.PreparedComparisons
  sample)
  (outer : Fin prepared.occurrences.length) {faceIndex : Nat}
  (data : FragmentQueries.RowData
    (ParentIndices.occurrenceAt prepared.occurrences outer) faceIndex)
  (ordered : SourceOrderedRuns.ParentOrderedRuns retained inputs outer
    data coefficients)
  (position : Fin (ParentIndices.occurrenceAt prepared.occurrences
    outer).compared.entered.cache.parents.length)

/-- The physical block's source summary is read at its actual retained
position. Repeated equal parent payloads cannot redirect the acquisition. -/
theorem ordered_forward_area
    (chains : ∀ run ∈ ordered.runs, SourceChains.SourceChain
      run.fragments 0 1) :
    Gaussian.Norm.Basic.normSq (Path.PairedIncrementArea.area (ordered.physical position) -
      (Sampled.parentPrepared sample
        comparisons outer position).weighted.source.area) ≤
    (Sampled.selectedRun sample
      comparisons outer data (ordered.runAt position)
      (chains _ (ordered.runAt_mem position))).error * (Readings.PreparedObservationCoercivity.coefficientNormSq
        coefficients)^2 := by
  have estimate :=
    Sampled.selectedRun_area sample
    comparisons outer data (ordered.runAt position)
    (chains _ (ordered.runAt_mem position))
  have selected := congrArg (fun parent =>
    (Sampled.parentPrepared sample
    comparisons outer parent).weighted.source.area)
    (ordered.runAt_parent position)
  rw [selected] at estimate
  exact estimate

/-- The source-ordered physical run retains the original forward total bound at its selected parent position. -/
theorem ordered_forward_total
    (chains : ∀ run ∈ ordered.runs, SourceChains.SourceChain
      run.fragments 0 1) :
    Bounded ((Path.PairedIncrementArea.total (ordered.physical
      position)).sub
      (Path.ConjugatePathReadback.conjugateDiagonal
        (Sampled.parentPrepared
          sample comparisons outer position).weighted.source.total))
      ((Sampled.selectedRun sample
        comparisons outer data (ordered.runAt position)
        (chains _ (ordered.runAt_mem position))).totalError * Readings.PreparedObservationCoercivity.coefficientNormSq
          coefficients) := by
  have estimate :=
    Sampled.selectedRun_total sample
    comparisons outer data (ordered.runAt position)
    (chains _ (ordered.runAt_mem position))
  have selected := congrArg (fun parent =>
    (Sampled.parentPrepared sample
    comparisons outer parent).weighted.source.total)
    (ordered.runAt_parent position)
  rw [selected] at estimate
  exact estimate

/-- The reversed source-ordered run retains its paid area comparison with the original source polygon. -/
theorem ordered_reverse_area
    (chains : ∀ run ∈ ordered.runs,
      ReverseSourceChains.ReverseSourceChain run.fragments 1 0) :
    Gaussian.Norm.Basic.normSq (Path.PairedIncrementArea.area (Path.PairedAreaReversal.reverseIncrements
      (ordered.physical position)) -
      (Sampled.parentPrepared sample
        comparisons outer position).weighted.source.area) ≤
    (Sampled.selectedReverseRun sample
      comparisons outer data (ordered.runAt position)
      (chains _ (ordered.runAt_mem position))).error * (Readings.PreparedObservationCoercivity.coefficientNormSq
        coefficients)^2 := by
  have estimate :=
    (Sampled.selectedReverseRun sample
    comparisons outer data (ordered.runAt position)
    (chains _ (ordered.runAt_mem position))).oriented_area
      (Sampled.parentPrepared sample
        comparisons outer (ordered.runAt position).parent).weighted
  have selected := congrArg (fun parent =>
    (Sampled.parentPrepared sample
    comparisons outer parent).weighted.source.area)
    (ordered.runAt_parent position)
  rw [selected] at estimate
  exact estimate

/-- The reversed physical run retains the original total bound at its selected source-parent position. -/
theorem ordered_reverse_total
    (chains : ∀ run ∈ ordered.runs,
      ReverseSourceChains.ReverseSourceChain run.fragments 1 0) :
    Bounded ((Path.PairedIncrementArea.total
      (Path.PairedAreaReversal.reverseIncrements (ordered.physical position))).sub
      (Path.ConjugatePathReadback.conjugateDiagonal
        (Sampled.parentPrepared
          sample comparisons outer position).weighted.source.total))
      ((Sampled.selectedReverseRun
        sample comparisons outer data (ordered.runAt position)
        (chains _ (ordered.runAt_mem position))).totalError * Readings.PreparedObservationCoercivity.coefficientNormSq
          coefficients) := by
  have estimate :=
    (Sampled.selectedReverseRun sample
    comparisons outer data (ordered.runAt position)
    (chains _ (ordered.runAt_mem position))).oriented_total
      (Sampled.parentPrepared sample
        comparisons outer (ordered.runAt position).parent).weighted
  have selected := congrArg (fun parent =>
    (Sampled.parentPrepared sample
    comparisons outer parent).weighted.source.total)
    (ordered.runAt_parent position)
  rw [selected] at estimate
  exact estimate

/-- Source-position magnitude bounds retain the physical endpoint error. -/
theorem ordered_forward_bounded
    (chains : ∀ run ∈ ordered.runs, SourceChains.SourceChain
      run.fragments 0 1) :
    Bounded (Path.PairedIncrementArea.total (ordered.physical position))
      (2 * ((Sampled.selectedRun
        sample comparisons outer data (ordered.runAt position)
        (chains _ (ordered.runAt_mem position))).totalError +
          BasisSourceCovers.primitiveSlope
            (ParentInputs.parentInput retained inputs outer
            position).sources) * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients) := by
  have estimate :=
    Sampled.selectedRun_bounded sample
    comparisons outer data (ordered.runAt position)
    (chains _ (ordered.runAt_mem position))
  have selected := congrArg (fun parent =>
    BasisSourceCovers.primitiveSlope
    (ParentInputs.parentInput retained inputs outer parent).sources)
    (ordered.runAt_parent position)
  rw [selected] at estimate
  exact estimate

/-- Every fragment in a reversed source-ordered run retains its original coefficient-weighted endpoint bound. -/
theorem ordered_reverse_bounded
    (chains : ∀ run ∈ ordered.runs,
      ReverseSourceChains.ReverseSourceChain run.fragments 1 0) :
    Bounded (Path.PairedIncrementArea.total
      (Path.PairedAreaReversal.reverseIncrements (ordered.physical position)))
      (2 *
        ((Sampled.selectedReverseRun
        sample comparisons outer data (ordered.runAt position)
        (chains _ (ordered.runAt_mem position))).totalError +
          BasisSourceCovers.primitiveSlope
            (ParentInputs.parentInput retained inputs outer
            position).sources) * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients) := by
  have estimate :=
    (Sampled.selectedReverseRun sample
    comparisons outer data (ordered.runAt position)
    (chains _ (ordered.runAt_mem position))).oriented_bounded
      (Sampled.parentPrepared sample
        comparisons outer (ordered.runAt position).parent).weighted
  have selected := congrArg (fun parent =>
    BasisSourceCovers.primitiveSlope
    (ParentInputs.parentInput retained inputs outer parent).sources)
    (ordered.runAt_parent position)
  rw [selected] at estimate
  exact estimate

/-- This cached source bound does not depend on a physical fragmentation. -/
theorem ordered_source_bounded :
    Bounded (Path.ConjugatePathReadback.conjugateDiagonal
      (Sampled.parentPrepared sample
        comparisons outer position).weighted.source.total)
      (BasisSourceCovers.primitiveSlope
        (ParentInputs.parentInput retained inputs outer
        position).sources * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients) :=
  SourceRuns.SourceRun.cached_source_bounded
    (Sampled.parentPrepared sample
    comparisons outer position).weighted

end Sampled
end CommonBasisRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OrderedRunComparison

end

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SelectedRuns.CommonBasisRequest

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentPrepared.CommonBasisRequest

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OrderedRunComparison.CommonBasisRequest

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib.Integration

open Purelib.Curves.Hyperelliptic

public section

/-! Pay the complete occurrence polygon, including cross-parent joining wedges. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Connection

open Purelib

open Purelib.Data.Rat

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

variable {bounds : Charts.Reciprocal.ReciprocalPaddedInverse.UniformBounds regular.padded}
  {retained : Preparation.CommonBasisPreparation prepared}
  {basis : Charts.Reciprocal.ReciprocalPaddedBasisBounds.BasisBounds bounds}
  {target coefficientTarget : InverseRootPolynomial.Coordinate} {coverFloor floor index minimum stage
    energyFloor radialDepth : Nat}
  {box : Rational.Box} {capSample : Charts.Reciprocal.Cap.Primitives.Sample cap
    differential index box}
  {polynomials : CapBasisEnergy.RegularBasisPolynomials cap index box}

namespace CommonBasisRequest

variable {request : Preparation.CommonBasisRequest retained basis
  target coefficientTarget coverFloor floor}
  {plans : request.Plans capSample polynomials minimum} {inputs : retained.Inputs index}
  {readings : Readings retained.anchors retained.sources
    request.schedule.bank plans inputs stage}

variable {fans : FanPreparation request
  plans inputs readings energyFloor}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

namespace Sampled

variable (sample : Sampled fans
  coefficients radialDepth) (comparisons :
  CommonPreparedComparison.CommonBasisRequest.Sampled.PreparedComparisons
  sample)
  (outer : Fin prepared.occurrences.length)

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Connection.CommonBasisRequest in
/-- The local source polygon uses the already selected acquisitions in retained
parent order. Its joining area is included in this scalar path area. -/
@[expose] def occurrenceSourcePath : List InverseRootPolynomial.Gaussian :=
  (List.ofFn (fun position :
    Fin (ParentIndices.occurrenceAt prepared.occurrences
      outer).compared.entered.cache.parents.length =>
      (Sampled.parentPrepared sample
        comparisons outer position).weighted.values.map Prod.fst)).flatten

/-- Read the area of the complete retained source polygon, including all wedges joining its original parent paths. -/
@[expose] def occurrenceSourceArea : InverseRootPolynomial.Gaussian :=
  Path.IncrementArea.pathArea (sample.occurrenceSourcePath comparisons outer)

/-- Total displacement of the retained local polygon, used by the joins
between occurrences. It need not vanish. -/
@[expose] def occurrenceSourceTotal : InverseRootPolynomial.Gaussian :=
  Gaussian.Norm.Sum.Basic.gaussianSum (sample.occurrenceSourcePath comparisons outer)

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Connection.CommonBasisRequest in
/-- Assemble the physical/source comparisons on the retained parent order.
The endpoint hypotheses pay all cross-parent wedges in the complete polygon. -/
theorem occurrence_physical_source_area_bound
    (physical : Fin (ParentIndices.occurrenceAt prepared.occurrences
      outer).compared.entered.cache.parents.length → List Topology.Polygon.Stokes.PrimitivePoint)
    {areaError totalError bound : InverseRootPolynomial.Coordinate} (totalNN : 0 ≤ totalError) (boundNN :
      0 ≤ bound)
    (areas : ∀ position, Gaussian.Norm.Basic.normSq
      (Path.PairedIncrementArea.area (physical position) -
        (Sampled.parentPrepared
          sample comparisons outer position).weighted.source.area) ≤ areaError)
    (errors : ∀ position, Bounded ((Path.PairedIncrementArea.total (physical
      position)).sub
      (Path.ConjugatePathReadback.conjugateDiagonal
        (Sampled.parentPrepared
          sample comparisons outer position).weighted.source.total)) totalError)
    (leftBound : ∀ position, Bounded (Path.PairedIncrementArea.total
      (physical position)) bound)
    (rightBound : ∀ position, Bounded
      (Path.ConjugatePathReadback.conjugateDiagonal
      (Sampled.parentPrepared sample
        comparisons outer position).weighted.source.total) bound) :
    Gaussian.Norm.Basic.normSq
      (Path.PairedIncrementArea.area (List.ofFn physical).flatten -
        sample.occurrenceSourceArea comparisons outer) ≤
      2 * (((ParentIndices.occurrenceAt prepared.occurrences
        outer).compared.entered.cache.parents.length : InverseRootPolynomial.Coordinate)^2 * areaError +
        16 * ((ParentIndices.occurrenceAt prepared.occurrences
          outer).compared.entered.cache.parents.length : InverseRootPolynomial.Coordinate)^4 * totalError
          * bound) := by
  have estimate := Path.ConjugateBlockComparison.conjugate_blocks_area_difference_bound
    (List.ofFn (fun position => (physical position,
      (Sampled.parentPrepared sample
        comparisons outer position).weighted.values.map Prod.fst))) totalNN boundNN
    (by
      intro pair member
      obtain ⟨position, rfl⟩ := Data.List.OfFn.Basic.mem_ofFn.mp member
      rw [← (Sampled.parentPrepared
        sample comparisons outer position).weighted.source.area_eq]
      exact areas position)
    (by
      intro pair member
      obtain ⟨position, rfl⟩ := Data.List.OfFn.Basic.mem_ofFn.mp member
      rw [← (Sampled.parentPrepared
        sample comparisons outer position).weighted.source.total_eq]
      exact errors position)
    (by
      intro pair member
      obtain ⟨position, rfl⟩ := Data.List.OfFn.Basic.mem_ofFn.mp member
      exact leftBound position)
    (by
      intro pair member
      obtain ⟨position, rfl⟩ := Data.List.OfFn.Basic.mem_ofFn.mp member
      rw [← (Sampled.parentPrepared
        sample comparisons outer position).weighted.source.total_eq]
      exact rightBound position)
  rw [List.OfFn.Basic.map_ofFn, List.OfFn.Basic.map_ofFn, List.OfFn.Basic.length_ofFn] at estimate
  exact estimate

variable {faceIndex : Nat}
  (data : FragmentQueries.RowData
    (ParentIndices.occurrenceAt prepared.occurrences outer) faceIndex)
  (ordered : SourceOrderedRuns.ParentOrderedRuns retained inputs outer
    data coefficients)

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Connection.CommonBasisRequest
/-- Uniform paid run budgets control the complete forward occurrence polygon. -/
theorem ordered_forward_source_area_bound
    (chains : ∀ run ∈ ordered.runs, SourceChains.SourceChain
      run.fragments 0 1)
    {areaError totalError bound : InverseRootPolynomial.Coordinate} (totalNN : 0 ≤ totalError) (boundNN :
      0 ≤ bound)
    (areaPaid : ∀ position,
      (Sampled.selectedRun sample
      comparisons outer data (ordered.runAt position)
      (chains _ (ordered.runAt_mem position))).error * (Readings.PreparedObservationCoercivity.coefficientNormSq
        coefficients) ^ 2 ≤ areaError)
    (totalPaid : ∀ position,
      (Sampled.selectedRun sample
      comparisons outer data (ordered.runAt position)
      (chains _ (ordered.runAt_mem position))).totalError * Readings.PreparedObservationCoercivity.coefficientNormSq
        coefficients ≤ totalError)
    (physicalPaid : ∀ position, 2 *
      ((Sampled.selectedRun sample
      comparisons outer data (ordered.runAt position)
      (chains _ (ordered.runAt_mem position))).totalError +
        primitiveSlope
          (ParentInputs.parentInput retained inputs outer
          position).sources) * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients ≤ bound)
    (sourcePaid : ∀ position,
      primitiveSlope
      (ParentInputs.parentInput retained inputs outer
      position).sources *
      Readings.PreparedObservationCoercivity.coefficientNormSq coefficients ≤ bound) :
    Gaussian.Norm.Basic.normSq (Path.PairedIncrementArea.area (List.ofFn ordered.physical).flatten -
      sample.occurrenceSourceArea comparisons outer) ≤
      2 * (((ParentIndices.occurrenceAt prepared.occurrences
        outer).compared.entered.cache.parents.length : InverseRootPolynomial.Coordinate)^2 * areaError +
        16 * ((ParentIndices.occurrenceAt prepared.occurrences
          outer).compared.entered.cache.parents.length : InverseRootPolynomial.Coordinate)^4 *
          totalError * bound) := by
  apply sample.occurrence_physical_source_area_bound comparisons outer ordered.physical totalNN boundNN
  · intro position
    exact
      (Sampled.ordered_forward_area
      sample comparisons outer data ordered position chains).trans (areaPaid position)
  · intro position
    have estimate :=
      Sampled.ordered_forward_total
      sample comparisons outer data ordered position chains
    exact ⟨estimate.1.trans (totalPaid position), estimate.2.trans (totalPaid position)⟩
  · intro position
    have estimate :=
      Sampled.ordered_forward_bounded
      sample comparisons outer data ordered position chains
    exact ⟨estimate.1.trans (physicalPaid position), estimate.2.trans (physicalPaid position)⟩
  · intro position
    have estimate :=
      Sampled.ordered_source_bounded
      sample comparisons outer position
    exact ⟨estimate.1.trans (sourcePaid position), estimate.2.trans (sourcePaid position)⟩

/-- Uniform paid run budgets control the complete reverse occurrence polygon. -/
theorem ordered_reverse_source_area_bound
    (chains : ∀ run ∈ ordered.runs,
      ReverseSourceChains.ReverseSourceChain run.fragments 1 0)
    {areaError totalError bound : InverseRootPolynomial.Coordinate} (totalNN : 0 ≤ totalError) (boundNN :
      0 ≤ bound)
    (areaPaid : ∀ position,
      (Sampled.selectedReverseRun
      sample comparisons outer data (ordered.runAt position)
      (chains _ (ordered.runAt_mem position))).error * (Readings.PreparedObservationCoercivity.coefficientNormSq
        coefficients) ^ 2 ≤ areaError)
    (totalPaid : ∀ position,
      (Sampled.selectedReverseRun
      sample comparisons outer data (ordered.runAt position)
      (chains _ (ordered.runAt_mem position))).totalError * Readings.PreparedObservationCoercivity.coefficientNormSq
        coefficients ≤ totalError)
    (physicalPaid : ∀ position, 2 *
      ((Sampled.selectedReverseRun
      sample comparisons outer data (ordered.runAt position)
      (chains _ (ordered.runAt_mem position))).totalError +
        primitiveSlope
          (ParentInputs.parentInput retained inputs outer
          position).sources) * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients ≤ bound)
    (sourcePaid : ∀ position,
      primitiveSlope
      (ParentInputs.parentInput retained inputs outer
      position).sources *
      Readings.PreparedObservationCoercivity.coefficientNormSq coefficients ≤ bound) :
    Gaussian.Norm.Basic.normSq (Path.PairedIncrementArea.area (List.ofFn (fun position =>
      Path.PairedAreaReversal.reverseIncrements (ordered.physical position))).flatten -
      sample.occurrenceSourceArea comparisons outer) ≤
      2 * (((ParentIndices.occurrenceAt prepared.occurrences
        outer).compared.entered.cache.parents.length : InverseRootPolynomial.Coordinate)^2 * areaError +
        16 * ((ParentIndices.occurrenceAt prepared.occurrences
          outer).compared.entered.cache.parents.length : InverseRootPolynomial.Coordinate)^4 *
          totalError * bound) := by
  apply sample.occurrence_physical_source_area_bound comparisons outer (fun position =>
    Path.PairedAreaReversal.reverseIncrements (ordered.physical position)) totalNN boundNN
  · intro position
    exact
      (Sampled.ordered_reverse_area
      sample comparisons outer data ordered position chains).trans (areaPaid position)
  · intro position
    have estimate :=
      Sampled.ordered_reverse_total
      sample comparisons outer data ordered position chains
    exact ⟨estimate.1.trans (totalPaid position), estimate.2.trans (totalPaid position)⟩
  · intro position
    have estimate :=
      Sampled.ordered_reverse_bounded
      sample comparisons outer data ordered position chains
    exact ⟨estimate.1.trans (physicalPaid position), estimate.2.trans (physicalPaid position)⟩
  · intro position
    have estimate :=
      Sampled.ordered_source_bounded
      sample comparisons outer position
    exact ⟨estimate.1.trans (sourcePaid position), estimate.2.trans (sourcePaid position)⟩

end Sampled
end CommonBasisRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Connection

end
