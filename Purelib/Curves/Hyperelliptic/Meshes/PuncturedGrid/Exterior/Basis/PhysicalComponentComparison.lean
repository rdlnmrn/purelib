module

import Purelib.Data.Gaussian.Norm.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentPlans
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Connection
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Preparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CommonPreparedComparison
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CommonSourceArea
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Integration.Path.ConjugateBlockComparison
public import Purelib.Integration.Path.ConjugatePathReadback
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OccurrenceSourcePaths
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentJoins
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OccurrenceComparison
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Integration.Budget.Trace.Family
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Periods.PreparedGridPeriodPrograms
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedGridRootClosure
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OccurrenceTotals
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentIndices
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentPrepared
public import Purelib.Integration.Budget.Path.Aggregation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonArcRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonDepthRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.NumericalSelection
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedAreaRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedSelection
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedWeightedPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentInputs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Geometry.Path.Gaussian.IncrementArea
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.HierarchicalTargets
import Purelib.Tactic.Ring
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PreparedPhysicalRuns
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SourceMagnitude
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PreparedPhysicalBounds
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalRunEntries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalRunBank

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Curves
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentPrepared.CommonBasisRequest.Sampled
  (parentPrepared)
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds.PrimitivePoint (Bounded)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_nonneg_direct mul_le_mul_of_nonneg_right_direct)

open Purelib.Data

open Purelib.Geometry

open Purelib.Integration

open Purelib.Curves.Hyperelliptic

public section

/-! Compare the entire physical component with its common source bank, retaining occurrence joins. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OccurrenceAssembly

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
  {readings : Charts.Reciprocal.Disk.Basis.CommonParentPlans.Readings retained.anchors retained.sources
    request.schedule.bank plans inputs stage}

variable {fans : Connection.CommonBasisRequest.FanPreparation request
  plans inputs readings energyFloor}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

namespace Sampled

/-- Assemble the physical/source comparisons on the retained occurrence order.
The endpoint hypotheses pay all inter-occurrence wedges in the complete polygon. -/
theorem occurrences_source_area_bound (sample :
  Connection.CommonBasisRequest.Sampled fans coefficients radialDepth)
    (comparisons :
      CommonPreparedComparison.CommonBasisRequest.Sampled.PreparedComparisons
      sample) (periodStage : Nat)
    (physical : Fin prepared.occurrences.length → List Topology.Polygon.Stokes.PrimitivePoint)
    {areaError totalError bound : InverseRootPolynomial.Coordinate} (totalNN : 0 ≤ totalError) (boundNN :
      0 ≤ bound)
    (areas : ∀ position, Gaussian.Norm.Basic.normSq
      (Path.PairedIncrementArea.area (physical position) -
        sample.occurrenceSourceArea comparisons position) ≤ areaError)
    (errors : ∀ position, Bounded ((Path.PairedIncrementArea.total (physical
      position)).sub
      (Path.ConjugatePathReadback.conjugateDiagonal
        (sample.occurrenceSourceTotal comparisons position))) totalError)
    (leftBound : ∀ position, Bounded (Path.PairedIncrementArea.total
      (physical position)) bound)
    (rightBound : ∀ position, Bounded
      (Path.ConjugatePathReadback.conjugateDiagonal
      (sample.occurrenceSourceTotal comparisons position)) bound) :
    Gaussian.Norm.Basic.normSq
      (Path.PairedIncrementArea.area (List.ofFn physical).flatten -
        CommonSourceArea.CommonBasisRequest.Sampled.sourceAreaAt sample
          comparisons periodStage) ≤
      2 * ((prepared.occurrences.length : InverseRootPolynomial.Coordinate)^2 * areaError +
        16 * (prepared.occurrences.length : InverseRootPolynomial.Coordinate)^4 * totalError * bound) :=
          by
  have estimate := Path.ConjugateBlockComparison.conjugate_blocks_area_difference_bound
    (List.ofFn (fun position => (physical position,
      sample.occurrenceSourcePath comparisons position))) totalNN boundNN
    (by
      intro pair member
      obtain ⟨position, rfl⟩ := Data.List.OfFn.Basic.mem_ofFn.mp member
      exact areas position)
    (by
      intro pair member
      obtain ⟨position, rfl⟩ := Data.List.OfFn.Basic.mem_ofFn.mp member
      exact errors position)
    (by
      intro pair member
      obtain ⟨position, rfl⟩ := Data.List.OfFn.Basic.mem_ofFn.mp member
      exact leftBound position)
    (by
      intro pair member
      obtain ⟨position, rfl⟩ := Data.List.OfFn.Basic.mem_ofFn.mp member
      exact rightBound position)
  rw [List.OfFn.Basic.map_ofFn, List.OfFn.Basic.map_ofFn, List.OfFn.Basic.length_ofFn] at estimate
  rw [sample.sourceAreaAt_eq_occurrences comparisons periodStage]
  exact estimate

end Sampled
end CommonBasisRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OccurrenceAssembly

end

open Purelib.Data.Gaussian

open Purelib.Algebra.FiniteSum.Rational

open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib.Integration

open Purelib.Curves.Hyperelliptic

public section

/-! Pay the occurrence and component comparisons with explicit homogeneous requests. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedAggregation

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
  {readings : Charts.Reciprocal.Disk.Basis.CommonParentPlans.Readings retained.anchors retained.sources
    request.schedule.bank plans inputs stage}

variable {fans : Connection.CommonBasisRequest.FanPreparation request
  plans inputs readings energyFloor}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

namespace Sampled

open Purelib.Integration.Budget.Path.Aggregation (aggregationTolerance aggregationTolerance_positive
  aggregationTolerance_area_scaled aggregationTolerance_total_scaled)

open Purelib.Data.Rat.Fraction.Compatibility

variable (sample : Connection.CommonBasisRequest.Sampled fans
  coefficients radialDepth) (comparisons :
  CommonPreparedComparison.CommonBasisRequest.Sampled.PreparedComparisons
  sample)

/-- A single positive local tolerance pays the complete occurrence area,
including its joining polygon, for every coefficient vector. -/
theorem occurrence_area_requested (outer : Fin prepared.occurrences.length)
    (physical : Fin (ParentIndices.occurrenceAt prepared.occurrences
      outer).compared.entered.cache.parents.length → List Topology.Polygon.Stokes.PrimitivePoint)
    {bound requested : InverseRootPolynomial.Coordinate} (boundNN : 0 ≤ bound) (positive : 0 < requested)
    (areas : ∀ position, Norm.Basic.normSq (Path.PairedIncrementArea.area (physical position) -
      (parentPrepared sample
      comparisons outer position).weighted.source.area) ≤
      Budget.Path.Aggregation.aggregationTolerance
        (ParentIndices.occurrenceAt prepared.occurrences
        outer).compared.entered.cache.parents.length bound requested *
        (Readings.PreparedObservationCoercivity.coefficientNormSq coefficients) ^ 2)
    (errors : ∀ position, PrimitivePoint.Bounded ((Path.PairedIncrementArea.total (physical
      position)).sub
      (Path.ConjugatePathReadback.conjugateDiagonal
        ((parentPrepared
        sample comparisons outer position).weighted.source.total)))
        (Budget.Path.Aggregation.aggregationTolerance
          (ParentIndices.occurrenceAt prepared.occurrences
          outer).compared.entered.cache.parents.length bound requested *
          Readings.PreparedObservationCoercivity.coefficientNormSq coefficients))
    (leftBound : ∀ position, PrimitivePoint.Bounded (Path.PairedIncrementArea.total
      (physical position)) (bound * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients))
    (rightBound : ∀ position, PrimitivePoint.Bounded
      (Path.ConjugatePathReadback.conjugateDiagonal
      ((parentPrepared
      sample comparisons outer position).weighted.source.total))
      (bound * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients)) :
    Norm.Basic.normSq (Path.PairedIncrementArea.area (List.ofFn physical).flatten -
      sample.occurrenceSourceArea comparisons outer) ≤ requested *
      (Readings.PreparedObservationCoercivity.coefficientNormSq coefficients)^2 := open Rat in by
  have estimate :=
    Connection.CommonBasisRequest.Sampled.occurrence_physical_source_area_bound
    sample comparisons outer physical
    (mul_nonneg_direct (Budget.Path.Aggregation.aggregationTolerance_positive _ boundNN
      positive).le (Order.weight_sum_nonnegative _ (fun row =>
      Basic.Canonical.normSq_nonneg (coefficients row))))
    (mul_nonneg_direct boundNN (Order.weight_sum_nonnegative _ (fun
      row => Basic.Canonical.normSq_nonneg (coefficients row)))) areas errors leftBound rightBound
  exact estimate.trans (Budget.Path.Aggregation.aggregationTolerance_area_scaled _ boundNN positive
    (Readings.PreparedObservationCoercivity.coefficientNormSq coefficients))

/-- A single positive local tolerance pays the complete component area,
including its joining polygon, for every coefficient vector. -/
theorem component_area_requested (periodStage : Nat)
    (physical : Fin prepared.occurrences.length → List Topology.Polygon.Stokes.PrimitivePoint)
    {bound requested : InverseRootPolynomial.Coordinate} (boundNN : 0 ≤ bound) (positive : 0 < requested)
    (areas : ∀ position, Norm.Basic.normSq (Path.PairedIncrementArea.area (physical position) -
      sample.occurrenceSourceArea comparisons position) ≤
      Budget.Path.Aggregation.aggregationTolerance prepared.occurrences.length bound requested *
        (Readings.PreparedObservationCoercivity.coefficientNormSq coefficients) ^ 2)
    (errors : ∀ position, PrimitivePoint.Bounded ((Path.PairedIncrementArea.total (physical
      position)).sub
      (Path.ConjugatePathReadback.conjugateDiagonal (sample.occurrenceSourceTotal comparisons position)))
        (Budget.Path.Aggregation.aggregationTolerance prepared.occurrences.length bound requested *
          Readings.PreparedObservationCoercivity.coefficientNormSq coefficients))
    (leftBound : ∀ position, PrimitivePoint.Bounded (Path.PairedIncrementArea.total
      (physical position)) (bound * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients))
    (rightBound : ∀ position, PrimitivePoint.Bounded
      (Path.ConjugatePathReadback.conjugateDiagonal (sample.occurrenceSourceTotal comparisons position))
      (bound * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients)) :
    Norm.Basic.normSq (Path.PairedIncrementArea.area (List.ofFn physical).flatten -
      CommonSourceArea.CommonBasisRequest.Sampled.sourceAreaAt sample
      comparisons periodStage) ≤ requested * (Readings.PreparedObservationCoercivity.coefficientNormSq coefficients)^2
      := open Rat in by
  have estimate :=
    OccurrenceAssembly.CommonBasisRequest.Sampled.occurrences_source_area_bound
    sample comparisons periodStage physical
    (mul_nonneg_direct (Budget.Path.Aggregation.aggregationTolerance_positive _ boundNN
      positive).le (Order.weight_sum_nonnegative _ (fun row =>
      Basic.Canonical.normSq_nonneg (coefficients row))))
    (mul_nonneg_direct boundNN (Order.weight_sum_nonnegative _ (fun
      row => Basic.Canonical.normSq_nonneg (coefficients row)))) areas errors leftBound rightBound
  exact estimate.trans (Budget.Path.Aggregation.aggregationTolerance_area_scaled _ boundNN positive
    (Readings.PreparedObservationCoercivity.coefficientNormSq coefficients))

/-- Paying an occurrence's area tolerance also supplies the endpoint
accuracy required by the next assembly level. -/
theorem occurrence_total_requested (outer : Fin prepared.occurrences.length)
    (physical : Fin (ParentIndices.occurrenceAt prepared.occurrences
      outer).compared.entered.cache.parents.length → List Topology.Polygon.Stokes.PrimitivePoint)
    {bound requested : InverseRootPolynomial.Coordinate} (boundNN : 0 ≤ bound) (positive : 0 < requested)
    (errors : ∀ position, PrimitivePoint.Bounded ((Path.PairedIncrementArea.total (physical
      position)).sub
      (Path.ConjugatePathReadback.conjugateDiagonal
        (parentPrepared
        sample comparisons outer position).weighted.source.total))
        (Budget.Path.Aggregation.aggregationTolerance
          (ParentIndices.occurrenceAt prepared.occurrences
          outer).compared.entered.cache.parents.length
          bound requested * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients)) :
    PrimitivePoint.Bounded ((Path.PairedIncrementArea.total (List.ofFn
      physical).flatten).sub
      (Path.ConjugatePathReadback.conjugateDiagonal (sample.occurrenceSourceTotal comparisons outer)))
        (requested * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients) := open Rat in by
  have estimate :=
    Connection.CommonBasisRequest.Sampled.occurrence_total_error
    sample comparisons outer physical
    (mul_nonneg_direct (Budget.Path.Aggregation.aggregationTolerance_positive _ boundNN
      positive).le (Order.weight_sum_nonnegative _ (fun row =>
      Basic.Canonical.normSq_nonneg (coefficients row)))) errors
  have paid := Budget.Path.Aggregation.aggregationTolerance_total_scaled
    (ParentIndices.occurrenceAt prepared.occurrences
      outer).compared.entered.cache.parents.length
    boundNN positive (Order.weight_sum_nonnegative _ (fun row =>
      Basic.Canonical.normSq_nonneg (coefficients row)))
  exact ⟨estimate.1.trans paid, estimate.2.trans paid⟩

end Sampled
end CommonBasisRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedAggregation

end

open Purelib.Data.Rat.Fraction.Order

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib.Integration

open Purelib.Curves.Hyperelliptic

public section

/-! Compute the two-level parent/occurrence request before taking physical samples. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.HierarchicalRequest

open Purelib

open Purelib.Data.Rat

open Purelib.Approximation.InverseRootPolynomial (Coordinate)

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
  {target coefficientTarget : Coordinate} {coverFloor floor index minimum stage
    energyFloor radialDepth : Nat}
  {box : Rational.Box} {capSample : Charts.Reciprocal.Cap.Primitives.Sample cap
    differential index box}
  {polynomials : CapBasisEnergy.RegularBasisPolynomials cap index box}

namespace CommonBasisRequest

variable {request : Preparation.CommonBasisRequest retained basis
  target coefficientTarget coverFloor floor}
  {plans : request.Plans capSample polynomials minimum} {inputs : retained.Inputs index}
  {readings : Charts.Reciprocal.Disk.Basis.CommonParentPlans.Readings retained.anchors retained.sources
    request.schedule.bank plans inputs stage}

variable {fans : Connection.CommonBasisRequest.FanPreparation request
  plans inputs readings energyFloor}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

namespace Sampled

open Purelib.Integration.Budget.Path.Aggregation (aggregationTolerance aggregationTolerance_positive
  aggregationTolerance_area_scaled aggregationTolerance_total_scaled)

open Purelib.Data.Rat.Fraction.Compatibility

variable (sample : Connection.CommonBasisRequest.Sampled fans
  coefficients radialDepth) (comparisons :
  CommonPreparedComparison.CommonBasisRequest.Sampled.PreparedComparisons
  sample)

/-- Instantiate this with the source-ordered physical runs. The computed parent
target pays internal areas, cross-parent joins, and cross-occurrence joins. -/
theorem hierarchical_area_requested (periodStage : Nat)
    (physical : (outer : Fin prepared.occurrences.length) →
      Fin (ParentIndices.occurrenceAt prepared.occurrences
        outer).compared.entered.cache.parents.length → List Topology.Polygon.Stokes.PrimitivePoint)
    {parentBound requested : Coordinate} (boundNN : 0 ≤ parentBound) (positive : 0 <
      requested)
    (areas : ∀ outer position, Gaussian.Norm.Basic.normSq (Path.PairedIncrementArea.area (physical outer
      position) -
      (parentPrepared sample
        comparisons outer position).weighted.source.area) ≤
        Sampled.parentTarget
          prepared outer parentBound requested * (Readings.PreparedObservationCoercivity.coefficientNormSq
          coefficients) ^ 2)
    (errors : ∀ outer position, Bounded ((Path.PairedIncrementArea.total
      (physical outer position)).sub
      (Path.ConjugatePathReadback.conjugateDiagonal
        (parentPrepared
        sample comparisons outer position).weighted.source.total))
        (Sampled.parentTarget
          prepared outer parentBound requested * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients))
    (leftBound : ∀ outer position, Bounded (Path.PairedIncrementArea.total
      (physical outer position))
      (parentBound * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients))
    (rightBound : ∀ outer position, Bounded
      (Path.ConjugatePathReadback.conjugateDiagonal
      (parentPrepared sample
        comparisons outer position).weighted.source.total)
        (parentBound * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients)) :
    Gaussian.Norm.Basic.normSq (Path.PairedIncrementArea.area (List.ofFn (fun outer => (List.ofFn (physical
      outer)).flatten)).flatten -
      CommonSourceArea.CommonBasisRequest.Sampled.sourceAreaAt sample
        comparisons periodStage) ≤ requested * (Readings.PreparedObservationCoercivity.coefficientNormSq coefficients)^2
        := open Algebra in open Rat in by
  have massNN : 0 ≤ Readings.PreparedObservationCoercivity.coefficientNormSq coefficients :=
    FiniteSum.Fin.sumFin_zero.symm.trans_le
    (FiniteSum.Rational.Order.Positivity.sumFin_mono (fun _ : Fin genus => (0 :
      Coordinate)) _
      (fun row => Gaussian.Basic.Canonical.normSq_nonneg (coefficients row)))
  apply
    RequestedAggregation.CommonBasisRequest.Sampled.component_area_requested
    sample comparisons periodStage
    (fun outer => (List.ofFn (physical outer)).flatten)
      (componentMagnitude_nonnegative
      boundNN) positive
  · intro outer
    exact
      RequestedAggregation.CommonBasisRequest.Sampled.occurrence_area_requested
      sample comparisons outer (physical outer) boundNN

        (occurrenceTarget_positive
        boundNN positive) (areas outer) (errors outer) (leftBound outer) (rightBound outer)
  · intro outer
    exact
      RequestedAggregation.CommonBasisRequest.Sampled.occurrence_total_requested
      sample comparisons outer (physical outer) boundNN

        (occurrenceTarget_positive
        boundNN positive) (errors outer)
  · intro outer
    have estimate :=
      Connection.CommonBasisRequest.Sampled.occurrence_physical_total_bound
      outer (physical outer)
      (mul_nonneg_direct boundNN massNN) (leftBound outer)
    have paid := mul_le_mul_of_nonneg_right_direct
      (occurrenceMagnitude_le
      outer boundNN) massNN
    have rearrange : ((ParentIndices.occurrenceAt prepared.occurrences
      outer).compared.entered.cache.parents.length : Coordinate)^2 *
        (parentBound * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients) =
      (((ParentIndices.occurrenceAt prepared.occurrences
        outer).compared.entered.cache.parents.length : Coordinate)^2 * parentBound)
        *
        Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := by ring1
    exact ⟨estimate.1.trans (rearrange.trans_le paid), estimate.2.trans (rearrange.trans_le paid)⟩
  · intro outer
    have estimate := sample.occurrence_source_total_bound comparisons outer
      (mul_nonneg_direct boundNN massNN) (rightBound outer)
    have paid := mul_le_mul_of_nonneg_right_direct
      (occurrenceMagnitude_le
      outer boundNN) massNN
    have rearrange : ((ParentIndices.occurrenceAt prepared.occurrences
      outer).compared.entered.cache.parents.length : Coordinate)^2 *
        (parentBound * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients) =
      (((ParentIndices.occurrenceAt prepared.occurrences
        outer).compared.entered.cache.parents.length : Coordinate)^2 * parentBound)
        *
        Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := by ring1
    exact ⟨estimate.1.trans (rearrange.trans_le paid), estimate.2.trans (rearrange.trans_le paid)⟩

end Sampled
end CommonBasisRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.HierarchicalRequest

end

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib.Integration

open Purelib.Curves.Hyperelliptic

public section

/-! Pay the component comparison using certified physical runs on the same prepared sources. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalComponentComparison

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
  {readings : Charts.Reciprocal.Disk.Basis.CommonParentPlans.Readings retained.anchors retained.sources
    request.schedule.bank plans inputs stage}

variable {fans : Connection.CommonBasisRequest.FanPreparation request
  plans inputs readings energyFloor}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

namespace Sampled

open Purelib.Topology.Polygon.Stokes (PrimitivePoint)

open Purelib.Data.Rat.Fraction.Compatibility

variable (sample : Connection.CommonBasisRequest.Sampled fans
  coefficients radialDepth) (comparisons :
  CommonPreparedComparison.CommonBasisRequest.Sampled.PreparedComparisons
  sample)
  {faceIndex : Nat} (banks : PhysicalRunEntries
    retained inputs coefficients faceIndex)

/-- Source-oriented paths are read directly from the retained occurrence banks. -/
@[expose] def physicalPaths (outer : Fin prepared.occurrences.length)
    (position : Fin (ParentIndices.occurrenceAt prepared.occurrences
      outer).compared.entered.cache.parents.length) : List PrimitivePoint :=
  (banks.get outer).bank.physical position

/-- Every certificate retains the exact prepared source and physical path of
its occurrence and parent, at the computed homogeneous parent target. -/
@[expose] def PreparedPhysicalRows (magnitude requested : InverseRootPolynomial.Coordinate) :=
  Vector.DependentVector (fun outer : Fin prepared.occurrences.length =>
    Vector.DependentVector (fun position : Fin
      (ParentIndices.occurrenceAt prepared.occurrences
      outer).compared.entered.cache.parents.length =>
      PreparedPhysicalRuns.PhysicalRunBank.PreparedRun (banks.get
        outer).bank position
        (parentPrepared
        sample comparisons outer position)
        (HierarchicalRequest.CommonBasisRequest.Sampled.parentTarget
          prepared outer magnitude requested)))

variable {magnitude requested : InverseRootPolynomial.Coordinate}
  (magnitudeEq : magnitude =
    SourceMagnitude.CommonBasisRequest.Sampled.parentMagnitude
    retained inputs)
  (positive : 0 < requested) (runs :
    PreparedPhysicalRows
    sample comparisons banks magnitude requested)

include magnitudeEq positive runs

/-- The retained parent certificates pay both levels of joining terms in the
same component source-area expression consumed by the surface lower bound. -/
theorem physical_area_requested (periodStage : Nat) :
    Gaussian.Norm.Basic.normSq (Path.PairedIncrementArea.area
      (List.ofFn (fun outer => (List.ofFn
        (physicalPaths
        banks outer)).flatten)).flatten -
      CommonSourceArea.CommonBasisRequest.Sampled.sourceAreaAt sample
        comparisons periodStage) ≤ requested * (Readings.PreparedObservationCoercivity.coefficientNormSq coefficients)^2
        := open Algebra in open Rat in by
  have magnitudeNN : 0 ≤ magnitude :=
    (SourceMagnitude.CommonBasisRequest.Sampled.parentMagnitude_nonnegative
    retained inputs).trans_eq magnitudeEq.symm
  have massNN : 0 ≤ Readings.PreparedObservationCoercivity.coefficientNormSq coefficients :=
    FiniteSum.Fin.sumFin_zero.symm.trans_le
    (FiniteSum.Rational.Order.Positivity.sumFin_mono (fun _ : Fin genus => (0 :
      InverseRootPolynomial.Coordinate)) _
      (fun row => Gaussian.Basic.Canonical.normSq_nonneg (coefficients row)))
  apply
    HierarchicalRequest.CommonBasisRequest.Sampled.hierarchical_area_requested
    sample comparisons periodStage
    (physicalPaths
    banks) magnitudeNN positive
  · intro outer position
    exact
      PreparedPhysicalBounds.PhysicalRunBank.PreparedRun.area_requested
      ((runs.get outer).get position)
  · intro outer position
    exact
      PreparedPhysicalBounds.PhysicalRunBank.PreparedRun.total_requested
      ((runs.get outer).get position)
      (HierarchicalRequest.CommonBasisRequest.Sampled.parentTarget_positive
      outer magnitudeNN positive).le
  · intro outer position
    have bounded :=
      PreparedPhysicalBounds.PhysicalRunBank.PreparedRun.total_bounded_requested
      ((runs.get outer).get position)
      (HierarchicalRequest.CommonBasisRequest.Sampled.parentTarget_le_one
      outer magnitude requested)
    have paid := mul_le_mul_of_nonneg_right_direct
      ((SourceMagnitude.CommonBasisRequest.Sampled.runMagnitude_le
        retained inputs outer position).trans_eq magnitudeEq.symm) massNN
    exact ⟨bounded.1.trans paid, bounded.2.trans paid⟩
  · intro outer position
    have bounded :=
      SourceMagnitude.CommonBasisRequest.Sampled.source_uniform_bounded
      sample comparisons outer position
    have equal := congrArg (fun value : InverseRootPolynomial.Coordinate => value *
      Readings.PreparedObservationCoercivity.coefficientNormSq coefficients) magnitudeEq.symm
    exact ⟨bounded.1.trans_eq equal, bounded.2.trans_eq equal⟩

end Sampled
end CommonBasisRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalComponentComparison

end
