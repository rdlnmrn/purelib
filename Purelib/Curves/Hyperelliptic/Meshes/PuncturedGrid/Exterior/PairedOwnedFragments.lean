module
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentArea
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentQueries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedSourceReferences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
public import Purelib.Integration.Path.NoisyPathArea
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
import Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedOwnerRequest
import Purelib.Integration.Path.OwnedPathComparison
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedParentRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

open Purelib.Integration.Periods

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Topology.Surface.Boundary

open Purelib.Data.Rat.Fraction.Order

public section

open Purelib.Curves
open Purelib.Data
open Purelib.Geometry
open Purelib.Integration
open Purelib.Curves.Hyperelliptic
open Purelib

/-! Complete fragment areas with the fine trace's actual point owners.
Owner changes are paid by an automatically selected grid request, including
at repeated coordinates. The cached source samples remain unchanged. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedOwnedFragments

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentValues
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentArea

open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)

open Purelib.Data.Rat.Fraction.Compatibility
variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential other : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {occurrence :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceOccurrence
    regular domains differential} {target : InverseRootPolynomial.Coordinate} {minimum stage fine : Nat}
  {box otherBox : Rational.Box}
  {sample : Charts.Reciprocal.Cap.Primitives.Sample cap differential stage box}
  {otherSample : Charts.Reciprocal.Cap.Primitives.Sample cap other stage otherBox}
  {plan : PairedSourceReferences.PairedSourcePlan occurrence other target
    minimum}

/-- The actual first-differential point-owner readings at the selected original parent parameters. -/
@[expose] def FirstReadings (entry : PairedFragmentQueries.SourceEntry plan
  sample otherSample fine) {index count : Nat}
    (data : FirstData occurrence index) (parameters :
      Fin (count + 1) → InverseRootPolynomial.Coordinate) :=
  Readings.RectangularPointReadings.PointReadings data.anchors data.offsets (fun vertex => entry.plan.parent.edge.point
    (parameters vertex))

/-- The actual recast second-differential point-owner readings at those same parameters. -/
@[expose] def SecondReadings (entry : PairedFragmentQueries.SourceEntry plan
  sample otherSample fine) {index count : Nat}
    (data : SecondData occurrence other index)
      (parameters : Fin (count + 1) → InverseRootPolynomial.Coordinate) :=
  Readings.RectangularPointReadings.PointReadings data.anchors data.offsets (fun vertex => entry.plan.parent.edge.point
    (parameters vertex))

/-- Pair the two retained original point-owner values at one shared sample index. -/
@[expose] def ownedValues {entry : PairedFragmentQueries.SourceEntry plan
  sample otherSample fine} {index count : Nat}
    {data : FirstData occurrence index} {otherData :
      SecondData occurrence other index}
    {parameters : Fin (count + 1) → InverseRootPolynomial.Coordinate}
    (first : FirstReadings entry data parameters)
      (second : SecondReadings entry otherData
      parameters)
    (vertex : Fin (count + 1)) : PrimitivePoint := ⟨first.values vertex, second.values vertex⟩

/-- Bound the original owned increment error against both retained source increments.

The paid common owner stage and same-fragment query density retain the actual start and finish observations. -/
theorem owned_fragment_increment_error (evaluated :
  PairedSourceReferences.PairedSourcePlan.ParentEvaluation plan sample
  otherSample fine)
    (entry : PairedFragmentQueries.SourceEntry plan sample otherSample fine)
      (member : entry ∈ evaluated.retained)
    (piece : PairedFragmentQueries.Fragment entry) {index count : Nat}
    (data : FirstData occurrence index) (otherData :
      SecondData occurrence other index)
    (parameters : Fin (count + 1) → InverseRootPolynomial.Coordinate)
    (inside : ∀ vertex, piece.interval.lower ≤ parameters vertex ∧ parameters vertex ≤ piece.interval.upper)
    {tolerance : InverseRootPolynomial.Coordinate} (owners :
      PairedOwnerRequest.OwnerRequest occurrence other tolerance) (later :
      owners.index ≤ index)
    (first : FirstReadings entry data parameters)
      (second : SecondReadings entry otherData
      parameters)
    (start finish : Fin (count + 1)) :
    PrimitiveAreaBounds.PrimitivePoint.Bounded
      (((PairedOwnedFragments.ownedValues first second finish).sub
        (PairedOwnedFragments.ownedValues first second start)).sub
        ((PairedFragmentValues.sourceValues entry (parameters finish)).sub
          (PairedFragmentValues.sourceValues entry (parameters start))))
      (2 * (tolerance + PairedFragmentValues.queryDensity entry piece index
        * Gaussian.Norm.Basic.normSq
        (entry.plan.parent.edge.point (parameters finish) - entry.plan.parent.edge.point (parameters start)))) := open
          Rat in by
  have ownerError := Path.OwnedPathComparison.increment_difference
    (first := PairedOwnedFragments.ownedValues first second)
    (second := fun vertex => PairedFragmentValues.gridValues entry piece
      data otherData (parameters vertex))
    (fun vertex => ⟨by simpa only [PairedOwnedFragments.ownedValues,
        PairedFragmentValues.gridValues,
        PrimitivePoint.sub,
        Gaussian.Norm.Basic.normSq_eq_canonical, -eq_self, -iff_self] using
        (owners.first_bound later data first vertex piece.column piece.row
          (PairedFragmentArea.fragment_contains entry piece _ (inside
            vertex))),
      by simpa only [PairedOwnedFragments.ownedValues,
        PairedFragmentValues.gridValues,
        PrimitivePoint.sub,
        Gaussian.Norm.Basic.normSq_eq_canonical, -eq_self, -iff_self] using
        (owners.second_bound later otherData second vertex piece.column piece.row
          (PairedFragmentArea.fragment_contains entry piece _ (inside
            vertex)))⟩) start finish
  have queryError := PairedFragmentValues.paired_query_error evaluated entry
    member piece data otherData
    (parameters start) (parameters finish) (inside start) (inside finish)
  have scalar {a b c : InverseRootPolynomial.Gaussian} {error :
    InverseRootPolynomial.Coordinate}
      (owned : Gaussian.Basic.Canonical.normSq (a - b) ≤ tolerance) (source : Gaussian.Basic.Canonical.normSq (b - c) ≤
        error) :
      Gaussian.Basic.Canonical.normSq (a - c) ≤ 2 * (tolerance + error) := by
    rw [show a - c = (a - b) + (b - c) by ring1]
    have estimate := Gaussian.Norm.Bounds.normSq_add_le_two (a - b) (b - c)
    simp only [Gaussian.Norm.Basic.normSq_eq_canonical, -eq_self, -iff_self] at estimate
    exact estimate.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct owned source) (by decide))
  exact ⟨scalar ownerError.1 queryError.1, scalar ownerError.2 queryError.2⟩

/-- Bound the complete owned fragment area against its original cached source sample.

The retained length budget pays point-owner changes, while the same monotone fragment parameters pay the full
grid-to-source area error without a vertex-count factor. -/
theorem owned_fragment_area_bound (evaluated :
  PairedSourceReferences.PairedSourcePlan.ParentEvaluation plan sample
  otherSample fine)
    (entry : PairedFragmentQueries.SourceEntry plan sample otherSample fine)
      (member : entry ∈ evaluated.retained)
    (piece : PairedFragmentQueries.Fragment entry) {index count : Nat}
    (data : FirstData occurrence index) (otherData :
      SecondData occurrence other index)
    (parameters : Fin (count + 1) → InverseRootPolynomial.Coordinate)
    (inside : ∀ vertex, piece.interval.lower ≤ parameters vertex ∧ parameters vertex ≤ piece.interval.upper)
    (forward : Bool)
    (ordered : ∀ edge : Fin count, if forward then parameters edge.castSucc ≤ parameters edge.succ
      else parameters edge.succ ≤ parameters edge.castSucc)
    {allowance : InverseRootPolynomial.Coordinate} (budget : Path.NoisyPathArea.LengthErrorBudget count
      allowance)
    (owners : PairedOwnerRequest.OwnerRequest occurrence other
      budget.tolerance) (later : owners.index ≤ index)
    (first : FirstReadings entry data parameters)
      (second : SecondReadings entry otherData
      parameters)
    (owned : CenteredBilinearPath.Sample
      (PairedOwnedFragments.ownedValues first second))
    (source : CenteredBilinearPath.Sample (fun vertex =>
      PairedFragmentValues.sourceValues entry (parameters vertex))) :
    Gaussian.Norm.Basic.normSq (owned.centeredArea - source.centeredArea) ≤
      2 * (40 * budget.tolerance * (4 * PairedFragmentArea.traceDensity
        entry piece index + 3) *
        (PairedFragmentArea.parameterStep forward (parameters 0) (parameters
          (Fin.last count)) + allowance)^2 +
        40 * PairedFragmentArea.traceError entry piece index *
          PairedFragmentArea.traceDensity entry piece index *
          (PairedFragmentArea.parameterStep forward (parameters 0)
            (parameters (Fin.last count)))^2) := open Rat in by
  let fixed := CenteredBilinearPath.Sample.build (fun vertex =>
    PairedFragmentValues.gridValues entry piece data otherData (parameters
    vertex))
  have densityNonnegative : 0 ≤ PairedFragmentArea.traceDensity entry piece
    index :=
    Arithmetic.mul_nonneg_direct (by decide) (add_nonneg
      (Arithmetic.mul_nonneg_direct
        (PairedFragmentArea.queryDensity_nonnegative entry piece index)
        (Gaussian.Norm.Basic.normSq_nonneg (entry.plan.parent.edge.point 1 - entry.plan.parent.edge.point 0)))
          (PairedFragmentArea.sourceDensity_nonnegative entry))
  have ownerError := Path.OwnedPathComparison.LengthErrorBudget.reading_comparison budget owned fixed
    (fun edge : Fin count => PairedFragmentArea.parameterStep forward
      (parameters edge.castSucc) (parameters edge.succ))
    densityNonnegative (fun edge =>
      PairedFragmentArea.parameterStep_nonnegative forward _ _ (ordered
      edge))
    (fun vertex => show PrimitiveAreaBounds.PrimitivePoint.Bounded
      ((PairedOwnedFragments.ownedValues first second vertex).sub
      (PairedFragmentValues.gridValues entry piece data otherData
        (parameters vertex))) (budget.tolerance / 4) from
      ⟨by simpa only [PairedOwnedFragments.ownedValues,
          PairedFragmentValues.gridValues,
          PrimitivePoint.sub,
          Gaussian.Norm.Basic.normSq_eq_canonical, -eq_self, -iff_self] using
          (owners.first_bound later data first vertex piece.column piece.row
            (PairedFragmentArea.fragment_contains entry piece _ (inside
            vertex))),
        by simpa only [PairedOwnedFragments.ownedValues,
          PairedFragmentValues.gridValues,
          PrimitivePoint.sub,
          Gaussian.Norm.Basic.normSq_eq_canonical, -eq_self, -iff_self] using
          (owners.second_bound later otherData second vertex piece.column piece.row
            (PairedFragmentArea.fragment_contains entry piece _ (inside
            vertex)))⟩)
    (fun edge => by
      rw [PairedFragmentArea.parameterStep_sq]
      exact PairedFragmentArea.grid_increment_bound evaluated entry member
        piece data otherData _ _ (inside edge.castSucc) (inside edge.succ))
  rw [PairedFragmentArea.parameterSteps_total] at ownerError
  have sourceError := PairedFragmentArea.fragment_area_bound evaluated entry
    member piece data otherData parameters inside forward ordered fixed source
  have identity : owned.centeredArea - source.centeredArea =
      (owned.centeredArea - fixed.centeredArea) + (fixed.centeredArea - source.centeredArea) := by ring1
  rw [identity]
  exact (Gaussian.Norm.Bounds.normSq_add_le_two _ _).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct ownerError sourceError) (by decide))

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedOwnedFragments
