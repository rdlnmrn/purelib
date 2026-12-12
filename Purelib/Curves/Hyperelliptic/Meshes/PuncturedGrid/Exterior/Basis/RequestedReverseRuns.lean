module

import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedCommonRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentQueries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedFragments
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseSourceRuns
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseRunTotals
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Map
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedChildPairs
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedWeightedPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedOwners
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseSourceChains
import Purelib.Integration.Budget.Path.Capacity
import Purelib.Integration.Path.ConjugatePathReadback
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedRuns
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseRunBudget
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseRunWidths
import Init.Prelude
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentBlocks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.QuerySchedule
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedBlocks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseParameters
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceRunRefinement
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Path.Gaussian.IncrementArea

open Purelib.Data.Rat.Fraction.Order

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedFragments

open Purelib.Data.Rat

public section

/-! Pay complete-run endpoint errors from the existing fragment request. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseSourceRuns
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Coordinate Gaussian)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
  (SurfaceOccurrence)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations (BasisSourceCovers BasisSourceLocations)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover (BasisCommonCover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedCommonRequest (BasisPreparedCommonRequest)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples.BasisSourceLocations
  (PrimitiveBank)
open Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cover)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy (RegularBasisPolynomials)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentQueries (RowData)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentArea (traceDensity queryScale
  queryScale_nonnegative)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedFragments (OwnedFragment)

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks (FragmentAreaBudget maximum
  maximum_nonnegative le_maximum)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentBlocks (fragmentBlockError)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseSourceRuns (ReverseSourceRun)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting (recastCenteredEdge)
variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {differential other :
    Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    FaceDomainBank lifted.frames base.faces.regulars}
  {occurrence :
    SurfaceOccurrence
    regular domains differential}
  {parent : Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {count : Nat} {patch : PreparedPatch parent}
  {sourceData : Charts.Reciprocal.UniformReciprocalModels.Data patch count} {cover :
    Cover sourceData}
  {covers : BasisSourceCovers parent} {minimum
    floor index depth : Nat}
  {common : BasisCommonCover cover covers minimum}
  {areaAllowance sourceTarget coefficientTarget : Coordinate}
  {request : BasisPreparedCommonRequest
    regular common areaAllowance sourceTarget coefficientTarget floor}
  {box : Geometry.Rational.Box}
  {polynomials : RegularBasisPolynomials cap
    index box}
  {originals :
    PrimitiveBank
    covers index}
  {cells : BasisSourceLocations.SampleBank
    covers index}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_sub sumFin_congr sumFin_mul_right sumFin_zero)
open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Data.Gaussian.Norm.Basic (normSq_nonneg)
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationCoercivity (coefficientNormSq)

variable {acquired :
  BasisPreparedCommonRequest.Acquisition
  request polynomials originals cells coefficients depth}

open Purelib.Integration.Periods.CenteredBilinearPath (Sample)
open Purelib.Integration.Path.NoisyPathArea (LengthErrorBudget)
open Purelib.Integration.Path.ConjugateIncrementComparison (conjugateFirst conjugateFirst_error)

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentArea (parameterStep)

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks (maximum maximum_nonnegative
  le_maximum)

variable {faceIndex : Nat} {data :
  RowData occurrence faceIndex}

namespace ReverseSourceRun

/-- The existing local fragment tolerance also pays the whole-run endpoint error; no additional numerical acquisition is
required. -/
theorem totalError_lt (run : ReverseSourceRun acquired data) {bound target :
  Coordinate}
    (boundNN : 0 ≤ bound) (positive : 0 < target)
    (errors : ∀ fragment ∈ run.fragments,
      OwnedFragment.totalError (acquired := acquired) fragment ≤
        PairedFragmentBlocks.fragmentLocalTolerance run.fragments.length bound target) :
    run.totalError < target := by
  let tolerance := PairedFragmentBlocks.fragmentLocalTolerance run.fragments.length bound target
  have tolerancePos : 0 < tolerance :=
    PairedFragmentBlocks.fragmentLocalTolerance_positive _ boundNN positive
  have maxBound : PairedFragmentBlocks.maximum (OwnedFragment.totalError (acquired := acquired)) run.fragments ≤
    tolerance := by
    have general (fragments : List (OwnedFragment (originals := originals) (coefficients := coefficients)
      data))
        (bounded : ∀ fragment ∈ fragments, OwnedFragment.totalError (acquired := acquired) fragment ≤ tolerance) :
        PairedFragmentBlocks.maximum (OwnedFragment.totalError (acquired := acquired)) fragments ≤ tolerance := by
      induction fragments with
      | nil => exact tolerancePos.le
      | cons first rest ih =>
        exact Basic.max_le (bounded first List.mem_cons_self)
          (ih (fun fragment member => bounded fragment (List.mem_cons_of_mem _ member)))
    exact general run.fragments errors
  have squareNN := Arithmetic.sq_nonneg_direct (run.fragments.length : Coordinate)
  have crossNN : 0 ≤ 32 * (run.fragments.length : Coordinate)^4 * bound :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel)
      (Arithmetic.pow_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) 4)) boundNN
  have restPos : 0 < (run.fragments.length : Coordinate)^2 +
      32 * (run.fragments.length : Coordinate)^4 * bound + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.add_le_add_direct squareNN crossNN) (by decide)
  have denomPos : 0 < 2 * ((run.fragments.length : Coordinate)^2 +
      16 * (run.fragments.length : Coordinate)^4 * bound) + 1 := by
    have positive := Arithmetic.add_pos_of_nonneg_of_pos_direct squareNN restPos
    exact positive.trans_eq (by ring1)
  have paid : (2 * ((run.fragments.length : Coordinate)^2 +
      16 * (run.fragments.length : Coordinate)^4 * bound) + 1) * tolerance = target := by
    rw [Fraction.Field.mul_comm]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ denomPos.ne'
  have strict : (run.fragments.length : Coordinate)^2 * tolerance <
      (run.fragments.length : Coordinate)^2 * tolerance +
        ((run.fragments.length : Coordinate)^2 + 32 *
          (run.fragments.length : Coordinate)^4 * bound + 1) *
          tolerance := by
    have translated := Arithmetic.add_lt_add_left_direct
      (Arithmetic.mul_pos_direct restPos tolerancePos)
      ((run.fragments.length : Coordinate)^2 * tolerance)
    simpa only [-eq_self, -iff_self, AddZeroClass.add_zero] using translated
  have strictPaid : (run.fragments.length : Coordinate)^2 * tolerance < target :=
    strict.trans_eq ((show
      (run.fragments.length : Coordinate)^2 * tolerance +
        ((run.fragments.length : Coordinate)^2 + 32 * (run.fragments.length :
          Coordinate)^4 * bound + 1) * tolerance =
      (2 * ((run.fragments.length : Coordinate)^2 + 16 * (run.fragments.length :
        Coordinate)^4 * bound) + 1) * tolerance by ring1).trans paid)
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct maxBound squareNN).trans_lt strictPaid

end ReverseSourceRun
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseSourceRuns

end

open Purelib.Algebra

open Purelib.Algebra.FiniteSum.Rational

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedChildPairs.BasisPreparedCommonRequest

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedCommonRequest

open
  Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedWeightedPairs.BasisPreparedCommonRequest.Acquisition

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedFragments

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedBlocks

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedBlocks.BlockRequest

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseSourceRuns

open Purelib.Data.List

open Purelib.Data.Rat

open Purelib.Integration.Budget.Path

open Purelib.Integration.Path

open Purelib.Curves.Hyperelliptic.Readings

open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds

open Purelib.Topology.Polygon.Stokes

public section

/-! Prepare and certify complete requested common-source runs. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedRuns

open Purelib
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Coordinate Gaussian)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
  (SurfaceOccurrence)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations (BasisSourceCovers BasisSourceLocations)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover (BasisCommonCover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedCommonRequest (BasisPreparedCommonRequest)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples.BasisSourceLocations
  (PrimitiveBank)
open Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cover)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy (RegularBasisPolynomials)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentQueries (RowData)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentArea (traceDensity queryScale
  queryScale_nonnegative)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedFragments (OwnedFragment)

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks (FragmentAreaBudget maximum
  maximum_nonnegative le_maximum)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentBlocks (fragmentBlockError)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentArea (traceDensity queryScale)

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SourceRuns (SourceRun sourceRunRefinement)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SourceChains (SourceChain)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseSourceRuns (ReverseSourceRun)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseSourceChains (ReverseSourceChain)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting (recastCenteredEdge)
variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {differential other :
    Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    FaceDomainBank lifted.frames base.faces.regulars}
  {occurrence :
    SurfaceOccurrence
    regular domains differential}
  {parent : Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {count : Nat} {patch : PreparedPatch parent}
  {sourceData : Charts.Reciprocal.UniformReciprocalModels.Data patch count} {cover :
    Cover sourceData}
  {covers : Charts.Reciprocal.Disk.Basis.SourceLocations.BasisSourceCovers parent} {minimum floor
    index depth : Nat}
  {common : BasisCommonCover cover covers minimum}
  {areaAllowance sourceTarget coefficientTarget : Coordinate}
  {request : BasisPreparedCommonRequest regular
    common areaAllowance sourceTarget coefficientTarget floor}
  {box : Geometry.Rational.Box}
  {polynomials : RegularBasisPolynomials cap index
    box}
  {originals :
    PrimitiveBank covers
    index}
  {cells : BasisSourceLocations.SampleBank covers
    index}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_sub sumFin_congr sumFin_mul_right sumFin_zero)
open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Data.Gaussian.Norm.Basic (normSq_nonneg)
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationCoercivity (coefficientNormSq)

variable {acquired :
  BasisPreparedCommonRequest.Acquisition request
  polynomials originals cells coefficients depth}

open Purelib.Integration.Periods.CenteredBilinearPath (Sample)
open Purelib.Integration.Path.NoisyPathArea (LengthErrorBudget)
open Purelib.Integration.Path.ConjugateIncrementComparison (conjugateFirst conjugateFirst_error)

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentArea (parameterStep)

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks (maximum maximum_nonnegative
  le_maximum)

variable {faceIndex : Nat} {data : RowData
  occurrence faceIndex}

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks (FragmentAreaBudget)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentArea (parameterStep_nonnegative
  parameterSteps_total)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks (fragmentLocalTolerance
  fragmentLocalTolerance_positive)

/-- Keep the computed run error alongside the samples and its specification. Subsequent comparisons consume this cached
value and its paid certificate. -/
structure CertifiedReverseRun (acquired : BasisPreparedCommonRequest.Acquisition request polynomials originals cells
  coefficients depth)
    {faceIndex : Nat} (data : RowData occurrence faceIndex) (target : Coordinate)
      where
  /-- The actual descending physical source run retained by this acquisition. -/ run :
    ReverseSourceRun acquired data
  /-- The cached coefficient-independent area error of this reverse run. -/ error : Coordinate
  /-- The area-error cache equals the retained reverse run's original error. -/ error_eq : error = run.error
  /-- The retained reverse-run area error is strictly below the requested target. -/ paid : error < target
  /-- The cached displacement error of the same reverse run. -/ totalError : Coordinate
  /-- The displacement-error cache equals the original reverse run's total error. -/ totalError_eq : totalError =
    run.totalError
  /-- The retained displacement error is strictly below one quarter of the requested target. -/ totalPaid : totalError <
    target / 4

constructive_injectivity CertifiedReverseRun

namespace RunRequest
variable {fragmentCount runMinimum : Nat} {target : Coordinate}
  (selected : RunRequest occurrence covers
    fragmentCount target runMinimum)

/-- Assemble and certify the original reverse source run from paid fragments and a complete descending source chain.

The original count, source and face stages, reversed parameter widths and refinement depth pay both cached area and
displacement errors. -/
@[expose] def acquireReverse {vertices : Fin fragmentCount → Nat}
    (owners : selected.blocks.OwnerPreparation vertices)
    (fragments : List (BudgetedFragment (originals := originals) (coefficients := coefficients)
      selected.blocks data))
    (countLe : fragments.length ≤ fragmentCount)
    (chain : ReverseSourceChain (fragments.map BudgetedFragment.fragment) 1 0)
    (sourcePaid : selected.blocks.queries.sourceMinimum ≤ index) (facePaid : owners.faceIndex ≤ faceIndex)
    (widths : ∀ fragment ∈ fragments, fragment.fragment.reverseSourceWidth ≤ selected.refinement.width)
    (depthPaid : selected.refinement.depth ≤ common.depth + acquired.extraDepth) :
    CertifiedReverseRun acquired data target :=
      by
  let retained := fragments.map BudgetedFragment.fragment
  let run := ReverseSourceRun.ofChain (acquired := acquired) retained chain
  have blocks := owners.block_error (acquired := acquired) fragments countLe sourcePaid facePaid
  have widthLe : run.width ≤ selected.refinement.width := by
    apply ReverseSourceRun.ofChain_width_le retained chain selected.refinement.width_positive.le
    intro fragment member
    obtain ⟨certified, present, rfl⟩ := Map.mem_map.mp member
    exact widths certified present
  have totalPaid : run.totalError < target / 4 := by
    apply run.totalError_lt
      (bound := 2 * (1 + (BasisSourceCovers.primitiveSlope covers)))
      (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) (add_nonneg (by decide)
        (BasisSourceCovers.primitiveSlope_nonnegative covers)))
      selected.blocks.positive
    intro fragment member
    obtain ⟨certified, present, rfl⟩ := Map.mem_map.mp member
    have localBound := certified.fragment.totalError_paid (acquired := acquired) selected.blocks.budget
      certified.tolerance_le
      (selected.blocks.fragment_bounds (acquired := acquired) certified.fragment sourcePaid (owners.query_le.trans
        facePaid)).2
    have countRead : run.fragments.length ≤ fragmentCount := (Map.length_map ..).trans_le countLe
    have toleranceLe := Capacity.fragmentLocalTolerance_count_antitone countRead
      (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide : (0 : Coordinate) ≤ 2)
        (add_nonneg (by decide : (0 : Coordinate) ≤ 1)
          (BasisSourceCovers.primitiveSlope_nonnegative covers))) selected.blocks.positive.le
    exact localBound.trans ((Fraction.Order.Basic.min_le_right ..).trans toleranceLe)
  exact ⟨run, run.error, rfl, run.error_lt selected.refinement blocks.le widthLe depthPaid,
    run.totalError, rfl, totalPaid⟩

end RunRequest
namespace CertifiedReverseRun
variable {target : Coordinate}

/-- The descending physical area plus its exact original source area satisfies the certified homogeneous error bound. -/
theorem area_bound (certified :
  CertifiedReverseRun acquired data target)
    {pairs : Acquisition.ChildPairs acquired} (weighted : ChildPairs.Weighted pairs) :
    Data.Gaussian.Norm.Basic.normSq (PairedIncrementArea.area ((certified.run.fragments.map
      OwnedFragment.pair).map Prod.fst).flatten +
      weighted.source.area) ≤ certified.error * (PreparedObservationCoercivity.coefficientNormSq coefficients)^2 := by
  rw [certified.error_eq]
  exact certified.run.cached_source_area_bound weighted

/-- The descending physical area satisfies the requested homogeneous bound against the negative original source area. -/
theorem area_requested (certified :
  CertifiedReverseRun acquired data target)
    {pairs : Acquisition.ChildPairs acquired} (weighted : ChildPairs.Weighted pairs) :
    Data.Gaussian.Norm.Basic.normSq (PairedIncrementArea.area ((certified.run.fragments.map
      OwnedFragment.pair).map Prod.fst).flatten +
      weighted.source.area) ≤ target * (PreparedObservationCoercivity.coefficientNormSq coefficients)^2 :=
  (certified.area_bound weighted).trans (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct certified.paid.le
    (Fraction.Order.Arithmetic.sq_nonneg_direct _))

/-- The cached endpoint error is paid by the same request as the area error. -/
theorem total_requested (certified :
  CertifiedReverseRun acquired data target)
    {pairs : Acquisition.ChildPairs acquired} (weighted : ChildPairs.Weighted pairs) :
    PrimitivePoint.Bounded
      ((PairedIncrementArea.total
      ((certified.run.fragments.map OwnedFragment.pair).map Prod.fst).flatten).sub
        (PrimitivePoint.zero.sub (ConjugatePathReadback.conjugateDiagonal weighted.source.total)))
          ((target / 4) * PreparedObservationCoercivity.coefficientNormSq coefficients) := by
  have bounded := certified.run.cached_source_total_bound weighted
  rw [← certified.totalError_eq] at bounded
  have massNN : 0 ≤ PreparedObservationCoercivity.coefficientNormSq coefficients :=
    FiniteSum.Fin.sumFin_zero.symm.trans_le
    (Order.Positivity.sumFin_mono (fun _ : Fin genus => (0 : Coordinate)) _
      (fun row => Data.Gaussian.Basic.Canonical.normSq_nonneg (coefficients row)))
  have upper := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct certified.totalPaid.le massNN
  exact ⟨bounded.1.trans upper, bounded.2.trans upper⟩

end CertifiedReverseRun
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedRuns

end
