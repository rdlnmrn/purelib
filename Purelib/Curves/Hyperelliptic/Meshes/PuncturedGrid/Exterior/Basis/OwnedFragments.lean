module

import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveReadback
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedCommonRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentQueries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentArea
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Integration.Path.ConjugateIncrementComparison
public import Purelib.Integration.Path.NoisyPathArea
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Topology.Polygon.Stokes
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentArea
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest
import Purelib.Integration.Path.HomogeneousOwnedPathComparison
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.WeightedResampling
import Purelib.Integration.Path.DyadicConjugateIncrementComparison
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
public import Purelib.Integration.Path.CenteredPathIncrements

open Purelib.Integration.Periods

open Purelib.Integration.Rectangular

open Purelib.Approximation

open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Dense.Gaussian

section

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Integration

open Purelib

open Purelib.Curves.Hyperelliptic

@[expose] public section

/-! Keep actual point owners in the common-basis conjugate area comparison. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedArea
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Charts.Reciprocal.Disk.Basis.CommonPrimitiveReadback.BasisSourceLocations.PrimitiveBank

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentQueries (RowData gridValue)

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest (OwnedReadings
  ownedValue owned_value_bound)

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
    regular domains differential}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {count : Nat} {patch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent}
  {sourceData : Charts.Reciprocal.UniformReciprocalModels.Data patch count} {cover :
    Charts.Reciprocal.UniformReciprocalCover.Cover sourceData}
  {covers : SourceLocations.BasisSourceCovers parent} {minimum floor index
    depth : Nat}
  {common : CommonCover.BasisCommonCover cover covers minimum}
  {areaAllowance sourceTarget coefficientTarget : InverseRootPolynomial.Coordinate}
  {request : PreparedCommonRequest.BasisPreparedCommonRequest regular common
    areaAllowance sourceTarget coefficientTarget floor}
  {box : Rational.Box}
  {polynomials : CapBasisEnergy.RegularBasisPolynomials cap index box}
  {originals : CommonPrimitiveSamples.BasisSourceLocations.PrimitiveBank
    covers index}
  {cells : SourceLocations.BasisSourceLocations.SampleBank covers index}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

open Purelib.Data.Rat.Fraction.Compatibility

variable (acquired :
  PreparedCommonRequest.BasisPreparedCommonRequest.Acquisition request
  polynomials originals cells coefficients depth)
  (piece : RectangularSegmentSplitting.SegmentPiece occurrence.compared.entered.domain.geometry
    (parent.edge.point 0) (parent.edge.point 1))

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest in
/-- Owner changes and the complete grid/source comparison share one
coefficient vector and retain the full homogeneous area error. -/
theorem owned_conjugate_area_bound (member : parent ∈ occurrence.compared.entered.cache.parents)
    {faceIndex vertices : Nat} (data : RowData
      occurrence faceIndex)
    (parameters : Fin (vertices + 1) → InverseRootPolynomial.Coordinate)
    (inside : ∀ vertex, piece.interval.lower ≤ parameters vertex ∧ parameters vertex ≤ piece.interval.upper)
    (forward : Bool)
    (ordered : ∀ edge : Fin vertices, if forward then parameters edge.castSucc ≤ parameters edge.succ
      else parameters edge.succ ≤ parameters edge.castSucc)
    {allowance : InverseRootPolynomial.Coordinate} (budget : Path.NoisyPathArea.LengthErrorBudget vertices
      allowance)
    (owners : OwnerRequest occurrence budget.tolerance)
      (later : owners.index ≤ faceIndex)
    (readings : OwnedReadings data (fun vertex =>
      parent.edge.point (parameters vertex)))
    (owned : CenteredBilinearPath.Sample (fun vertex => Path.ConjugateIncrementComparison.conjugateFirst
      (⟨ownedValue readings coefficients vertex, ownedValue readings coefficients vertex⟩ :
        Topology.Polygon.Stokes.PrimitivePoint)))
    (source : CenteredBilinearPath.Sample (fun vertex => Path.ConjugateIncrementComparison.conjugateFirst
      (⟨value
        originals coefficients (parameters vertex),
        value
        originals coefficients (parameters vertex)⟩ : Topology.Polygon.Stokes.PrimitivePoint))) :
    Gaussian.Norm.Basic.normSq (owned.centeredArea - source.centeredArea) ≤
      2 * (40 * budget.tolerance * (4 * FragmentArea.traceDensity
        acquired piece faceIndex + 3) *
          (PairedFragmentArea.parameterStep forward (parameters 0)
            (parameters (Fin.last vertices)) + allowance)^2 +
        40 * (FragmentArea.queryScale acquired piece faceIndex *
          (occurrence.compared.entered.domain.geometry.box piece.column piece.row).diagonalSq) *
          FragmentArea.traceDensity acquired piece faceIndex *
          (PairedFragmentArea.parameterStep forward (parameters 0)
            (parameters (Fin.last vertices)))^2) *
        (Readings.PreparedObservationCoercivity.coefficientNormSq coefficients)^2 := open Algebra in by
  let fixed := CenteredBilinearPath.Sample.build (fun vertex => Path.ConjugateIncrementComparison.conjugateFirst
    (⟨gridValue (coefficients := coefficients) piece data (parameters vertex),
      FragmentQueries.gridValue (coefficients := coefficients) piece
        data (parameters vertex)⟩ : Topology.Polygon.Stokes.PrimitivePoint))
  have massNonnegative : 0 ≤ Readings.PreparedObservationCoercivity.coefficientNormSq coefficients :=
    FiniteSum.Fin.sumFin_zero.symm.trans_le
    (FiniteSum.Rational.Order.Positivity.sumFin_mono (fun _ : Fin genus => (0 :
      InverseRootPolynomial.Coordinate)) _ (fun row => Gaussian.Basic.Canonical.normSq_nonneg
      (coefficients row)))
  have movement : 0 ≤ parent.edge.pointMovement := Gaussian.Norm.Basic.normSq_nonneg _
  have densityNonnegative : 0 ≤ FragmentArea.traceDensity acquired
    piece faceIndex :=
    mul_nonneg_direct (by decide : (0 : InverseRootPolynomial.Coordinate) ≤ 2)
      (add_nonneg (mul_nonneg_direct
        (FragmentArea.queryScale_nonnegative acquired piece faceIndex)
        movement)
        (CommonPrimitiveBounds.BasisSourceCovers.primitiveSlope_nonnegative
          covers))
  have ownerError := Path.HomogeneousOwnedPathComparison.LengthErrorBudget.homogeneous_reading_comparison budget
    massNonnegative owned fixed
    (fun edge : Fin vertices => PairedFragmentArea.parameterStep forward
      (parameters edge.castSucc) (parameters edge.succ))
    densityNonnegative (fun edge =>
      PairedFragmentArea.parameterStep_nonnegative forward _ _ (ordered
      edge))
    (fun vertex => by
      apply Path.ConjugateIncrementComparison.conjugateFirst_error
      have contained : (occurrence.compared.entered.domain.geometry.box piece.column piece.row).Contains
          (parent.edge.point (parameters vertex)) :=
        (congrArg (occurrence.compared.entered.domain.geometry.box piece.column piece.row).Contains
          (Integration.PreparedParentSplitting.prepared_point_eq parent (parameters vertex))).mpr
          (piece.contains_query (parameters vertex) (inside vertex))
      have bound := OwnerRequest.owned_value_bound owners
        budget.tolerance_positive later data readings coefficients
        vertex piece.column piece.row contained
      change Fraction.Order.Basic.LessEqual _ _ at bound
      exact ⟨by
        change Fraction.Order.Basic.LessEqual _ _
        simp only [Gaussian.Norm.Basic.normSq_eq_canonical] at bound
        convert bound using 1; rfl,
        by
        change Fraction.Order.Basic.LessEqual _ _
        simp only [Gaussian.Norm.Basic.normSq_eq_canonical] at bound
        convert bound using 1; rfl⟩)
    (fun edge => by
      rw [PairedFragmentArea.parameterStep_sq]
      apply Path.ConjugateIncrementComparison.conjugateFirst_error
      have bound := FragmentArea.grid_increment_bound acquired piece
        member data _ _ (inside edge.castSucc) (inside edge.succ)
      change Fraction.Order.Basic.LessEqual _ _ at bound
      exact ⟨by
        change Fraction.Order.Basic.LessEqual _ _
        simpa only [Topology.Polygon.Stokes.PrimitivePoint.sub,
          Gaussian.Norm.Basic.normSq_eq_canonical] using bound,
        by
        change Fraction.Order.Basic.LessEqual _ _
        simpa only [Topology.Polygon.Stokes.PrimitivePoint.sub,
          Gaussian.Norm.Basic.normSq_eq_canonical] using bound⟩)
  rw [PairedFragmentArea.parameterSteps_total] at ownerError
  have sourceError := FragmentArea.conjugate_area_bound acquired piece
    member data parameters inside forward ordered fixed source
  rw [show owned.centeredArea - source.centeredArea =
    (owned.centeredArea - fixed.centeredArea) + (fixed.centeredArea - source.centeredArea) by ring1]
  exact (Gaussian.Norm.Bounds.normSq_add_le_two _ _).trans
    ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct ownerError
      sourceError)
      (by decide : (0 : InverseRootPolynomial.Coordinate) ≤ 2)).trans_eq (by ring1))

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedArea

end

section

section

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveReadback.BasisSourceLocations

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib

open Purelib.Curves.Hyperelliptic

@[expose] public section

/-! Endpoint discrepancies for composing the actual owned source fragments. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentEndpoints

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential other : Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {regular : Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {occurrence :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceOccurrence
    regular domains differential}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {count : Nat} {patch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent}
  {sourceData : UniformReciprocalModels.Data patch count} {cover :
    UniformReciprocalCover.Cover sourceData}
  {covers : Disk.Basis.SourceLocations.BasisSourceCovers parent} {minimum floor index
    depth : Nat}
  {common : Disk.Basis.CommonCover.BasisCommonCover cover covers minimum}
  {areaAllowance sourceTarget coefficientTarget : InverseRootPolynomial.Coordinate}
  {request : Disk.Basis.PreparedCommonRequest.BasisPreparedCommonRequest regular common
    areaAllowance sourceTarget coefficientTarget floor}
  {box : Rational.Box}
  {polynomials : CapBasisEnergy.RegularBasisPolynomials cap index box}
  {originals : Disk.Basis.CommonPrimitiveSamples.BasisSourceLocations.PrimitiveBank
    covers index}
  {cells : Disk.Basis.SourceLocations.BasisSourceLocations.SampleBank covers index}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

open Purelib.Data.Rat.Fraction.Compatibility

variable (acquired :
  Disk.Basis.PreparedCommonRequest.BasisPreparedCommonRequest.Acquisition request
  polynomials originals cells coefficients depth)
  (piece : RectangularSegmentSplitting.SegmentPiece occurrence.compared.entered.domain.geometry
    (parent.edge.point 0) (parent.edge.point 1))

/-- Bound one original coefficient-weighted point-owner reading against its containing cell's aligned value.

The paid positive owner tolerance and common stage retain the same coefficient vector and sample index. -/
private theorem owner_at {faceIndex vertices : Nat} (data :
  FragmentQueries.RowData occurrence faceIndex)
    (parameters : Fin (vertices + 1) → InverseRootPolynomial.Coordinate)
    (inside : ∀ vertex, piece.interval.lower ≤ parameters vertex ∧ parameters vertex ≤ piece.interval.upper)
    {tolerance : InverseRootPolynomial.Coordinate} (owners :
      OwnerRequest occurrence tolerance) (positive : 0 <
      tolerance)
    (later : owners.index ≤ faceIndex)
    (readings : OwnerRequest.OwnedReadings data (fun vertex =>
      parent.edge.point (parameters vertex))) (vertex : Fin (vertices + 1)) :
    Gaussian.Norm.Basic.normSq (OwnerRequest.ownedValue
      readings coefficients vertex - FragmentQueries.gridValue
      (coefficients := coefficients) piece data (parameters vertex)) ≤
      (tolerance / 4) * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := by
  have contained : (occurrence.compared.entered.domain.geometry.box piece.column piece.row).Contains
      (parent.edge.point (parameters vertex)) :=
    (congrArg (occurrence.compared.entered.domain.geometry.box piece.column piece.row).Contains
      (Integration.PreparedParentSplitting.prepared_point_eq parent (parameters vertex))).mpr
      (piece.contains_query (parameters vertex) (inside vertex))
  exact OwnerRequest.owned_value_bound owners positive later data
    readings coefficients vertex piece.column piece.row contained

/-- Endpoint error includes owner changes at both ends, even at identical
coordinates. The same estimate pays the total of a retained fragment. -/
theorem owned_increment_error (member : parent ∈ occurrence.compared.entered.cache.parents)
    {faceIndex vertices : Nat} (data : FragmentQueries.RowData
      occurrence faceIndex)
    (parameters : Fin (vertices + 1) → InverseRootPolynomial.Coordinate)
    (inside : ∀ vertex, piece.interval.lower ≤ parameters vertex ∧ parameters vertex ≤ piece.interval.upper)
    {tolerance : InverseRootPolynomial.Coordinate} (owners :
      OwnerRequest occurrence tolerance) (positive : 0 <
      tolerance)
    (later : owners.index ≤ faceIndex)
    (readings : OwnerRequest.OwnedReadings data (fun vertex =>
      parent.edge.point (parameters vertex)))
    (start finish : Fin (vertices + 1)) :
    Gaussian.Norm.Basic.normSq ((OwnerRequest.ownedValue
      readings coefficients finish - OwnerRequest.ownedValue readings
      coefficients start) -
      (PrimitiveBank.value
        originals coefficients (parameters finish) -
        PrimitiveBank.value
        originals coefficients (parameters start))) ≤
      2 * (tolerance + FragmentArea.queryScale acquired piece
        faceIndex * Gaussian.Norm.Basic.normSq
        (parent.edge.point (parameters finish) - parent.edge.point (parameters start))) *
          Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := by
  let owned := OwnerRequest.ownedValue readings coefficients finish -
    OwnerRequest.ownedValue readings coefficients start
  let fixed := FragmentQueries.gridValue (coefficients :=
    coefficients) piece data (parameters finish) -
    FragmentQueries.gridValue (coefficients := coefficients) piece
      data (parameters start)
  let source :=
    PrimitiveBank.value
    originals coefficients (parameters finish) -
    PrimitiveBank.value
    originals coefficients (parameters start)
  have ownerError : Gaussian.Norm.Basic.normSq (owned - fixed) ≤ tolerance *
    Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := by
    have bounded := (Gaussian.Norm.Bounds.normSq_sub_le_two _ _).trans
      (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Fraction.Order.Arithmetic.add_le_add_direct
          (FragmentEndpoints.owner_at (coefficients := coefficients)
          piece data parameters inside owners positive later readings finish)
          (FragmentEndpoints.owner_at (coefficients := coefficients)
            piece data parameters inside owners positive later readings start)) (by
                decide : (0 : InverseRootPolynomial.Coordinate) ≤ 2))
    have identity : owned - fixed =
        (OwnerRequest.ownedValue readings coefficients finish -
          FragmentQueries.gridValue (coefficients := coefficients)
          piece data (parameters finish)) -
        (OwnerRequest.ownedValue readings coefficients start -
          FragmentQueries.gridValue (coefficients := coefficients)
          piece data (parameters start)) := by
      dsimp only [owned, fixed]
      ring1
    rw [identity]
    exact bounded.trans_eq (by
      rw [show 2 * ((tolerance / 4) * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients + (tolerance
        / 4) * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients) =
        ((tolerance / 4) * 4) * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients by ring1,
          Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)])
  have sourceError := FragmentQueries.weighted_increment_error
    acquired piece member data _ _ (inside start) (inside finish)
  change Gaussian.Norm.Basic.normSq (owned - source) ≤ _
  rw [show owned - source = (owned - fixed) + (fixed - source) by ring1]
  exact (Gaussian.Norm.Bounds.normSq_add_le_two _ _).trans
    ((Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (Fraction.Order.Arithmetic.add_le_add_direct ownerError
      sourceError)
      (by decide : (0 : InverseRootPolynomial.Coordinate) ≤ 2)).trans_eq (by
          unfold FragmentArea.queryScale;
          ring1))

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentEndpoints

end

section

open Purelib.Curves.Hyperelliptic.Readings

open Purelib.Topology.Surface.Boundary
open Purelib.Data.Rat.Fraction.Order

open Purelib.Integration.Path.CenteredPathIncrements

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Integration

open Purelib

open Purelib.Curves.Hyperelliptic

public section

/-! Retain actual common-source fragment paths and their derived errors. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedFragments

open Purelib.Approximation.InverseRootPolynomial (Coordinate Gaussian)

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest (OwnedReadings
  ownedValue)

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
    regular domains differential}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {count : Nat} {patch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent}
  {sourceData : Charts.Reciprocal.UniformReciprocalModels.Data patch count} {cover :
    Charts.Reciprocal.UniformReciprocalCover.Cover sourceData}
  {covers : SourceLocations.BasisSourceCovers parent} {minimum floor index
    depth : Nat}
  {common : CommonCover.BasisCommonCover cover covers minimum}
  {areaAllowance sourceTarget coefficientTarget : Coordinate}
  {request : PreparedCommonRequest.BasisPreparedCommonRequest regular common
    areaAllowance sourceTarget coefficientTarget floor}
  {box : Rational.Box}
  {polynomials : CapBasisEnergy.RegularBasisPolynomials cap index box}
  {originals : CommonPrimitiveSamples.BasisSourceLocations.PrimitiveBank
    covers index}
  {cells : SourceLocations.BasisSourceLocations.SampleBank covers index}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

open Purelib.Data.Rat.Fraction.Compatibility

variable (acquired :
  PreparedCommonRequest.BasisPreparedCommonRequest.Acquisition request
  polynomials originals cells coefficients depth)

open Purelib.Topology.Polygon.Stokes (PrimitivePoint)

/-- Geometric fragment, vertex sampling, orientation and containment laws for `OwnedFragment`. -/
structure OwnedFragmentGeometry (occurrence :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceOccurrence
    regular domains differential)
    (parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential) where
  /-- The selected original parent belongs to the occurrence's retained cache. -/
  member : parent ∈ occurrence.compared.entered.cache.parents
  /-- The original common geometric fragment of that retained parent. -/
  piece : RectangularSegmentSplitting.SegmentPiece occurrence.compared.entered.domain.geometry
    (parent.edge.point 0) (parent.edge.point 1)
  /-- The actual retained number of sampled increments. -/
  vertices : Nat
  /-- The complete original parameter sample, including repeated coordinates. -/
  parameters : Fin (vertices + 1) → Coordinate
  /-- Every retained parameter lies inside the original fragment interval. -/
  inside : ∀ vertex, piece.interval.lower ≤ parameters vertex ∧ parameters vertex ≤ piece.interval.upper
  /-- The retained source traversal orientation. -/
  forward : Bool
  /-- The original parameter sample follows its retained orientation. -/
  ordered : ∀ edge : Fin vertices, if forward
    then parameters edge.castSucc ≤ parameters edge.succ
    else parameters edge.succ ≤ parameters edge.castSucc

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest in
/-- Length-error allowance, budget, basis-row owner requests and face-stage readiness for `OwnedFragment`. -/
structure OwnedFragmentBudget (occurrence :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceOccurrence
    regular domains differential) (vertices faceIndex : Nat) where
  /-- The original finite length-error allowance. -/
  allowance : Coordinate
  /-- The retained length-error budget for the actual increment count. -/
  budget : Path.NoisyPathArea.LengthErrorBudget vertices allowance
  /-- The original basis-row owner requests at the retained budget tolerance. -/
  owners : OwnerRequest occurrence budget.tolerance
  /-- The shared face stage pays the retained owner requests. -/
  later : owners.index ≤ faceIndex

/-- Geometry and existing readings only; area and total estimates are derived. -/
structure OwnedFragment {faceIndex : Nat} (data :
    FragmentQueries.RowData occurrence faceIndex) where
  /-- Geometric fragment, vertex sampling, orientation and containment laws. -/
  geometry : OwnedFragmentGeometry occurrence parent
  /-- Length-error allowance, budget, basis-row owner requests and face-stage readiness. -/
  budgetData : OwnedFragmentBudget occurrence geometry.vertices faceIndex
  /-- The actual original point-owner readings for every basis row and retained vertex. -/
  readings : OwnedReadings data (fun vertex => parent.edge.point (geometry.parameters vertex))
  /-- The retained conjugate sample of the coefficient-weighted owned values. -/
  owned : CenteredBilinearPath.Sample (fun vertex => Path.ConjugateIncrementComparison.conjugateFirst
    (⟨ownedValue readings coefficients vertex, ownedValue readings coefficients vertex⟩ :
      PrimitivePoint))
  /-- The retained conjugate sample of the same coefficient-weighted source primitives. -/
  source : CenteredBilinearPath.Sample (fun vertex => Path.ConjugateIncrementComparison.conjugateFirst
    (⟨CommonPrimitiveReadback.BasisSourceLocations.PrimitiveBank.value
      originals coefficients (geometry.parameters vertex),
      CommonPrimitiveReadback.BasisSourceLocations.PrimitiveBank.value
      originals coefficients (geometry.parameters vertex)⟩ : PrimitivePoint))

constructive_injectivity OwnedFragment

namespace OwnedFragment
variable {acquired} {faceIndex : Nat} {data : FragmentQueries.RowData
  occurrence faceIndex}

/-- The selected original parent belongs to the occurrence's retained cache. -/
theorem member (fragment : OwnedFragment (originals := originals) (coefficients := coefficients) data) :
    parent ∈ occurrence.compared.entered.cache.parents :=
  fragment.geometry.member

/-- The original common geometric fragment of that retained parent. -/
abbrev piece (fragment : OwnedFragment (originals := originals) (coefficients := coefficients) data) :
    RectangularSegmentSplitting.SegmentPiece occurrence.compared.entered.domain.geometry
      (parent.edge.point 0) (parent.edge.point 1) :=
  fragment.geometry.piece

/-- The actual retained number of sampled increments. -/
abbrev vertices (fragment : OwnedFragment (originals := originals) (coefficients := coefficients) data) : Nat :=
  fragment.geometry.vertices

/-- The complete original parameter sample, including repeated coordinates. -/
abbrev parameters (fragment : OwnedFragment (originals := originals) (coefficients := coefficients) data) :
    Fin (fragment.vertices + 1) → Coordinate :=
  fragment.geometry.parameters

/-- Every retained parameter lies inside the original fragment interval. -/
theorem inside (fragment : OwnedFragment (originals := originals) (coefficients := coefficients) data) :
    ∀ vertex, fragment.piece.interval.lower ≤ fragment.parameters vertex ∧
      fragment.parameters vertex ≤ fragment.piece.interval.upper :=
  fragment.geometry.inside

/-- The retained source traversal orientation. -/
abbrev forward (fragment : OwnedFragment (originals := originals) (coefficients := coefficients) data) : Bool :=
  fragment.geometry.forward

/-- The original parameter sample follows its retained orientation. -/
theorem ordered (fragment : OwnedFragment (originals := originals) (coefficients := coefficients) data) :
    ∀ edge : Fin fragment.vertices, if fragment.forward
      then fragment.parameters edge.castSucc ≤ fragment.parameters edge.succ
      else fragment.parameters edge.succ ≤ fragment.parameters edge.castSucc :=
  fragment.geometry.ordered

/-- The original finite length-error allowance. -/
abbrev allowance (fragment : OwnedFragment (originals := originals) (coefficients := coefficients) data) : Coordinate :=
  fragment.budgetData.allowance

/-- The retained length-error budget for the actual increment count. -/
abbrev budget (fragment : OwnedFragment (originals := originals) (coefficients := coefficients) data) :
    Path.NoisyPathArea.LengthErrorBudget fragment.vertices fragment.allowance :=
  fragment.budgetData.budget

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest in
/-- The original basis-row owner requests at the retained budget tolerance. -/
abbrev owners (fragment : OwnedFragment (originals := originals) (coefficients := coefficients) data) :
    OwnerRequest occurrence fragment.budget.tolerance :=
  fragment.budgetData.owners

/-- The shared face stage pays the retained owner requests. -/
theorem later (fragment : OwnedFragment (originals := originals) (coefficients := coefficients) data) :
    fragment.owners.index ≤ faceIndex :=
  fragment.budgetData.later

/-- Both increment lists are retained by their original area samples. -/
@[expose] def pair (fragment : OwnedFragment (originals
  := originals) (coefficients := coefficients) data) :
    List PrimitivePoint × List PrimitivePoint := ((Sample.increments
      fragment.owned), (Sample.increments fragment.source))

/-- The coefficient-independent complete owner and source-query area error for this retained fragment. -/
@[expose] def areaError (fragment : OwnedFragment
  (originals := originals) (coefficients := coefficients) data) : Coordinate :=
  2 * (40 * fragment.budget.tolerance * (4 * FragmentArea.traceDensity
    acquired fragment.piece faceIndex + 3) *
      (PairedFragmentArea.parameterStep fragment.forward
        (fragment.parameters 0) (fragment.parameters (Fin.last fragment.vertices)) + fragment.allowance)^2 +
    40 * (FragmentArea.queryScale acquired fragment.piece faceIndex *
      (occurrence.compared.entered.domain.geometry.box fragment.piece.column fragment.piece.row).diagonalSq) *
      FragmentArea.traceDensity acquired fragment.piece faceIndex *
      (PairedFragmentArea.parameterStep fragment.forward
        (fragment.parameters 0) (fragment.parameters (Fin.last fragment.vertices)))^2)

/-- The coefficient-independent endpoint-total discrepancy from original owner tolerance and query displacement. -/
@[expose] def totalError (fragment : OwnedFragment
  (originals := originals) (coefficients := coefficients) data) : Coordinate :=
  2 * (fragment.budget.tolerance + FragmentArea.queryScale acquired
    fragment.piece faceIndex * Gaussian.Norm.Basic.normSq
    (parent.edge.point (fragment.parameters (Fin.last fragment.vertices)) - parent.edge.point (fragment.parameters 0)))

/-- The retained conjugate owned and source areas differ by the computed error times the squared coefficient norm. -/
theorem area_accurate (fragment : OwnedFragment
  (originals := originals) (coefficients := coefficients) data) :
    Gaussian.Norm.Basic.normSq (Path.PairedIncrementArea.area fragment.pair.1 - Path.PairedIncrementArea.area
      fragment.pair.2) ≤
      OwnedFragment.areaError (acquired := acquired)
        fragment * (PreparedObservationCoercivity.coefficientNormSq coefficients)^2 := by
  change Gaussian.Norm.Basic.normSq (Path.PairedIncrementArea.area
    (Sample.increments fragment.owned) -
    Path.PairedIncrementArea.area (Sample.increments fragment.source)) ≤ _
  rw [Sample.increments_area fragment.owned,
    Sample.increments_area fragment.source]
  exact OwnedArea.owned_conjugate_area_bound acquired fragment.piece
    fragment.member data fragment.parameters fragment.inside
    fragment.forward fragment.ordered fragment.budget fragment.owners fragment.later fragment.readings fragment.owned
      fragment.source

/-- Both retained conjugate totals differ by the computed endpoint error times the coefficient norm. -/
theorem total_accurate (fragment : OwnedFragment
  (originals := originals) (coefficients := coefficients) data) :
    PrimitiveAreaBounds.PrimitivePoint.Bounded ((Path.PairedIncrementArea.total fragment.pair.1).sub
      (Path.PairedIncrementArea.total fragment.pair.2))
      (OwnedFragment.totalError (acquired := acquired)
        fragment * PreparedObservationCoercivity.coefficientNormSq coefficients) := by
  change PrimitiveAreaBounds.PrimitivePoint.Bounded ((Path.PairedIncrementArea.total
    (Sample.increments fragment.owned)).sub
    (Path.PairedIncrementArea.total (Sample.increments fragment.source))) _
  rw [Sample.increments_total fragment.owned,
    Sample.increments_total fragment.source, ←
    Path.DyadicConjugateIncrementComparison.PairedIncrementArea.conjugateFirst_sub, ←
    Path.DyadicConjugateIncrementComparison.PairedIncrementArea.conjugateFirst_sub]
  apply Path.ConjugateIncrementComparison.conjugateFirst_error
  have bound := FragmentEndpoints.owned_increment_error acquired
    fragment.piece fragment.member data fragment.parameters fragment.inside
    fragment.owners fragment.budget.tolerance_positive fragment.later fragment.readings 0 (Fin.last fragment.vertices)
  change Basic.LessEqual _ _ at bound
  simp only [Gaussian.Norm.Basic.normSq_eq_canonical] at bound
  exact ⟨by
    change Basic.LessEqual _ _
    convert bound using 1
    · rfl
    · unfold OwnedFragment.totalError
      rw [Gaussian.Norm.Basic.normSq_eq_canonical],
    by
    change Basic.LessEqual _ _
    convert bound using 1
    · rfl
    · unfold OwnedFragment.totalError
      rw [Gaussian.Norm.Basic.normSq_eq_canonical]⟩

/-- The original basis-source slope weighted by the squared retained endpoint displacement. -/
@[expose] def sourceBound (fragment : OwnedFragment
  (originals := originals) (coefficients := coefficients) data) : Coordinate :=
  CommonPrimitiveBounds.BasisSourceCovers.primitiveSlope covers *
    (fragment.parameters (Fin.last fragment.vertices) - fragment.parameters 0)^2

/-- The common coefficient-independent magnitude bound for the owned and source totals. -/
@[expose] def totalBound (fragment : OwnedFragment
  (originals := originals) (coefficients := coefficients) data) : Coordinate :=
  2 * (OwnedFragment.totalError (acquired := acquired)
    fragment + fragment.sourceBound)

/-- Both original retained source totals meet the source slope bound times the coefficient norm. -/
private theorem source_raw_bound (fragment :
  OwnedFragment (originals := originals) (coefficients
  := coefficients) data) :
    PrimitiveAreaBounds.PrimitivePoint.Bounded (Path.PairedIncrementArea.total fragment.pair.2)
      (fragment.sourceBound * PreparedObservationCoercivity.coefficientNormSq coefficients) := by
  change PrimitiveAreaBounds.PrimitivePoint.Bounded (Path.PairedIncrementArea.total
    (Sample.increments fragment.source)) _
  rw [Sample.increments_total fragment.source, ←
    Path.DyadicConjugateIncrementComparison.PairedIncrementArea.conjugateFirst_sub]
  apply Path.ConjugateIncrementComparison.conjugateFirst_bounded
  have unit (vertex : Fin (fragment.vertices + 1)) : 0 ≤ fragment.parameters vertex ∧ fragment.parameters vertex ≤ 1 :=
    ⟨fragment.piece.within.1.trans (fragment.inside vertex).1, (fragment.inside vertex).2.trans fragment.piece.within.2⟩
  have bounded := WeightedResampling.ReciprocalDiskArcOwners.increment_bound
    originals coefficients (unit 0) (unit (Fin.last fragment.vertices))
  have bound : Gaussian.Norm.Basic.normSq
    (CommonPrimitiveReadback.BasisSourceLocations.PrimitiveBank.value
    originals coefficients (fragment.parameters (Fin.last fragment.vertices)) -
      CommonPrimitiveReadback.BasisSourceLocations.PrimitiveBank.value
        originals coefficients (fragment.parameters 0)) ≤ fragment.sourceBound *
        PreparedObservationCoercivity.coefficientNormSq coefficients :=
    bounded.trans_eq (by
        unfold OwnedFragment.sourceBound;
        ring1)
  change Basic.LessEqual _ _ at bound
  simp only [Gaussian.Norm.Basic.normSq_eq_canonical] at bound
  exact ⟨by
    change Basic.LessEqual _ _
    convert bound using 1; rfl,
    by
    change Basic.LessEqual _ _
    convert bound using 1; rfl⟩

/-- Both original retained source totals meet the common total bound times the coefficient norm. -/
theorem source_bounded (fragment : OwnedFragment
  (originals := originals) (coefficients := coefficients) data) :
    PrimitiveAreaBounds.PrimitivePoint.Bounded (Path.PairedIncrementArea.total fragment.pair.2)
      (OwnedFragment.totalBound (acquired := acquired)
        fragment * PreparedObservationCoercivity.coefficientNormSq coefficients) := open Algebra in by
  have errorNN : 0 ≤ OwnedFragment.totalError (acquired
    := acquired) fragment :=
    Arithmetic.mul_nonneg_direct (by decide : (0 : Coordinate) ≤ 2)
      (add_nonneg fragment.budget.tolerance_positive.le
        (Arithmetic.mul_nonneg_direct
          (FragmentArea.queryScale_nonnegative acquired fragment.piece
          faceIndex) (Gaussian.Norm.Basic.normSq_nonneg _)))
  have sourceNN : 0 ≤ fragment.sourceBound :=
    Arithmetic.mul_nonneg_direct
      (CommonPrimitiveBounds.BasisSourceCovers.primitiveSlope_nonnegative
      covers) (Arithmetic.sq_nonneg_direct _)
  have paid : fragment.sourceBound ≤
    OwnedFragment.totalBound (acquired := acquired)
    fragment :=
    (le_add_of_nonneg_left errorNN).trans
      ((le_add_of_nonneg_right (add_nonneg errorNN sourceNN)).trans_eq (by
          unfold OwnedFragment.totalBound;
          ring1))
  have massNN : 0 ≤ PreparedObservationCoercivity.coefficientNormSq coefficients :=
    FiniteSum.Fin.sumFin_zero.symm.trans_le
    (FiniteSum.Rational.Order.Positivity.sumFin_mono (fun _ : Fin genus => (0 :
      Coordinate)) _ (fun row => Gaussian.Basic.Canonical.normSq_nonneg
      (coefficients row)))
  have raw := fragment.source_raw_bound
  have upper := Arithmetic.mul_le_mul_of_nonneg_right_direct paid massNN
  exact ⟨raw.1.trans upper, raw.2.trans upper⟩

/-- Both actual retained owned totals meet that same homogeneous common total bound. -/
theorem owned_bounded (fragment : OwnedFragment
  (originals := originals) (coefficients := coefficients) data) :
    PrimitiveAreaBounds.PrimitivePoint.Bounded (Path.PairedIncrementArea.total fragment.pair.1)
      (OwnedFragment.totalBound (acquired := acquired)
        fragment * PreparedObservationCoercivity.coefficientNormSq coefficients) := by
  have errors := OwnedFragment.total_accurate (acquired
    := acquired) fragment
  have source := fragment.source_raw_bound
  have scalar {a b : InverseRootPolynomial.Gaussian} (error : Gaussian.Norm.Basic.normSq (a - b)
    ≤ OwnedFragment.totalError (acquired := acquired)
    fragment * PreparedObservationCoercivity.coefficientNormSq coefficients)
      (bounded : Gaussian.Norm.Basic.normSq b ≤ fragment.sourceBound *
        PreparedObservationCoercivity.coefficientNormSq coefficients) :
      Gaussian.Norm.Basic.normSq a ≤
        OwnedFragment.totalBound (acquired := acquired)
        fragment * PreparedObservationCoercivity.coefficientNormSq coefficients := by
    have result := (Gaussian.Norm.Bounds.normSq_add_le_two (a - b) b).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct error
        bounded) (by decide : (0 : Coordinate) ≤ 2))
    rw [sub_add_cancel] at result
    exact result.trans_eq (by
        unfold OwnedFragment.totalBound;
        ring1)
  have oldBound {value : Gaussian.Basic.Canonical} {limit : Coordinate}
      (bound : Gaussian.Basic.Canonical.normSq value ≤ limit) :
      Gaussian.Norm.Basic.normSq value ≤ limit := by
    change Basic.LessEqual _ _ at bound ⊢
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using bound
  have canonicalBound {value : Gaussian.Basic.Canonical} {limit : Coordinate}
      (bound : Gaussian.Norm.Basic.normSq value ≤ limit) :
      Gaussian.Basic.Canonical.normSq value ≤ limit := by
    change Basic.LessEqual _ _ at bound ⊢
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using bound
  exact ⟨canonicalBound (scalar (oldBound errors.1) (oldBound source.1)),
    canonicalBound (scalar (oldBound errors.2) (oldBound source.2))⟩

end OwnedFragment
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedFragments

end

end
