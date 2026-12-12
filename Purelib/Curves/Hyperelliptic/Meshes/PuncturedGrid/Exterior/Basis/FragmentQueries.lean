module
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveReadback
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Integration.Rectangular.RectangularPrimitiveGluing
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Readings.AffineBasisEnergy
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedPreparation
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedCommonRequest
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentQueries
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.LinearAlgebra.Grid.Offsets
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Curves.Hyperelliptic.Normalization.OwnerSeededInverseRoot
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Tactic.Ring

open Purelib.Integration.Rectangular

open Purelib.Geometry.Rectangle.Partition

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveReadback.BasisSourceLocations

section

open Purelib.Algebra

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib

open Purelib.Curves.Hyperelliptic

public section

/-! Compare shared grid queries with the exact common-basis source bank.
Root transport follows the retained occurrence; weighted errors retain the
same coefficient vector as the source-area lower bound. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentQueries

open Purelib.Approximation.InverseRootPolynomial (Coordinate Gaussian)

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
  {areaAllowance sourceTarget coefficientTarget : Coordinate}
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

/-- The density is computed from the actual retained row request. -/
@[expose] def rowDensity (row : Fin genus) (faceIndex : Nat) : Coordinate :=
  Face.FragmentQueries.queryDensity
    (occurrence.recastComparison (Periods.PeriodMatrix.standardDifferential row)).entered.bounds
    piece.column piece.row (acquired.prepared.get row).localRequest faceIndex

/-- The retained domain primitive data for every original basis differential at one shared face index. -/
@[expose] def RowData (occurrence :
  SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceOccurrence
  regular domains differential) (faceIndex : Nat) :=
  (row : Fin genus) → Face.PrimitiveData.DomainPrimitives
    (occurrence.recastComparison (Periods.PeriodMatrix.standardDifferential row)).entered.domain
    (Periods.PeriodMatrix.standardDifferential row) faceIndex

/-- Read the common coefficient-weighted grid primitive at a parameter point of the original retained parent segment. -/
@[expose] def gridValue {faceIndex : Nat} (data :
  RowData occurrence faceIndex) (parameter :
  Coordinate) : Gaussian :=
  FiniteSum.Fin.sumFin fun row => coefficients row *
    (data row).anchors.alignedValue (data row).offsets piece.column piece.row (parent.edge.point parameter)

/-- Root transport comes from membership in the occurrence's retained parent
cache; source readback uses the existing acquisition's exact polynomial. -/
theorem row_increment_error (member : parent ∈ occurrence.compared.entered.cache.parents)
    (row : Fin genus) {faceIndex : Nat} (data :
      RowData occurrence faceIndex)
    (first last : Coordinate)
    (firstInside : piece.interval.lower ≤ first ∧ first ≤ piece.interval.upper)
    (lastInside : piece.interval.lower ≤ last ∧ last ≤ piece.interval.upper) :
    Gaussian.Norm.Basic.normSq (((data row).anchors.alignedValue (data row).offsets piece.column piece.row
      (parent.edge.point last) -
        (data row).anchors.alignedValue (data row).offsets piece.column piece.row (parent.edge.point first)) -
      ((originals.get row).primitive.value.eval (parent.edge.point last) -
        (originals.get row).primitive.value.eval (parent.edge.point first))) ≤
      FragmentQueries.rowDensity acquired piece row faceIndex *
        Gaussian.Norm.Basic.normSq (parent.edge.point last - parent.edge.point first) := by
  have present : Integration.PreparedEdgeRecasting.recastCenteredEdge (Periods.PeriodMatrix.standardDifferential row)
    parent ∈
      occurrence.compared.entered.cache.parents.map (Integration.PreparedEdgeRecasting.recastCenteredEdge
        (Periods.PeriodMatrix.standardDifferential row)) :=
    List.Map.mem_map_of_mem member
  have reached := (occurrence.recastComparison (Periods.PeriodMatrix.standardDifferential row)).entered.reached _
    present
  have bounded := Face.FragmentQueries.query_increment_le
    (occurrence.recastComparison (Periods.PeriodMatrix.standardDifferential row)).entered.bounds
    (parent := Integration.PreparedEdgeRecasting.recastCenteredEdge (Periods.PeriodMatrix.standardDifferential row)
      parent)
    (count := (covers.get row).count) (target := request.sourceTolerance)
    piece (data row).primitives reached (acquired.prepared.get row).localRequest first last firstInside lastInside
  rw [acquired.primitive_eq row] at bounded
  have point_eq (parameter : Coordinate) :
      (Integration.PreparedEdgeRecasting.recastCenteredEdge (Periods.PeriodMatrix.standardDifferential row)
        parent).edge.point parameter = parent.edge.point parameter := rfl
  rw [point_eq first, point_eq last] at bounded
  dsimp only [RectangularPrimitiveGluing.PrimitiveAnchors.alignedValue]
  rw [show ((data row).offsets.values piece.column piece.row + (data row).primitives.value piece.column piece.row
    (parent.edge.point last)) -
      ((data row).offsets.values piece.column piece.row + (data row).primitives.value piece.column piece.row
        (parent.edge.point first)) =
      (data row).primitives.value piece.column piece.row (parent.edge.point last) -
        (data row).primitives.value piece.column piece.row (parent.edge.point first) by ring1]
  exact bounded

/-- The grid/source error remains homogeneous in the one coefficient vector
used by the common source-area certificate. -/
theorem weighted_increment_error (member : parent ∈ occurrence.compared.entered.cache.parents)
    {faceIndex : Nat} (data : RowData occurrence
      faceIndex) (first last : Coordinate)
    (firstInside : piece.interval.lower ≤ first ∧ first ≤ piece.interval.upper)
    (lastInside : piece.interval.lower ≤ last ∧ last ≤ piece.interval.upper) :
    Gaussian.Norm.Basic.normSq ((FragmentQueries.gridValue
      (coefficients := coefficients) piece data last -
      FragmentQueries.gridValue (coefficients := coefficients) piece
      data first) -
      (PrimitiveBank.value
        originals coefficients last -
        PrimitiveBank.value
        originals coefficients first)) ≤
      (genus : Coordinate) * FiniteSum.Fin.sumFin (fun row =>
        FragmentQueries.rowDensity acquired piece row faceIndex) *
        Readings.PreparedObservationCoercivity.coefficientNormSq coefficients * Gaussian.Norm.Basic.normSq
          (parent.edge.point last - parent.edge.point first) := open Rat in by
  let errors := fun row =>
    ((data row).anchors.alignedValue (data row).offsets piece.column piece.row (parent.edge.point last) -
      (data row).anchors.alignedValue (data row).offsets piece.column piece.row (parent.edge.point first)) -
    ((originals.get row).primitive.value.eval (parent.edge.point last) -
      (originals.get row).primitive.value.eval (parent.edge.point first))
  let budget := Readings.AffineBasisEnergy.WeightedNormBudget.build errors
  have paid : budget.scale ≤ (genus : Coordinate) * FiniteSum.Fin.sumFin (fun row =>
    FragmentQueries.rowDensity acquired piece row faceIndex) *
      Gaussian.Norm.Basic.normSq (parent.edge.point last - parent.edge.point first) := by
    rw [budget.scale_eq]
    have bound := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (FiniteSum.Rational.Order.Positivity.sumFin_mono _ _ (fun row =>
        FragmentQueries.row_increment_error acquired piece member row
        data first last firstInside lastInside))
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le genus))
    rw [FiniteSum.Fin.sumFin_mul_right] at bound
    exact bound.trans_eq (by ring1)
  have equal : (FragmentQueries.gridValue (coefficients :=
    coefficients) piece data last - FragmentQueries.gridValue
    (coefficients := coefficients) piece data first) -
      (PrimitiveBank.value
        originals coefficients last -
        PrimitiveBank.value
        originals coefficients first) =
      FiniteSum.Fin.sumFin (fun row => coefficients row * errors row) := by
    unfold FragmentQueries.gridValue
      PrimitiveBank.value
    rw [← FiniteSum.Fin.sumFin_sub, ← FiniteSum.Fin.sumFin_sub, ← FiniteSum.Fin.sumFin_sub]
    exact FiniteSum.Fin.sumFin_congr (fun row => by dsimp only [errors]; ring1)
  have nonnegative : 0 ≤ Readings.PreparedObservationCoercivity.coefficientNormSq coefficients :=
    FiniteSum.Fin.sumFin_zero.symm.trans_le
    (FiniteSum.Rational.Order.Positivity.sumFin_mono (fun _ : Fin genus => (0 :
      Coordinate)) _ (fun row => Gaussian.Basic.Canonical.normSq_nonneg
      (coefficients row)))
  rw [equal]
  exact (budget.bound coefficients).trans
    ((Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct paid nonnegative).trans_eq (by ring1))

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentQueries

end
