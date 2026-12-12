module
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Bounds

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedCommonRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentArea
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentQueries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentArea
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedFragments
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.QuerySchedule
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks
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
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Integration.Path.NoisyPathArea
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Tactic.Ring

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis

open Purelib.Data.Rat.Fraction.Order

public section

open Purelib.Approximation
open Purelib.Curves
open Purelib.Data.Rat
open Purelib.Geometry
open Purelib
open Purelib.Curves.Hyperelliptic

/-! Pay local common-source area and endpoint errors with finite budgets. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis

open Purelib.Approximation.InverseRootPolynomial (Coordinate Gaussian)

open Purelib.Curves.Hyperelliptic.Normalization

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

variable {acquired :
  PreparedCommonRequest.BasisPreparedCommonRequest.Acquisition request
  polynomials originals cells coefficients depth}

variable {faceIndex : Nat} {data : FragmentQueries.RowData occurrence
  faceIndex}

section OwnedFragment
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedFragments.OwnedFragment

/-- A retained parameter in the original fragment interval lies in its actual containing cell. -/
private theorem FragmentBudget.OwnedFragment.contains (fragment : OwnedFragments.OwnedFragment
  (originals := originals) (coefficients := coefficients) data)
    (parameter : Coordinate) (inside : fragment.piece.interval.lower ≤ parameter ∧
      parameter ≤ fragment.piece.interval.upper) :
    (occurrence.compared.entered.domain.geometry.box fragment.piece.column fragment.piece.row).Contains
      (parent.edge.point parameter) :=
  (congrArg (occurrence.compared.entered.domain.geometry.box fragment.piece.column fragment.piece.row).Contains
    (Integration.PreparedParentSplitting.prepared_point_eq parent parameter)).mpr (fragment.piece.contains_query
      parameter inside)

/-- Compute the original sampled parameter displacement in its retained traversal orientation. -/
@[expose] def OwnedFragments.OwnedFragment.width
  (fragment : OwnedFragments.OwnedFragment (originals := originals)
  (coefficients := coefficients) data) : Coordinate :=
  PairedFragmentArea.parameterStep fragment.forward (fragment.parameters 0)
    (fragment.parameters (Fin.last fragment.vertices))

/-- The original ordered parameter sample has nonnegative oriented width. -/
theorem
  OwnedFragments.OwnedFragment.width_nonnegative
  (fragment : OwnedFragments.OwnedFragment (originals := originals)
  (coefficients := coefficients) data) : 0 ≤ fragment.width := open Algebra in by
  have sumNonnegative {n : Nat} (values : Fin n → Coordinate) (nonnegative : ∀ i, 0
    ≤ values i) :
      0 ≤ FiniteSum.Fin.sumFin values := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [FiniteSum.Fin.sumFin_succ]
      exact add_nonneg (nonnegative 0) (ih _ (fun i => nonnegative i.succ))
  have bound := sumNonnegative
    (fun edge : Fin fragment.vertices => PairedFragmentArea.parameterStep
      fragment.forward (fragment.parameters edge.castSucc) (fragment.parameters edge.succ))
    (fun edge => PairedFragmentArea.parameterStep_nonnegative
      fragment.forward _ _ (fragment.ordered edge))
  exact bound.trans_eq (PairedFragmentArea.parameterSteps_total
    fragment.forward fragment.parameters)

/-- The original unit-interval parameter sample has oriented width at most one. -/
theorem
  OwnedFragments.OwnedFragment.width_le_one
  (fragment : OwnedFragments.OwnedFragment (originals := originals)
  (coefficients := coefficients) data) : fragment.width ≤ 1 := by
  have unit (vertex : Fin (fragment.vertices + 1)) : 0 ≤ fragment.parameters vertex ∧ fragment.parameters vertex ≤ 1 :=
    ⟨fragment.piece.within.1.trans (fragment.inside vertex).1, (fragment.inside vertex).2.trans fragment.piece.within.2⟩
  cases direction : fragment.forward with
  | true =>
    have bound := Arithmetic.sub_le_sub_direct (unit (Fin.last fragment.vertices)).2 (unit 0).1
    rw [show (1 : Fraction.Rational) - 0 = 1 by ring1] at bound
    simpa only [OwnedFragments.OwnedFragment.width,
      PairedFragmentArea.parameterStep, direction, ite_eq_left (Eq.refl true),
      -eq_self, -iff_self] using bound
  | false =>
    have bound := Arithmetic.sub_le_sub_direct (unit 0).2 (unit (Fin.last fragment.vertices)).1
    rw [show (1 : Fraction.Rational) - 0 = 1 by ring1] at bound
    simpa only [OwnedFragments.OwnedFragment.width,
      PairedFragmentArea.parameterStep, direction, ite_eq_right (by
          decide : ¬ false = true), ite_eq_left (Eq.refl true), -eq_self, -iff_self] using bound

/-- The retained common-source fragment trace density is nonnegative. -/
theorem
  OwnedFragments.OwnedFragment.density_nonnegative
  (fragment : OwnedFragments.OwnedFragment (originals := originals)
  (coefficients := coefficients) data) :
    0 ≤ FragmentArea.traceDensity acquired fragment.piece faceIndex :=
  open Purelib.Data in Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) (add_nonneg
    (Fraction.Order.Arithmetic.mul_nonneg_direct
      (Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentArea.queryScale_nonnegative acquired fragment.piece
      faceIndex) (Gaussian.Norm.Basic.normSq_nonneg _))
      (Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds.BasisSourceCovers.primitiveSlope_nonnegative
      covers))

/-- Bound the scalar area rate using the unit width and padded-width estimates.

The owner tolerance, source discrepancy and trace density must all be nonnegative. -/
private theorem FragmentBudget.OwnedFragment.area_rate_scalar {t d e w a :
  Coordinate}
    (ht : 0 ≤ t) (hd : 0 ≤ d) (he : 0 ≤ e) (hw : w ^ 2 ≤ 1) (ha : (w + a) ^ 2 ≤ 4) :
    2 * (40 * t * (4 * d + 3) * (w + a) ^ 2 + 40 * e * d * w ^ 2) ≤
      320 * t * (4 * d + 3) + 80 * e * d := by
  have first := Arithmetic.mul_le_mul_of_nonneg_left_direct ha
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by
        decide +kernel : (0 : Coordinate) ≤ 40) ht)
      (add_nonneg (Arithmetic.mul_nonneg_direct (by
          decide : (0 : Coordinate) ≤ 4) hd) (by
            decide : (0 : Coordinate) ≤ 3)))
  have second := Arithmetic.mul_le_mul_of_nonneg_left_direct hw
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by
        decide +kernel : (0 : Coordinate) ≤ 40) he) hd)
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct first
    second) (by decide : (0 : Coordinate) ≤ 2)).trans_eq (by ring1)

/-- Eliminate the sampled parameter width from the error rate using its
retained unit-interval containment, in either source orientation. -/
theorem
  OwnedFragments.OwnedFragment.areaError_rate
  (fragment : OwnedFragments.OwnedFragment (originals := originals)
  (coefficients := coefficients) data) (allowanceLe : fragment.allowance ≤ 1) :
    (OwnedFragments.OwnedFragment.areaError (acquired := acquired)
      fragment) ≤ 320 * fragment.budget.tolerance * (4 *
      FragmentArea.traceDensity acquired fragment.piece faceIndex + 3)
      +
      80 * (FragmentArea.queryScale acquired fragment.piece faceIndex
        * (occurrence.compared.entered.domain.geometry.box fragment.piece.column fragment.piece.row).diagonalSq) *
        FragmentArea.traceDensity acquired fragment.piece faceIndex :=
        by
  have densityNonnegative :=
    (OwnedFragments.OwnedFragment.density_nonnegative (acquired :=
    acquired) fragment)
  have errorNonnegative : 0 ≤ (FragmentArea.queryScale acquired
    fragment.piece faceIndex * (occurrence.compared.entered.domain.geometry.box fragment.piece.column
    fragment.piece.row).diagonalSq) :=
    Arithmetic.mul_nonneg_direct
      (FragmentArea.queryScale_nonnegative acquired fragment.piece
      faceIndex) (occurrence.compared.entered.domain.geometry.box fragment.piece.column
      fragment.piece.row).diagonalSq_nonneg
  have allowanceNonnegative : 0 ≤ fragment.allowance :=
    (Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le fragment.vertices))
      fragment.budget.padding_positive.le).trans fragment.budget.paid
  have widthSquare : fragment.width ^ 2 ≤ 1 :=
    (Arithmetic.pow_le_pow_direct fragment.width_nonnegative fragment.width_le_one 2).trans_eq (by
      decide)
  have paddedSquare : (fragment.width + fragment.allowance) ^ 2 ≤ 4 :=
    (Arithmetic.pow_le_pow_direct (add_nonneg fragment.width_nonnegative allowanceNonnegative)
      (Arithmetic.add_le_add_direct fragment.width_le_one allowanceLe) 2).trans_eq (by decide)
  exact FragmentBudget.OwnedFragment.area_rate_scalar
    fragment.budget.tolerance_positive.le densityNonnegative errorNonnegative widthSquare paddedSquare

/-- The retained finite area budget pays the actual fragment area error under its density, owner and cell-query bounds.
-/
theorem
  OwnedFragments.OwnedFragment.areaError_paid
  (fragment : OwnedFragments.OwnedFragment (originals := originals)
  (coefficients := coefficients) data) {density target : Coordinate}
    (budget : PairedFragmentBlocks.FragmentAreaBudget density target)
      (allowanceLe : fragment.allowance ≤ 1)
    (densityLe : FragmentArea.traceDensity acquired fragment.piece
      faceIndex ≤ density)
    (ownerLe : fragment.budget.tolerance ≤ budget.tolerance)
    (errorLe : (FragmentArea.queryScale acquired fragment.piece
      faceIndex * (occurrence.compared.entered.domain.geometry.box fragment.piece.column fragment.piece.row).diagonalSq)
      ≤ budget.tolerance) : (OwnedFragments.OwnedFragment.areaError
      (acquired := acquired) fragment) ≤ target :=
  ((OwnedFragments.OwnedFragment.areaError_rate (acquired := acquired)
    fragment) allowanceLe).trans (budget.bound
    (OwnedFragments.OwnedFragment.density_nonnegative (acquired :=
    acquired) fragment) ownerLe densityLe errorLe)

/-- Bound the original endpoint-total discrepancy by owner tolerance and the actual containing cell's squared diameter.
-/
theorem
  OwnedFragments.OwnedFragment.totalError_rate
  (fragment : OwnedFragments.OwnedFragment (originals := originals)
  (coefficients := coefficients) data) :
    (OwnedFragments.OwnedFragment.totalError (acquired := acquired)
      fragment) ≤ 2 * (fragment.budget.tolerance +
      (FragmentArea.queryScale acquired fragment.piece faceIndex *
      (occurrence.compared.entered.domain.geometry.box fragment.piece.column fragment.piece.row).diagonalSq)) := by
  have displacement := Rational.Box.normSq_sub_le_diagonalSq
    (FragmentBudget.OwnedFragment.contains fragment _ (fragment.inside
      (Fin.last fragment.vertices)))
    (FragmentBudget.OwnedFragment.contains fragment _ (fragment.inside
      0))
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct le_rfl (Arithmetic.mul_le_mul_of_nonneg_left_direct
      displacement (FragmentArea.queryScale_nonnegative acquired
      fragment.piece faceIndex))) (by decide)

/-- The retained finite area budget also pays the original endpoint-total discrepancy. -/
theorem
  OwnedFragments.OwnedFragment.totalError_paid
  (fragment : OwnedFragments.OwnedFragment (originals := originals)
  (coefficients := coefficients) data) {density target : Coordinate}
    (budget : PairedFragmentBlocks.FragmentAreaBudget density target)
      (ownerLe : fragment.budget.tolerance ≤ budget.tolerance)
    (errorLe : (FragmentArea.queryScale acquired fragment.piece
      faceIndex * (occurrence.compared.entered.domain.geometry.box fragment.piece.column fragment.piece.row).diagonalSq)
      ≤ budget.tolerance) : (OwnedFragments.OwnedFragment.totalError
      (acquired := acquired) fragment) ≤ target := by
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct
    ownerLe errorLe) (by decide : (0 : Coordinate) ≤ 2)
  have bounded : (OwnedFragments.OwnedFragment.totalError (acquired :=
    acquired) fragment) ≤ 4 * budget.tolerance :=
    ((OwnedFragments.OwnedFragment.totalError_rate (acquired :=
      acquired) fragment).trans scaled).trans_eq (by ring1)
  exact bounded.trans budget.four_tolerance_le

/-- The original source-total bound is at most the retained common primitive slope. -/
theorem
  OwnedFragments.OwnedFragment.sourceBound_uniform
  (fragment : OwnedFragments.OwnedFragment (originals := originals)
  (coefficients := coefficients) data) :
    fragment.sourceBound ≤
      CommonPrimitiveBounds.BasisSourceCovers.primitiveSlope covers := by
  have widthSquare : fragment.width ^ 2 ≤ 1 :=
    (Arithmetic.pow_le_pow_direct fragment.width_nonnegative fragment.width_le_one 2).trans_eq (by
      decide)
  rw [OwnedFragments.OwnedFragment.width,
    PairedFragmentArea.parameterStep_sq] at widthSquare
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct widthSquare
    (CommonPrimitiveBounds.BasisSourceCovers.primitiveSlope_nonnegative
    covers)).trans_eq (mul_one _)

/-- A paid endpoint discrepancy and the common source slope give the displayed uniform total bound. -/
theorem
  OwnedFragments.OwnedFragment.totalBound_uniform
  (fragment : OwnedFragments.OwnedFragment (originals := originals)
  (coefficients := coefficients) data) {target : Coordinate}
    (errorLe : (OwnedFragments.OwnedFragment.totalError (acquired :=
      acquired) fragment) ≤ target) :
      (OwnedFragments.OwnedFragment.totalBound (acquired := acquired)
      fragment) ≤ 2 * (target +
      CommonPrimitiveBounds.BasisSourceCovers.primitiveSlope covers) :=
  Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct errorLe
    fragment.sourceBound_uniform) (by decide)

/-- Pay both local errors using the pre-acquisition cell query. The cell
square diameter is charged explicitly when selecting its query target. -/
theorem
  OwnedFragments.OwnedFragment.errors_paid_of_query
  (fragment : OwnedFragments.OwnedFragment (originals := originals)
  (coefficients := coefficients) data)
    {density target : Coordinate} (budget :
      PairedFragmentBlocks.FragmentAreaBudget density target)
    (allowanceLe : fragment.allowance ≤ 1)
    (densityLe : FragmentArea.traceDensity acquired fragment.piece
      faceIndex ≤ density)
    (ownerLe : fragment.budget.tolerance ≤ budget.tolerance)
    (query : QuerySchedule.CellQuery occurrence fragment.piece.column
      fragment.piece.row
      (Rational.Budget.Weighted.allowance budget.tolerance
        (occurrence.compared.entered.domain.geometry.box fragment.piece.column fragment.piece.row).diagonalSq))
    (sourcePaid : query.sourceMinimum ≤ index) (facePaid : query.faceIndex ≤ faceIndex) :
    OwnedFragments.OwnedFragment.areaError (acquired := acquired)
      fragment ≤ target ∧ OwnedFragments.OwnedFragment.totalError
      (acquired := acquired) fragment ≤ target := by
  have diameterNonnegative := (occurrence.compared.entered.domain.geometry.box fragment.piece.column
    fragment.piece.row).diagonalSq_nonneg
  have queryBound := query.accurate acquired fragment.piece
    (Rational.Budget.Weighted.allowance_positive budget.tolerance_positive diameterNonnegative) sourcePaid facePaid
  have errorLe : FragmentArea.queryScale acquired fragment.piece
    faceIndex *
      (occurrence.compared.entered.domain.geometry.box fragment.piece.column fragment.piece.row).diagonalSq ≤
        budget.tolerance :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct queryBound diameterNonnegative).trans
      ((Fraction.Field.mul_comm ..).trans_le (Rational.Budget.Weighted.mul_allowance_le budget.tolerance_positive.le
        diameterNonnegative))
  exact ⟨areaError_paid fragment budget allowanceLe densityLe ownerLe errorLe,
    OwnedFragments.OwnedFragment.totalError_paid fragment budget
      ownerLe errorLe⟩

end OwnedFragment
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis
