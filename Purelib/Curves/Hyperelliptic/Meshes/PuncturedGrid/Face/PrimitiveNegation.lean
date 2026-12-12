module
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy

import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Algebra.Group.Negation
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Branches.ContainedPreparedPolynomialSheets
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.PrimitiveEdgeComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Integration.InverseModel.InverseModelEdgeTransition
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.CellNegation
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Clearance.Box.Region
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularPrimitiveModels
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Approximation.InverseModelOverlap
import Purelib.Integration.InverseModel.InverseModelOverlapCocycle
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Curves.Hyperelliptic.Normalization.RegularFaceInverseModels
import Purelib.Curves.Hyperelliptic.Normalization.TransportedFaceInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Tactic.Ring
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveComparison

open Purelib.Integration.InverseModel

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Data.Gaussian.Norm

section

open Purelib

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels

open Purelib.Data.Rat

open Purelib.Integration.Rectangular.RectangularSheetGauge

open Purelib.Curves.Hyperelliptic.Comparison

open Purelib.Integration.Rectangular.PrimitiveEdgeComparison

open Purelib.Integration.Rectangular.RectangularPrimitiveModels

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Readings

public section

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace (TracedPath)
open Purelib.Polynomial.Geometry (ClearPath)
open Purelib.Curves.Hyperelliptic.Branches

/-!
# Opposite-sheet increments in the existing shared face domains

The two domains may retain different axes, cells and polynomial indices.
On any edge contained in a cell from each sheet, their actual primitive
increments sum to a requested error. The existing gauge and root transport
proofs supply the sign throughout both domains, including non-origin cells.
-/

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : Branches.BranchCellBank curve branches
    higher}
  {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {face :
    Curves.Hyperelliptic.Meshes.PuncturedGridFaces.RegularFace bank}

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples (differentialNumerator)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (RegularFace)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels.BranchCellBank (FaceModels)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods (PeriodDomain)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomains)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (DomainPrimitives)
open Purelib.Integration.InverseModel.InverseModelEdgeTransition (EdgeTransition line_one line_zero)
open Purelib.Approximation.InverseRootPolynomial (Model)
open Purelib.Integration.Rectangular.PrimitiveEdgeComparison (PrimitiveOverlapBounds PrimitiveEdgeAccuracy)
open Purelib.Data.Gaussian.Basic.Canonical

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods.PeriodDomain

/-- Read the retained oriented inverse-root model at the supplied domain cell and polynomial stage. -/
@[expose] def cellModel
    {models : FaceModels frames face} {sheet : Fin 2}
    (domain : PeriodDomain models sheet) (index : Nat) (column row : Fin (domain.steps + 1)) :
    Model curve.polynomial (domain.geometry.box column row) :=
  ((Transitions.oriented
    (domain.patch.sheets.refine index).transitions (domain.patch.sheets.refine index).gauge).ready column row).model

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods.PeriodDomain

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveNegation

/-- The oriented cell polynomial has the same value as the exact transported model refined two stages further. -/
private theorem cell_value {models : FaceModels frames face} {sheet : Fin 2}
    (domain : PeriodDomain models sheet) (differential : Differential genus)
    (index : Nat) (column row : Fin (domain.steps + 1)) (point : Gaussian) :
    (domain.cellModel index column row).value.eval point =
      ((domain.patch.transported.cell column row).model.refine (index + 2)).value.eval point :=
  domain.patch.oriented_value (entered := TracedPath.build
      (ClearPath.nil (polynomial := curve.polynomial) (ambient := face.cell.box) face.cell.box.anchor)
      (.nil face.cell.box.anchor) (models.frame.owners sheet))
    face.cell.box.contains_anchor differential (BranchIsolation.degreePositive curve)
    (LoopMonodromy.BranchCellBank.referenceAt bank _ (face.cell.anchor_mem face.member)).toLoop
      index column row point

/-- The oriented cell model keeps exactly the bound of the retained coarse model refined to this stage. -/
private theorem cell_bound {models : FaceModels frames face} {sheet : Fin 2}
    (domain : PeriodDomain models sheet) (index : Nat) (column row : Fin (domain.steps + 1)) :
    (domain.cellModel index column row).bound =
      ((domain.patch.models.ready column row).model.refine index).bound := by
  rw [PeriodDomain.cellModel,
    Transitions.oriented,
    Bank.orient_bound]
  exact (domain.patch.models.refine_bound index column row).trans
    ((domain.patch.models.ready column row).model.refine_bound index).symm

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveNegation

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks.FaceDomains

/-- The actual cached models have a negative transition on any common edge. No source-sign, winding, or canonical-gauge
premise is supplied. -/
@[expose] def cellTransition
    (domains : FaceDomains frames face) (differential : Differential genus)
    (leftColumn leftRow : Fin ((domains.domain 0).steps + 1))
    (rightColumn rightRow : Fin ((domains.domain 1).steps + 1)) (leftIndex rightIndex : Nat)
    (start finish : Gaussian)
    (leftStart : ((domains.domain 0).geometry.box leftColumn leftRow).Contains start)
    (leftFinish : ((domains.domain 0).geometry.box leftColumn leftRow).Contains finish)
    (rightStart : ((domains.domain 1).geometry.box rightColumn rightRow).Contains start)
    (rightFinish : ((domains.domain 1).geometry.box rightColumn rightRow).Contains finish) :
    InverseModelEdgeTransition.EdgeTransition
      ((domains.domain 0).cellModel leftIndex leftColumn leftRow)
      ((domains.domain 1).cellModel rightIndex rightColumn rightRow) start finish where
  leftStart := leftStart
  leftFinish := leftFinish
  rightStart := rightStart
  rightFinish := rightFinish
  sample :=
    let first := ((domains.domain 0).cellModel leftIndex leftColumn leftRow).value.eval start
    let second := ((domains.domain 1).cellModel rightIndex rightColumn rightRow).value.eval start
    ⟨first, rfl, second, rfl, ⟨true, -second, rfl, by
      dsimp only [first, second]
      rw [Gaussian.sub_eq_add_neg, neg_neg,
        ← Data.Gaussian.Basic.sub_eq_add_neg,
        PrimitiveNegation.cell_value (domains.domain 0) differential,
          PrimitiveNegation.cell_value (domains.domain 1) differential]
      have scalar := CellNegation.opposite_cells_nearest
        ((domains.domain 0).patch.transported.cell leftColumn leftRow)
        ((domains.domain 1).patch.transported.cell rightColumn rightRow)
        differential leftStart rightStart leftIndex rightIndex
      simpa only [Basic.normSq_eq_canonical] using scalar⟩⟩

/-- The values are the retained primitives used by face sewing and period comparison. Their same-oriented increment sum
pays both residual budgets. -/
theorem cell_primitive_sum_le
    (domains : FaceDomains frames face)
    {differential : Differential genus} {numerator : CoefficientPolynomial} {leftIndex rightIndex : Nat}
    (first : DomainPrimitives (domains.domain 0) differential leftIndex (numerator := numerator))
    (second : DomainPrimitives (domains.domain 1) differential rightIndex (numerator := numerator))
    (leftColumn leftRow : Fin ((domains.domain 0).steps + 1))
    (rightColumn rightRow : Fin ((domains.domain 1).steps + 1))
    (bounds : PrimitiveOverlapBounds
      (face.clearance.restrict ((domains.domain 0).patch.transported.cell leftColumn leftRow).geometry.refines)
      numerator)
    (start finish : Gaussian)
    (leftStart : ((domains.domain 0).geometry.box leftColumn leftRow).Contains start)
    (leftFinish : ((domains.domain 0).geometry.box leftColumn leftRow).Contains finish)
    (rightStart : ((domains.domain 1).geometry.box rightColumn rightRow).Contains start)
    (rightFinish : ((domains.domain 1).geometry.box rightColumn rightRow).Contains finish) :
    Basic.normSq ((first.primitives.value leftColumn leftRow finish - first.primitives.value
      leftColumn leftRow start) +
      (second.primitives.value rightColumn rightRow finish - second.primitives.value rightColumn rightRow start)) ≤
      12 * (((domains.domain 0).cellModel leftIndex leftColumn leftRow).bound +
        ((domains.domain 1).cellModel rightIndex rightColumn rightRow).bound) *
        (bounds.numeratorUpper * bounds.inverseUpper) * Basic.normSq (finish - start) := by
  let edge := domains.cellTransition differential
    leftColumn leftRow rightColumn rightRow leftIndex rightIndex
    start finish leftStart leftFinish rightStart rightFinish
  have estimate := EdgeTransition.primitive_increment_le (pairs := 0)
    edge bounds (first.primitives.dense leftColumn leftRow)
    (second.primitives.dense rightColumn rightRow)
    (first.primitives.coefficient_eq leftColumn leftRow) (second.primitives.coefficient_eq rightColumn rightRow)
    (first := 1) (last := 0) ⟨by decide, le_rfl⟩ ⟨le_rfl, by decide⟩
  rewrite [PrimitiveOverlapBounds.weight_zero] at estimate
  have sign : edge.sign = -1 := rfl
  rw [sign, InverseModelEdgeTransition.line_one, InverseModelEdgeTransition.line_zero] at estimate
  have same (a b : Gaussian) : a - (-1) * b = a + b := by ring1
  rw [same] at estimate
  have scalar := estimate.trans_eq (by rw [show (1 : Fraction.Rational) - 0 = 1 by ring1, one_pow,
    Fraction.Field.mul_one_direct])
  simpa only [Basic.normSq_eq_canonical, Primitives.dense, Primitives.value] using scalar

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks.FaceDomains

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveNegation

/-- One existing executable edge request pays the actual two-domain sum at every pair of later polynomial indices. It
reuses the cached coarse bounds. -/
theorem FaceDomains.cell_primitive_sum_accurate (domains : DomainBanks.FaceDomains frames face)
    {differential : Differential genus} {numerator : CoefficientPolynomial} {leftIndex rightIndex : Nat}
    (leftColumn leftRow : Fin ((domains.domain 0).steps + 1))
    (rightColumn rightRow : Fin ((domains.domain 1).steps + 1))
    {start finish : Gaussian} {target : InverseRootPolynomial.Coordinate}
    {bounds : PrimitiveOverlapBounds
      (face.clearance.restrict ((domains.domain 0).patch.transported.cell leftColumn leftRow).geometry.refines)
      numerator}
    (request : PrimitiveEdgeAccuracy bounds ((domains.domain 0).patch.models.ready leftColumn
      leftRow).model
      ((domains.domain 1).patch.models.ready rightColumn rightRow).model start finish target)
    (first : DomainPrimitives (domains.domain 0) differential leftIndex (numerator := numerator))
    (second : DomainPrimitives (domains.domain 1) differential rightIndex (numerator := numerator))
    (leftStart : ((domains.domain 0).geometry.box leftColumn leftRow).Contains start)
    (leftFinish : ((domains.domain 0).geometry.box leftColumn leftRow).Contains finish)
    (rightStart : ((domains.domain 1).geometry.box rightColumn rightRow).Contains start)
    (rightFinish : ((domains.domain 1).geometry.box rightColumn rightRow).Contains finish)
    (leftLater : request.index ≤ leftIndex) (rightLater : request.index ≤ rightIndex) :
    Basic.normSq ((first.primitives.value leftColumn leftRow finish - first.primitives.value
      leftColumn leftRow start) +
      (second.primitives.value rightColumn rightRow finish - second.primitives.value rightColumn rightRow start)) <
        target := by
  have bound := domains.cell_primitive_sum_le first second leftColumn leftRow rightColumn rightRow
    bounds start finish leftStart leftFinish rightStart rightFinish
  rw [PrimitiveNegation.cell_bound,
    PrimitiveNegation.cell_bound] at bound
  have leftBound := (((domains.domain 0).patch.models.ready leftColumn leftRow).model.refine_bound leftIndex).trans_le
    ((quarterRadius_antitone
      ((domains.domain 0).patch.models.ready leftColumn leftRow).model.bound_nonnegative leftLater).trans_eq
      (((domains.domain 0).patch.models.ready leftColumn leftRow).model.refine_bound request.index).symm)
  have rightBound := (((domains.domain 1).patch.models.ready rightColumn rightRow).model.refine_bound
    rightIndex).trans_le
    ((quarterRadius_antitone
      ((domains.domain 1).patch.models.ready rightColumn rightRow).model.bound_nonnegative rightLater).trans_eq
      (((domains.domain 1).patch.models.ready rightColumn rightRow).model.refine_bound request.index).symm)
  simp only [Basic.normSq_eq_canonical] at bound
  rw [Basic.normSq_eq_canonical]
  apply bound.trans_lt
  apply lt_of_le_of_lt _ request.refined_scale_lt
  exact Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (add_le_add leftBound rightBound) (by decide))
      (Fraction.Order.Arithmetic.mul_nonneg_direct bounds.numeratorUpper_nonnegative bounds.inverseUpper_positive.le))
    (Gaussian.normSq_nonneg (finish - start))

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveNegation

end
