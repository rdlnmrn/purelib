module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBasisBounds
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Geometry.Path.Gaussian.BoundaryRibbon
public import Purelib.Integration.Path.EnergyRibbonCombination
import Purelib.Curves.Hyperelliptic.Integration.RectangularWholeSideMagnitude
import Purelib.Curves.Hyperelliptic.Integration.RectangularWholeVerticalSideMagnitude
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Integration.Readings.RectangularMatchedObservationSides
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.ReadingCaps
public import Purelib.Curves.Hyperelliptic.Readings.RectangularMatchedEnergyRibbons
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Integration.Path.JoinedTrace
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedSideTrace
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Integration.Rectangular.RectangularPrimitiveOverlap

open Purelib.Geometry.Rectangle.Partition

open Purelib.Data.Rat.Fraction.Order

open Purelib.Integration.Readings.RectangularMatchedObservationSides

open Purelib.Curves.Hyperelliptic.Readings.RectangularMatchedEnergyRibbons.RectangularInverseModels.ObservationMesh

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib

open Purelib.Geometry

open Purelib.Integration

open Purelib.Curves.Hyperelliptic

open Purelib.Roots

public section

/-! Coefficient-independent numerical budgets on matched traces in one
retained face domain. Cached basis ribbons supply the combined energy;
the complete trace count and open endpoint correction remain explicit. -/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainMatchedEnergy

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : Branches.BranchCellBank curve branches higher}
  {frames : SquareRoot.Grid.RootFrames bank.grid} {face : Meshes.PuncturedGridFaces.RegularFace bank}
      {models
    : Face.InverseModels.BranchCellBank.FaceModels frames face} {sheet : Fin 2}
  {domain : Face.Periods.PeriodDomain models sheet} {preflight :
    DomainBasisBounds.EnergyPreflight domain}
  {leftBox rightBox : Rational.Box} {left : RectangularObservationMesh.ObservationMesh
    domain.cuts leftBox} {right : RectangularObservationMesh.ObservationMesh domain.cuts rightBox}
  {depth stage : Nat} {localTarget target : Fraction.Rational}

/-- The fixed trace-magnitude ceiling from the original slope and retained boundary-segment count. -/
@[expose] def matchedMagnitude (slope : Fraction.Rational) (segments : Nat) : Fraction.Rational :=
  2 * (slope + (segments : Fraction.Rational) ^ 2 * (2 * (4 + slope)))

/-- The original matched-trace magnitude is nonnegative when its slope is nonnegative. -/
theorem matchedMagnitude_nonnegative {slope : Fraction.Rational} (nonnegative : 0 ≤ slope) (segments : Nat) :
    0 ≤ DomainMatchedEnergy.matchedMagnitude slope segments :=
  Arithmetic.mul_nonneg_direct (by decide) (add_nonneg nonnegative
    (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _)
      (Arithmetic.mul_nonneg_direct (by decide) (add_nonneg (by decide) nonnegative))))

/-- Increasing the retained slope increases the matched-trace magnitude ceiling. -/
private theorem magnitude_mono {first last : Fraction.Rational} (bound : first ≤ last) (segments : Nat) :
    DomainMatchedEnergy.matchedMagnitude first segments ≤
      DomainMatchedEnergy.matchedMagnitude last segments :=
  Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct bound
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct le_rfl bound) (by decide))
        (Arithmetic.sq_nonneg_direct _))) (by decide)

/-- A fixed trace geometry determines the numerical stage independently of
the eventual coefficient vector. Both the allowance and model requests are
retained, so a later shared numerical bank can discharge the same request. -/
structure MatchedEnergyRequest (preflight : DomainBasisBounds.EnergyPreflight domain)
    (slope : Fraction.Rational) (segments count : Nat) (target : Fraction.Rational) where
  /-- The original trace-count budget with its retained common magnitude and positive reading cap. -/ budget :
    Path.EnergyRibbonCombination.CombinationBudget count
    (DomainMatchedEnergy.matchedMagnitude slope segments) target
  /-- The basis model request at that exact retained trace budget cap. -/ models :
    DomainBasisBounds.EnergyPreflight.Request preflight budget.cap

constructive_injectivity MatchedEnergyRequest

namespace MatchedEnergyRequest

/-- Allocate the matched-trace budget from its original geometry and request the basis models at the same positive cap.
-/
@[expose] def build (preflight : DomainBasisBounds.EnergyPreflight domain) (slope :
  Fraction.Rational) (segments count : Nat) (target : Fraction.Rational)
    (nonnegative : 0 ≤ slope) (positive : 0 < target) :
      MatchedEnergyRequest preflight slope segments count target
      :=
  let budget := Path.EnergyRibbonCombination.CombinationBudget.build count
    (DomainMatchedEnergy.matchedMagnitude slope segments) target
    (DomainMatchedEnergy.matchedMagnitude_nonnegative nonnegative segments) positive
  ⟨budget, DomainBasisBounds.EnergyPreflight.Request.build preflight budget.cap
    budget.positive⟩

variable {leftRow : Fin left.partition.y.intervals.length} {rightRow : Fin right.partition.y.intervals.length}
  {height : Fraction.Rational} {horizontal :
    ObservationMesh.MatchedHorizontalSide left right leftRow rightRow
    height}
  {leftColumn : Fin left.partition.x.intervals.length} {rightColumn : Fin right.partition.x.intervals.length}
  {coordinate : Fraction.Rational} {vertical :
    ObservationMesh.MatchedVerticalSide left right leftColumn rightColumn
    coordinate}

/-- The actual retained horizontal basis ribbons satisfy the homogeneous combined energy bound at a sufficient common
model stage. -/
theorem horizontal_combination_bound (tolerance :
  Exterior.ReadingCaps.DomainPrimitives.FaceExteriorTolerance preflight left
  localTarget)
    (trace : horizontal.Trace depth)
    (request : MatchedEnergyRequest preflight tolerance.slope
      left.boundaryColumns trace.vertices.rest.length target)
    (later : request.models.index ≤ stage)
    (cached : (row : Fin genus) → Face.PrimitiveData.DomainPrimitives domain
      (Periods.PeriodMatrix.standardDifferential row) stage)
    (ribbons : Data.Vector (Path.BoundaryRibbon.Ribbon trace.vertices.rest.length) genus)
    (readback : ∀ row, ribbons row =
      MatchedHorizontalSide.Trace.energyRibbon
      trace (cached row).anchors (cached row).offsets)
    (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) :
    Gaussian.Norm.Basic.normSq (Path.EnergyRibbonCombination.combine (fun row => coefficients row) (fun row =>
      ribbons row)).difference ≤
      (genus : Fraction.Rational) ^ 2 * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients ^ 2 *
        target := open Algebra in by
  have coefficientNorm := FiniteSum.Fin.sumFin_congr
    (fun row : Fin genus => Gaussian.Norm.Basic.normSq_eq_canonical (coefficients row))
  unfold Readings.PreparedObservationCoercivity.coefficientNormSq
  rw [← coefficientNorm]
  apply request.budget.combine_bound
  · intro row vertex
    rw [readback row]
    let accuracy := request.models.rowAtStage stage later row
    let ribbon :=
      MatchedHorizontalSide.Trace.energyRibbon
      trace (cached row).anchors (cached row).offsets
    rw [ribbon.errors_eq]
    change Gaussian.Norm.Basic.normSq ((trace.leftReadings (cached row).anchors (cached row).offsets).values
      vertex -
      (trace.rightReadings (cached row).anchors (cached row).offsets).values vertex) ≤ _
    rw [trace.leftReadings_value, trace.rightReadings_value]
    have scalar := Basic.le_trans _ _ _ (accuracy.overlap_bound (cached row).anchors (cached
      row).offsets domain.patch.cell_refines
      (trace.leftOwner (trace.vertices.indexed vertex)).column (trace.rightOwner (trace.vertices.indexed vertex)).column
      (trace.leftOwner (trace.vertices.indexed vertex)).row (trace.rightOwner (trace.vertices.indexed vertex)).row
      (trace.leftOwner (trace.vertices.indexed vertex)).contains (trace.rightOwner (trace.vertices.indexed
        vertex)).contains)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct accuracy.accurate.le (by decide))
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    simp only [ObservationMesh.MatchedHorizontalSide.Trace.leftOwner,
      ObservationMesh.MatchedHorizontalSide.Trace.rightOwner] at scalar
    exact scalar
  · intro row vertex
    rw [readback row]
    let accuracy := request.models.rowAtStage stage later row
    have estimate := Integration.RectangularWholeSideMagnitude.matched_readings_magnitude accuracy (cached row).anchors
      (cached row).offsets domain.patch.cell_refines
      (accuracy.accurate.le.trans request.budget.le_one) trace vertex
    change Gaussian.Norm.Basic.normSq
      ((trace.rightReadings (cached row).anchors (cached row).offsets).values vertex -
        (trace.rightReadings (cached row).anchors (cached row).offsets).values 0) ≤ _
    have scalar := Basic.le_trans _ _ _ estimate
      (DomainMatchedEnergy.magnitude_mono (tolerance.row_le row)
        left.boundaryColumns)
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    exact scalar

/-- The actual retained vertical basis ribbons satisfy the homogeneous combined energy bound at a sufficient common
model stage. -/
theorem vertical_combination_bound (tolerance :
  Exterior.ReadingCaps.DomainPrimitives.FaceExteriorTolerance preflight left
  localTarget)
    (trace : vertical.Trace depth)
    (request : MatchedEnergyRequest preflight tolerance.slope
      left.boundaryRows trace.vertices.rest.length target)
    (later : request.models.index ≤ stage)
    (cached : (row : Fin genus) → Face.PrimitiveData.DomainPrimitives domain
      (Periods.PeriodMatrix.standardDifferential row) stage)
    (ribbons : Data.Vector (Path.BoundaryRibbon.Ribbon trace.vertices.rest.length) genus)
    (readback : ∀ row, ribbons row =
      MatchedVerticalSide.Trace.energyRibbon
      trace (cached row).anchors (cached row).offsets)
    (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) :
    Gaussian.Norm.Basic.normSq (Path.EnergyRibbonCombination.combine (fun row => coefficients row) (fun row =>
      ribbons row)).difference ≤
      (genus : Fraction.Rational) ^ 2 * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients ^ 2 *
        target := open Algebra in by
  have coefficientNorm := FiniteSum.Fin.sumFin_congr
    (fun row : Fin genus => Gaussian.Norm.Basic.normSq_eq_canonical (coefficients row))
  unfold Readings.PreparedObservationCoercivity.coefficientNormSq
  rw [← coefficientNorm]
  apply request.budget.combine_bound
  · intro row vertex
    rw [readback row]
    let accuracy := request.models.rowAtStage stage later row
    let ribbon :=
      MatchedVerticalSide.Trace.energyRibbon
      trace (cached row).anchors (cached row).offsets
    rw [ribbon.errors_eq]
    change Gaussian.Norm.Basic.normSq ((trace.leftReadings (cached row).anchors (cached row).offsets).values
      vertex -
      (trace.rightReadings (cached row).anchors (cached row).offsets).values vertex) ≤ _
    rw [trace.leftReadings_value, trace.rightReadings_value]
    have scalar := Basic.le_trans _ _ _ (accuracy.overlap_bound (cached row).anchors (cached
      row).offsets domain.patch.cell_refines
      (trace.leftOwner (trace.vertices.indexed vertex)).column (trace.rightOwner (trace.vertices.indexed vertex)).column
      (trace.leftOwner (trace.vertices.indexed vertex)).row (trace.rightOwner (trace.vertices.indexed vertex)).row
      (trace.leftOwner (trace.vertices.indexed vertex)).contains (trace.rightOwner (trace.vertices.indexed
        vertex)).contains)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct accuracy.accurate.le (by decide))
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    simp only [ObservationMesh.MatchedVerticalSide.Trace.leftOwner,
      ObservationMesh.MatchedVerticalSide.Trace.rightOwner] at scalar
    exact scalar
  · intro row vertex
    rw [readback row]
    let accuracy := request.models.rowAtStage stage later row
    have estimate := Integration.RectangularWholeVerticalSideMagnitude.matched_vertical_readings_magnitude accuracy
      (cached row).anchors (cached row).offsets domain.patch.cell_refines
      (accuracy.accurate.le.trans request.budget.le_one) trace vertex
    change Gaussian.Norm.Basic.normSq
      ((trace.rightReadings (cached row).anchors (cached row).offsets).values vertex -
        (trace.rightReadings (cached row).anchors (cached row).offsets).values 0) ≤ _
    have scalar := Basic.le_trans _ _ _ estimate
      (DomainMatchedEnergy.magnitude_mono (tolerance.row_le row) left.boundaryRows)
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    exact scalar

end MatchedEnergyRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainMatchedEnergy
