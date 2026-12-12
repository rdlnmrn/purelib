module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Integration.Energy.Polygon

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBasisBounds
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Integration.Rectangular.RectangularPrimitiveGluing
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Topology.Surface.Sewing.BilinearCombination
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Integration.Readings.RectangularSeamBounds
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Topology.Polygon.Stokes
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.ReadingCaps
import Purelib.Integration.Rectangular.RectangularClippedConjugateSeams
import Purelib.Integration.Polynomial.Rectangle.ClippedExteriorCombination
import Purelib.Integration.Readings.RectangularBoundaryTranslations
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Integration.Polynomial.Rectangle.ClippedExteriorTolerance
import Purelib.LinearAlgebra.Grid.Offsets
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.RectangularPrimitiveModels
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Integration.Readings.RectangularClippedLocalBoundary
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Tactic.Ring

open Purelib.Integration.Readings
open Purelib.Integration.Rectangular

open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Surface.Sewing

open Purelib.Algebra

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Integration

open Purelib

open Purelib.Curves.Hyperelliptic

open Purelib.Roots

public section

/-!
# Requested conjugate energy comparison with stitched piece exteriors

The retained exterior includes the joining edges between local model
owners. A fixed slope ceiling chooses an overlap request which pays all
corrected seams and corner polygons, independently of the dyadic depth.
-/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainConjugateExteriorRequest

open _root_.Purelib.Data.Gaussian.Basic (conj)

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : Branches.BranchCellBank curve branches higher}
  {frames : SquareRoot.Grid.RootFrames bank.grid} {face : Meshes.PuncturedGridFaces.RegularFace bank}
      {models
    : Face.InverseModels.BranchCellBank.FaceModels frames face} {sheet : Fin 2}
  {domain : Face.Periods.PeriodDomain models sheet} {box :
    Rational.Box}

/-- A coefficient-independent request comparing the original conjugate local energy with its stitched exterior.

The fixed face slope allocates a retained reading cap, and the model request uses that exact cap on the same prepared
mesh. -/
structure ConjugateExteriorRequest (preflight : DomainBasisBounds.EnergyPreflight
  domain)
    (mesh : RectangularObservationMesh.ObservationMesh domain.cuts box) (target : Fraction.Rational) where
  /-- The original face's cached common slope and exterior-reading cap. -/ tolerance :
    Exterior.ReadingCaps.DomainPrimitives.FaceExteriorTolerance preflight mesh target
  /-- The original basis model request at the exact retained cap. -/ models :
    DomainBasisBounds.EnergyPreflight.Request preflight tolerance.budget.cap

constructive_injectivity ConjugateExteriorRequest

namespace ConjugateExteriorRequest

variable {preflight : DomainBasisBounds.EnergyPreflight domain} {mesh :
  RectangularObservationMesh.ObservationMesh domain.cuts box} {target : Fraction.Rational}

/-- Prepare the original face tolerance and request every basis model at that same retained positive cap. -/
@[expose] def build (preflight : DomainBasisBounds.EnergyPreflight domain) (mesh :
  RectangularObservationMesh.ObservationMesh domain.cuts box)
    (target : Fraction.Rational) (positive : 0 < target) :
      ConjugateExteriorRequest preflight mesh target
      :=
  let tolerance := Exterior.ReadingCaps.DomainPrimitives.FaceExteriorTolerance.build
    preflight mesh target positive
  ⟨tolerance, DomainBasisBounds.EnergyPreflight.Request.build preflight
    tolerance.budget.cap tolerance.budget.positive⟩

variable {stage : Nat}

/-- Every original conjugate basis-pair local-minus-exterior area satisfies the requested bound at a sufficient shared
model stage. -/
theorem pair_bound (request : ConjugateExteriorRequest
  preflight mesh target) (later : request.models.index ≤ stage)
    (cached : (row : Fin genus) → Face.PrimitiveData.DomainPrimitives domain
      (Periods.PeriodMatrix.standardDifferential row) stage)
    (first second : Fin genus)
    (assembly : RectangularObservationAssembly.ObservationMesh.ClippedAssembly mesh (fun column row point =>
      ⟨conj ((cached first).anchors.alignedValue (cached first).offsets column row point),
        (cached second).anchors.alignedValue (cached second).offsets column row point⟩)) :
    Gaussian.Norm.Basic.normSq (assembly.localTotal - assembly.exterior) ≤ target := by
  let left := request.models.rowAtStage stage later first
  let right := request.models.rowAtStage stage later second
  have estimate :=
    RectangularClippedConjugateSeams.ObservationMesh.ClippedAssembly.conjugate_local_sub_exterior_bound left
    right
    (cached first).anchors (cached second).anchors (cached first).offsets (cached second).offsets
      domain.patch.cell_refines assembly
  have slopeNonnegative : 0 ≤ RectangularSeamBounds.boundarySlope (preflight.overlaps.get first) :=
    Fraction.Order.Arithmetic.mul_nonneg_direct (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide)
      (Fraction.Order.Arithmetic.mul_nonneg_direct (preflight.overlaps.get first).numeratorUpper_nonnegative
        (preflight.overlaps.get first).inverseUpper_positive.le)) face.cell.box.diagonalSq_nonneg
  exact estimate.trans (request.tolerance.budget.pair_bound
    (left.edgeBound_nonnegative.trans left.edgeBound_le_globalBound) left.accurate.le right.accurate.le
    slopeNonnegative (request.tolerance.row_le first) (request.tolerance.row_le second))

/-- The conjugated coefficient expansion keeps a compact dependent assembly
type while referring to precisely the retained aligned primitive bank. -/
@[expose] def EnergyAssembly
    (cached : (row : Fin genus) → Face.PrimitiveData.DomainPrimitives domain
      (Periods.PeriodMatrix.standardDifferential row) stage)
    (mesh : RectangularObservationMesh.ObservationMesh domain.cuts box) (coefficients :
      LinearAlgebra.Gaussian.Energy.GaussianVector genus) :=
  RectangularObservationAssembly.ObservationMesh.ClippedAssembly mesh (fun column row point =>
    ⟨sumFin (fun i => Gaussian.Basic.conj (coefficients i) * Gaussian.Basic.conj ((cached
      i).anchors.alignedValue (cached i).offsets column row point)),
      FiniteSum.Fin.sumFin (fun i => coefficients i * (cached i).anchors.alignedValue (cached i).offsets column row
        point)⟩)

/-- Conjugation distributes through a finite Gaussian coefficient combination. -/
private theorem conjugate_combination {count : Nat} (coefficients values : Fin count → Gaussian.Basic.Canonical) :
    Gaussian.Basic.conj (FiniteSum.Fin.sumFin (fun i => coefficients i * values i)) = FiniteSum.Fin.sumFin (fun
      i => Gaussian.Basic.conj (coefficients i) * Gaussian.Basic.conj (values i)) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [FiniteSum.Fin.sumFin_succ, Gaussian.Basic.conj_add,
        Gaussian.Basic.conj_mul, ih, FiniteSum.Fin.sumFin_succ]

/-- Alignment adds a constant on each retained model rectangle. Its closed
energy boundary is unchanged, including the conjugated component. -/
theorem EnergyAssembly.raw_localTotal_eq
    (cached : (row : Fin genus) → Face.PrimitiveData.DomainPrimitives domain
      (Periods.PeriodMatrix.standardDifferential row) stage)
    (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) (assembly :
      EnergyAssembly cached
      mesh coefficients) :
    assembly.localTotal = mesh.pieces.localBoundary (fun column row point => Energy.Polygon.energyPrimitivePoint
      (FiniteSum.Fin.sumFin (fun i => coefficients i * (cached i).primitives.value column row point))) mesh.depth := by
  rw [assembly.localTotal_eq]
  let raw := fun column row point => Energy.Polygon.energyPrimitivePoint
    (FiniteSum.Fin.sumFin (fun i => coefficients i * (cached i).primitives.value column row point))
  let aligned := fun column row point => (⟨
    FiniteSum.Fin.sumFin (fun i => Gaussian.Basic.conj (coefficients i) * Gaussian.Basic.conj ((cached
      i).anchors.alignedValue (cached i).offsets column row point)),
    FiniteSum.Fin.sumFin (fun i => coefficients i * (cached i).anchors.alignedValue (cached i).offsets column row
      point)⟩ : Topology.Polygon.Stokes.PrimitivePoint)
  let offsets := fun column row => Energy.Polygon.energyPrimitivePoint
    (FiniteSum.Fin.sumFin (fun i => coefficients i * (cached i).offsets.values column row))
  apply mesh.pieces.localBoundary_eq_of_translation raw aligned offsets
  intro column row point
  have alignedSum : FiniteSum.Fin.sumFin (fun i => coefficients i * (cached i).anchors.alignedValue (cached i).offsets
    column row point) =
      FiniteSum.Fin.sumFin (fun i => coefficients i * (cached i).primitives.value column row point) +
        FiniteSum.Fin.sumFin (fun i => coefficients i * (cached i).offsets.values column row) := by
    rw [FiniteSum.Fin.sumFin_congr (fun i => show coefficients i * (cached i).anchors.alignedValue (cached i).offsets
      column row point =
      coefficients i * (cached i).primitives.value column row point + coefficients i * (cached i).offsets.values column
        row from by
        rw [RectangularPrimitiveGluing.PrimitiveAnchors.alignedValue]; ring1), FiniteSum.Fin.sumFin_add]
  dsimp only [raw, aligned, offsets, Energy.Polygon.energyPrimitivePoint, Topology.Polygon.Stokes.PrimitivePoint.add]
  rw [← ConjugateExteriorRequest.conjugate_combination
    coefficients (fun i => (cached i).anchors.alignedValue (cached i).offsets column row point),
    alignedSum, Gaussian.Basic.conj_add]

/-- The actual combined energy's local-minus-exterior discrepancy is bounded homogeneously by genus squared, coefficient
norm squared and the retained target. -/
theorem weighted_bound (request :
  ConjugateExteriorRequest preflight mesh target)
  (later : request.models.index ≤ stage)
    (cached : (row : Fin genus) → Face.PrimitiveData.DomainPrimitives domain
      (Periods.PeriodMatrix.standardDifferential row) stage)
    (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) (assembly :
      EnergyAssembly cached
      mesh coefficients) :
    Gaussian.Norm.Basic.normSq (assembly.localTotal - assembly.exterior) ≤
      (genus : Fraction.Rational) ^ 2 * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients ^ 2 *
        target := by
  let pairs := fun first second : Fin genus =>
    RectangularObservationAssembly.ObservationMesh.ClippedAssembly.build mesh
    (fun column row point => ⟨conj ((cached first).anchors.alignedValue (cached first).offsets column row point),
      (cached second).anchors.alignedValue (cached second).offsets column row point⟩)
  have expanded := assembly.local_sub_exterior_combination (fun i => Gaussian.Basic.conj (coefficients i))
    coefficients
    (fun i column row point => Gaussian.Basic.conj ((cached i).anchors.alignedValue (cached i).offsets column
      row point))
    (fun i column row point => (cached i).anchors.alignedValue (cached i).offsets column row point) pairs
  rw [expanded]
  have estimate := BilinearCombination.combination_bound (fun i => Gaussian.Basic.conj (coefficients
    i)) coefficients
    (fun first second => (pairs first second).localTotal - (pairs first second).exterior)
    (fun first second => request.pair_bound later cached first second (pairs first second))
  rw [FiniteSum.Fin.sumFin_congr (fun i => Gaussian.Norm.Basic.normSq_conj (coefficients i))] at estimate
  have coefficientNorm := FiniteSum.Fin.sumFin_congr
    (fun row : Fin genus => Gaussian.Norm.Basic.normSq_eq_canonical (coefficients row))
  rw [coefficientNorm] at estimate
  exact estimate.trans_eq (by unfold Readings.PreparedObservationCoercivity.coefficientNormSq; ring1)

end ConjugateExteriorRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainConjugateExteriorRequest
