module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Integration.Energy.Polygon

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.Excision
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.ConjugateRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Topology.Surface.Sewing.BilinearCombination
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonObservationLocalEnergy
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.ConjugateCombination
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Complement.ObservationLower
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation
import Purelib.Integration.Rectangular.RectangularPrimitiveModels
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Readings.AffineBasisEnergy
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Integration.Readings.RectangularClippedLocalBoundary
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfacePartition
import Purelib.Integration.Surface.PreparedSurfaceCoercivity
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Tactic.Ring

open Purelib.Topology.Surface.Sewing

open Purelib.Approximation.Rational.Budget

open Purelib.Algebra

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Integration

open Purelib

open Purelib.Curves.Hyperelliptic

open Purelib.Roots

public section

/-! The existing shared ownership request pays the conjugate boundary error
on precisely the regular faces retained after Newton annulus excision. -/

namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Complement.ConjugateComparison

attribute [local congr] FiniteSum.Fin.sumFin_congr

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : Branches.BranchCellBank curve branches higher}
  {preparation : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonPreparation original} {target radius :
    Fraction.Rational} {grid : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonGrid preparation target radius}
  {observations : RootContinuation.NewtonProtectedObservations.ProtectedObservations original} {frames :
    SquareRoot.Grid.RootFrames grid.shrunk.prepared.grid}
  {domains : PuncturedGrid.Face.DomainBanks.FaceDomainBank frames grid.faces.regulars} {sheet : Fin
    2}
  {partitions : Topology.NewtonRequestedSurfaceEnergy.SurfacePartitions observations grid} {coarse :
    Topology.NewtonRequestedSurfaceEnergy.SurfaceMeshes partitions domains sheet}
  {fixed : RootContinuation.NewtonRequestedObservationEnergy.Preflights domains sheet} {energyTarget error :
    Fraction.Rational}
  {lifted : Meshes.LiftedPuncturedGrid grid.punctured}
  {energy : Topology.NewtonRequestedSurfaceEnergy.SurfaceRequest partitions coarse fixed energyTarget} {stage : Nat}
    {cache : RootContinuation.NewtonObservationLocalEnergy.LocalMeshes.Numerics domains stage}

variable (excision : AllHoles.Excision.AllHoleExcision grid lifted)

/-- Each original remaining-face pair error meets its retained local allowance; excised faces contribute zero. -/
private theorem masked_pairError_bound (request : Surface.ConjugateRequest
  energy error) (later : request.index ≤ stage)
    (samples : energy.Readings cache) (first second : Fin genus)
    (position : Fin grid.faces.regulars.length) (piece : Fin (partitions.get position).cuts.boxes.length) :
    Gaussian.Norm.Basic.normSq (if ObservationLower.remainingFaceMask
      excision position then Surface.ConjugateRequest.pairError samples
      first second position piece else 0) ≤
      Aggregate.perTerm request.perFace (partitions.get
        position).cuts.boxes.length := open Approximation in by
  cases ObservationLower.remainingFaceMask excision position with
  | true =>
    exact (Surface.ConjugateRequest.pairError_bound request later samples
      first second position piece).le
  | false =>
      simp only [-eq_self, -iff_self, ite_eq_right (by decide : ¬ false = true), Gaussian.Norm.Basic.normSq_zero]
      have positive : 0 < request.perFace := by
        rw [request.perFace_eq]
        exact Aggregate.perTerm_positive request.positive _
      exact (Aggregate.perTerm_positive positive _).le

/-- The aggregate original pair error over the actual unexcised faces is strictly below the retained target. -/
theorem remaining_pairError_bound (request : Surface.ConjugateRequest
  energy error) (later : request.index ≤ stage)
    (samples : energy.Readings cache) (first second : Fin genus) :
    Gaussian.Norm.Basic.normSq (FiniteSum.Fin.sumFin (fun position => FiniteSum.Fin.sumFin (fun piece => (if
      ObservationLower.remainingFaceMask excision position then
      Surface.ConjugateRequest.pairError samples first second position
      piece else 0)))) < error := open Approximation in by
  have perFacePositive : 0 < request.perFace := by
    rw [request.perFace_eq]
    exact Aggregate.perTerm_positive request.positive _
  have faceBound (position : Fin grid.faces.regulars.length) :
      Gaussian.Norm.Basic.normSq (FiniteSum.Fin.sumFin (fun piece => (if
        ObservationLower.remainingFaceMask excision position then
        Surface.ConjugateRequest.pairError samples first second position
        piece else 0))) ≤ request.perFace := by
    have estimate := Gaussian.Norm.Sum.Indexed.normSq_sumFin_le _
      (Aggregate.perTerm request.perFace (partitions.get position).cuts.boxes.length)
      (fun piece => ConjugateComparison.masked_pairError_bound excision request
        later samples first second position piece)
    have payment := Aggregate.count_mul_perTerm_lt perFacePositive (partitions.get
      position).cuts.boxes.length
    have equal : ((partitions.get position).cuts.boxes.length : Fraction.Rational) ^ 2 *
        Aggregate.perTerm request.perFace (partitions.get position).cuts.boxes.length =
        ((partitions.get position).cuts.boxes.length : Fraction.Rational) *
          (((partitions.get position).cuts.boxes.length : Fraction.Rational) *
            Aggregate.perTerm request.perFace (partitions.get position).cuts.boxes.length) := by ring1
    exact (estimate.trans_lt (equal.trans_lt payment)).le
  have estimate := Gaussian.Norm.Sum.Indexed.normSq_sumFin_le _ request.perFace faceBound
  have payment := Aggregate.count_mul_perTerm_lt request.positive grid.faces.regulars.length
  have equal : (grid.faces.regulars.length : Fraction.Rational) ^ 2 * request.perFace =
      (grid.faces.regulars.length : Fraction.Rational) * ((grid.faces.regulars.length : Fraction.Rational) *
        Aggregate.perTerm error grid.faces.regulars.length) := by rw [request.perFace_eq]; ring1
  exact estimate.trans_lt (equal.trans_lt payment)

/-- The original masked combined error equals the conjugate-weighted sum of its retained component-pair errors. -/
theorem remaining_combinedError_eq (samples : energy.Readings cache) (coefficients :
  LinearAlgebra.Gaussian.Energy.GaussianVector genus)
    (position : Fin grid.faces.regulars.length) (piece : Fin (partitions.get position).cuts.boxes.length) :
    (if ObservationLower.remainingFaceMask excision position then
      Surface.ConjugateCombination.combinedError samples coefficients position piece else 0)
      =
      FiniteSum.Fin.sumFin (fun first => FiniteSum.Fin.sumFin (fun second => Gaussian.Basic.conj (coefficients
        first) * coefficients second *
        (if ObservationLower.remainingFaceMask excision position then
          Surface.ConjugateRequest.pairError samples first second position
          piece else 0))) := by
  cases ObservationLower.remainingFaceMask excision position with
  | true =>
    exact Surface.ConjugateCombination.combinedError_eq samples coefficients position piece
  | false =>
      change (0 : Gaussian.Basic.Canonical) =
        FiniteSum.Fin.sumFin (fun first => FiniteSum.Fin.sumFin
          (fun second => Gaussian.Basic.conj (coefficients first) * coefficients second * 0))
      have each (first : Fin genus) : FiniteSum.Fin.sumFin
          (fun second => Gaussian.Basic.conj (coefficients first) * coefficients second * 0) = 0 :=
        (FiniteSum.Fin.sumFin_congr (fun second => Gaussian.Basic.mul_zero _)).trans
          FiniteSum.Fin.sumFin_zero
      exact ((FiniteSum.Fin.sumFin_congr each).trans FiniteSum.Fin.sumFin_zero).symm

/-- The complete original remaining-face error equals the finite coefficient combination of the actual pair-error
totals. -/
theorem remaining_total_combinedError_eq (samples : energy.Readings cache) (coefficients :
  LinearAlgebra.Gaussian.Energy.GaussianVector genus) :
    FiniteSum.Fin.sumFin (fun position => FiniteSum.Fin.sumFin (fun piece => (if
      ObservationLower.remainingFaceMask excision position then
      Surface.ConjugateCombination.combinedError samples coefficients position piece else
      0))) =
      FiniteSum.Fin.sumFin (fun first => FiniteSum.Fin.sumFin (fun second => Gaussian.Basic.conj (coefficients
        first) * coefficients second *
        FiniteSum.Fin.sumFin (fun position => FiniteSum.Fin.sumFin (fun piece => (if
          ObservationLower.remainingFaceMask excision position then
          Surface.ConjugateRequest.pairError samples first second position
          piece else 0))))) := by
  rw [FiniteSum.Fin.sumFin_congr (fun position => FiniteSum.Fin.sumFin_congr (fun piece =>
    ConjugateComparison.remaining_combinedError_eq excision samples coefficients
    position piece))]
  rw [FiniteSum.Fin.sumFin_congr (fun position => BilinearCombination.sumFin_combination
    (fun row => Gaussian.Basic.conj (coefficients row)) coefficients (fun piece first second => (if
      ObservationLower.remainingFaceMask excision position then
      Surface.ConjugateRequest.pairError samples first second position
      piece else 0)))]
  exact BilinearCombination.sumFin_combination (fun row => Gaussian.Basic.conj (coefficients row))
    coefficients _

/-- The original remaining-face combined error is bounded by genus squared, the squared coefficient norm and the
retained target. -/
theorem remaining_combinedError_bound (request : Surface.ConjugateRequest
  energy error) (later : request.index ≤ stage)
    (samples : energy.Readings cache) (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) :
    Gaussian.Norm.Basic.normSq (FiniteSum.Fin.sumFin (fun position => FiniteSum.Fin.sumFin (fun piece => (if
      ObservationLower.remainingFaceMask excision position then
      Surface.ConjugateCombination.combinedError samples coefficients position piece else
      0)))) ≤
      (genus : Fraction.Rational) ^ 2 * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients ^ 2 *
        error := by
  rw [ConjugateComparison.remaining_total_combinedError_eq excision]
  have estimate := BilinearCombination.combination_bound (fun row => Gaussian.Basic.conj (coefficients
    row)) coefficients
    (fun first second => FiniteSum.Fin.sumFin (fun position => FiniteSum.Fin.sumFin (fun piece => (if
      ObservationLower.remainingFaceMask excision position then
      Surface.ConjugateRequest.pairError samples first second position
      piece else 0))))
    (fun first second => (ConjugateComparison.remaining_pairError_bound excision
      request later samples first second).le)
  rw [FiniteSum.Fin.sumFin_congr (fun row => Gaussian.Norm.Basic.normSq_conj (coefficients row))] at estimate
  have coefficientNorm := FiniteSum.Fin.sumFin_congr
    (fun row : Fin genus => Gaussian.Norm.Basic.normSq_eq_canonical (coefficients row))
  rw [coefficientNorm] at estimate
  exact estimate.trans_eq (by unfold Readings.PreparedObservationCoercivity.coefficientNormSq; ring1)

/-- The actual cached energy boundaries and retained local-owner boundaries differ within the paid bound on precisely
the original unexcised faces. -/
theorem remaining_boundary_error_bound (request : Surface.ConjugateRequest
  energy error) (later : request.index ≤ stage)
    (samples : energy.Readings cache) (budget : Topology.NewtonRequestedSurfaceEnergy.SurfaceRequest.Budget energy
      samples) (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) :
    Gaussian.Norm.Basic.normSq (FiniteSum.Fin.sumFin (fun position => FiniteSum.Fin.sumFin (fun piece =>
      if ObservationLower.remainingFaceMask excision position then
      (((budget.entries.get position).get piece).sample coefficients).boundaryArea -
        ((energy.meshes.get position).entries.get piece).pieces.localBoundary
          (fun column row point => Energy.Polygon.energyPrimitivePoint (FiniteSum.Fin.sumFin (fun rowIndex =>
            coefficients rowIndex * (cache.atDomain position sheet rowIndex).primitives.value column row point)))
          ((energy.meshes.get position).entries.get piece).depth else 0))) ≤
      (genus : Fraction.Rational) ^ 2 * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients ^ 2 *
        error := by
  rw [FiniteSum.Fin.sumFin_congr (fun position => FiniteSum.Fin.sumFin_congr (fun piece =>
    congrArg (fun value : Gaussian.Basic.Canonical => if
      ObservationLower.remainingFaceMask excision position then value else 0)
      (Surface.ConjugateCombination.sample_error_eq samples budget coefficients position
        piece)))]
  exact ConjugateComparison.remaining_combinedError_bound excision request later
    samples coefficients

end Purelib.Curves.Hyperelliptic.Meshes.Newton.Complement.ConjugateComparison
