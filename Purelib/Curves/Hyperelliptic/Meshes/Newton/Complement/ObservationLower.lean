module
import Purelib.Data.List.Search
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Topology.BranchedCover.Double.Attachment

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.Excision
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleOverlap
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Readings.AffineBasisEnergy
import Purelib.Curves.Hyperelliptic.Readings.PreparedObservationCoercivity
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonObservationLocalEnergy
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceArea
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfacePartition
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonSewnExcision
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceLower
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TriangleCornerSources
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Readings.ContainedObservationEnergy
import Purelib.Curves.Hyperelliptic.Readings.ProtectedObservationRegion
import Purelib.Integration.Surface.PreparedSurfaceCoercivity
import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

public section

/-! Observation positivity on the actual complement of the Newton annuli.
Every retained piece uses the existing complete-surface sample and budget. -/

namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Complement.ObservationLower

open Purelib
open Purelib.Algebra
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles
open Purelib.Data.Rat
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rectangle.Partition
open Purelib.LinearAlgebra.Gaussian.Energy
open Purelib.Curves.Hyperelliptic.Readings
open Purelib.Curves.Hyperelliptic.Readings.AffineBasisEnergy
open Purelib.Curves.Hyperelliptic.Topology
open Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceArea
open Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceEnergy
open Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceLower.SurfacePartition.LocalMeshes
open Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
open Purelib.Curves.Hyperelliptic.Topology.NewtonSewnExcision
open Purelib.Topology.BranchedCover.Double

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationCoercivity (coefficientNormSq)
open Purelib.Curves.Hyperelliptic.Readings.AffineBasisEnergy (AffineBasis)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_left sumFin_mul_right)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonObservationLocalEnergy.LocalMeshes (Numerics)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation NewtonGrid)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations (ProtectedObservations)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes (LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfacePartition (SurfacePartition)
open Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy (SurfacePartitions SurfaceMeshes SurfaceRequest)
open Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceLower (observationDensity surfaceLowerConstant)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchCellBank curve branches
    higher}
  {preparation : NewtonPreparation original} {target radius
    : Rational} {grid : NewtonGrid
    preparation target radius}
  {observations : ProtectedObservations original} {frames :
    Roots.SquareRoot.Grid.RootFrames grid.shrunk.prepared.grid}
  {domains : FaceDomainBank frames grid.faces.regulars}
    {sheet : Fin 2} {stage : Nat}
  {cache : Numerics domains stage}
  {lifted : LiftedPuncturedGrid grid.punctured}

/-- Select the retained regular faces outside every actual excised Newton hole. -/
@[expose] def remainingFaceMask (excision : Excision.AllHoleExcision grid lifted)
    (position : Fin grid.faces.regulars.length) : Bool :=
  !(excision.entries.any (fun entry => entry.keep (grid.faces.regulars[position.val]'position.isLt)))

/-- The lifted triangle mask agrees exactly with the remaining-face mask on both sheets and both face triangles. -/
theorem remainingFaceMask_triangleIndex (excision : Excision.AllHoleExcision grid lifted)
    (position : Fin grid.faces.regulars.length) (sheet : Fin 2) (upper : Bool) :
    (!(excision.entries.any (fun entry => AllHoleExcision.sourceMask entry
      (lifted.mesh.triangleIndex position sheet upper)))) =
        ObservationLower.remainingFaceMask excision position := by
  apply congrArg Bool.not
  induction excision.entries with
  | nil => rfl
  | cons entry tail ih =>
      change (AllHoleExcision.sourceMask entry _ || _) = (entry.keep _ || _)
      rw [AllHoleExcision.sourceMask_triangleIndex, ih]

/-- Every observation overlap on an excised face has zero area because the protected observation region lies below its
retained Newton band. -/
theorem SurfacePartition.removed_observationArea_zero
    {position : Fin grid.faces.regulars.length} (partition : NewtonObservationSurfacePartition.SurfacePartition
      observations grid position)
    (excision : Excision.AllHoleExcision grid lifted) (removed :
      ObservationLower.remainingFaceMask excision position = false)
    (site : Fin genus) (piece : Fin partition.cuts.boxes.length) : SurfacePartition.observationArea partition site piece
      = 0 := by
  have selected : excision.entries.any (fun entry => entry.keep (grid.faces.regulars[position.val]'position.isLt)) =
    true :=
    by
      cases value : excision.entries.any (fun entry => entry.keep (grid.faces.regulars[position.val]'position.isLt))
        with
      | false =>
          change (!excision.entries.any (fun entry => entry.keep (grid.faces.regulars[position.val]'position.isLt))) =
            false at removed
          rw [value] at removed
          nomatch removed
      | true => rfl
  obtain ⟨entry, _, kept⟩ := Data.List.Search.any_witness _ _ selected
  have band := (Refinement.StrictInterior.refines (grid.bands.entries.get
    entry.hole.index).selection.sample.output.strictCurrent)
  have faceIn : (grid.faces.regulars[position.val]'position.isLt).cell.box.Refines (grid.bands.box entry.hole.index) :=
    of_decide_eq_true kept
  have pieceIn := partition.cuts.refines (List.getElem_mem piece.isLt)
  have below := ((observations.energy.box_refines_region site).2.2.2.trans_lt
    (observations.region.below_state entry.hole.index)).trans_le
      (band.2.2.1.trans (faceIn.2.2.1.trans pieceIn.2.2.1))
  rw [SurfacePartition.observationArea_eq_content partition]
  exact PreparedRectangleOverlap.content_separated (Or.inr (Or.inr (Or.inr below.le)))

namespace SurfacePartition.LocalMeshes.Samples

variable {position : Fin grid.faces.regulars.length} {partition :
  NewtonObservationSurfacePartition.SurfacePartition observations grid position}
  {meshes : NewtonObservationSurfaceEnergy.LocalMeshes partition domains sheet}

/-- The retained observation lower bound survives masking an excised piece, whose observation overlap is zero. -/
theorem remaining_observation_lower (samples : LocalMeshes.Samples meshes cache)
    (excision : Excision.AllHoleExcision grid lifted) (piece : Fin partition.cuts.boxes.length)
    (budget : AffineBasis.SurfaceBudget (samples.readings.get piece).affine)
    (coefficients : GaussianVector genus) (face : Attachment.Face) (site : Fin genus) :
    SurfacePartition.observationArea partition site piece * (NewtonObservationSurfaceLower.observationDensity
      observations coefficients site / 4) ≤
      if ObservationLower.remainingFaceMask excision position then
        (budget.sample coefficients).affineEnergy else 0 := by
  cases kept : ObservationLower.remainingFaceMask excision position with
  | true => exact Samples.observation_lower samples piece budget coefficients face site
  | false =>
      rw [SurfacePartition.removed_observationArea_zero
        partition excision kept site piece, zero_mul]
      exact le_refl _

end SurfacePartition.LocalMeshes.Samples

namespace SurfaceRequest

variable {partitions : SurfacePartitions observations grid} {coarse :
  SurfaceMeshes partitions domains sheet}
  {fixed : Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy.Preflights domains sheet} {error :
    Rational}
  {request : NewtonRequestedSurfaceEnergy.SurfaceRequest partitions coarse fixed error} {samples :
    request.Readings cache}

/-- The sum of retained complement affine energies pays the observation lower bound after the finite genus factor. -/
theorem Budget.remaining_observation_lower (excision : Excision.AllHoleExcision grid lifted) (budget :
  SurfaceRequest.Budget request samples) (coefficients : GaussianVector genus)
    (face : Attachment.Face) :
    observations.energy.lower * PreparedObservationCoercivity.coefficientNormSq coefficients / 4 ≤
      (genus : Rational) * FiniteSum.Fin.sumFin (fun position => FiniteSum.Fin.sumFin (fun piece =>
        (if ObservationLower.remainingFaceMask excision position then
          (((budget.entries.get position).get piece).sample coefficients).affineEnergy else 0))) := by
  have siteBound (site : Fin genus) :
      observations.energy.area * (NewtonObservationSurfaceLower.observationDensity observations coefficients site / 4) ≤
        FiniteSum.Fin.sumFin (fun position => FiniteSum.Fin.sumFin (fun piece => (if
          ObservationLower.remainingFaceMask excision position then
          (((budget.entries.get position).get piece).sample coefficients).affineEnergy else 0))) := by
    have bound := Order.Positivity.sumFin_mono _ _ (fun position => Order.Positivity.sumFin_mono _ _
      (fun piece =>
        SurfacePartition.LocalMeshes.Samples.remaining_observation_lower
        (samples.get position) excision piece ((budget.entries.get position).get piece) coefficients face site))
    have area : FiniteSum.Fin.sumFin (fun position => FiniteSum.Fin.sumFin (fun piece =>
      SurfacePartition.observationArea (partitions.get position) site piece *
        (NewtonObservationSurfaceLower.observationDensity observations coefficients site / 4))) =
        observations.energy.area * (NewtonObservationSurfaceLower.observationDensity observations coefficients site / 4)
          := by
      rw [FiniteSum.Fin.sumFin_congr (fun position => FiniteSum.Fin.sumFin_mul_right (SurfacePartition.observationArea
        (partitions.get position) site) _),
        FiniteSum.Fin.sumFin_mul_right, NewtonObservationSurfaceArea.surface_observation_area]
    exact (le_of_eq area.symm).trans bound
  have bound := Order.Positivity.sumFin_mono _ _ siteBound
  rw [FiniteSum.Fin.Rational.sum_constant] at bound
  have original := observations.uniform_lower coefficients face
  rw [observations.energy.surfaceEnergy_eq] at original
  have divided := Arithmetic.mul_le_mul_of_nonneg_right_direct original
    (show (0 : Rational) ≤ (4 : Rational)⁻¹ by decide)
  have equal : FiniteSum.Fin.sumFin (fun site => observations.energy.area *
    (NewtonObservationSurfaceLower.observationDensity observations coefficients site / 4)) =
      (observations.energy.area * FiniteSum.Fin.sumFin (fun site => NewtonObservationSurfaceLower.observationDensity
        observations coefficients site)) * (4 : Rational)⁻¹ := by
    rw [FiniteSum.Fin.sumFin_congr (fun site => show observations.energy.area *
      (NewtonObservationSurfaceLower.observationDensity observations coefficients site / 4) =
      (observations.energy.area * NewtonObservationSurfaceLower.observationDensity observations coefficients site) * (4
        : Rational)⁻¹ from by
        rw [Fraction.Field.div_eq_mul_inv_direct]; ring1), FiniteSum.Fin.sumFin_mul_right,
          FiniteSum.Fin.sumFin_mul_left]
  rw [equal] at bound
  exact divided.trans bound

/-- Homogeneous positive affine energy on the retained complement. -/
theorem Budget.remaining_affine_lower (excision : Excision.AllHoleExcision grid lifted) (budget : SurfaceRequest.Budget
  request samples) (coefficients : GaussianVector genus)
    (face : Attachment.Face) :
    NewtonObservationSurfaceLower.surfaceLowerConstant observations * PreparedObservationCoercivity.coefficientNormSq
      coefficients ≤
      FiniteSum.Fin.sumFin (fun position => FiniteSum.Fin.sumFin (fun piece =>
        (if ObservationLower.remainingFaceMask excision position then
          (((budget.entries.get position).get piece).sample coefficients).affineEnergy else 0))) := by
  let energy := FiniteSum.Fin.sumFin (fun position => FiniteSum.Fin.sumFin (fun piece =>
    (if ObservationLower.remainingFaceMask excision position then
      (((budget.entries.get position).get piece).sample coefficients).affineEnergy else 0)))
  have nonnegative : 0 ≤ energy := by
    have inner (position : Fin grid.faces.regulars.length) := Order.Positivity.sumFin_mono
      (fun _ => (0 : Rational))
      (fun piece => if ObservationLower.remainingFaceMask excision
        position then
        (((budget.entries.get position).get piece).sample coefficients).affineEnergy else 0) (fun piece =>
        by
        cases ObservationLower.remainingFaceMask excision position with
        | false => exact le_refl _
        | true =>
          exact (samples.get position).piece_affine_nonnegative piece ((budget.entries.get position).get piece)
            coefficients)
    have nonnegativeInner (position : Fin grid.faces.regulars.length) : 0 ≤ FiniteSum.Fin.sumFin (fun piece =>
        (if ObservationLower.remainingFaceMask excision position then
          (((budget.entries.get position).get piece).sample coefficients).affineEnergy else 0)) :=
      (FiniteSum.Fin.sumFin_zero).symm.trans_le (inner position)
    exact (FiniteSum.Fin.sumFin_zero).symm.trans_le
      (Order.Positivity.sumFin_mono (fun _ => (0 : Rational)) _ nonnegativeInner)
  have factorPositive : 0 < (genus : Rational) + 1 := by
    calc
      0 < (1 : Rational) := by decide
      _ = 0 + 1 := by ring1
      _ ≤ (genus : Rational) + 1 := Arithmetic.add_le_add_right_direct
        (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le genus)) 1
  have genusLe : (genus : Rational) ≤ (genus : Rational) + 1 := by
    calc
      (genus : Rational) = (genus : Rational) + 0 := by ring1
      _ ≤ (genus : Rational) + 1 :=
        Arithmetic.add_le_add_direct (le_refl _) (by decide)
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := (genus : Rational) + 1) _ factorPositive
  calc
    _ = (NewtonObservationSurfaceLower.surfaceLowerConstant observations * ((genus : Rational) + 1)) *
      PreparedObservationCoercivity.coefficientNormSq coefficients := by
      ring1
    _ = (observations.energy.lower / 4) * PreparedObservationCoercivity.coefficientNormSq coefficients := by
      rw [NewtonObservationSurfaceLower.surfaceLowerConstant, Fraction.Field.div_mul_cancel_of_ne _ _
        factorPositive.ne']
    _ = observations.energy.lower * PreparedObservationCoercivity.coefficientNormSq coefficients / 4 := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]; ring1
    _ ≤ (genus : Rational) * energy :=
      Budget.remaining_observation_lower
      excision budget coefficients face
    _ ≤ ((genus : Rational) + 1) * energy := Arithmetic.mul_le_mul_of_nonneg_right_direct
      genusLe nonnegative
    _ = _ := by ring1

/-- The retained boundary sum keeps the observation margin. The full error budget pays every retained piece, so excision
cannot hide a negative error. -/
theorem remaining_boundary_lower (excision : Excision.AllHoleExcision grid lifted) (request :
  NewtonRequestedSurfaceEnergy.SurfaceRequest partitions coarse fixed error) (later : request.index ≤ stage)
    (samples : request.Readings cache) (coefficients : GaussianVector genus) (face :
      Attachment.Face) :
    (NewtonObservationSurfaceLower.surfaceLowerConstant observations - error) *
      PreparedObservationCoercivity.coefficientNormSq coefficients ≤
      FiniteSum.Fin.sumFin (fun position => FiniteSum.Fin.sumFin (fun piece =>
        (if ObservationLower.remainingFaceMask excision position then
          ((((request.budget later samples).entries.get position).get piece).sample coefficients).boundaryArea.im / 4
          else 0))) := by
  let budget := request.budget later samples
  have normNonnegative : 0 ≤ PreparedObservationCoercivity.coefficientNormSq coefficients := by
    have bound := Order.Positivity.sumFin_mono (fun _ : Fin genus => (0 : Rational))
      (fun row => Data.Gaussian.Basic.Canonical.normSq (coefficients row))
      (fun row => Data.Gaussian.Basic.Canonical.normSq_nonneg (coefficients row))
    exact (FiniteSum.Fin.sumFin_zero).symm.trans_le bound
  have pieceLower (position : Fin grid.faces.regulars.length) (piece : Fin (partitions.get position).cuts.boxes.length)
    :
      (if ObservationLower.remainingFaceMask excision position then
        (((budget.entries.get position).get piece).sample coefficients).affineEnergy else 0) -
        PreparedObservationCoercivity.coefficientNormSq coefficients * ((budget.entries.get position).get piece).total ≤
      (if ObservationLower.remainingFaceMask excision position then
        (((budget.entries.get position).get piece).sample coefficients).boundaryArea.im / 4 else 0) := by
    cases ObservationLower.remainingFaceMask excision position with
    | true => exact ((budget.entries.get position).get piece).energy_lower coefficients
    | false =>
        have totalNonnegative : 0 ≤ ((budget.entries.get position).get piece).total := by
          let entry := (budget.entries.get position).get piece
          rw [entry.total_eq]
          have bound := Order.Positivity.sumFin_mono
            (fun _ => (0 : Rational)) (fun face => (entry.triangles.get face).total)
            (fun face => by
              rw [(entry.triangles.get face).total_eq]
              exact add_nonneg (add_nonneg (entry.triangles.get face).products.first_nonnegative
                (entry.triangles.get face).products.second_nonnegative)
                (entry.triangles.get face).products.mixed_nonnegative)
          exact (FiniteSum.Fin.sumFin_zero).symm.trans_le bound
        have bound := Arithmetic.neg_le_neg_direct
          (Arithmetic.mul_nonneg_direct normNonnegative totalNonnegative)
        calc
          0 - PreparedObservationCoercivity.coefficientNormSq coefficients *
            ((budget.entries.get position).get piece).total =
              -(PreparedObservationCoercivity.coefficientNormSq coefficients *
                ((budget.entries.get position).get piece).total) := by ring1
          _ ≤ -(0 : Rational) := bound
          _ = 0 := by decide
  have boundary := Order.Positivity.sumFin_mono _ _ (fun position => Order.Positivity.sumFin_mono _ _
    (pieceLower position))
  have errorSum : FiniteSum.Fin.sumFin (fun position => FiniteSum.Fin.sumFin (fun piece =>
      PreparedObservationCoercivity.coefficientNormSq coefficients * ((budget.entries.get position).get piece).total)) =
      PreparedObservationCoercivity.coefficientNormSq coefficients * budget.total := by
    rw [FiniteSum.Fin.sumFin_congr (fun position => FiniteSum.Fin.sumFin_mul_left _ (fun piece => ((budget.entries.get
      position).get piece).total)),
      FiniteSum.Fin.sumFin_mul_left, budget.total_eq]
  rw [FiniteSum.Fin.sumFin_congr (fun position => FiniteSum.Fin.sumFin_sub _ _),
    FiniteSum.Fin.sumFin_sub, errorSum] at boundary
  have positive :=
    Budget.remaining_affine_lower excision
    budget coefficients face
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct (request.budget_total_lt later samples).le
    normNonnegative
  have lower := (Arithmetic.sub_le_sub_direct positive paid).trans boundary
  exact (le_of_eq (by ring1)).trans lower

end SurfaceRequest
end Purelib.Curves.Hyperelliptic.Meshes.Newton.Complement.ObservationLower
