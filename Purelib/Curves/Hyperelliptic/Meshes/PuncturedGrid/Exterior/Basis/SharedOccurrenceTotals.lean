module
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentIndices
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PerimeterSamples
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalRunBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.CommonPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Integration.Path.CenteredPathIncrements
import Purelib.Integration.Path.NoisyPathArea
import Purelib.Integration.Path.PairedAreaReversal
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace
import Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedOccurrenceRuns
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.HorizontalOccurrenceTotals
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.VerticalOccurrenceTotals
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PerimeterReadback
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SharedPhysicalPerimeterReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SideRemainders
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceGeometry
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SegmentSideSources
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Topology.Polygon.Stokes

open Purelib.Integration.Rectangular

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Geometry.Rectangle.Partition

open Purelib.Integration.Path.CenteredPathIncrements

open Purelib.Curves

open Purelib.Geometry

open Purelib.Integration

open Purelib

open Purelib.Curves.Hyperelliptic

@[expose] public section

/-! Exact physical path readback through the retained rectangle-side selection. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedOccurrenceTotals

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PerimeterSamples

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedHorizontalRuns
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedRunBudgets.SharedHorizontalRuns

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {program : PeriodPrograms.ExteriorProgram lifted differential} {prepared :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
    regular domains program}

open Purelib.Integration.InverseModel.RectangularInverseModels

namespace SharedOccurrenceRuns
variable (retained : Preparation.CommonBasisPreparation prepared)
  {index : Nat} (inputs : retained.Inputs index)
  (outer : Fin prepared.occurrences.length) {stage : Nat}
  {cuts : RectangularSegmentSplitting.GridCuts ((domains.get
    (ParentIndices.occurrenceAt prepared.occurrences
    outer).sideOccurrence.position).domain
    (ParentIndices.occurrenceAt prepared.occurrences
      outer).sideOccurrence.sheet).geometry}
  {meshBox : Rational.Box} {mesh : RectangularObservationMesh.ObservationMesh cuts meshBox}
  (traces : Paths.RectangularPerimeterTraces.PerimeterTraces mesh) (cache :
    RegularDomainMeshes.RegularMeshes.Numerics domains stage)
  (banks : SharedPerimeter.Banks (occurrence :=
    ParentIndices.occurrenceAt prepared.occurrences outer) traces
    cache)
  (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus)

variable {allowance : InverseRootPolynomial.Coordinate} (budget : Path.NoisyPathArea.LengthErrorBudget
  (Paths.RectangularDyadicPairedTrace.dyadicCount mesh.depth) allowance)
  (owners : OwnerRequest
    (ParentIndices.occurrenceAt prepared.occurrences outer)
    budget.tolerance) (later : owners.index ≤ stage)
  {junctionAllowance : InverseRootPolynomial.Coordinate} (junctionBudget :
    Path.NoisyPathArea.LengthErrorBudget 1 junctionAllowance)
  (junctionOwners : OwnerRequest
    (ParentIndices.occurrenceAt prepared.occurrences outer)
    junctionBudget.tolerance)
  (junctionLater : junctionOwners.index ≤ stage)
  (blocks : ParentBank.ParentBlockBank
    (ParentIndices.occurrenceAt prepared.occurrences outer) mesh
    (ParentIndices.occurrenceAt prepared.occurrences
      outer).sourceVertical (ParentIndices.occurrenceAt
      prepared.occurrences outer).sourceForward)
  (boxEq : meshBox = (base.faces.regulars[(ParentIndices.occurrenceAt prepared.occurrences
    outer).sideOccurrence.position.val]'(ParentIndices.occurrenceAt prepared.occurrences
      outer).sideOccurrence.position.isLt).cell.box)

/-- A property holding in each grid-side branch holds for the dependent case split on the retained side. -/
private theorem side_rec_property {side : Meshes.GridLiftedDualSteps.GridSide} {T : Sort u}
    (bottom : side = .bottom → T) (right : side = .right → T)
    (top : side = .top → T) (left : side = .left → T) (P : T → Prop)
    (hb : ∀ h, P (bottom h)) (hr : ∀ h, P (right h))
    (ht : ∀ h, P (top h)) (hl : ∀ h, P (left h)) :
    P ((Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps.GridSide.rec (motive := fun t => side = t → T) bottom
      right top left
      side) rfl) := by
  cases side with
  | bottom => exact hb rfl
  | right => exact hr rfl
  | top => exact ht rfl
  | left => exact hl rfl

/-- Applying a grid-side equality transport agrees with the original value after transporting its argument. -/
private theorem transport_apply {a b : Meshes.GridLiftedDualSteps.GridSide} {T : Sort u}
    (value : b = a → T) (equal : a = b) (selfEq : b = b) :
    (Eq.rec (motive := fun x _ => b = x → T) value equal) selfEq = value equal.symm := by
  cases equal
  rfl

/-- Equality transport of side capacity and area preserves the original physical run bank. -/
private theorem physical_side_cast (capacity : Meshes.GridLiftedDualSteps.GridSide → Nat) (area :
  Meshes.GridLiftedDualSteps.GridSide → InverseRootPolynomial.Gaussian)
    {first last : Meshes.GridLiftedDualSteps.GridSide} (equal : first = last)
    (bank : PhysicalRunBank retained inputs outer
      coefficients stage mesh.depth (capacity last) (area last)
      (max allowance junctionAllowance) (max budget.tolerance junctionBudget.tolerance)) :
    (Eq.mpr (congrArg (fun side => PhysicalRunBank
      retained inputs outer coefficients stage mesh.depth
      (capacity side) (area side) (max allowance junctionAllowance)
      (max budget.tolerance junctionBudget.tolerance)) equal) bank).physical = bank.physical := by
  cases equal
  rfl

/-- The actual occurrence builder preserves the selected oriented physical word. -/
theorem build_increments :
    (List.ofFn (SharedOccurrenceRuns.build
      retained inputs outer traces cache banks coefficients
      budget owners later junctionBudget junctionOwners junctionLater blocks boxEq).physical).flatten =
      let sample := (banks.sample traces cache coefficients).get traces cache coefficients
        (ParentIndices.occurrenceAt prepared.occurrences
          outer).sideOccurrence.side
      if (ParentIndices.occurrenceAt prepared.occurrences
        outer).sourceForward then Sample.increments sample
      else Path.PairedAreaReversal.reverseIncrements (Sample.increments sample) := by
  unfold SharedOccurrenceRuns.build
  apply SharedOccurrenceRuns.side_rec_property
    (T := PhysicalRunBank retained inputs outer
    coefficients stage mesh.depth
    (SharedOccurrenceRuns.sideCapacity outer
      (mesh := mesh))
      (SharedOccurrenceRuns.sideArea outer traces
      cache banks coefficients)
    (max allowance junctionAllowance) (max budget.tolerance junctionBudget.tolerance))
    _ _ _ _ (fun bank => (List.ofFn bank.physical).flatten = _)
  · intro side
    dsimp only [Eq.ndrec]
    rw [SharedOccurrenceRuns.transport_apply]
    erw
      [SharedOccurrenceRuns.physical_side_cast
      (retained := retained) (inputs := inputs) (outer := outer)
      (coefficients := coefficients) (budget := budget) (junctionBudget := junctionBudget) (equal := side)
      (capacity := fun side => match side with
        | .bottom | .top => 2 * mesh.boundaryColumns + 1
        | .left | .right => 2 * mesh.boundaryRows + 1)
      (area := fun side => ((banks.sample traces cache coefficients).get traces cache coefficients side).centeredArea)]
    have words := congrArg (fun chosen =>
      Sample.increments ((banks.sample traces cache coefficients).get traces cache
        coefficients chosen)) side
    rw [words]
    exact
      HorizontalOccurrenceTotals.SharedHorizontalRuns.forOccurrence_increments
      retained inputs outer traces.bottom cache banks.bottom coefficients
      budget owners later junctionBudget junctionOwners junctionLater blocks _ _ boxEq
  · intro side
    dsimp only [Eq.ndrec]
    rw [SharedOccurrenceRuns.transport_apply]
    erw
      [SharedOccurrenceRuns.physical_side_cast
      (retained := retained) (inputs := inputs) (outer := outer)
      (coefficients := coefficients) (budget := budget) (junctionBudget := junctionBudget) (equal := side)
      (capacity := fun side => match side with
        | .bottom | .top => 2 * mesh.boundaryColumns + 1
        | .left | .right => 2 * mesh.boundaryRows + 1)
      (area := fun side => ((banks.sample traces cache coefficients).get traces cache coefficients side).centeredArea)]
    have words := congrArg (fun chosen =>
      Sample.increments ((banks.sample traces cache coefficients).get traces cache
        coefficients chosen)) side
    rw [words]
    exact
      VerticalOccurrenceTotals.SharedVerticalRuns.forOccurrence_increments
      retained inputs outer traces.right cache banks.right coefficients
      budget owners later junctionBudget junctionOwners junctionLater blocks _ _ boxEq
  · intro side
    dsimp only [Eq.ndrec]
    rw [SharedOccurrenceRuns.transport_apply]
    erw
      [SharedOccurrenceRuns.physical_side_cast
      (retained := retained) (inputs := inputs) (outer := outer)
      (coefficients := coefficients) (budget := budget) (junctionBudget := junctionBudget) (equal := side)
      (capacity := fun side => match side with
        | .bottom | .top => 2 * mesh.boundaryColumns + 1
        | .left | .right => 2 * mesh.boundaryRows + 1)
      (area := fun side => ((banks.sample traces cache coefficients).get traces cache coefficients side).centeredArea)]
    have words := congrArg (fun chosen =>
      Sample.increments ((banks.sample traces cache coefficients).get traces cache
        coefficients chosen)) side
    rw [words]
    exact
      HorizontalOccurrenceTotals.SharedHorizontalRuns.forOccurrence_increments
      retained inputs outer traces.top cache banks.top coefficients
      budget owners later junctionBudget junctionOwners junctionLater blocks _ _ boxEq
  · intro side
    dsimp only [Eq.ndrec]
    rw [SharedOccurrenceRuns.transport_apply]
    erw
      [SharedOccurrenceRuns.physical_side_cast
      (retained := retained) (inputs := inputs) (outer := outer)
      (coefficients := coefficients) (budget := budget) (junctionBudget := junctionBudget) (equal := side)
      (capacity := fun side => match side with
        | .bottom | .top => 2 * mesh.boundaryColumns + 1
        | .left | .right => 2 * mesh.boundaryRows + 1)
      (area := fun side => ((banks.sample traces cache coefficients).get traces cache coefficients side).centeredArea)]
    have words := congrArg (fun chosen =>
      Sample.increments ((banks.sample traces cache coefficients).get traces cache
        coefficients chosen)) side
    rw [words]
    exact
      VerticalOccurrenceTotals.SharedVerticalRuns.forOccurrence_increments
      retained inputs outer traces.left cache banks.left coefficients
      budget owners later junctionBudget junctionOwners junctionLater blocks _ _ boxEq

end SharedOccurrenceRuns
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedOccurrenceTotals
