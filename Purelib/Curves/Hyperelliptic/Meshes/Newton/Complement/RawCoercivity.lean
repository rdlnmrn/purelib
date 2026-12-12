module
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Topology.BranchedCover.Double.Attachment

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.AreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Complement.CenteredBoundary
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.RawRequest
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.LocalEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.NewtonCombinedPeriodArea
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyBudget
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceLower
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Complement.RawComparison
import Purelib.Curves.Hyperelliptic.Meshes.Newton.ExteriorCapJoiningEnergy
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Complement.CapEnergy
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Complement.SewnEnergy
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawBoundarySchedule
import Purelib.Curves.Hyperelliptic.Periods.NewtonRawPeriodSamples
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawCapSampling
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawJoiningSamples
import Purelib.Curves.Hyperelliptic.Topology.NewtonRawSurfaceSamples
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.RawSamples
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.FineAreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PrimitiveComparison
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.FineAreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Roots.Newton.NewtonPathBudget
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Tactic.Ring

public section

/-! Pay the full regular exterior residual before deriving raw coercivity. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.RawSamples

open Purelib.Curves
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry
open Purelib
open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {bank :
    PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank lifted} {sheet : Fin 2}
  {ordered : PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.Ordered bank sheet}
    {paired : PuncturedGrid.OrderedBranchPairs.Ordered.Paired ordered} {prepared :
    PuncturedGrid.Paired.PeriodPrograms.Prepared paired}
  {preparation : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonPreparation base.bank.toBranchCellBank}
    {radius : Fraction.Rational}
  {observations : RootContinuation.NewtonProtectedObservations.ProtectedObservations base.bank.toBranchCellBank}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {newSheet : Fin 2} {floor : Nat}
  {raw : RawRequest.RegularRawRequest prepared observations preparation radius
    regular newSheet floor}

namespace RegularRawSamples

open Purelib.Data.Rat.Fraction.Compatibility

variable {stage : Nat} {cache : PuncturedGrid.RegularDomainMeshes.RegularMeshes.Numerics
  raw.grid.domains stage}

variable {box : Rational.Box} {polynomials :
  PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap stage box} {first : Fin genus}

/-- Combine the actual observation-surface lower bound with the paid regular
cap and joining comparisons. The conclusion belongs to the same corrected
resplit period matrices as the original raw comparison. All error allowances
are chosen independently of coefficients and leave the positive observation margin. -/
theorem remaining_regular_raw_lower
    (sampleData : RegularRawSamples prepared observations preparation
      radius regular raw polynomials cache first)
    (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus)
    (commonLater : raw.index ≤ stage)
    (degree : curve.polynomial.natDegree = 2 * genus + 2)
    (observationFace : Topology.BranchedCover.Double.Attachment.Face) :
    let values := fun basis => PuncturedGrid.CanonicalEdgeValues.edgeValuation raw.grid.lifted.mesh
      (sampleData.period.triangles.get basis).values
    let aMatrix := Periods.NewtonCombinedPeriodArea.resplitPeriodMatrix prepared
      raw.grid.allocated.family.single.grid.shrunk.included raw.grid.lifted.edges raw.grid.lifted.vertices newSheet
      values false
    let bMatrix := Periods.NewtonCombinedPeriodArea.resplitPeriodMatrix prepared
      raw.grid.allocated.family.single.grid.shrunk.included raw.grid.lifted.edges raw.grid.lifted.vertices newSheet
      values true
    Topology.NewtonObservationSurfaceLower.surfaceLowerConstant observations *
      Readings.PreparedObservationCoercivity.coefficientNormSq coefficients ≤
      LinearAlgebra.Gaussian.Energy.unnormalizedEnergyForm coefficients aMatrix bMatrix := by
  intro values aMatrix bMatrix
  let surfaceEnergy := Topology.NewtonRawSurfaceSamples.RawSurfaceEnergy.build raw.surface raw.sewing raw.joining
    raw.boundary cache coefficients
  have later : raw.period.cut.index ≤ stage := raw.period_le.trans commonLater
  have boundaryLater : raw.boundary.index ≤ stage := raw.boundary_le.trans commonLater
  have contactLater := raw.boundary.contacts_le.trans boundaryLater
  have remainingLater := raw.boundary.remaining_le.trans boundaryLater
  have joinedLater := raw.boundary.joining_le.trans boundaryLater
  have surfaceLater := raw.joining.surface_le.trans joinedLater
  have sewingLater := raw.joining.sewing_le.trans joinedLater
  have joiningLater := raw.joining.joining_le.trans joinedLater
  have positive := RootContinuation.NewtonRawEnergyBudget.rawEnergyAllowance_positive observations
  have annularPaid := RootContinuation.NewtonRawEnergyBudget.rawEnergyGridTarget_annular observations
    (Annulus.AreaRequests.NewtonPreparation.outerCount preparation)
  have remainingPaid := RootContinuation.NewtonRawEnergyBudget.rawEnergyGridTarget_remaining observations
    (Annulus.AreaRequests.NewtonPreparation.outerCount preparation)
  have physicalPaid : (genus : Fraction.Rational)^2 *
    Surface.LocalEnergy.ConjugateRequest.energyAllowanceTarget genus
    (RootContinuation.NewtonRawEnergyBudget.rawEnergyAllowance observations) ≤
      16 * (RootContinuation.NewtonRawEnergyBudget.rawEnergyAllowance observations)^2 :=
    (Surface.LocalEnergy.ConjugateRequest.energyAllowanceTarget_paid positive).trans_eq (by
      ring1)
  let remaining :=
    Complement.CenteredBoundary.SynchronizedSurfaceRequests.PerimeterSamples.remainingBoundaryCentered
    raw.grid.excision surfaceEnergy.remaining raw.grid.neighbors
  have sewnLower :=
    Complement.SewnEnergy.SynchronizedSurfaceRequests.remaining_sewn_energy_lower
    raw.grid.excision raw.surface.energy raw.sewing.sewing (raw.surface.energy_le.trans surfaceLater)
    (raw.sewing.sewing_le.trans sewingLater)
    sampleData.surface.surface observationFace surfaceEnergy.faces surfaceEnergy.remaining raw.grid.neighbors positive
      raw.boundary.contacts contactLater
    sampleData.period.triangles sampleData.period.surfaces sampleData.period.pairs sampleData.period.selected positive
  have capUpper := Complement.CapEnergy.remaining_cap_energy_upper raw.grid.allocated
    raw.surface.shared raw.surface.schedule surfaceEnergy.remaining surfaceEnergy.faces
    (fun position sheet => (surfaceEnergy.whole.get sheet).get position)
    (fun position sheet => (surfaceEnergy.wholePerimeters.get sheet).get position)
    (sampleData.joining.attachments.get first) sampleData.caps.request raw.boundary.remaining remainingLater
      sampleData.surface.physical sampleData.surface.physicalFaces sampleData.joining.attachments raw.grid.neighbors
      sampleData.caps.evaluated
    (raw.surface.schedule_le.trans surfaceLater) sampleData.caps.request.minimum_le sampleData.caps.caps
    ((sampleData.caps.request.certify sampleData.caps.caps).evaluate coefficients)
      (RootContinuation.NewtonRawEnergyBudget.rawEnergyAllowance observations) positive.le physicalPaid positive
      remainingPaid
  have exteriorUpper :=
    HomogeneousPhysicalComparison.Request.Samples.remaining_exterior_energy_upper
    sampleData.period.periods raw.joining.joining sampleData.joining.evaluated sampleData.joining.attachments
    joiningLater positive degree
    coefficients remaining capUpper
  have reduced := Fraction.Order.Arithmetic.sub_le_sub_direct sewnLower exteriorUpper
  have cancel : (sampleData.period.selected.energy coefficients + remaining).im / 4 - (remaining + 2 *
    sampleData.period.periods.exterior coefficients).im / 4 =
      (sampleData.period.selected.energy coefficients - 2 * sampleData.period.periods.exterior coefficients).im / 4 :=
        by
    simp only [Gaussian.Basic.add_im, Gaussian.Basic.sub_im,
      Fraction.Field.div_eq_mul_inv_direct, -eq_self, -iff_self]
    ring1
  change _ ≤ (sampleData.period.selected.energy coefficients + remaining).im / 4 -
    (remaining + 2 * sampleData.period.periods.exterior coefficients).im / 4 at reduced
  rw [cancel] at reduced
  have period := Complement.RawComparison.Request.Samples.remaining_raw_lower
    sampleData.period.periods raw.period.cut later positive raw.sewing.annular sampleData.period.annular
    (raw.sewing.annular_le.trans sewingLater) sampleData.period.selected sampleData.period.holes coefficients
    positive annularPaid
  have combined := (Fraction.Order.Arithmetic.sub_le_sub_direct reduced (le_refl (a :=
    (RootContinuation.NewtonRawEnergyBudget.rawEnergyAllowance observations +
    RootContinuation.NewtonRawEnergyBudget.rawEnergyAllowance observations) *
    Readings.PreparedObservationCoercivity.coefficientNormSq coefficients))).trans period
  have margin := RootContinuation.NewtonRawEnergyBudget.rawEnergyAllowance_paid observations
  have scalar := congrArg (fun value : Fraction.Rational => value *
    Readings.PreparedObservationCoercivity.coefficientNormSq coefficients) margin
  apply scalar.symm.trans_le
  exact (le_of_eq (by ring1)).trans combined

end RegularRawSamples
end Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.RawSamples
