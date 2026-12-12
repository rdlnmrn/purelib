module
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentPlans
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Connection
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Preparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Geometry.Path.Gaussian.BoundaryRibbon
import Purelib.Geometry.Path.Gaussian.IncrementArea
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementProgramCore
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.Rectangular.PathArea
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Periods.PreparedGridPeriodPrograms
import Purelib.Curves.Hyperelliptic.Periods.PreparedRootSafePeriodPrograms
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CommonScheduledTrace
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentJoins
import Purelib.Curves.Hyperelliptic.Integration.Algebraic.Period
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Integration.Budget.Trace.Family
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Integration.PreparedSwitchedRefinements
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedGridRootClosure
import Purelib.Curves.Hyperelliptic.Topology.PreparedBankRootChains
import Purelib.Curves.Hyperelliptic.Topology.PreparedRootSafeCycleStates
import Purelib.Tactic.Ring
import Purelib.Data.List.Map

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Algebra

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib.Integration

open Purelib

open Purelib.Curves.Hyperelliptic

@[expose] public section

/-! Exact period-program ownership of the weighted exterior child path. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.WeightedPeriodTrace.ExteriorProgram

open Purelib.Approximation.InverseRootPolynomial (Gaussian)

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}

/-- These are the original program's actual child integrals, in their
retained order, combined using one coefficient vector. -/
def weightedPeriodPath (program : PeriodPrograms.ExteriorProgram lifted
  differential)
    (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) (stage : Nat) : List Gaussian :=
  (program.period.initial.states (Integration.PreparedRefinementProgramCore.standardDifferentials genus)
    stage).state.parents.map (fun child =>
    FiniteSum.Fin.sumFin (fun row => coefficients row *
      (Integration.PreparedEdgeRecasting.recastCenteredEdge (Periods.PeriodMatrix.standardDifferential row)
        child).model.integralSample))

/-- Interchange a finite Gaussian list sum and its coefficient-weighted basis sum.

The original list order and coefficient vector remain fixed on both sides. -/
private theorem sum_weighted {Item : Type u} (items : List Item) (values : Item → Fin genus →
  InverseRootPolynomial.Gaussian)
    (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) :
    Gaussian.Norm.Sum.Basic.gaussianSum (items.map (fun item => FiniteSum.Fin.sumFin (fun row => coefficients row *
      values item row))) =
      FiniteSum.Fin.sumFin (fun row => coefficients row * Gaussian.Norm.Sum.Basic.gaussianSum (items.map (fun item
        => values item row))) := by
  induction items with
  | nil =>
      change (0 : InverseRootPolynomial.Gaussian) = FiniteSum.Fin.sumFin (fun row => coefficients row * 0)
      exact (FiniteSum.Fin.sumFin_congr (fun row => Gaussian.Basic.mul_zero (coefficients row))).trans
        FiniteSum.Fin.sumFin_zero |>.symm
  | cons head tail ih =>
      change FiniteSum.Fin.sumFin (fun row => coefficients row * values head row) + _ =
        FiniteSum.Fin.sumFin (fun row => coefficients row * (values head row + Gaussian.Norm.Sum.Basic.gaussianSum
          (tail.map (fun item => values item row))))
      rw [ih, ← FiniteSum.Fin.sumFin_add]
      exact FiniteSum.Fin.sumFin_congr (fun row => by ring1)

/-- Read back the total through the certified program's model, including
its switched/root-safe cells rather than assuming those models are equal. -/
theorem weightedPeriodPath_total (program : PeriodPrograms.ExteriorProgram
  lifted differential)
    (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) (stage : Nat) :
    Gaussian.Norm.Sum.Basic.gaussianSum
      (ExteriorProgram.weightedPeriodPath program
      coefficients stage) =
      FiniteSum.Fin.sumFin (fun row => coefficients row * ((program.period.program row).integral.model
        stage).integralSample) := by
  rw [ExteriorProgram.weightedPeriodPath,
    ExteriorProgram.sum_weighted]
  apply FiniteSum.Fin.sumFin_congr
  intro row
  apply congrArg (coefficients row * ·)
  rw [program.period.program_model]
  have flat := Periods.PreparedRootSafePeriodPrograms.RootClosedState.sample_eq_flat program.period.initial
    (Integration.PreparedRefinementProgramCore.standardDifferentials genus) (Periods.PeriodMatrix.standardDifferential
    row) stage
  dsimp only [Periods.PreparedGridPeriodPrograms.PeriodWalk.state]
  rw [flat, ← Rectangular.PathArea.increments_sum]
  unfold Periods.PreparedRootSafePeriodPrograms.RootClosedState.flatModel Rectangular.PathArea.increments
  rw [List.Map.map_map, List.Map.map_map]
  rfl

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.WeightedPeriodTrace.ExteriorProgram

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.WeightedPeriodTrace.SurfacePreparation
namespace CommonBasisRequest
namespace Sampled

open Purelib.Curves.Hyperelliptic.Normalization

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

variable {bounds : Charts.Reciprocal.ReciprocalPaddedInverse.UniformBounds regular.padded}
  {retained : Basis.Preparation.CommonBasisPreparation prepared}
  {basis : Charts.Reciprocal.ReciprocalPaddedBasisBounds.BasisBounds bounds}
  {target coefficientTarget : InverseRootPolynomial.Coordinate} {coverFloor floor index minimum stage
    energyFloor radialDepth : Nat}
  {box : Rational.Box} {capSample : Charts.Reciprocal.Cap.Primitives.Sample cap
    differential index box}
  {polynomials : CapBasisEnergy.RegularBasisPolynomials cap index box}

variable {request : Basis.Preparation.CommonBasisRequest retained basis
  target coefficientTarget coverFloor floor}
  {plans : request.Plans capSample polynomials minimum} {inputs : retained.Inputs index}
  {readings : Charts.Reciprocal.Disk.Basis.CommonParentPlans.Readings retained.anchors retained.sources
    request.schedule.bank plans inputs stage}
  {fans : Basis.Connection.CommonBasisRequest.FanPreparation request plans
    inputs readings energyFloor}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

/-- The synchronized trace's origin term multiplies the actual weighted
period sample. Root closure alone does not make this finite sample zero. -/
theorem period_trace_decomposition (sample :
  Basis.Connection.CommonBasisRequest.Sampled fans coefficients radialDepth)
  (periodStage : Nat) :
    CommonScheduledTrace.CommonBasisRequest.Sampled.periodTraceAt sample
      periodStage =
      Path.IncrementArea.pathArea
        (ExteriorProgram.weightedPeriodPath program
        coefficients periodStage) +
      Path.BoundaryRibbon.area
        (Charts.Reciprocal.Disk.Basis.CommonParentConnection.Samples.firstValues retained.anchors
          retained.sources request.schedule.bank
          plans inputs readings fans sample.parents).1
        (FiniteSum.Fin.sumFin (fun row => coefficients row *
          ((program.period.program row).integral.model periodStage).integralSample)) := by
  change Path.IncrementArea.traceArea _
    (ExteriorProgram.weightedPeriodPath program
    coefficients periodStage) = _
  rw [Path.IncrementArea.traceArea_eq,
    ExteriorProgram.weightedPeriodPath_total program]

end Sampled
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.WeightedPeriodTrace.SurfacePreparation.CommonBasisRequest
