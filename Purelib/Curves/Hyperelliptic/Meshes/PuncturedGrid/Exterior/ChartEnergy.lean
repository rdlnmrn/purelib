module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ConnectedCharts
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapComparison
import Purelib.Geometry.Path.Gaussian.BoundaryRibbon
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ConnectedEnergy
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.ChartClosure
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.ParentOrientation
import Mathlib.Algebra.Ring.Defs
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ConnectedSide
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentJoins
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideChartConnections
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideComparison
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideEnergy
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalSideArea
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Path.Gaussian.IncrementArea
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementMovement
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Periods.PreparedGridPeriodPrograms
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedGridRootClosure

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib.Integration

open Purelib.Curves.Hyperelliptic

@[expose] public section

/-!
# Complete odd energy for the actual closed exterior program

The program supplies every parent's orientation. Energy consumes the same
acquired chart path and source comparison, including the second lap. The
endpoint correction to the closed polygon remains explicit for sewing.
-/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.ChartEnergy

open Purelib.Data.Gaussian.Basic.Canonical

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {totalTarget areaTarget target :
    InverseRootPolynomial.Coordinate} {minimum : Nat}
  {entry : CapComparison.Entry regular lifted differential totalTarget
    areaTarget minimum}
  {charts : Charts.Reciprocal.Disk.ConnectedCharts.ChartRequest entry.request target}
  {index : Nat} {box : Rational.Box} {sample : Charts.Reciprocal.Cap.Primitives.Sample cap
    differential index box}
  {plan : ChartClosure.ChartPlan entry charts sample} {depth readingIndex :
    Nat}

/-- Prepare energy on the actual acquired chart using the original exterior program's parent orientations and positive
energy target. -/
def energy (evaluated : ChartClosure.ChartPlan.Evaluation plan depth
  readingIndex)
    (branch : Charts.Reciprocal.HyperellipticReciprocal.originOrder curve = 1)
    (energyTarget : InverseRootPolynomial.Coordinate) (positive : 0 < energyTarget) (energyFloor : Nat) :
    Charts.Reciprocal.Disk.ConnectedEnergy.RequestedEnergy evaluated.chart energyTarget energyFloor :=
  Charts.Reciprocal.Disk.ConnectedEnergy.Evaluation.energy evaluated.chart
    branch entry.prepared.program.parents_oriented energyTarget positive energyFloor

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.ChartEnergy in
/-- This is the actual closed polygon's area. The area of its closing
increment vanishes; the trace-origin term still belongs to the open path
and is retained along with the explicit parent boundary potentials. -/
theorem energy_polygon_close (evaluated : ChartClosure.ChartPlan.Evaluation
  plan depth readingIndex)
    {energyTarget : InverseRootPolynomial.Coordinate} {energyFloor : Nat}
    (energy : Charts.Reciprocal.Disk.ConnectedEnergy.RequestedEnergy evaluated.chart energyTarget
      energyFloor) :
    Gaussian.Norm.Basic.normSq (energy.connected.energy - (-evaluated.polygon.area -
      Path.BoundaryRibbon.area evaluated.chart.original.firstValue evaluated.chart.connected.summary.total +
        energy.connected.boundary)) <
        256 * (4 * target + ((((totalTarget / 4) / 4) / 4) / 4) / 4) := by
  rw [evaluated.area_eq]
  exact energy.boundary_close

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.ChartEnergy
