module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartAreaRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartEnergy
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentCells
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentOwners
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexTree
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives
import Purelib.Integration.Path.BoundaryRibbon
import Purelib.Integration.Path.IncrementArea
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore
import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Riemann.RootContinuation.RootRadialBoundary
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartEnergyBoundary
import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.EnergyRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcCoarsening
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcOwners
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartReadings
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexPaths
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexRequests
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalRootChannels
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Riemann.Integration.PreparedConstantModels
import Purelib.Riemann.Normalization.InverseModelRootChannels
import Purelib.Riemann.Normalization.InverseModelRootSamples
import Purelib.Riemann.RootContinuation.CertifiedSquareRoot
import Purelib.Riemann.RootContinuation.RootRadialGeometry
import Purelib.Riemann.RootContinuation.SquareRootChannelOwnership
import Purelib.Riemann.Topology.SquareRootContinuationChain

open Purelib

open Purelib.Data.Rat

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib.Integration

open Purelib.Riemann

public section

/-!
# Cached odd cap energy blocks

Each block comes from an actual chart evaluation and its generated fans.
The restored connection consumes these cached radial endpoints and errors
without evaluating a polynomial or radial path again.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.EnergyBlocks

open Purelib.Data.Gaussian.Basic.Canonical

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {differential :
  Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {index : Nat} {box : Rational.Box} {sample : Cap.Primitives.Sample cap
    differential index box}

set_option genInjectivity false in
/-- One cached radial endpoint reading with its sample evaluation and finite radial area. -/
structure RadialEndpoint (sample : Cap.Primitives.Sample cap differential index box) (depth : Nat) where
  /-- The original retained root-coordinate reading. -/
  root : Normalization.InverseRootPolynomial.Gaussian
  /-- The original chart value at the retained root reading. -/
  value : Normalization.InverseRootPolynomial.Gaussian
  /-- The retained value is exactly the original sample polynomial evaluated at its root. -/
  value_eq : value = sample.primitive.value.eval root
  /-- The retained original radial area at the root and shared depth. -/
  radial : Normalization.InverseRootPolynomial.Gaussian
  /-- The radial value equals its exact original finite radial-area computation. -/
  radial_eq : radial = RootContinuation.RootRadialGeometry.radialArea sample.primitive.value.eval depth root

set_option genInjectivity false in
/-- Total, energy lower-bound and residual laws for one cached odd-cap energy block. -/
structure EnergyBlockLaws (target energyTarget : Normalization.InverseRootPolynomial.Coordinate)
    {depth : Nat} (first last : RadialEndpoint sample depth)
    {path : List Normalization.InverseRootPolynomial.Gaussian}
    (summary : Path.IncrementArea.Summary path)
    (energy error : Normalization.InverseRootPolynomial.Gaussian) : Prop where
  /-- The retained path total equals the original last chart value minus the first. -/
  total_eq : summary.total = last.value - first.value
  /-- The retained imaginary fan energy divided by four is at least minus the energy target. -/
  lower : -energyTarget ≤ energy.im / 4
  /-- The residual is exactly fan energy minus the original path, endpoint and radial boundary expression. -/
  error_eq : error = energy - (-summary.area - Path.BoundaryRibbon.area first.value last.value +
    last.radial - first.radial)
  /-- The retained residual squared norm is at most the original comparison target. -/
  bounded : Gaussian.Norm.Basic.normSq error ≤ target

set_option genInjectivity false in
/-- A cached odd-cap chart energy with its original path, radial endpoints and paid error.

Keep the actual sample, depth, endpoint evaluations, finite path summary and imaginary-energy lower bound. -/
structure EnergyBlock (sample : Cap.Primitives.Sample cap differential index box)
    (depth : Nat) (target energyTarget : Normalization.InverseRootPolynomial.Coordinate) where
  /-- The cached initial radial endpoint reading and evaluation. -/
  first : RadialEndpoint sample depth
  /-- The cached final radial endpoint reading and evaluation. -/
  last : RadialEndpoint sample depth
  /-- The original complete chart increment path. -/
  path : List Normalization.InverseRootPolynomial.Gaussian
  /-- The finite area summary of the exact retained chart path. -/
  summary : Path.IncrementArea.Summary path
  /-- The actual retained fan energy. -/
  energy : Normalization.InverseRootPolynomial.Gaussian
  /-- The retained fan-minus-boundary Gaussian residual. -/
  error : Normalization.InverseRootPolynomial.Gaussian
  /-- Total, imaginary-energy and residual comparison laws for the retained block. -/
  laws : EnergyBlockLaws target energyTarget first last summary energy error

constructive_injectivity EnergyBlock

namespace EnergyBlock

section

variable {depth : Nat} {target energyTarget : Normalization.InverseRootPolynomial.Coordinate}

/-- The original first retained root-coordinate reading. -/
abbrev firstRoot (block : EnergyBlock sample depth target energyTarget) :
    Normalization.InverseRootPolynomial.Gaussian :=
  block.first.root

/-- The original final retained root-coordinate reading. -/
abbrev lastRoot (block : EnergyBlock sample depth target energyTarget) :
    Normalization.InverseRootPolynomial.Gaussian :=
  block.last.root

/-- The original chart value at the retained first root reading. -/
abbrev firstValue (block : EnergyBlock sample depth target energyTarget) :
    Normalization.InverseRootPolynomial.Gaussian :=
  block.first.value

/-- The original chart value at the retained final root reading. -/
abbrev lastValue (block : EnergyBlock sample depth target energyTarget) :
    Normalization.InverseRootPolynomial.Gaussian :=
  block.last.value

/-- The retained original radial area at the first root and shared depth. -/
abbrev firstRadial (block : EnergyBlock sample depth target energyTarget) :
    Normalization.InverseRootPolynomial.Gaussian :=
  block.first.radial

/-- The retained original radial area at the final root and shared depth. -/
abbrev lastRadial (block : EnergyBlock sample depth target energyTarget) :
    Normalization.InverseRootPolynomial.Gaussian :=
  block.last.radial

/-- The retained first value is exactly the original sample polynomial evaluated at its first root. -/
theorem first_value (block : EnergyBlock sample depth target energyTarget) :
    block.firstValue = sample.primitive.value.eval block.firstRoot :=
  block.first.value_eq

/-- The retained final value is exactly the original sample polynomial evaluated at its final root. -/
theorem last_value (block : EnergyBlock sample depth target energyTarget) :
    block.lastValue = sample.primitive.value.eval block.lastRoot :=
  block.last.value_eq

/-- The first radial value equals its exact original finite radial-area computation. -/
theorem first_radial (block : EnergyBlock sample depth target energyTarget) :
    block.firstRadial =
      RootContinuation.RootRadialGeometry.radialArea sample.primitive.value.eval depth block.firstRoot :=
  block.first.radial_eq

/-- The final radial value equals its exact original finite radial-area computation. -/
theorem last_radial (block : EnergyBlock sample depth target energyTarget) :
    block.lastRadial =
      RootContinuation.RootRadialGeometry.radialArea sample.primitive.value.eval depth block.lastRoot :=
  block.last.radial_eq

/-- The retained path total equals the original last chart value minus the first. -/
theorem total_eq (block : EnergyBlock sample depth target energyTarget) :
    block.summary.total = block.lastValue - block.firstValue :=
  block.laws.total_eq

/-- The retained imaginary fan energy divided by four is at least minus the energy target. -/
theorem lower (block : EnergyBlock sample depth target energyTarget) :
    -energyTarget ≤ block.energy.im / 4 :=
  block.laws.lower

/-- The residual is exactly fan energy minus the original path, endpoint and radial boundary expression. -/
theorem error_eq (block : EnergyBlock sample depth target energyTarget) :
    block.error = block.energy - (-block.summary.area -
      Path.BoundaryRibbon.area block.firstValue block.lastValue + block.lastRadial - block.firstRadial) :=
  block.laws.error_eq

/-- The retained residual squared norm is at most the original comparison target. -/
theorem bounded (block : EnergyBlock sample depth target energyTarget) :
    Gaussian.Norm.Basic.normSq block.error ≤ target :=
  block.laws.bounded

end

variable {count : Nat} {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {edge : Branches.ClearSheetContinuation.Subdivision.ParameterEdge} {cell :
    UniformReciprocalCover.Cell data edge}
  {regular : RegularBounds.Data cap} {owners :
    ParentOwners.OwnedEndpoints regular cell}
  {comparison : ArcSamples.Data regular cell} {target energyTarget :
    Normalization.InverseRootPolynomial.Coordinate} {floor energyFloor : Nat}
  {depth stage minimum energyDepth : Nat} {source :
    UniformReciprocalPrimitives.SourcePrimitive data index}
  {request : ChartAreaRequest.AreaRequest comparison owners target floor} {charts :
    VertexTree.ChartMesh request.mesh sample minimum}
  {original : ParentCells.ComparedCell comparison source sample depth}

/-- Package the original chart evaluation and requested fan energy at the retained common depth. -/
@[expose] def build (evaluated : ChartAreaRequest.AreaRequest.Evaluation charts
  original stage)
    (energy : ChartEnergy.AreaRequest.Evaluation.RequestedEnergy evaluated
      energyTarget energyFloor)
    (branch : HyperellipticReciprocal.originOrder curve = 1) (sameDepth :
      energy.request.depth = energyDepth) :
    EnergyBlock sample energyDepth target energyTarget := by
  let firstRadial := RootContinuation.RootRadialGeometry.radialArea sample.primitive.value.eval energyDepth
    evaluated.vertices.first.root.coordinate
  let terminalRadial := RootContinuation.RootRadialGeometry.radialArea sample.primitive.value.eval energyDepth
    evaluated.vertices.last.root.coordinate
  let error := energy.area - (-evaluated.vertices.path.chart.area - Path.BoundaryRibbon.area
    evaluated.vertices.first.chartValue evaluated.vertices.last.chartValue +
    terminalRadial - firstRadial)
  have estimate :=
    ChartEnergyBoundary.AreaRequest.Evaluation.RequestedEnergy.chart_boundary_close
    energy branch
  rw [sameDepth] at estimate
  refine ⟨⟨evaluated.vertices.first.root.coordinate, evaluated.vertices.first.chartValue, ?_, firstRadial, rfl⟩,
    ⟨evaluated.vertices.last.root.coordinate, evaluated.vertices.last.chartValue, ?_, terminalRadial, rfl⟩,
    evaluated.vertices.path.chartPath, evaluated.vertices.path.chart, energy.area, error,
    ⟨evaluated.vertices.path.chart_total, energy.lower.le, rfl, estimate.le⟩⟩
  · have value := evaluated.vertices.first.chart_eq
    rewrite [branch, ite_eq_right (by decide : ¬ (1 : Nat) = 0)] at value
    exact value
  · have value := evaluated.vertices.last.chart_eq
    rewrite [branch, ite_eq_right (by decide : ¬ (1 : Nat) = 0)] at value
    exact value

end EnergyBlock
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.EnergyBlocks
