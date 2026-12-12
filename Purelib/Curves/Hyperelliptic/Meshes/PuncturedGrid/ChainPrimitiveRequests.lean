module
import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.CyclePrograms
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementProgramCore
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Periods.PreparedGridPeriodPrograms
import Purelib.Curves.Hyperelliptic.Periods.PreparedPeriodPrimitiveRequests
import Purelib.Curves.Hyperelliptic.Periods.PreparedRootSafePeriodPrograms
import Purelib.Approximation.Budget.WeightedPeriods
import Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests
import Purelib.Topology.Surface.Sewing.CutCycleChains
import Purelib.Topology.Surface.Sewing.VertexSewing
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.ChainPeriods
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Integration.Algebraic.Period
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.Forest
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Integration.PreparedSwitchedRefinements
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Periods.PreparedPeriodPrimitiveDecay
import Purelib.Integration.Readings.PreparedPrimitiveRequests
import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests
import Purelib.Curves.Hyperelliptic.Topology.PreparedBankRootChains
import Purelib.Curves.Hyperelliptic.Topology.PreparedRootSafeCycleStates
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Cut.Patch
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib

open Purelib.Approximation.Rational

open Purelib.Approximation.Rational.Geometric

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.CyclePrograms

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Curves.Hyperelliptic.Periods

open Purelib.Approximation.Budget
open Purelib.Curves.Hyperelliptic.Periods.PreparedGridPeriodPrograms

open Purelib.Curves.Hyperelliptic.Periods.PreparedRootSafePeriodPrograms

open Purelib.Curves.Hyperelliptic.Readings

@[expose] public section

/-!
# Requested primitive comparisons for weighted cut-cycle periods

Each component retains its actual local polynomial requests and selected
period sample. A common later stage is computed from the finite cached
indices; movement to that stage is paid before the integer-row amplification.
The result certifies a requested comparison with the existing weighted
period stream. It does not supply globally compatible cut-face primitives.
-/

open Purelib.Data

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ChainPrimitiveRequests

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Topology.Polygon.Stokes
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (GaussianMatrix)
open Purelib.Approximation.Budget.WeightedPeriods (Gaussian Coordinate)
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting (recastCenteredEdge)
open Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementProgramCore (standardDifferentials)
open Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests (ControlledSumRequest)
open Purelib.Curves.Hyperelliptic.Periods.PreparedPeriodPrimitiveRequests (PeriodSample)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Topology.Surface.Sewing.CutCycleChains (ClosedCutCycle)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.CyclePrograms (CutCycleProgramBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.ChainPeriods (ComponentSamples ChainPeriod)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix (standardDifferential)
open Purelib.Topology.Surface.Sewing.VertexSewing.OrientedEdge (map)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)

/-- A finite vector retaining its original entry count. -/
abbrev Vector := Data.Vector

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {source :
    Differential genus} {count : Nat}
  {cycles : Vector
    (ClosedCutCycle lifted.cutPolygon.patch.cut.vertexLabels
    (lifted.cutPolygon.patch.cut.boundary.map (Topology.Surface.Sewing.VertexSewing.OrientedEdge.map
      lifted.cutPolygon.patch.cut.vertexLabels))) count}
  {bank : CutCycleProgramBank lifted source cycles}
    {differential : Fin genus}

/-- Index-tagged dependent requests can be materialized in one ordinary finite vector. The row request below checks
every tag against its position. -/
structure ComponentPrimitiveRequest (components : ComponentSamples bank differential) (target :
  Coordinate) (minimumStage : Nat) where
  /-- The actual original component index selected by this local request. -/ index : Fin count
  /-- The retained controlled primitive request on the exact original recast period parents. -/ request :
    ControlledSumRequest ((bank.programs index).period.initial.state.parents.map
    (PreparedEdgeRecasting.recastCenteredEdge (PeriodMatrix.standardDifferential differential))) genus target
  /-- The cached original component period comparison at its selected stage. -/ comparison :
    PeriodSample (bank.programs index).period.initial
    (PreparedRefinementProgramCore.standardDifferentials genus)
    (PeriodMatrix.standardDifferential differential) request minimumStage
  /-- The original component stream's remaining movement is below its retained local target. -/ movement_small :
    quarterRadius (components.streams index).errorScale comparison.stage < target

constructive_injectivity ComponentPrimitiveRequest

namespace ComponentPrimitiveRequest

variable {components : ComponentSamples bank
  differential} {target : Coordinate} {minimumStage : Nat}

/-- Acquire the original component primitive requests once and retain a paid common stage above their exact selected
floors. -/
def acquire (components : ComponentSamples bank differential) (index : Fin count) (target :
  Coordinate)
    (positive : 0 < target) (minimumStage : Nat) :
      ComponentPrimitiveRequest components target
      minimumStage :=
  let period := (bank.programs index).period
  let stream := components.streams index
  let first := Search.firstQuarterBelow stream.errorScale minimumStage target
  let request := period.primitiveRequest differential target positive
  let selected := period.requestedPrimitiveComparison differential request first
  ⟨index, request,
    { selected with
      stage_ge := (Search.firstQuarterBelow_ge stream.errorScale minimumStage target).trans selected.stage_ge },
    (quarterRadius_antitone stream.errorScale_nonneg selected.stage_ge).trans_lt
      (Search.firstQuarterBelow_accurate stream.errorScale stream.errorScale_nonneg minimumStage target positive)⟩

/-- The retained comparison sample is exactly the corresponding original geometric stream sample. -/
theorem sample_eq (entry : ComponentPrimitiveRequest
  components target minimumStage) :
    entry.comparison.sample = (components.streams entry.index).sample entry.comparison.stage := by
  rw [components.samples_eq, entry.comparison.sample_eq,
    CutCycleProgram.program,
    PeriodWalk.program_model]
  exact (RootClosedState.sample_eq_flat
    (bank.programs entry.index).period.initial (PreparedRefinementProgramCore.standardDifferentials genus)
    (PeriodMatrix.standardDifferential differential) _).symm

/-- Every later original component sample remains within four local targets of the retained primitive sum. -/
theorem accurate_later (entry :
  ComponentPrimitiveRequest components target
  minimumStage) {stage : Nat}
    (later : entry.comparison.stage ≤ stage) :
    Gaussian.Norm.Basic.normSq (entry.request.primitiveSum - (components.streams entry.index).sample
      stage) < 4 * target := by
  have initial := entry.comparison.accurate
  rw [entry.sample_eq] at initial
  rw [← Gaussian.Norm.Basic.normSq_eq_canonical] at initial
  have movement := ((components.streams entry.index).later_close later).trans_lt entry.movement_small
  calc
    _ = Gaussian.Norm.Basic.normSq ((entry.request.primitiveSum - (components.streams entry.index).sample
      entry.comparison.stage) -
        ((components.streams entry.index).sample stage - (components.streams entry.index).sample
          entry.comparison.stage)) := by
      congr 1; ring1
    _ ≤ 2 * (Gaussian.Norm.Basic.normSq (entry.request.primitiveSum - (components.streams
      entry.index).sample entry.comparison.stage) +
        Gaussian.Norm.Basic.normSq ((components.streams entry.index).sample stage - (components.streams
          entry.index).sample entry.comparison.stage)) :=
      Gaussian.Norm.Bounds.normSq_sub_le_two _ _
    _ < 2 * (target + target) := Fraction.Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by decide)
      (Fraction.Order.Arithmetic.add_lt_add_direct initial movement)
    _ = 4 * target := by ring1

end ComponentPrimitiveRequest

/-- Compute the maximum of the original finite natural-number vector, with zero for the empty vector. -/
def maximum : {size : Nat} → Vector Nat size → Nat
  | _, .nil => 0
  | _, .cons first rest => max first (ChainPrimitiveRequests.maximum
    rest)

/-- Every original finite-vector entry is bounded by the computed retained maximum. -/
theorem le_maximum : {size : Nat} → (values : Vector
  Nat size) → (index : Fin size) → values index ≤
  ChainPrimitiveRequests.maximum values
  | _, .nil, index => Fin.elim0 index
  | _, .cons _ _, ⟨0, _⟩ => Nat.Order.le_max_left _ _
  | _, .cons _ rest, ⟨index + 1, bound⟩ =>
    (ChainPrimitiveRequests.le_maximum rest ⟨index,
    Nat.lt_of_succ_lt_succ bound⟩).trans (Nat.Order.le_max_right _ _)

namespace ChainPeriod

variable {components : ComponentSamples bank
  differential} {weights : Vector Int count}

/-- Budget, tag, stage, primitive, and sample readback laws for `PrimitiveRequest`. -/
structure PrimitiveRequestLaws (period : ChainPeriods.ChainPeriod components weights)
    (target : Coordinate) (minimumStage : Nat) (budget : Coordinate)
    (entries : Vector (ComponentPrimitiveRequest components budget minimumStage) count)
    (stages : Vector Nat count) (stage : Nat)
    (primitives : Vector WeightedPeriods.Gaussian count)
    (value sample : WeightedPeriods.Gaussian) : Prop where
  /-- The local budget is one quarter of the original coefficient certificate's per-component target. -/
  budget_eq : budget = period.coefficients.perComponent target / 4
  /-- Each cached component request retains exactly its original vector position. -/
  indices_eq : ∀ index, (entries index).index = index
  /-- Every cached stage is exactly its retained component comparison stage. -/
  stages_eq : ∀ index, stages index = (entries index).comparison.stage
  /-- The common stage respects the original caller-supplied minimum. -/
  stage_ge : minimumStage ≤ stage
  /-- The common stage is at least every original retained component stage. -/
  entries_le : ∀ index, stages index ≤ stage
  /-- Every cached primitive value is its exact retained request sum. -/
  primitives_eq : ∀ index, primitives index = (entries index).request.primitiveSum
  /-- The value is exactly the retained coefficient combination of original primitive entries. -/
  value_eq : value = period.coefficients.combine primitives
  /-- The cached sample is exactly the original weighted period stream at the retained common stage. -/
  sample_eq : sample = period.approximation.sample stage

/-- Cached local primitive requests and their original weighted period comparison.

The retained component tags match their vector positions, and one stage pays all original component floors before
applying the actual integer-weight amplification. -/
structure PrimitiveRequest (period : ChainPeriods.ChainPeriod components weights) (target : Coordinate)
    (minimumStage : Nat) where
  /-- The cached per-component budget after paying the original integer-weight amplification. -/
  budget : Coordinate
  /-- The cached primitive requests for all original component programs. -/
  entries : Vector (ComponentPrimitiveRequest components budget minimumStage) count
  /-- The cached selected stage of every original component request. -/
  stages : Vector Nat count
  /-- The cached common stage used by the original weighted period comparison. -/
  stage : Nat
  /-- The cached primitive sums of the original component requests. -/
  primitives : Vector WeightedPeriods.Gaussian count
  /-- The cached original coefficient-weighted primitive sum. -/
  value : WeightedPeriods.Gaussian
  /-- The cached original chain-period approximation at the retained common stage. -/
  sample : WeightedPeriods.Gaussian
  /-- Budget, tag, stage, primitive, and sample readback laws for this primitive request. -/
  laws : PrimitiveRequestLaws period target minimumStage budget entries stages stage primitives value sample

constructive_injectivity PrimitiveRequest

namespace PrimitiveRequest

variable {period : ChainPeriods.ChainPeriod components weights}
  {target : Coordinate} {minimumStage : Nat}

/-- The local budget is one quarter of the original coefficient certificate's per-component target. -/
theorem budget_eq (request : PrimitiveRequest period target minimumStage) :
    request.budget = period.coefficients.perComponent target / 4 :=
  request.laws.budget_eq

/-- Each cached component request retains exactly its original vector position. -/
theorem indices_eq (request : PrimitiveRequest period target minimumStage) :
    ∀ index, (request.entries index).index = index :=
  request.laws.indices_eq

/-- Every cached stage is exactly its retained component comparison stage. -/
theorem stages_eq (request : PrimitiveRequest period target minimumStage) :
    ∀ index, request.stages index = (request.entries index).comparison.stage :=
  request.laws.stages_eq

/-- The common stage respects the original caller-supplied minimum. -/
theorem stage_ge (request : PrimitiveRequest period target minimumStage) :
    minimumStage ≤ request.stage :=
  request.laws.stage_ge

/-- The common stage is at least every original retained component stage. -/
theorem entries_le (request : PrimitiveRequest period target minimumStage) :
    ∀ index, request.stages index ≤ request.stage :=
  request.laws.entries_le

/-- Every cached primitive value is its exact retained request sum. -/
theorem primitives_eq (request : PrimitiveRequest period target minimumStage) :
    ∀ index, request.primitives index = (request.entries index).request.primitiveSum :=
  request.laws.primitives_eq

/-- The value is exactly the retained coefficient combination of original primitive entries. -/
theorem value_eq (request : PrimitiveRequest period target minimumStage) :
    request.value = period.coefficients.combine request.primitives :=
  request.laws.value_eq

/-- The cached sample is exactly the original weighted period stream at the retained common stage. -/
theorem sample_eq (request : PrimitiveRequest period target minimumStage) :
    request.sample = period.approximation.sample request.stage :=
  request.laws.sample_eq

/-- Acquire the original component primitive requests once and retain a paid common stage above their exact selected
floors. -/
def acquire (period : ChainPeriods.ChainPeriod components weights) (target : Coordinate) (positive : 0 <
  target) (minimumStage : Nat) :
    PrimitiveRequest period target
      minimumStage :=
  let budget := period.coefficients.perComponent target / 4
  have budgetPositive := Fraction.Order.Field.div_pos_direct (period.coefficients.perComponent_positive positive) (by
    decide : (0 : Coordinate) < 4)
  let entries := Vector.Basic.vectorOfFn fun index =>
    ComponentPrimitiveRequest.acquire components index
    budget budgetPositive minimumStage
  let stages := Vector.Basic.vectorOfFn fun index => (entries index).comparison.stage
  let stage := max minimumStage (ChainPrimitiveRequests.maximum stages)
  let primitives := Vector.Basic.vectorOfFn fun index => (entries index).request.primitiveSum
  ⟨budget, entries, stages, stage, primitives, period.coefficients.combine primitives,
    period.approximation.sample stage,
    ⟨rfl, fun index => by rw [Vector.Basic.vectorOfFn_apply]; rfl,
      Vector.Basic.vectorOfFn_apply _, Nat.Order.le_max_left _ _, fun index =>
        (ChainPrimitiveRequests.le_maximum stages index).trans
        (Nat.Order.le_max_right _ _),
      Vector.Basic.vectorOfFn_apply _, rfl, rfl⟩⟩

/-- The actual retained weighted primitive value differs from its original chain-period sample by less than the
requested target. -/
theorem accurate (request :
  PrimitiveRequest period target
  minimumStage) (positive : 0 < target) :
    Gaussian.Norm.Basic.normSq (request.value - request.sample) < target := by
  rw [Gaussian.Norm.Basic.normSq_eq_canonical]
  rw [request.value_eq, request.sample_eq, period.sample_eq]
  apply period.coefficients.normSq_difference_lt _ _ positive
  intro index
  have later : (request.entries index).comparison.stage ≤ request.stage := by
    rw [← request.stages_eq]; exact request.entries_le index
  have bounded := (request.entries index).accurate_later later
  rw [← request.primitives_eq index] at bounded
  rw [request.indices_eq index, request.budget_eq] at bounded
  have paid : 4 * (period.coefficients.perComponent target / 4) = period.coefficients.perComponent target := by
    rw [Fraction.Field.mul_comm]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  rw [Gaussian.Norm.Basic.normSq_eq_canonical] at bounded
  exact bounded.le.trans_eq paid

end PrimitiveRequest
end ChainPeriod
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ChainPrimitiveRequests
