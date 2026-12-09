module
import Purelib.Data.Rat.Bounds.Quarter
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Nat.Order
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ClosingJoins
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentJoins
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Integration.Path.IncrementArea
import Purelib.Riemann.Integration.PreparedEdgeRecasting
import Purelib.Riemann.Integration.PreparedRefinementProgramCore
import Purelib.Riemann.Meshes.FramedPuncturedGrid
import Purelib.Riemann.Meshes.LiftedPuncturedGrid
import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Riemann.Paths.OwnerTraceReadings
import Purelib.Riemann.Paths.PreparedPathGluing
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Riemann.Periods.PreparedPeriodPrimitiveRequests
import Purelib.Riemann.Readings.PreparedControlledPrimitiveRequests
import Purelib.Riemann.RootContinuation.PreparedCachedParentRoots
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ConnectedSide
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ClosingRequests
public import Purelib.Integration.Path.IncrementAreaClosure
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideComparison
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideConnections
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SideRequests
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.PreparedReciprocalControlledRequests
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalSideArea
import Purelib.Curves.Hyperelliptic.Integration.Algebraic.Period
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Path.Gaussian.Lifted.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Riemann.Integration.PreparedRefinementMovement
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore
import Purelib.Riemann.Integration.PreparedSwitchedRefinements
import Purelib.Riemann.Meshes.GridLiftedBoundaryLoops
import Purelib.Riemann.Paths.PreparedPathParentCaches
import Purelib.Riemann.Paths.PreparedPathPrimitiveCover
import Purelib.Riemann.Paths.PreparedPathTrace
import Purelib.Riemann.Periods.PreparedGridPeriodPrograms
import Purelib.Riemann.Readings.PreparedPrimitiveRequests
import Purelib.Riemann.RootContinuation.PreparedGridRootClosure
import Purelib.Riemann.Topology.PreparedBankRootChains
import Purelib.Riemann.Topology.PreparedRootSafeCycleStates
import Purelib.RootIsolation.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

open Purelib.Approximation.Rational.Budget

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

public section

open Purelib.Approximation
open Purelib.Curves
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry
open Purelib.Integration
open Purelib.Riemann

/-!
# Shared cap requests on the actual complete exterior components

All adjacent grid intervals and required laps are retained. The original
root-closed period parents supply the reciprocal covers and every junction,
including the ambient corners. One polynomial and reading stage serves both
components in even degree and the full two-lap component in odd degree.
The actual root return bounds each final connector. Appending it closes the
retained increment polygon and preserves its full signed area exactly.
-/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapComparison

open Purelib.Data.Gaussian.Basic.Canonical

open Purelib.Riemann.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {regular : Disk.RegularBounds.Data cap}

set_option genInjectivity false in
/-- Root-closed programs and reciprocal covers are prepared once, before
any requested accuracy is chosen. -/
structure PreparedProgram (regular : Disk.RegularBounds.Data cap) (lifted :
  Meshes.LiftedPuncturedGrid base)
    (differential : Differentials.Basic.Differential genus) where
  /-- The actual retained root-closed exterior program and its original indexed boundary. -/ program :
    PeriodPrograms.ExteriorProgram lifted differential
  /-- The reciprocal-cap preparation over that exact original program's cached parents. -/ cap :
    Disk.ParentJoins.Path.Preparation regular program.cache.parents
  /-- The retained final coordinate join determined by the original root-return equivalence. -/ closing :
    Disk.ClosingJoins.ClosingJoin cap.bank

constructive_injectivity PreparedProgram

/-- Prepare reciprocal covers and the final root-return join of the original root-closed exterior program. -/
@[expose] def PreparedProgram.build (regular : Disk.RegularBounds.Data cap) (program :
  PeriodPrograms.ExteriorProgram lifted differential) :
    PreparedProgram regular lifted differential :=
  let cache := program.cache
  let covers := UniformReciprocalCover.ParentCovers.build cache.parents cache.covered
    program.onBoundary
  let prepared := Disk.ParentJoins.Path.Preparation.ofCache regular cache covers
  ⟨program, prepared, Disk.ClosingJoins.ClosingJoin.build prepared.bank
    (RootContinuation.PreparedCachedParentRoots.ParentCache.rootChain cache) cache.chain rfl (by
    change Gaussian.Equivalence.NamedEquivalent
      (Paths.OwnerTraceReadings.ownerName (Paths.PreparedPathGluing.finishOwner program.period.closed.traced.prepared))
      (Paths.OwnerTraceReadings.ownerName (PeriodPrograms.exteriorOwner
        lifted program.sheet))
    rw [← program.period.closed.traced.finishOwner_eq]
    exact program.period.closed.rootReturn)⟩

set_option genInjectivity false in
/-- The retained complete exterior programs and their reciprocal-cap preparations.

The ordered indexed programs equal the actual exterior boundaries, including every required lap and component. -/
structure Preparation (regular : Disk.RegularBounds.Data cap) (lifted :
  Meshes.LiftedPuncturedGrid base)
    (differential : Differentials.Basic.Differential genus) where
  /-- The ordered complete original exterior programs with their retained cap covers. -/ programs : List
    (PreparedProgram regular lifted differential)
  /-- The retained programs project to the exact original exterior boundary list. -/ indexed_eq : programs.map (fun
    prepared => prepared.program.indexed) = lifted.exteriorBoundaries

constructive_injectivity Preparation

/-- Prepare each original exterior program once while preserving its exact ordered boundary list. -/
@[expose] def Preparation.build (regular : Disk.RegularBounds.Data cap) (lifted :
  Meshes.LiftedPuncturedGrid base)
    (differential : Differentials.Basic.Differential genus) :
      Preparation regular lifted differential :=
  let programs := PeriodPrograms.exteriorPrograms lifted differential
  ⟨programs.map (PreparedProgram.build regular), by
    rw [List.Map.map_map]
    change (PeriodPrograms.exteriorPrograms lifted differential).map
      PeriodPrograms.ExteriorProgram.indexed = lifted.exteriorBoundaries
    exact PeriodPrograms.exteriorPrograms_indexed lifted differential⟩

set_option genInjectivity false in
/-- An accuracy request consumes its retained program and covers. -/
structure Entry (regular : Disk.RegularBounds.Data cap) (lifted :
  Meshes.LiftedPuncturedGrid base)
    (differential : Differentials.Basic.Differential genus) (totalTarget areaTarget :
      InverseRootPolynomial.Coordinate) (minimum : Nat) where
  /-- The original exterior program and its previously prepared reciprocal covers and closing join. -/ prepared :
    PreparedProgram regular lifted differential
  /-- The original total-comparison target is strictly positive. -/ positive : 0 < totalTarget
  /-- The connected-cap request paid from the original total tolerance while retaining its independent area target. -/
    request : Disk.ConnectedSide.ConnectedRequest prepared.cap ((totalTarget / 4) / 4)
    areaTarget minimum
  /-- The original final-connector request paid by one quarter of the total target. -/ closing :
    Disk.ClosingRequests.ClosingRequest (totalTarget / 4) minimum prepared.cap.bank
    prepared.closing

constructive_injectivity Entry

namespace Entry

/-- Prepare the original connected cap and closing requests with their retained quarter-paid total and independent area
tolerances. -/
@[expose] def build (prepared : PreparedProgram regular lifted
  differential)
    (totalTarget areaTarget : InverseRootPolynomial.Coordinate) (totalPositive : 0 < totalTarget)
      (areaPositive : 0 < areaTarget) (minimum : Nat) :
    Entry regular lifted differential totalTarget areaTarget
      minimum :=
  have quarterPositive := Fraction.Order.Field.div_pos_direct totalPositive (by
      decide : (0 : InverseRootPolynomial.Coordinate) < 4)
  ⟨prepared, totalPositive, Disk.ConnectedSide.ConnectedRequest.build prepared.cap
    ((totalTarget / 4) / 4) areaTarget
    (Fraction.Order.Field.div_pos_direct quarterPositive (by decide)) areaPositive minimum,
    Disk.ClosingRequests.ClosingRequest.build (totalTarget / 4) quarterPositive minimum
      prepared.cap.bank prepared.closing⟩

/-- Take the common original reading stage for connected-cap evaluation and the final closing request. -/
@[expose] def readingIndex (entry : Entry regular lifted
  differential totalTarget areaTarget minimum) : Nat :=
  max entry.request.readingIndex entry.closing.maximum

/-- Building an accuracy entry retains the exact original prepared exterior program. -/
theorem build_prepared (prepared : PreparedProgram regular
  lifted differential)
    (totalTarget areaTarget : InverseRootPolynomial.Coordinate) (totalPositive : 0 < totalTarget)
      (areaPositive : 0 < areaTarget) (minimum : Nat) :
    (Entry.build prepared totalTarget areaTarget totalPositive
      areaPositive minimum).prepared = prepared := rfl

end Entry

variable {totalTarget areaTarget : InverseRootPolynomial.Coordinate} {minimum : Nat}

/-- Take the largest original polynomial stage across all cap-entry requests and the minimum floor. -/
@[expose] def maximum : List (Entry regular lifted
  differential totalTarget areaTarget minimum) → Nat
  | [] => minimum
  | entry :: tail => max entry.request.index
    (CapComparison.maximum tail)

/-- Take the largest original coordinate-reading stage across all cap entries and the minimum floor. -/
@[expose] def readingMaximum : List (Entry regular lifted
  differential totalTarget areaTarget minimum) → Nat
  | [] => minimum
  | entry :: tail => max entry.readingIndex
    (CapComparison.readingMaximum tail)

set_option genInjectivity false in
/-- Source-primitive agreement, program-sample identity, and closing-connector laws for `SampledEntry`. -/
structure SampledEntryClosingLaws {index depth readingIndex : Nat} {box : Rational.Box}
    {sample : Cap.Primitives.Sample cap differential index box}
    (entry : Entry regular lifted differential totalTarget areaTarget minimum)
    (result : Disk.ConnectedSide.ConnectedRequest.Evaluation entry.request sample depth readingIndex)
    (source : Readings.PreparedControlledPrimitiveRequests.ControlledSumRequest
      (entry.prepared.program.period.initial.state.parents.map
        (Integration.PreparedEdgeRecasting.recastCenteredEdge
          (Periods.PeriodMatrix.standardDifferential differential.index)))
      genus ((((totalTarget / 4) / 4) / 4) / 4))
    (period : Periods.PreparedPeriodPrimitiveRequests.PeriodSample entry.prepared.program.period.initial
      (Integration.PreparedRefinementProgramCore.standardDifferentials genus)
      (Periods.PeriodMatrix.standardDifferential differential.index) source minimum) : Prop where
  /-- The period source request and retained cap comparison use exactly the same original primitive sum. -/
  source_sum : source.primitiveSum = result.separated.compared.source.primitiveSum
  /-- The retained period sample is exactly the original integral program's model sample at its selected stage. -/
  program_sample : period.sample =
    ((entry.prepared.program.period.program differential.index).integral.model period.stage).integralSample
  /-- The cap's negative total is exactly the original first value minus the last. -/
  closing_eq : -result.cap.total = result.firstValue - result.lastValue
  /-- The original final closing increment has squared norm below one quarter of the total target. -/
  closing_small : Gaussian.Norm.Basic.normSq (-result.cap.total) < totalTarget / 4
  /-- The retained original endpoint coordinate gap satisfies the collar-scaled closing bound. -/
  coordinate_closing :
    Gaussian.Norm.Basic.normSq (result.coordinates.first - result.coordinates.last) < collar.coordinateBound / 64

set_option genInjectivity false in
/-- Closed-polygon total, area, and period-comparison laws for `SampledEntry`. -/
structure SampledEntryPolygonLaws {index depth readingIndex : Nat} {box : Rational.Box}
    {sample : Cap.Primitives.Sample cap differential index box}
    {entry : Entry regular lifted differential totalTarget areaTarget minimum}
    (result : Disk.ConnectedSide.ConnectedRequest.Evaluation entry.request sample depth readingIndex)
    {source : Readings.PreparedControlledPrimitiveRequests.ControlledSumRequest
      (entry.prepared.program.period.initial.state.parents.map
        (Integration.PreparedEdgeRecasting.recastCenteredEdge
          (Periods.PeriodMatrix.standardDifferential differential.index)))
      genus ((((totalTarget / 4) / 4) / 4) / 4)}
    (period : Periods.PreparedPeriodPrimitiveRequests.PeriodSample entry.prepared.program.period.initial
      (Integration.PreparedRefinementProgramCore.standardDifferentials genus)
      (Periods.PeriodMatrix.standardDifferential differential.index) source minimum)
    (polygon : Path.IncrementArea.Summary
      ((result.blocks.map (fun block => block.1 :: block.2)).flatten ++ [-result.cap.total])) : Prop where
  /-- The original closed cap polygon has total increment zero. -/
  polygon_total : polygon.total = 0
  /-- Appending the actual closing increment preserves the original cap's signed area exactly. -/
  polygon_area : polygon.area = result.cap.area
  /-- The original scheduled period sample differs from the open cap total by less than one quarter of the total target.
  -/
  open_integral_close : Gaussian.Norm.Basic.normSq (period.sample - result.cap.total) < totalTarget / 4
  /-- The original scheduled period sample differs from the retained closed polygon total by less than the total target.
  -/
  integral_close : Gaussian.Norm.Basic.normSq (period.sample - polygon.total) < totalTarget

set_option genInjectivity false in
/-- An original exterior period sample and its exact closed reciprocal-cap polygon.

Retain the shared source primitive bank, final connector, zero-total polygon, unchanged signed area and all paid
comparison bounds. -/
structure SampledEntry (regular : Disk.RegularBounds.Data cap) (lifted :
    Meshes.LiftedPuncturedGrid base)
    (sample : Cap.Primitives.Sample cap differential index box)
    (totalTarget areaTarget : InverseRootPolynomial.Coordinate) (minimum depth readingIndex : Nat) where
  /-- The original prepared cap entry consumed by this retained sample. -/
  entry : Entry regular lifted differential totalTarget areaTarget minimum
  /-- The actual connected-cap evaluation at the original shared sample, depth and reading stage. -/
  result : Disk.ConnectedSide.ConnectedRequest.Evaluation entry.request sample depth readingIndex
  /-- The controlled source-primitive request used by the original exterior period comparison. -/
  source : Readings.PreparedControlledPrimitiveRequests.ControlledSumRequest
    (entry.prepared.program.period.initial.state.parents.map
      (Integration.PreparedEdgeRecasting.recastCenteredEdge
        (Periods.PeriodMatrix.standardDifferential differential.index)))
    genus ((((totalTarget / 4) / 4) / 4) / 4)
  /-- The actual scheduled sample of the original exterior period using the retained source request. -/
  period : Periods.PreparedPeriodPrimitiveRequests.PeriodSample entry.prepared.program.period.initial
    (Integration.PreparedRefinementProgramCore.standardDifferentials genus)
    (Periods.PeriodMatrix.standardDifferential differential.index) source minimum
  /-- The complete retained cap increment path followed by its actual closing increment. -/
  polygon : Path.IncrementArea.Summary
    ((result.blocks.map (fun block => block.1 :: block.2)).flatten ++ [-result.cap.total])
  /-- Source-primitive agreement, program-sample identity, and closing-connector laws. -/
  closingLaws : SampledEntryClosingLaws entry result source period
  /-- Closed-polygon total, area, and period-comparison laws. -/
  polygonLaws : SampledEntryPolygonLaws result period polygon

constructive_injectivity SampledEntry

namespace SampledEntry

/-- The period source request and retained cap comparison use exactly the same original primitive sum. -/
theorem source_sum {index depth readingIndex : Nat} {box : Rational.Box}
    {sample : Cap.Primitives.Sample cap differential index box}
    (sampled : SampledEntry regular lifted sample totalTarget areaTarget minimum depth readingIndex) :
    sampled.source.primitiveSum = sampled.result.separated.compared.source.primitiveSum :=
  sampled.closingLaws.source_sum

/-- The retained period sample is exactly the original integral program's model sample at its selected stage. -/
theorem program_sample {index depth readingIndex : Nat} {box : Rational.Box}
    {sample : Cap.Primitives.Sample cap differential index box}
    (sampled : SampledEntry regular lifted sample totalTarget areaTarget minimum depth readingIndex) :
    sampled.period.sample =
      ((sampled.entry.prepared.program.period.program differential.index).integral.model
        sampled.period.stage).integralSample :=
  sampled.closingLaws.program_sample

/-- The cap's negative total is exactly the original first value minus the last. -/
theorem closing_eq {index depth readingIndex : Nat} {box : Rational.Box}
    {sample : Cap.Primitives.Sample cap differential index box}
    (sampled : SampledEntry regular lifted sample totalTarget areaTarget minimum depth readingIndex) :
    -sampled.result.cap.total = sampled.result.firstValue - sampled.result.lastValue :=
  sampled.closingLaws.closing_eq

/-- The original final closing increment has squared norm below one quarter of the total target. -/
theorem closing_small {index depth readingIndex : Nat} {box : Rational.Box}
    {sample : Cap.Primitives.Sample cap differential index box}
    (sampled : SampledEntry regular lifted sample totalTarget areaTarget minimum depth readingIndex) :
    Gaussian.Norm.Basic.normSq (-sampled.result.cap.total) < totalTarget / 4 :=
  sampled.closingLaws.closing_small

/-- The retained original endpoint coordinate gap satisfies the collar-scaled closing bound. -/
theorem coordinate_closing {index depth readingIndex : Nat} {box : Rational.Box}
    {sample : Cap.Primitives.Sample cap differential index box}
    (sampled : SampledEntry regular lifted sample totalTarget areaTarget minimum depth readingIndex) :
    Gaussian.Norm.Basic.normSq (sampled.result.coordinates.first - sampled.result.coordinates.last) <
      collar.coordinateBound / 64 :=
  sampled.closingLaws.coordinate_closing

/-- The original closed cap polygon has total increment zero. -/
theorem polygon_total {index depth readingIndex : Nat} {box : Rational.Box}
    {sample : Cap.Primitives.Sample cap differential index box}
    (sampled : SampledEntry regular lifted sample totalTarget areaTarget minimum depth readingIndex) :
    sampled.polygon.total = 0 :=
  sampled.polygonLaws.polygon_total

/-- Appending the actual closing increment preserves the original cap's signed area exactly. -/
theorem polygon_area {index depth readingIndex : Nat} {box : Rational.Box}
    {sample : Cap.Primitives.Sample cap differential index box}
    (sampled : SampledEntry regular lifted sample totalTarget areaTarget minimum depth readingIndex) :
    sampled.polygon.area = sampled.result.cap.area :=
  sampled.polygonLaws.polygon_area

/-- The original scheduled period sample differs from the open cap total by less than one quarter of the total target.
-/
theorem open_integral_close {index depth readingIndex : Nat} {box : Rational.Box}
    {sample : Cap.Primitives.Sample cap differential index box}
    (sampled : SampledEntry regular lifted sample totalTarget areaTarget minimum depth readingIndex) :
    Gaussian.Norm.Basic.normSq (sampled.period.sample - sampled.result.cap.total) < totalTarget / 4 :=
  sampled.polygonLaws.open_integral_close

/-- The original scheduled period sample differs from the retained closed polygon total by less than the total target.
-/
theorem integral_close {index depth readingIndex : Nat} {box : Rational.Box}
    {sample : Cap.Primitives.Sample cap differential index box}
    (sampled : SampledEntry regular lifted sample totalTarget areaTarget minimum depth readingIndex) :
    Gaussian.Norm.Basic.normSq (sampled.period.sample - sampled.polygon.total) < totalTarget :=
  sampled.polygonLaws.integral_close

/-- Read a certified scheduled sample of the original exterior program,
using the same source primitive bank as the cap comparison. -/
@[expose] def build {index depth readingIndex : Nat} {box : Rational.Box}
    {sample : Cap.Primitives.Sample cap differential index box}
    (entry : Entry regular lifted differential totalTarget
      areaTarget minimum)
    (result : Disk.ConnectedSide.ConnectedRequest.Evaluation entry.request sample depth
      readingIndex)
    (closingLater : entry.closing.maximum ≤ readingIndex) :
    SampledEntry regular lifted sample totalTarget areaTarget
      minimum depth readingIndex := by
  let program := entry.prepared.program
  let source := program.periodRequest result.separated.compared.source
  have sourceEq : source.primitiveSum = result.separated.compared.source.primitiveSum := program.periodRequest_sum _
  let period := program.period.requestedPrimitiveComparison differential.index source minimum
  have quarterPositive := Fraction.Order.Field.div_pos_direct entry.positive (by
      decide : (0 : InverseRootPolynomial.Coordinate) < 4)
  have localPositive := Fraction.Order.Field.div_pos_direct quarterPositive (by
      decide : (0 : InverseRootPolynomial.Coordinate) < 4)
  have scheduledClose : Gaussian.Norm.Basic.normSq (period.sample - result.separated.left.total) < (totalTarget
    / 4) / 4 := by
    rw [result.separated.source_total, ← sourceEq,
      show period.sample - source.primitiveSum = -(source.primitiveSum - period.sample) by ring1,
        Gaussian.Norm.Basic.normSq_neg]
    have periodAccurate := period.accurate
    rw [← Gaussian.Norm.Basic.normSq_eq_canonical] at periodAccurate
    exact periodAccurate.trans ((Bounds.Quarter.quarter_lt_self (Fraction.Order.Field.div_pos_direct
      localPositive (by decide))).trans
      (Bounds.Quarter.quarter_lt_self localPositive))
  have openClose : Gaussian.Norm.Basic.normSq (period.sample - result.cap.total) < totalTarget / 4 :=
    (fun {first middle last : InverseRootPolynomial.Gaussian} {target :
      InverseRootPolynomial.Coordinate}
      (before : Gaussian.Norm.Basic.normSq (first - middle) < target / 4)
      (after : Gaussian.Norm.Basic.normSq (middle - last) < target / 4) =>
      show Gaussian.Norm.Basic.normSq (first - last) < target from by
      have triangle : first - last = (first - middle) + (middle - last) := by ring1
      rewrite [triangle]
      exact Polynomial.Clearance.Box.Boundary.Basic.BoundaryClearance.normSq_add_lt_of_quarters before after.le)
        scheduledClose result.total_close
  have closingEq : -result.cap.total = result.firstValue - result.lastValue := by rw [result.total_eq]; ring1
  have closingSmall : Gaussian.Norm.Basic.normSq (-result.cap.total) < totalTarget / 4 := by
    rw [closingEq, result.lastValue_eq, result.firstValue_eq]
    exact Disk.ClosingRequests.ClosingRequest.accurate result.separated.parents
      entry.closing quarterPositive closingLater
  let polygon := Path.IncrementAreaClosure.Summary.close result.cap
  have close : Gaussian.Norm.Basic.normSq (period.sample - polygon.total) < totalTarget := by
    apply (fun {first middle last : InverseRootPolynomial.Gaussian} {target :
      InverseRootPolynomial.Coordinate}
      (before : Gaussian.Norm.Basic.normSq (first - middle) < target / 4)
      (after : Gaussian.Norm.Basic.normSq (middle - last) < target / 4) =>
      show Gaussian.Norm.Basic.normSq (first - last) < target from by
      have triangle : first - last = (first - middle) + (middle - last) := by ring1
      rewrite [triangle]
      exact Polynomial.Clearance.Box.Boundary.Basic.BoundaryClearance.normSq_add_lt_of_quarters before after.le)
        openClose
    change Gaussian.Norm.Basic.normSq (result.cap.total - 0) < totalTarget / 4
    rw [Gaussian.Basic.sub_zero, ← Gaussian.Norm.Basic.normSq_neg result.cap.total]
    exact closingSmall
  refine ⟨entry, result, source, period, polygon,
    ⟨sourceEq, program.period.requestedPrimitiveComparison_sample differential.index source minimum,
      closingEq, closingSmall, ?_⟩,
    ⟨rfl, rfl, openClose, close⟩⟩
  rw [result.coordinates.last_eq, result.coordinates.first_eq]
  exact Disk.ClosingRequests.ClosingRequest.coordinate_accurate result.separated.parents
    entry.closing closingLater

end SampledEntry

set_option genInjectivity false in
/-- The ordered original cap-entry evaluations using one common retained polynomial sample and reading stage. -/
structure Samples (entries : List (Entry regular lifted
  differential totalTarget areaTarget minimum))
    (sample : Cap.Primitives.Sample cap differential index box) (depth readingIndex :
      Nat) where
  /-- The ordered evaluations of all original exterior entries using the same retained sample. -/ values : List
    (SampledEntry regular lifted sample totalTarget areaTarget
    minimum depth readingIndex)
  /-- Projecting the retained sampled entries gives exactly the original entry list. -/ entries_eq : values.map
    SampledEntry.entry = entries

constructive_injectivity Samples

namespace Samples

variable {index depth readingIndex : Nat} {box : Rational.Box}
  {sample : Cap.Primitives.Sample cap differential index box}

/-- Evaluate every original entry at the shared sufficient stages, retaining the exact ordered entry list. -/
@[expose] def build : (entries : List (Entry regular lifted
  differential totalTarget areaTarget minimum)) →
    CapComparison.maximum entries ≤ index →
      CapComparison.readingMaximum entries ≤ readingIndex →
      Samples entries sample depth readingIndex
  | [], _, _ => ⟨[], rfl⟩
  | entry :: tail, later, readingLater =>
      have headReading : entry.readingIndex ≤ readingIndex := (Nat.Order.le_max_left _ _).trans readingLater
      let head := entry.request.evaluate sample depth readingIndex ((Nat.Order.le_max_left _ _).trans later)
        ((Nat.Order.le_max_left _ _).trans headReading)
      let remaining := Samples.build tail
        ((Nat.Order.le_max_right _ _).trans later) ((Nat.Order.le_max_right _ _).trans readingLater)
      ⟨SampledEntry.build entry head ((Nat.Order.le_max_right _ _).trans headReading) :: remaining.values,
        by
          change entry :: remaining.values.map
            SampledEntry.entry = entry :: tail
          exact congrArg (List.cons entry) remaining.entries_eq⟩

end Samples

set_option genInjectivity false in
/-- Count-paid total and area tolerance equations, positivity, and payment laws for `Request`. -/
structure RequestToleranceLaws (totalTarget areaTarget : InverseRootPolynomial.Coordinate)
    (count : Nat) (total area : InverseRootPolynomial.Coordinate) : Prop where
  /-- The total allowance is exactly the finite per-term payment of the original total target. -/
  total_eq : total = Aggregate.perTerm totalTarget count
  /-- The retained per-component total allowance is strictly positive. -/
  total_positive : 0 < total
  /-- The area allowance is exactly the finite per-term payment of the original area target. -/
  area_eq : area = Aggregate.perTerm areaTarget count
  /-- The retained per-component area allowance is strictly positive. -/
  area_positive : 0 < area
  /-- The original count-squared sum of total allowances is strictly below the total target. -/
  total_paid :
    (count : InverseRootPolynomial.Coordinate) *
      ((count : InverseRootPolynomial.Coordinate) * total) < totalTarget
  /-- The original count-squared sum of area allowances is strictly below the area target. -/
  area_paid :
    (count : InverseRootPolynomial.Coordinate) *
      ((count : InverseRootPolynomial.Coordinate) * area) < areaTarget

set_option genInjectivity false in
/-- Entry-projection, count, and stage-maximum readback laws for `Request`. -/
structure RequestStageLaws {prepared : Preparation regular lifted differential}
    {total area : InverseRootPolynomial.Coordinate} {minimum : Nat}
    (count : Nat) (entries : List (Entry regular lifted differential total area minimum))
    (index readingIndex : Nat) : Prop where
  /-- Each retained entry has the exact corresponding original prepared program. -/
  entries_eq : entries.map Entry.prepared = prepared.programs
  /-- The retained entry count equals the original stored component count. -/
  count_eq : entries.length = count
  /-- The polynomial stage is exactly the retained original entry maximum. -/
  index_eq : index = CapComparison.maximum entries
  /-- The reading stage is exactly the retained original reading maximum. -/
  readingIndex_eq : readingIndex = CapComparison.readingMaximum entries

set_option genInjectivity false in
/-- Count-paid cap comparisons for the complete original exterior preparation.

Total and area allowances remain separate, with their actual payment bounds and independent polynomial and reading
maxima. -/
structure Request (prepared : Preparation regular lifted differential)
    (totalTarget areaTarget : InverseRootPolynomial.Coordinate) (minimum : Nat) where
  /-- The retained number of complete original exterior programs. -/
  count : Nat
  /-- The retained count-paid total-comparison allowance for each original component. -/
  total : InverseRootPolynomial.Coordinate
  /-- The separate retained count-paid area allowance for each original component. -/
  area : InverseRootPolynomial.Coordinate
  /-- The actual ordered cap comparison entries for all original prepared programs. -/
  entries : List (Entry regular lifted differential total area minimum)
  /-- The sufficient common polynomial sample stage for all original entries. -/
  index : Nat
  /-- The sufficient common coordinate-reading stage for all original entries. -/
  readingIndex : Nat
  /-- Count-paid total and area tolerance laws for this request. -/
  toleranceLaws : RequestToleranceLaws totalTarget areaTarget count total area
  /-- Entry-projection, count, and stage-maximum laws for this request. -/
  stageLaws : RequestStageLaws (prepared := prepared) count entries index readingIndex

constructive_injectivity Request

namespace Request

/-- Prepare separate count-paid total and area tolerances for every original exterior program before taking both stage
maxima. -/
@[expose] def build (prepared : Preparation regular lifted
  differential) (totalTarget areaTarget : InverseRootPolynomial.Coordinate)
    (totalPositive : 0 < totalTarget) (areaPositive : 0 < areaTarget) (minimum : Nat) :
    Request prepared totalTarget areaTarget minimum := by
  let programs := prepared.programs
  let count := programs.length
  let total := Aggregate.perTerm totalTarget count
  let area := Aggregate.perTerm areaTarget count
  have totalLocal : 0 < total := Aggregate.perTerm_positive totalPositive count
  have areaLocal : 0 < area := Aggregate.perTerm_positive areaPositive count
  let entries := programs.map (fun program => Entry.build
    program total area totalLocal areaLocal minimum)
  have retained : entries.map Entry.prepared =
    prepared.programs := by
    simp only [entries, List.Map.map_map, Function.comp_def,
      Entry.build_prepared, -eq_self, -iff_self]
    change programs.map (fun value => value) = programs
    induction programs with
    | nil => rfl
    | cons head tail ih => exact congrArg (List.cons head) ih
  exact ⟨count, total, area, entries, CapComparison.maximum entries,
    CapComparison.readingMaximum entries,
    ⟨rfl, totalLocal, rfl, areaLocal, Aggregate.count_mul_perTerm_lt totalPositive count,
      Aggregate.count_mul_perTerm_lt areaPositive count⟩,
    ⟨retained, List.Map.length_map _ programs, rfl, rfl⟩⟩

variable {prepared : Preparation regular lifted
  differential} {request : Request prepared
  totalTarget areaTarget minimum}
  {index depth readingIndex : Nat} {box : Rational.Box}
  {sample : Cap.Primitives.Sample cap differential index box}

/-- The total allowance is exactly the finite per-term payment of the original total target. -/
theorem total_eq (request : Request prepared totalTarget areaTarget minimum) :
    request.total = Aggregate.perTerm totalTarget request.count :=
  request.toleranceLaws.total_eq

/-- The retained per-component total allowance is strictly positive. -/
theorem total_positive (request : Request prepared totalTarget areaTarget minimum) :
    0 < request.total :=
  request.toleranceLaws.total_positive

/-- The area allowance is exactly the finite per-term payment of the original area target. -/
theorem area_eq (request : Request prepared totalTarget areaTarget minimum) :
    request.area = Aggregate.perTerm areaTarget request.count :=
  request.toleranceLaws.area_eq

/-- The retained per-component area allowance is strictly positive. -/
theorem area_positive (request : Request prepared totalTarget areaTarget minimum) :
    0 < request.area :=
  request.toleranceLaws.area_positive

/-- The original count-squared sum of total allowances is strictly below the total target. -/
theorem total_paid (request : Request prepared totalTarget areaTarget minimum) :
    (request.count : InverseRootPolynomial.Coordinate) *
      ((request.count : InverseRootPolynomial.Coordinate) * request.total) < totalTarget :=
  request.toleranceLaws.total_paid

/-- The original count-squared sum of area allowances is strictly below the area target. -/
theorem area_paid (request : Request prepared totalTarget areaTarget minimum) :
    (request.count : InverseRootPolynomial.Coordinate) *
      ((request.count : InverseRootPolynomial.Coordinate) * request.area) < areaTarget :=
  request.toleranceLaws.area_paid

/-- Each retained entry has the exact corresponding original prepared program. -/
theorem entries_eq (request : Request prepared totalTarget areaTarget minimum) :
    request.entries.map Entry.prepared = prepared.programs :=
  request.stageLaws.entries_eq

/-- The retained entry count equals the original stored component count. -/
theorem count_eq (request : Request prepared totalTarget areaTarget minimum) :
    request.entries.length = request.count :=
  request.stageLaws.count_eq

/-- The polynomial stage is exactly the retained original entry maximum. -/
theorem index_eq (request : Request prepared totalTarget areaTarget minimum) :
    request.index = CapComparison.maximum request.entries :=
  request.stageLaws.index_eq

/-- The reading stage is exactly the retained original reading maximum. -/
theorem readingIndex_eq (request : Request prepared totalTarget areaTarget minimum) :
    request.readingIndex = CapComparison.readingMaximum request.entries :=
  request.stageLaws.readingIndex_eq

/-- The request retains the exact original complete exterior boundary occurrences. -/
theorem indexed_eq (request : Request prepared totalTarget
  areaTarget minimum) :
    request.entries.map (fun entry => entry.prepared.program.indexed) = lifted.exteriorBoundaries := by
  have retained := congrArg (fun programs : List
    (PreparedProgram regular lifted differential) =>
    programs.map (fun prepared => prepared.program.indexed)) request.entries_eq
  have same : request.entries.map (fun entry => entry.prepared.program.indexed) =
      prepared.programs.map (fun prepared => prepared.program.indexed) := by
    simpa only [List.Map.map_map, Function.comp_def, -eq_self, -iff_self] using retained
  exact same.trans prepared.indexed_eq

set_option genInjectivity false in
/-- Exact sum-readback, vanishing-total, and error-bound laws for a cap-comparison evaluation. -/
structure EvaluationLaws (request : Request prepared totalTarget areaTarget minimum)
    (sample : Cap.Primitives.Sample cap differential index box) (depth readingIndex : Nat)
    (samples : Samples request.entries sample depth readingIndex)
    (integral capTotal sourceArea capArea : InverseRootPolynomial.Gaussian) : Prop where
  /-- The retained integral is exactly the sum of the actual sampled original periods. -/
  integral_eq : integral =
    Gaussian.Norm.Sum.Basic.gaussianSum (samples.values.map (fun value => value.period.sample))
  /-- The retained cap total is exactly the sum of the actual closed polygon totals. -/
  capTotal_eq : capTotal =
    Gaussian.Norm.Sum.Basic.gaussianSum (samples.values.map (fun value => value.polygon.total))
  /-- The total of all retained closed-cap polygons is zero. -/
  capTotal_zero : capTotal = 0
  /-- The source area is exactly the sum of the original retained left-path areas. -/
  sourceArea_eq : sourceArea =
    Gaussian.Norm.Sum.Basic.gaussianSum (samples.values.map (fun value => value.result.separated.left.area))
  /-- The cap area is exactly the sum of the retained closed polygon areas. -/
  capArea_eq : capArea =
    Gaussian.Norm.Sum.Basic.gaussianSum (samples.values.map (fun value => value.polygon.area))
  /-- The original total period sample and retained cap total satisfy the requested total error. -/
  integral_close : Gaussian.Norm.Basic.normSq (integral - capTotal) < totalTarget
  /-- The original source and retained cap area sums satisfy the separate requested area error. -/
  area_close : Gaussian.Norm.Basic.normSq (sourceArea - capArea) < areaTarget

set_option genInjectivity false in
/-- The summed original exterior period and cap readings with separately paid total and area comparisons. -/
structure Evaluation (request : Request prepared totalTarget
  areaTarget minimum)
    (sample : Cap.Primitives.Sample cap differential index box) (depth readingIndex :
      Nat) where
  /-- The actual original entry evaluations using one shared retained cap sample. -/
  samples : Samples request.entries sample depth readingIndex
  /-- The retained sum of all original scheduled exterior period samples. -/
  integral : InverseRootPolynomial.Gaussian
  /-- The retained sum of all original closed-cap polygon totals. -/
  capTotal : InverseRootPolynomial.Gaussian
  /-- The retained sum of the original exterior source-path areas. -/
  sourceArea : InverseRootPolynomial.Gaussian
  /-- The retained sum of all actual closed-cap signed areas. -/
  capArea : InverseRootPolynomial.Gaussian
  /-- Exact sum-readback, vanishing-total, and error-bound laws. -/
  laws : EvaluationLaws request sample depth readingIndex samples integral capTotal sourceArea capArea

constructive_injectivity Evaluation

namespace Evaluation

/-- The retained integral is exactly the sum of the actual sampled original periods. -/
theorem integral_eq (evaluated : Evaluation request sample depth readingIndex) :
    evaluated.integral =
      Gaussian.Norm.Sum.Basic.gaussianSum (evaluated.samples.values.map (fun value => value.period.sample)) :=
  evaluated.laws.integral_eq

/-- The retained cap total is exactly the sum of the actual closed polygon totals. -/
theorem capTotal_eq (evaluated : Evaluation request sample depth readingIndex) :
    evaluated.capTotal =
      Gaussian.Norm.Sum.Basic.gaussianSum (evaluated.samples.values.map (fun value => value.polygon.total)) :=
  evaluated.laws.capTotal_eq

/-- The total of all retained closed-cap polygons is zero. -/
theorem capTotal_zero (evaluated : Evaluation request sample depth readingIndex) :
    evaluated.capTotal = 0 :=
  evaluated.laws.capTotal_zero

/-- The source area is exactly the sum of the original retained left-path areas. -/
theorem sourceArea_eq (evaluated : Evaluation request sample depth readingIndex) :
    evaluated.sourceArea =
      Gaussian.Norm.Sum.Basic.gaussianSum
        (evaluated.samples.values.map (fun value => value.result.separated.left.area)) :=
  evaluated.laws.sourceArea_eq

/-- The cap area is exactly the sum of the retained closed polygon areas. -/
theorem capArea_eq (evaluated : Evaluation request sample depth readingIndex) :
    evaluated.capArea =
      Gaussian.Norm.Sum.Basic.gaussianSum (evaluated.samples.values.map (fun value => value.polygon.area)) :=
  evaluated.laws.capArea_eq

/-- The original total period sample and retained cap total satisfy the requested total error. -/
theorem integral_close (evaluated : Evaluation request sample depth readingIndex) :
    Gaussian.Norm.Basic.normSq (evaluated.integral - evaluated.capTotal) < totalTarget :=
  evaluated.laws.integral_close

/-- The original source and retained cap area sums satisfy the separate requested area error. -/
theorem area_close (evaluated : Evaluation request sample depth readingIndex) :
    Gaussian.Norm.Basic.normSq (evaluated.sourceArea - evaluated.capArea) < areaTarget :=
  evaluated.laws.area_close

end Evaluation

/-- All complete components consume this exact common polynomial sample. -/
@[expose] def evaluate (request : Request prepared totalTarget
  areaTarget minimum)
    (sample : Cap.Primitives.Sample cap differential index box) (depth readingIndex :
      Nat)
    (later : request.index ≤ index) (readingLater : request.readingIndex ≤ readingIndex) :
      Evaluation request sample depth readingIndex :=
      by
  let samples : Samples request.entries sample depth
    readingIndex := Samples.build request.entries
    (request.index_eq ▸ later) (request.readingIndex_eq ▸ readingLater)
  have countEq : samples.values.length = request.count := by
    rw [← List.Map.length_map (values := samples.values)
      SampledEntry.entry, samples.entries_eq,
      request.count_eq]
  let integral := Gaussian.Norm.Sum.Basic.gaussianSum (samples.values.map (fun value => value.period.sample))
  let capTotal := Gaussian.Norm.Sum.Basic.gaussianSum (samples.values.map (fun value => value.polygon.total))
  let sourceArea := Gaussian.Norm.Sum.Basic.gaussianSum (samples.values.map (fun value =>
    value.result.separated.left.area))
  let capArea := Gaussian.Norm.Sum.Basic.gaussianSum (samples.values.map (fun value => value.polygon.area))
  have capTotalZero : capTotal = 0 := by
    have zero : ∀ values : List (SampledEntry regular lifted
      sample request.total request.area minimum depth readingIndex),
        Gaussian.Norm.Sum.Basic.gaussianSum (values.map (fun value => value.polygon.total)) = 0 := by
      intro values
      induction values with
      | nil => rfl
      | cons head tail ih =>
          simp only [List.map_cons, Gaussian.Norm.Sum.Basic.gaussianSum, head.polygon_total, ih,
            Gaussian.Basic.add_zero, -eq_self, -iff_self]
          rfl
    exact zero samples.values
  have integralClose : Gaussian.Norm.Basic.normSq (integral - capTotal) < totalTarget := by
    have estimate := Gaussian.Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le samples.values (fun value =>
      value.period.sample)
      (fun value => value.polygon.total) (fun value _ => value.integral_close.le)
    rw [countEq] at estimate
    exact estimate.trans_lt request.total_paid
  have areaClose : Gaussian.Norm.Basic.normSq (sourceArea - capArea) < areaTarget := by
    have estimate := Gaussian.Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le samples.values (bound :=
      request.area) (fun value => value.result.separated.left.area)
      (fun value => value.polygon.area) (fun value _ => by rw [value.polygon_area]; exact value.result.area_close.le)
    rw [countEq] at estimate
    exact estimate.trans_lt request.area_paid
  exact
    { samples := samples
      integral := integral
      capTotal := capTotal
      sourceArea := sourceArea
      capArea := capArea
      laws := by
        exact
          { integral_eq := rfl
            capTotal_eq := rfl
            capTotal_zero := capTotalZero
            sourceArea_eq := rfl
            capArea_eq := rfl
            integral_close := integralClose
            area_close := areaClose } }

set_option genInjectivity false in
/-- One retained cap-polynomial sample and the complete original request evaluated at its prepared reading stage. -/
structure Acquisition (request : Request prepared totalTarget
  areaTarget minimum) (depth : Nat) where
  /-- The one actual cap-polynomial sample acquired at the original shared stage and collar box. -/ sample :
    Cap.Primitives.Sample cap differential request.index collar.box
  /-- The complete original cap comparison evaluated using that exact sample and retained reading stage. -/ evaluated :
    Evaluation request sample depth
    request.readingIndex

constructive_injectivity Acquisition

/-- Acquire the original shared cap sample once, then evaluate all complete exterior components at the retained stages.
-/
@[expose] def acquire (request : Request prepared totalTarget
  areaTarget minimum) (depth : Nat) : Acquisition
  request depth :=
  let sample := Cap.Primitives.Sample.build cap differential request.index collar.box
  ⟨sample, request.evaluate sample depth request.readingIndex le_rfl le_rfl⟩

end Request
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapComparison
