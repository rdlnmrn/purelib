module

public import Purelib.Data.List.DependentProduct
import Purelib.Data.Fin.Bijection.Path

import Purelib.Geometry.Rational.Affine

public import Purelib.RootIsolation.Power.Frame.TraceComparison
public import Purelib.RootIsolation.Power.Frame.TraceComparison.Refinement
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Moves
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Refinement
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Riemann.RootContinuation.RootOwnerFrames.Comparison
import Purelib.Data.Rat.Geometric.QuarterRadius

public import
  Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation.Words
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order

open Purelib.RootIsolation.Power.Frame.Preparation

/-!
# The original reciprocal-key trace of a retained homotopy source row

The first retained mix clock is zero. Its actual row program therefore
reads the same original reciprocal key at the affine spatial clock.
Positive width follows from its actual dyadic edge occurrence. The
original fibre and Move caches are pushed forward without re-preparation.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame
open Purelib.Riemann.Branches
open Purelib.Topology.Surface.Sewing

variable {chosenDepth : Nat} {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences

variable {assembly : Incidence meshes} {neighbors : faces.NeighborBank} {sides : sewing.Sides neighbors}
  {prepared : assembly.BoundaryPreparation sides} {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid
    (Gaussian.Components.Basic.point bank.ambient.xLower bank.ambient.yLower)
    (Gaussian.Components.Basic.point bank.ambient.xLower bank.ambient.yLower)}
  {saved : prepared.FrameSources frame walk}

namespace ReciprocalChordSampling

open ClearSheetContinuation (Subdivision)

variable {occurrences : saved.SourceOccurrences} {source : Fin saved.positions.length}
  {lower upper : Fraction.Rational} {initial : Nat}

/-- The original reciprocal key meets the quarter-floor bound of its same saved homotopy sampling.

The floor is read from the retained sampling value. Its scalar identity
and the original perimeter bound give the full unit-domain inequality;
no new path sample or eligibility certificate is requested.
-/
theorem source_parameter_lower (sampling : ReciprocalChordSampling occurrences source lower upper initial)
    (upper_eq : upper = bank.ambient.normSqBound) (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    sampling.floor.val / 4 ≤ normSq (((occurrences.get source).point time)⁻¹) := by
  have upperPositive : 0 < upper := (upper_positive occurrences source ⟨time, inside⟩).trans_eq upper_eq.symm
  have floorPositive : 0 < sampling.floor.val :=
    (Fraction.Order.Field.inv_pos_direct upperPositive).trans_eq sampling.floor.property.symm
  have scaled := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (show (1 : Fraction.Rational) ≤ 4 by decide) floorPositive.le
  have quarter : sampling.floor.val / 4 ≤ sampling.floor.val :=
    (Fraction.Order.Field.div_le_iff_pos
      (Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide))).mpr
      ((Fraction.Field.mul_one_direct sampling.floor.val).symm.trans_le scaled)
  have sameFloor := sampling.floor.property.trans (congrArg (fun value : Fraction.Rational => value⁻¹) upper_eq)
  exact quarter.trans (sameFloor.trans_le (reciprocal_lower occurrences source inside))

namespace HomotopyPayment

variable {sampling : ReciprocalChordSampling occurrences source lower upper initial}
  {parameterDegree : Nat.Positive.RootDegree}

open Purelib.Data.Gaussian.Power.Bounds (inverseSlope)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

/-- Prepare the homotopy budget on an actual retained reciprocal source trace without changing its word.

The supplied source trace supplies every original frame as a value. The
retained homotopy clock pays the same complete dyadic word at any later
depth, and its own budget prepares those original frames independently.
The original positive-degree equal-word law proves exact matching
agreement; no endpoint agreement or comparison is supplied by the caller.
-/
def prepareSourceTraceOnWord
    (payment : HomotopyPayment sampling parameterDegree)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (originalBudget : Preparation.Budget upper⁻¹ lower⁻¹ parameterDegree)
    (parameterAt : Fraction.Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((occurrences.get source).point time)⁻¹)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → upper⁻¹ ≤ normSq (parameterAt time))
    (first : Budget.Fibre originalBudget parameterAt parameterLower
      ⟨0, by constructor <;> decide⟩)
    (trace : Budget.Trace originalBudget parameterAt parameterLower
      ⟨0, by constructor <;> decide⟩ first)
    (depth : Nat) (later : payment.clocks.stage ≤ depth)
    (word : trace.targets = Subdivision.dyadicTargets depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    let homotopyLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → sampling.floor.val / 4 ≤ normSq (parameterAt time) :=
      fun time inside => (sampling.source_parameter_lower upper_eq time inside).trans_eq
        (congrArg normSq (parameter_eq time).symm)
    (original : {value : Budget.Fibre payment.budget parameterAt homotopyLower
        ⟨0, by constructor <;> decide⟩ // value.original = first.original}) ×
      {actual : Budget.Trace payment.budget parameterAt homotopyLower
          ⟨0, by constructor <;> decide⟩ original.val //
        actual.targets = trace.targets ∧ actual.endpoint = trace.endpoint ∧
        (∀ same : actual.endpoint = trace.endpoint,
          (actual.fibreAt trace.endpoint same).original = trace.lastFibre.original) ∧
        ∀ index, actual.matching.forward index = trace.matching.forward index} := by
  let homotopyLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → sampling.floor.val / 4 ≤ normSq (parameterAt time) :=
    fun time inside => (sampling.source_parameter_lower upper_eq time inside).trans_eq
      (congrArg normSq (parameter_eq time).symm)
  have radiusCeiling := congrArg (fun value : Fraction.Rational => value⁻¹) lower_eq
  have originalUpper (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      normSq (parameterAt time) ≤ originalBudget.upper :=
    ((congrArg normSq (parameter_eq time)).trans_le (reciprocal_upper occurrences source inside)).trans_eq
      (originalBudget.upper_eq.trans radiusCeiling).symm
  have homotopyUpper (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      normSq (parameterAt time) ≤ payment.budget.upper :=
    ((congrArg normSq (parameter_eq time)).trans_le (reciprocal_upper occurrences source inside)).trans_eq
      (payment.budget.upper_eq.trans radiusCeiling).symm
  have scaleRead := sampling.scale.property.trans
    (congrArg (fun value : Fraction.Rational => value *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
      (congrArg₂ (fun ceiling floor : Fraction.Rational => inverseSlope ceiling floor 1) upper_eq lower_eq))
  have scaleLarge : sampling.scale.val ≤ 10 * sampling.scale.val :=
    (Fraction.Field.one_mul sampling.scale.val).symm.trans_le
      (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Fraction.Cast.Order.natCast_le_direct (m := 1) (n := 10) (by decide))
        sampling.selection.scaleNonnegative)
  have variation (firstTime lastTime : Fraction.Rational)
      (firstInside : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastInside : 0 ≤ lastTime ∧ lastTime ≤ 1) :
      normSq (parameterAt firstTime - parameterAt lastTime) ≤
        (10 * sampling.scale.val) * (firstTime - lastTime) ^ 2 := by
    have reading := congrArg₂ (fun first last : Canonical => normSq (first - last))
      (parameter_eq firstTime) (parameter_eq lastTime)
    have original := (reciprocal_variation occurrences source firstInside lastInside).trans_eq
      (congrArg (fun value : Fraction.Rational => value * (firstTime - lastTime) ^ 2) scaleRead.symm)
    exact (reading.trans_le original).trans
      (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct scaleLarge
        (Fraction.Order.Arithmetic.sq_nonneg_direct (firstTime - lastTime)))
  let left : Subdivision.Endpoint := ⟨0, by constructor <;> decide⟩
  let right : Subdivision.Endpoint := ⟨1, by constructor <;> decide⟩
  let ceiling := quarterRadius (10 * sampling.scale.val) depth
  have ceilingSmall : ceiling < payment.budget.bound := payment.clocks.later_accurate later
  have originalBounded := Preparation.Budget.TargetsBounded.dyadic parameterAt (10 * sampling.scale.val)
    payment.clocks.scaleNonnegative variation depth left right (by decide : (0 : Fraction.Rational) ≤ 1)
  have gapRead : (10 * sampling.scale.val) * (left.parameter - right.parameter) ^ 2 =
      10 * sampling.scale.val :=
    (congrArg (fun value : Fraction.Rational => (10 * sampling.scale.val) * value)
      (show ((0 : Fraction.Rational) - 1) ^ 2 = 1 by decide)).trans
        (Fraction.Field.mul_one_direct (10 * sampling.scale.val))
  have ceilingRead := congrArg
    (fun value : Fraction.Rational => quarterRadius value depth) gapRead
  have boundedWord : Preparation.Budget.TargetsBounded parameterAt ceiling left
      (Subdivision.dyadicTargets depth left right) :=
    Eq.mp (congrArg (fun value : Fraction.Rational => Preparation.Budget.TargetsBounded parameterAt value left
      (Subdivision.dyadicTargets depth left right)) ceilingRead) originalBounded
  have bounded : Preparation.Budget.TargetsBounded parameterAt ceiling left trace.targets :=
    Eq.mpr (congrArg (fun values : List Subdivision.Endpoint =>
      Preparation.Budget.TargetsBounded parameterAt ceiling left values) word) boundedWord
  exact Budget.Trace.prepareInBudget
    (otherParameterLower := homotopyLower) originalUpper homotopyUpper ceiling ceilingSmall trace bounded

namespace FibreGrid

variable {payment : HomotopyPayment sampling parameterDegree} {edge : Subdivision.ParameterEdge}
  {first : PointFibre payment.budget ((occurrences.get source).point edge.left.parameter)⁻¹}
  {last : PointFibre payment.budget ((occurrences.get source).point edge.right.parameter)⁻¹}

namespace Moves

variable {grid : FibreGrid.Fixed payment edge first last} {moves : Moves grid}

namespace RowTrace

/-- The retained first homotopy row reads the same original reciprocal key at its actual affine spatial clock. -/
theorem source_program (row : RowTrace.Fixed moves moves.original.word.first) (time : Fraction.Rational) :
    row.program time =
      ((occurrences.get source).point ((1 - time) * edge.left.parameter + time * edge.right.parameter))⁻¹ := by
  have clockRead := congrArg
    (fun clock : Subdivision.Endpoint => (occurrences.get source).reciprocalChord edge time clock.parameter)
    moves.original.word.get_first
  exact (row.program_eq time).trans
    (clockRead.trans ((occurrences.get source).reciprocalChord_source edge time))

/-- Retag the same source-row trace as an original reciprocal-key trace on its actual positive parameter edge.

The retained first mix-clock identity supplies the exact program equality.
The original dyadic occurrence gives positive parameter width internally.
All stored row fibres and Moves are passed to the original affine trace
operation; no new target word, preparation or classification is requested.
-/
def sourceTrace (row : RowTrace.Fixed moves moves.original.word.first)
    (upper_eq : upper = bank.ambient.normSqBound)
    (baseMember : edge ∈ Subdivision.dyadicEdges payment.clocks.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    Budget.Trace payment.budget
      (fun time => ((occurrences.get source).point time)⁻¹)
      (ReciprocalChordSampling.source_parameter_lower sampling upper_eq)
      (edge.interpolate 0 (by constructor <;> decide))
      (Budget.Fibre.interpolate (budget := payment.budget)
        (left := (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint))
        (parameterAt := row.program) (parameterLower := row.parameter_lower)
        (otherParameterAt := fun time => ((occurrences.get source).point time)⁻¹)
        (ReciprocalChordSampling.source_parameter_lower sampling upper_eq)
        edge (source_program (grid := grid) (moves := moves) row)
        ((nodes (grid := grid) (moves := moves) (mix := moves.original.word.first) row).get 0)) :=
  Budget.Trace.interpolate (budget := payment.budget)
    (parameterAt := row.program) (parameterLower := row.parameter_lower)
    (otherParameterAt := fun time => ((occurrences.get source).point time)⁻¹)
    (ReciprocalChordSampling.source_parameter_lower sampling upper_eq) edge
    (Subdivision.dyadicEdges_strict payment.clocks.stage _ _ (by decide) edge baseMember)
    (source_program (grid := grid) (moves := moves) row) ⟨0, by constructor <;> decide⟩
    ((nodes (grid := grid) (moves := moves) (mix := moves.original.word.first) row).get 0)
    (actual (grid := grid) (moves := moves) (mix := moves.original.word.first) row)

/-- The source trace retains the same-depth dyadic word on its original actual perimeter parameter edge. -/
theorem sourceTrace_targets (row : RowTrace.Fixed moves moves.original.word.first)
    (upper_eq : upper = bank.ambient.normSqBound)
    (baseMember : edge ∈ Subdivision.dyadicEdges payment.clocks.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    (sourceTrace row upper_eq baseMember).targets =
      Subdivision.dyadicTargets payment.clocks.stage edge.left edge.right := by
  have originalWord := row.word_eq.trans moves.original.word.property
  have targets := row.actual_targets.trans (congrArg List.tail originalWord)
  have mapped := Budget.Trace.interpolate_targets
    (otherParameterLower := ReciprocalChordSampling.source_parameter_lower sampling upper_eq) edge
    (Subdivision.dyadicEdges_strict payment.clocks.stage _ _ (by decide) edge baseMember)
    (source_program row) row.actual
  have wordRead := congrArg (fun values : List Subdivision.Endpoint =>
    values.map (fun clock => edge.interpolate clock.parameter clock.inside)) targets
  exact mapped.trans (wordRead.trans (edge.interpolate_unitTargets payment.clocks.stage))

/-- The same original source-row action is preserved at every original retained parameter-root label. -/
theorem sourceTrace_matching (row : RowTrace.Fixed moves moves.original.word.first)
    (upper_eq : upper = bank.ambient.normSqBound)
    (baseMember : edge ∈ Subdivision.dyadicEdges payment.clocks.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) (label : Fin parameterDegree.value) :
    (sourceTrace row upper_eq baseMember).matching.forward label =
      (moves.row moves.original.word.first).forward label :=
  (Budget.Trace.interpolate_matching
    (otherParameterLower := ReciprocalChordSampling.source_parameter_lower sampling upper_eq) edge
    (Subdivision.dyadicEdges_strict payment.clocks.stage _ _ (by decide) edge baseMember)
    (source_program row) row.actual label).trans (row.matching label)

open Purelib.Geometry.Rational

/-- The retained final homotopy row reads its same original reciprocal-endpoint chord. -/
theorem chord_program (row : RowTrace.Fixed moves moves.original.word.last) (time : Fraction.Rational) :
    row.program time = Affine.line ((occurrences.get source).point edge.left.parameter)⁻¹
      (((occurrences.get source).point edge.right.parameter)⁻¹ -
        ((occurrences.get source).point edge.left.parameter)⁻¹) time := by
  have clockRead := congrArg
    (fun clock : Subdivision.Endpoint => (occurrences.get source).reciprocalChord edge time clock.parameter)
    moves.original.word.get_last
  exact (row.program_eq time).trans
    (clockRead.trans ((occurrences.get source).reciprocalChord_target edge time))

/-- The actual source-row trace reaches its original base-edge right Endpoint. -/
theorem sourceTrace_endpoint (row : RowTrace.Fixed moves moves.original.word.first)
    (upper_eq : upper = bank.ambient.normSqBound)
    (baseMember : edge ∈ Subdivision.dyadicEdges payment.clocks.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    (sourceTrace row upper_eq baseMember).endpoint = edge.right := by
  let parameterAt := fun time => ((occurrences.get source).point time)⁻¹
  let parameterLower := ReciprocalChordSampling.source_parameter_lower sampling upper_eq
  have finalRead := congrArg₂ Subdivision.finalTarget
    (edge.interpolate_zero (by constructor <;> decide)) (sourceTrace_targets row upper_eq baseMember)
  exact (Budget.Trace.endpoint_eq_finalTarget payment.budget parameterAt parameterLower
    (sourceTrace row upper_eq baseMember)).trans
      (finalRead.trans (Subdivision.dyadicTargets_finalTarget payment.clocks.stage edge.left edge.right))

/-- The actual interpolated source row starts in the whole supplied original grid boundary fibre.

The original row producer's complete point/fibre readback is transported
through the same affine source clock. No independently prepared endpoint
or equality of coordinates is substituted for the retained boundary value.
-/
theorem sourceTrace_source_data (row : RowTrace.Fixed moves moves.original.word.first)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (baseMember : edge ∈ Subdivision.dyadicEdges payment.clocks.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (same : row = prepareRowTrace moves moves.original.word.first lower_eq upper_eq baseMember) :
    (⟨((occurrences.get source).point (edge.interpolate 0 (by constructor <;> decide)).parameter)⁻¹,
      ReciprocalChordSampling.source_parameter_lower sampling upper_eq
        (edge.interpolate 0 (by constructor <;> decide)).parameter
        (edge.interpolate 0 (by constructor <;> decide)).inside,
      Budget.Fibre.interpolate
        (budget := payment.budget)
        (left := (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint))
        (parameterAt := row.program) (parameterLower := row.parameter_lower)
        (otherParameterAt := fun time => ((occurrences.get source).point time)⁻¹)
        (ReciprocalChordSampling.source_parameter_lower sampling upper_eq)
        edge (source_program (grid := grid) (moves := moves) row)
        ((nodes (grid := grid) (moves := moves) (mix := moves.original.word.first) row).get 0)⟩ :
      (parameter : Canonical) × PSigma fun paid : sampling.floor.val / 4 ≤ normSq parameter =>
        Preparation.Budget.FibreAt payment.budget parameter paid) = first.data := by
  have interpolated := Budget.Fibre.interpolate_packed_data
    (budget := payment.budget)
    (left := (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint))
    (parameterAt := row.program) (parameterLower := row.parameter_lower)
    (otherParameterAt := fun time => ((occurrences.get source).point time)⁻¹)
    (otherParameterLower := ReciprocalChordSampling.source_parameter_lower sampling upper_eq)
    edge (source_program (grid := grid) (moves := moves) row)
    ((nodes (grid := grid) (moves := moves) (mix := moves.original.word.first) row).get 0)
  exact interpolated.trans
    (prepareRowTrace_source_data moves moves.original.word.first lower_eq upper_eq baseMember row same)

/-- The actual interpolated source row ends in the whole supplied original grid boundary fibre.

The complete original terminal trace value is passed through its affine
clock and the row producer's cached terminal readback. Both boundary
owners remain the original supplied values even when their points agree.
-/
theorem sourceTrace_terminal_data (row : RowTrace.Fixed moves moves.original.word.first)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (baseMember : edge ∈ Subdivision.dyadicEdges payment.clocks.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (same : row = prepareRowTrace moves moves.original.word.first lower_eq upper_eq baseMember) :
    let trace := sourceTrace row upper_eq baseMember
    (⟨((occurrences.get source).point trace.endpoint.parameter)⁻¹,
      ReciprocalChordSampling.source_parameter_lower sampling upper_eq trace.endpoint.parameter trace.endpoint.inside,
      trace.lastFibre⟩ : (parameter : Canonical) ×
        PSigma fun paid : sampling.floor.val / 4 ≤ normSq parameter =>
          Preparation.Budget.FibreAt payment.budget parameter paid) = last.data := by
  let parameterAt := fun time => ((occurrences.get source).point time)⁻¹
  let parameterLower := ReciprocalChordSampling.source_parameter_lower sampling upper_eq
  let trace := sourceTrace row upper_eq baseMember
  let image := edge.interpolate row.actual.endpoint.parameter row.actual.endpoint.inside
  let positive := Subdivision.dyadicEdges_strict payment.clocks.stage
    (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ⟨1, by constructor <;> decide⟩ (by decide) edge baseMember
  have endpoint := Budget.Trace.interpolate_endpoint
    (otherParameterLower := parameterLower) edge positive (source_program row) row.actual
  have actual := Budget.Trace.fibreAt_data payment.budget parameterAt parameterLower trace image endpoint
  have terminal := congrArg
    (fun fibre : Budget.Fibre payment.budget parameterAt parameterLower image =>
      (⟨parameterAt image.parameter, parameterLower image.parameter image.inside, fibre⟩ :
        (parameter : Canonical) × PSigma fun paid : sampling.floor.val / 4 ≤ normSq parameter =>
          Preparation.Budget.FibreAt payment.budget parameter paid))
    (Budget.Trace.interpolate_terminal
      (otherParameterLower := parameterLower) edge positive (source_program row) row.actual)
  have interpolated := Budget.Fibre.interpolate_packed_data
    (otherParameterLower := parameterLower) edge (source_program row) row.actual.lastFibre
  exact actual.symm.trans (terminal.trans (interpolated.trans
    (prepareRowTrace_terminal_data moves moves.original.word.first lower_eq upper_eq baseMember row same)))

open Purelib.Riemann.RootContinuation.RootOwnerFrames

/-- The interpolated source row refines to the exact dyadic block on its original base edge.

The first affine clock is the original edge's left Endpoint. The source
row's complete word and the original dyadic concatenation law preserve
all target occurrences and their order.
-/
theorem sourceTrace_refinedTargets (row : RowTrace.Fixed moves moves.original.word.first)
    (upper_eq : upper = bank.ambient.normSqBound)
    (baseMember : edge ∈ Subdivision.dyadicEdges payment.clocks.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) (additional : Nat) :
    Subdivision.dyadicTargets (payment.clocks.stage + additional) edge.left edge.right =
      (Subdivision.parameterEdgesFrom (edge.interpolate 0 (by constructor <;> decide))
        (sourceTrace row upper_eq baseMember).targets).flatMap
          (fun part => Subdivision.dyadicTargets additional part.left part.right) := by
  have edgesRead := (congrArg₂ Subdivision.parameterEdgesFrom
    (edge.interpolate_zero (by constructor <;> decide))
    (sourceTrace_targets row upper_eq baseMember)).trans
      (Subdivision.parameterEdgesFrom_dyadicTargets payment.clocks.stage edge.left edge.right)
  exact (Subdivision.dyadicTargets_refine payment.clocks.stage additional edge.left edge.right).trans
    (congrArg (fun parts : List Subdivision.ParameterEdge => parts.flatMap
      (fun part => Subdivision.dyadicTargets additional part.left part.right)) edgesRead.symm)

/-- A retained fine source trace has the actual final homotopy-row action under its endpoint comparisons.

The fine word is an exact refinement of this base edge's source row.
Independent budgets and prepared endpoint frames remain distinct. The
original refined-trace comparison and the same grid's row cancellation
identify the retained chord-row action, including at positive degree one.
-/
theorem refined_source_matching (row : RowTrace.Fixed moves moves.original.word.first)
    (upper_eq : upper = bank.ambient.normSqBound)
    (baseMember : edge ∈ Subdivision.dyadicEdges payment.clocks.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    {fineLower fineCeiling : Fraction.Rational}
    {fineBudget : Preparation.Budget fineLower fineCeiling parameterDegree}
    {fineParameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      fineLower ≤ normSq (((occurrences.get source).point time)⁻¹)}
    (sourceUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      normSq (((occurrences.get source).point time)⁻¹) ≤ payment.budget.upper)
    (fineUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      normSq (((occurrences.get source).point time)⁻¹) ≤ fineBudget.upper)
    {first : Budget.Fibre fineBudget
      (fun time => ((occurrences.get source).point time)⁻¹) fineParameterLower
      (edge.interpolate 0 (by constructor <;> decide))}
    (fine : Budget.Trace fineBudget
      (fun time => ((occurrences.get source).point time)⁻¹) fineParameterLower
      (edge.interpolate 0 (by constructor <;> decide)) first)
    (additional : Nat)
    (word : fine.targets = Subdivision.dyadicTargets (payment.clocks.stage + additional) edge.left edge.right)
    (sourceComparison : OccurrenceFrame.Comparison
      (Budget.Fibre.frame (Budget.Fibre.interpolate
        (ReciprocalChordSampling.source_parameter_lower sampling upper_eq)
        edge (source_program row) (row.nodes.get 0))) first.frame)
    (targetComparison : OccurrenceFrame.Comparison
      (sourceTrace row upper_eq baseMember).lastFibre.frame
      (fine.fibreAt (sourceTrace row upper_eq baseMember).endpoint
        (Budget.Trace.endpoint_of_refinedTargets_eq
          (sourceTrace row upper_eq baseMember) fine additional
          (word.trans (sourceTrace_refinedTargets row upper_eq baseMember additional)))).frame)
    (index : Fin parameterDegree.value) :
    fine.matching.forward (sourceComparison.target index) =
      targetComparison.target ((moves.row moves.original.word.last).forward index) := by
  have compared := Budget.Trace.matching_refinedTargets_comparison sourceUpper fineUpper additional
    (sourceTrace row upper_eq baseMember) fine
    (word.trans (sourceTrace_refinedTargets row upper_eq baseMember additional))
    sourceComparison targetComparison index
  have rowRead := (sourceTrace_matching row upper_eq baseMember index).trans (moves.row_eq (payment := payment) index)
  exact compared.trans (congrArg targetComparison.target rowRead)

end RowTrace

namespace EndpointRows

/-- Read a retained source row at its exact supplied original boundary fibres.

The whole endpoint-data identities identify both original prepared fibres.
Only their Endpoint and source-fibre indices are transported. The same
row trace and cached Moves provide its complete original target word and
the action of its retained chord row.
-/
def sourceAt
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (baseMember : edge ∈ Subdivision.dyadicEdges payment.clocks.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (rows : EndpointRows moves lower_eq upper_eq baseMember)
    (leftFibre : Budget.Fibre payment.budget
      (fun time => ((occurrences.get source).point time)⁻¹)
      (ReciprocalChordSampling.source_parameter_lower sampling upper_eq) edge.left)
    (rightFibre : Budget.Fibre payment.budget
      (fun time => ((occurrences.get source).point time)⁻¹)
      (ReciprocalChordSampling.source_parameter_lower sampling upper_eq) edge.right)
    (leftData : (⟨((occurrences.get source).point edge.left.parameter)⁻¹,
      ReciprocalChordSampling.source_parameter_lower sampling upper_eq edge.left.parameter edge.left.inside,
      leftFibre⟩ : (parameter : Canonical) ×
        PSigma fun paid : sampling.floor.val / 4 ≤ normSq parameter =>
          Preparation.Budget.FibreAt payment.budget parameter paid) = first.data)
    (rightData : (⟨((occurrences.get source).point edge.right.parameter)⁻¹,
      ReciprocalChordSampling.source_parameter_lower sampling upper_eq edge.right.parameter edge.right.inside,
      rightFibre⟩ : (parameter : Canonical) ×
        PSigma fun paid : sampling.floor.val / 4 ≤ normSq parameter =>
          Preparation.Budget.FibreAt payment.budget parameter paid) = last.data) :
    {actual : Budget.Trace payment.budget
        (fun time => ((occurrences.get source).point time)⁻¹)
        (ReciprocalChordSampling.source_parameter_lower sampling upper_eq) edge.left leftFibre //
      actual.targets = Subdivision.dyadicTargets payment.clocks.stage edge.left edge.right ∧
      actual.endpoint = edge.right ∧
      (∀ endpoint : actual.endpoint = edge.right, actual.fibreAt edge.right endpoint = rightFibre) ∧
      ∀ index, actual.matching.forward index = rows.2.val.actual.matching.forward index} := by
  let parameterAt := fun time => ((occurrences.get source).point time)⁻¹
  let parameterLower := ReciprocalChordSampling.source_parameter_lower sampling upper_eq
  let row := rows.1.val
  let original := RowTrace.sourceTrace row upper_eq baseMember
  let initial := Budget.Fibre.interpolate parameterLower edge
    (RowTrace.source_program row) (row.nodes.get 0)
  have start := edge.interpolate_zero (by constructor <;> decide)
  let sourceFibre := Eq.mp (congrArg (fun endpoint : Subdivision.Endpoint =>
    Budget.Fibre payment.budget parameterAt parameterLower endpoint) start) initial
  have sourceData := (Budget.Fibre.transport_data start initial).trans
    (RowTrace.sourceTrace_source_data row lower_eq upper_eq baseMember rows.1.property)
  have sourceRead : sourceFibre = leftFibre :=
    Preparation.Budget.FibreAt.eq_of_packed_data sourceFibre leftFibre (sourceData.trans leftData.symm)
  let actual := Budget.Trace.reindexStart original edge.left leftFibre start sourceRead
  have word := (Budget.Trace.reindexStart_targets original edge.left leftFibre start sourceRead).trans
    (RowTrace.sourceTrace_targets row upper_eq baseMember)
  have endpoint := (Budget.Trace.reindexStart_endpoint original edge.left leftFibre start sourceRead).trans
    (RowTrace.sourceTrace_endpoint row upper_eq baseMember)
  have finalData := (Budget.Trace.reindexStart_terminal_data
    original edge.left leftFibre start sourceRead).trans
      (RowTrace.sourceTrace_terminal_data row lower_eq upper_eq baseMember rows.1.property)
  have terminalData := (Budget.Trace.fibreAt_data payment.budget parameterAt parameterLower
    actual edge.right endpoint).trans (finalData.trans rightData.symm)
  have terminal : actual.fibreAt edge.right endpoint = rightFibre :=
    Preparation.Budget.FibreAt.eq_of_packed_data _ rightFibre terminalData
  have matching (index : Fin parameterDegree.value) :
      actual.matching.forward index = rows.2.val.actual.matching.forward index :=
    (Budget.Trace.reindexStart_matching original edge.left leftFibre start sourceRead index).trans
      ((RowTrace.sourceTrace_matching row upper_eq baseMember index).trans
        ((row.matching index).symm.trans (rows.2.property.2 index)))
  exact ⟨actual, word, endpoint, fun _ => terminal, matching⟩

end EndpointRows

end Moves

end FibreGrid

open Preparation.Budget (Fibre FibreAt Trace)

set_option genInjectivity false in
/-- One original source-edge occurrence with its actual boundary fibres, grid, Moves and endpoint rows.

This is a nominal record of the existing owners. The original
edge membership supplies the retained payment's geometric hypotheses;
both supplied boundary fibres remain values beside the shared grid.
-/
structure SourceRow (payment : HomotopyPayment sampling parameterDegree)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (edge : Subdivision.ParameterEdge) : Type 3 where
  /-- Membership of the parameter edge in the dyadic edge subdivision at the clock stage. -/
  member : edge ∈ Subdivision.dyadicEdges payment.clocks.stage
    ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩
  /-- The retained left boundary point fibre. -/
  first : PointFibre payment.budget ((occurrences.get source).point edge.left.parameter)⁻¹
  /-- The retained right boundary point fibre. -/
  last : PointFibre payment.budget ((occurrences.get source).point edge.right.parameter)⁻¹
  /-- The retained fixed fibre grid across the edge. -/
  grid : FibreGrid.Fixed payment edge first last
  /-- The retained horizontal and vertical move bank on the grid. -/
  moves : FibreGrid.Moves grid
  /-- The retained endpoint row traces on the move bank. -/
  rows : FibreGrid.Moves.EndpointRows moves lower_eq upper_eq member

namespace SourceRow

variable {payment : HomotopyPayment sampling parameterDegree}
  {lower_eq : lower = bank.radius ^ 2} {upper_eq : upper = bank.ambient.normSqBound}
  {edge : Subdivision.ParameterEdge}

/-- Read the complete matching of the actual retained chord row at this original edge occurrence. -/
def chordAction (entry : SourceRow payment lower_eq upper_eq edge) :
    Fin.Bijection parameterDegree.value parameterDegree.value :=
  entry.rows.2.val.actual.matching

end SourceRow

/-- The original dependent product of row caches in the exact supplied consecutive-edge order. -/
@[expose] def SourceRows (payment : HomotopyPayment sampling parameterDegree)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (current : Subdivision.Endpoint) (targets : List Subdivision.Endpoint) : Type 3 :=
  List.DependentProduct (Subdivision.parameterEdgesFrom current targets)
    (fun index => SourceRow payment lower_eq upper_eq
      ((Subdivision.parameterEdgesFrom current targets)[index.val]'index.isLt))

namespace SourceRows

variable {payment : HomotopyPayment sampling parameterDegree}
  {lower_eq : lower = bank.radius ^ 2} {upper_eq : upper = bank.ambient.normSqBound}

/-- Read every original retained chord-row action once in the same edge-occurrence order. -/
def chordActions : (current : Subdivision.Endpoint) → (targets : List Subdivision.Endpoint) →
    SourceRows payment lower_eq upper_eq current targets →
      List (Fin.Bijection parameterDegree.value parameterDegree.value)
  | _current, [], _entries => []
  | _current, next :: remaining, entries =>
      entries.1.chordAction :: chordActions next remaining entries.2

/-- Compose the original complete chord-row word using the original finite bijection fold. -/
def chordMatching (current : Subdivision.Endpoint) (targets : List Subdivision.Endpoint)
    (entries : SourceRows payment lower_eq upper_eq current targets) :
    Fin.Bijection parameterDegree.value parameterDegree.value :=
  Fin.Bijection.along id (chordActions current targets entries)

end SourceRows

/-- Retained original rows and their aggregate source trace with exact word, fibre and action readbacks.

The aggregate shares the fine trace's whole terminal fibre. Its ordered
target word expands the original base edges, and both complete matchings
are identified at the same original label indices.
-/
@[expose] def SourceFold (payment : HomotopyPayment sampling parameterDegree)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (current : Subdivision.Endpoint) (targets : List Subdivision.Endpoint)
    (first : Fibre payment.budget (fun time => ((occurrences.get source).point time)⁻¹)
      (ReciprocalChordSampling.source_parameter_lower sampling upper_eq) current)
    (fine : Trace payment.budget (fun time => ((occurrences.get source).point time)⁻¹)
      (ReciprocalChordSampling.source_parameter_lower sampling upper_eq) current first) : Type 3 :=
  (rows : SourceRows payment lower_eq upper_eq current targets) ×
    {actual : Trace payment.budget (fun time => ((occurrences.get source).point time)⁻¹)
        (ReciprocalChordSampling.source_parameter_lower sampling upper_eq) current first //
      actual.targets = (Subdivision.parameterEdgesFrom current targets).flatMap
        (fun edge => Subdivision.dyadicTargets payment.clocks.stage edge.left edge.right) ∧
      actual.endpoint = fine.endpoint ∧
      (∀ same : actual.endpoint = fine.endpoint, actual.fibreAt fine.endpoint same = fine.lastFibre) ∧
      (∀ index, actual.matching.forward index = (SourceRows.chordMatching current targets rows).forward index) ∧
      ∀ index, fine.matching.forward index = actual.matching.forward index} ×
    {sourcePoint : PointFibre payment.budget ((occurrences.get source).point current.parameter)⁻¹ //
      (⟨((occurrences.get source).point current.parameter)⁻¹,
        ReciprocalChordSampling.source_parameter_lower sampling upper_eq current.parameter current.inside, first⟩ :
        (parameter : Canonical) × PSigma fun paid : sampling.floor.val / 4 ≤ normSq parameter =>
          FibreAt payment.budget parameter paid) = sourcePoint.data}

namespace SourceFold

variable {payment : HomotopyPayment sampling parameterDegree}
  {lower_eq : lower = bank.radius ^ 2} {upper_eq : upper = bank.ambient.normSqBound}
  {current : Subdivision.Endpoint} {targets : List Subdivision.Endpoint}
  {first : Fibre payment.budget (fun time => ((occurrences.get source).point time)⁻¹)
    (ReciprocalChordSampling.source_parameter_lower sampling upper_eq) current}
  {fine : Trace payment.budget (fun time => ((occurrences.get source).point time)⁻¹)
    (ReciprocalChordSampling.source_parameter_lower sampling upper_eq) current first}

/-- Read the same actual ordered source/chord row caches retained by the original fold. -/
@[expose] def rows (saved : SourceFold payment lower_eq upper_eq current targets first fine) :
    SourceRows payment lower_eq upper_eq current targets := saved.1

/-- Read the original aggregate trace without repeating any row, move or root preparation. -/
@[expose] def actual (saved : SourceFold payment lower_eq upper_eq current targets first fine) :
    Trace payment.budget (fun time => ((occurrences.get source).point time)⁻¹)
      (ReciprocalChordSampling.source_parameter_lower sampling upper_eq) current first := saved.2.1.val

/-- Read the same complete source PointFibre supplied before the structural row construction. -/
@[expose] def sourcePoint (saved : SourceFold payment lower_eq upper_eq current targets first fine) :
    PointFibre payment.budget ((occurrences.get source).point current.parameter)⁻¹ := saved.2.2.val

/-- The retained source PointFibre contains the identical original point, lower proof and supplied fibre. -/
theorem sourcePoint_data (saved : SourceFold payment lower_eq upper_eq current targets first fine) :
    (⟨((occurrences.get source).point current.parameter)⁻¹,
      ReciprocalChordSampling.source_parameter_lower sampling upper_eq current.parameter current.inside, first⟩ :
      (parameter : Canonical) × PSigma fun paid : sampling.floor.val / 4 ≤ normSq parameter =>
        FibreAt payment.budget parameter paid) = saved.sourcePoint.data := saved.2.2.property

/-- The aggregate trace retains the exact refined target word of the same original ordered rows. -/
theorem actual_targets (saved : SourceFold payment lower_eq upper_eq current targets first fine) :
    saved.actual.targets = (Subdivision.parameterEdgesFrom current targets).flatMap
      (fun edge => Subdivision.dyadicTargets payment.clocks.stage edge.left edge.right) :=
  saved.2.1.property.1

/-- The aggregate trace ends at the same actual endpoint as its retained fine source trace. -/
theorem actual_endpoint (saved : SourceFold payment lower_eq upper_eq current targets first fine) :
    saved.actual.endpoint = fine.endpoint := saved.2.1.property.2.1

/-- The typed aggregate terminal value is the whole original terminal fibre of the retained fine trace. -/
theorem actual_terminal (saved : SourceFold payment lower_eq upper_eq current targets first fine)
    (same : saved.actual.endpoint = fine.endpoint) :
    saved.actual.fibreAt fine.endpoint same = fine.lastFibre := saved.2.1.property.2.2.1 same

/-- The aggregate trace retains the actual complete ordered chord-row action at every label. -/
theorem actual_matching (saved : SourceFold payment lower_eq upper_eq current targets first fine)
    (index : Fin parameterDegree.value) :
    saved.actual.matching.forward index = (SourceRows.chordMatching current targets saved.rows).forward index :=
  saved.2.1.property.2.2.2.1 index

/-- The retained fine trace and aggregate source/chord fold have the same original endpoint labels. -/
theorem fine_matching (saved : SourceFold payment lower_eq upper_eq current targets first fine)
    (index : Fin parameterDegree.value) : fine.matching.forward index = saved.actual.matching.forward index :=
  saved.2.1.property.2.2.2.2 index

end SourceFold

/-- Append one actual retained row to its already prepared original suffix.

The original cut, endpoint rows and recursive suffix are supplied as
values. Their whole shared-fibre laws preserve the same append and
refinement comparisons outside the structural recursive equations.
-/
private def appendRows
    (payment : HomotopyPayment sampling parameterDegree)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (sourceUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      normSq (((occurrences.get source).point time)⁻¹) ≤ payment.budget.upper)
    (additional : Nat) (current next : Subdivision.Endpoint) (remaining : List Subdivision.Endpoint)
    (firstPoint : PointFibre payment.budget ((occurrences.get source).point current.parameter)⁻¹)
    (first : Fibre payment.budget (fun time => ((occurrences.get source).point time)⁻¹)
      (ReciprocalChordSampling.source_parameter_lower sampling upper_eq) current)
    (firstData : (⟨((occurrences.get source).point current.parameter)⁻¹,
      ReciprocalChordSampling.source_parameter_lower sampling upper_eq current.parameter current.inside, first⟩ :
      (parameter : Canonical) × PSigma fun paid : sampling.floor.val / 4 ≤ normSq parameter =>
        FibreAt payment.budget parameter paid) = firstPoint.data)
    (fine : Trace payment.budget (fun time => ((occurrences.get source).point time)⁻¹)
      (ReciprocalChordSampling.source_parameter_lower sampling upper_eq) current first)
    (cut : Trace.Cut fine (Subdivision.dyadicTargets (payment.clocks.stage + additional) current next).length)
    (middle : cut.middle = next)
    (initialWord : cut.initial.targets = Subdivision.dyadicTargets (payment.clocks.stage + additional) current next)
    (cutTerminal : cut.suffix.fibreAt fine.endpoint cut.suffix_endpoint = fine.lastFibre)
    (member : (⟨current, next⟩ : Subdivision.ParameterEdge) ∈
      Subdivision.dyadicEdges payment.clocks.stage
        ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (lastPoint : PointFibre payment.budget ((occurrences.get source).point next.parameter)⁻¹)
    (grid : FibreGrid.Fixed payment ⟨current, next⟩ firstPoint lastPoint)
    (moves : FibreGrid.Moves grid)
    (endpoints : FibreGrid.Moves.EndpointRows moves lower_eq upper_eq member) :
    let parameterAt := fun time => ((occurrences.get source).point time)⁻¹
    let parameterLower := ReciprocalChordSampling.source_parameter_lower sampling upper_eq
    let nextFibre := Eq.mp (congrArg (fun endpoint : Subdivision.Endpoint =>
      Fibre payment.budget parameterAt parameterLower endpoint) middle) cut.fibre
    let suffix := Trace.reindexSource cut.suffix next middle
    (head : {actual : Trace payment.budget parameterAt parameterLower current first //
      actual.targets = Subdivision.dyadicTargets payment.clocks.stage current next ∧
      actual.endpoint = next ∧
      (∀ same : actual.endpoint = next, actual.fibreAt next same = nextFibre) ∧
      ∀ index, actual.matching.forward index = endpoints.2.val.actual.matching.forward index}) →
    (rest : SourceFold payment lower_eq upper_eq next remaining nextFibre suffix) →
      SourceFold payment lower_eq upper_eq current (next :: remaining) first fine := by
  intro parameterAt parameterLower nextFibre suffix head rest
  let rows : SourceRows payment lower_eq upper_eq current (next :: remaining) :=
    (⟨member, firstPoint, lastPoint, grid, moves, endpoints⟩, rest.rows)
  have headEnd : head.val.endpoint = next := head.property.2.1
  have headLast : head.val.fibreAt next headEnd = nextFibre := head.property.2.2.1 headEnd
  let actual := Trace.appendAt head.val next nextFibre headEnd headLast rest.actual
  have targetWord := (Trace.appendAt_targets head.val next nextFibre headEnd headLast rest.actual).trans
    (congrArg₂ List.append head.property.1 rest.actual_targets)
  have suffixEnd : suffix.endpoint = fine.endpoint :=
    (Trace.reindexSource_endpoint cut.suffix next middle).trans cut.suffix_endpoint
  have endpoint : actual.endpoint = fine.endpoint :=
    (Trace.appendAt_endpoint head.val next nextFibre headEnd headLast rest.actual).trans
      (rest.actual_endpoint.trans suffixEnd)
  have terminal (same : actual.endpoint = fine.endpoint) :
      actual.fibreAt fine.endpoint same = fine.lastFibre := by
    have appendEnd := Trace.appendAt_endpoint head.val next nextFibre headEnd headLast rest.actual
    have appendLast := Trace.appendAt_terminal head.val next nextFibre headEnd headLast rest.actual
    have restEnd := rest.actual_endpoint
    have restLast := rest.actual_terminal restEnd
    have suffixLast := Trace.reindexSource_terminal cut.suffix next middle
    have originalLast := cutTerminal
    have appendData := (Trace.fibreAt_data payment.budget parameterAt parameterLower
      actual rest.actual.endpoint appendEnd).symm.trans
        (congrArg (fun owned : Fibre payment.budget parameterAt parameterLower rest.actual.endpoint =>
          (⟨parameterAt rest.actual.endpoint.parameter,
            parameterLower rest.actual.endpoint.parameter rest.actual.endpoint.inside, owned⟩ :
            (parameter : Canonical) × PSigma fun paid : sampling.floor.val / 4 ≤ normSq parameter =>
              FibreAt payment.budget parameter paid)) appendLast)
    have restData := (Trace.fibreAt_data payment.budget parameterAt parameterLower
      rest.actual suffix.endpoint restEnd).symm.trans
        (congrArg (fun owned : Fibre payment.budget parameterAt parameterLower suffix.endpoint =>
          (⟨parameterAt suffix.endpoint.parameter, parameterLower suffix.endpoint.parameter suffix.endpoint.inside,
            owned⟩ : (parameter : Canonical) ×
              PSigma fun paid : sampling.floor.val / 4 ≤ normSq parameter =>
                FibreAt payment.budget parameter paid)) restLast)
    have suffixData := (Trace.fibreAt_data payment.budget parameterAt parameterLower
      suffix cut.suffix.endpoint (Trace.reindexSource_endpoint cut.suffix next middle)).symm.trans
        (congrArg (fun owned : Fibre payment.budget parameterAt parameterLower cut.suffix.endpoint =>
          (⟨parameterAt cut.suffix.endpoint.parameter,
            parameterLower cut.suffix.endpoint.parameter cut.suffix.endpoint.inside, owned⟩ :
            (parameter : Canonical) × PSigma fun paid : sampling.floor.val / 4 ≤ normSq parameter =>
              FibreAt payment.budget parameter paid)) suffixLast)
    have originalData := (Trace.fibreAt_data payment.budget parameterAt parameterLower
      cut.suffix fine.endpoint cut.suffix_endpoint).symm.trans
        (congrArg (fun owned : Fibre payment.budget parameterAt parameterLower fine.endpoint =>
          (⟨parameterAt fine.endpoint.parameter, parameterLower fine.endpoint.parameter fine.endpoint.inside,
            owned⟩ : (parameter : Canonical) ×
              PSigma fun paid : sampling.floor.val / 4 ≤ normSq parameter =>
                FibreAt payment.budget parameter paid)) originalLast)
    have sameData := (Trace.fibreAt_data payment.budget parameterAt parameterLower actual fine.endpoint same).trans
      (appendData.trans (restData.trans (suffixData.trans originalData)))
    exact FibreAt.eq_of_packed_data _ fine.lastFibre sameData
  have chordMatching (index : Fin parameterDegree.value) :
      actual.matching.forward index =
        (SourceRows.chordMatching current (next :: remaining) rows).forward index := by
    have ordered := Trace.appendAt_matching head.val next nextFibre headEnd headLast rest.actual index
    have tailRead := rest.actual_matching (head.val.matching.forward index)
    have headRead := congrArg
      (SourceRows.chordMatching next remaining rest.rows).forward (head.property.2.2.2 index)
    exact ordered.trans (tailRead.trans headRead)
  have prefixEnd : cut.initial.endpoint = next := cut.prefix_endpoint.trans middle
  have prefixLast : cut.initial.fibreAt next prefixEnd = nextFibre := Trace.cut_initial_fibre cut next middle
  have refinedWord : cut.initial.targets =
      (Subdivision.parameterEdgesFrom current head.val.targets).flatMap
        (fun part => Subdivision.dyadicTargets additional part.left part.right) := by
    have edges := (congrArg (Subdivision.parameterEdgesFrom current) head.property.1).trans
      (Subdivision.parameterEdgesFrom_dyadicTargets payment.clocks.stage current next)
    exact initialWord.trans
      ((Subdivision.dyadicTargets_refine payment.clocks.stage additional current next).trans
        (congrArg (fun parts : List Subdivision.ParameterEdge => parts.flatMap
          (fun part => Subdivision.dyadicTargets additional part.left part.right)) edges.symm))
  have headMatching (index : Fin parameterDegree.value) :
      cut.initial.matching.forward index = head.val.matching.forward index :=
    Trace.matching_refinedTargets_of_original_at sourceUpper sourceUpper head.val cut.initial additional
      refinedWord next headEnd prefixEnd rfl
      (congrArg Fibre.original (headLast.trans prefixLast.symm)) index
  have fineMatching (index : Fin parameterDegree.value) :
      fine.matching.forward index = actual.matching.forward index := by
    have firstRead := cut.matching index
    have suffixRead := Trace.reindexSource_matching cut.suffix next middle
      (cut.initial.matching.forward index)
    have restRead := rest.fine_matching (cut.initial.matching.forward index)
    have headRead := congrArg rest.actual.matching.forward (headMatching index)
    have joined := Trace.appendAt_matching head.val next nextFibre headEnd headLast rest.actual index
    exact firstRead.trans (suffixRead.symm.trans (restRead.trans (headRead.trans joined.symm)))
  exact ⟨rows, ⟨actual, targetWord, endpoint, terminal, chordMatching, fineMatching⟩,
    ⟨firstPoint, firstData⟩⟩

/-- Construct original homotopy rows by cutting the same fine trace at each exact source-edge block.

Each cut's whole middle fibre is shared by its grid's final boundary and
the recursive suffix's first boundary. One original grid, Move cache and
endpoint-row pair are prepared per occurrence. Original trace append
retains the source-row actions in order; independent interior fibres are
identified only by the original refined-trace comparison theorem.
-/
private def prepareRows
    (payment : HomotopyPayment sampling parameterDegree)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (sourceUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      normSq (((occurrences.get source).point time)⁻¹) ≤ payment.budget.upper)
    (additional : Nat) :
    (current : Subdivision.Endpoint) → (targets : List Subdivision.Endpoint) →
    (∀ edge ∈ Subdivision.parameterEdgesFrom current targets,
      edge ∈ Subdivision.dyadicEdges payment.clocks.stage
        ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) →
    (firstPoint : PointFibre payment.budget ((occurrences.get source).point current.parameter)⁻¹) →
    (first : Fibre payment.budget (fun time => ((occurrences.get source).point time)⁻¹)
      (ReciprocalChordSampling.source_parameter_lower sampling upper_eq) current) →
    (⟨((occurrences.get source).point current.parameter)⁻¹,
      ReciprocalChordSampling.source_parameter_lower sampling upper_eq current.parameter current.inside, first⟩ :
      (parameter : Canonical) × PSigma fun paid : sampling.floor.val / 4 ≤ normSq parameter =>
        FibreAt payment.budget parameter paid) = firstPoint.data →
    (fine : Trace payment.budget (fun time => ((occurrences.get source).point time)⁻¹)
      (ReciprocalChordSampling.source_parameter_lower sampling upper_eq) current first) →
    fine.targets = (Subdivision.parameterEdgesFrom current targets).flatMap
      (fun edge => Subdivision.dyadicTargets (payment.clocks.stage + additional) edge.left edge.right) →
      SourceFold payment lower_eq upper_eq current targets first fine
  | current, [], _members, firstPoint, first, firstData, .nil _ _, _word =>
      ⟨PUnit.unit, ⟨.nil current first, rfl, rfl, (fun _ => rfl),
        (fun _ => by rewrite [Trace.matching_nil]; rfl), fun _ => rfl⟩, ⟨firstPoint, firstData⟩⟩
  | _current, [], _members, _firstPoint, _first, _firstData,
      .cons _next _nextFibre _ordered _small _move _remaining, word =>
      nomatch word
  | current, next :: remaining, members, firstPoint, first, firstData, fine, word => by
      let parameterAt := fun time => ((occurrences.get source).point time)⁻¹
      let parameterLower := ReciprocalChordSampling.source_parameter_lower sampling upper_eq
      let edge : Subdivision.ParameterEdge := ⟨current, next⟩
      let block := Subdivision.dyadicTargets (payment.clocks.stage + additional) current next
      let later := (Subdivision.parameterEdgesFrom next remaining).flatMap
        (fun part => Subdivision.dyadicTargets (payment.clocks.stage + additional) part.left part.right)
      have words : fine.targets = block ++ later := word
      let cut := Trace.cutWord fine block later words
      have middle : cut.middle = next :=
        (Trace.cutWord_middle fine block later words).trans
          (Subdivision.dyadicTargets_finalTarget (payment.clocks.stage + additional) current next)
      let nextFibre := Eq.mp (congrArg (fun endpoint : Subdivision.Endpoint =>
        Fibre payment.budget parameterAt parameterLower endpoint) middle) cut.fibre
      let suffix := Trace.reindexSource cut.suffix next middle
      have suffixWord : suffix.targets = later :=
        (Trace.reindexSource_targets cut.suffix next middle).trans
          (Trace.cutWord_suffix fine block later words)
      have tailMembers (part : Subdivision.ParameterEdge)
          (member : part ∈ Subdivision.parameterEdgesFrom next remaining) :
          part ∈ Subdivision.dyadicEdges payment.clocks.stage
            ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩ :=
        members part (List.Mem.tail edge member)
      have member := members edge (List.Mem.head _)
      let lastPoint := PointFibre.ofFibre payment.budget (parameterAt next.parameter)
        (parameterLower next.parameter next.inside) nextFibre
      let grid := prepareFibreGrid payment lower_eq upper_eq edge member firstPoint lastPoint
      let moves := FibreGrid.prepareMoves parameterDegree payment edge firstPoint lastPoint grid
        lower_eq upper_eq member
      let endpoints := FibreGrid.Moves.prepareEndpointRows moves lower_eq upper_eq member
      let head := FibreGrid.Moves.EndpointRows.sourceAt
        lower_eq upper_eq member endpoints first nextFibre firstData rfl
      let rest := prepareRows payment lower_eq upper_eq sourceUpper additional
        next remaining tailMembers lastPoint nextFibre rfl suffix suffixWord
      exact appendRows payment lower_eq upper_eq sourceUpper additional current next remaining
        firstPoint first firstData fine cut middle (Trace.cutWord_initial fine block later words)
        (Trace.cutWord_terminal fine block later words) member lastPoint grid moves endpoints head rest
termination_by structural _ targets _ _ _ _ _ _ => targets

/-- Materialize the original homotopy rows on the actual retained unit-source trace.

The saved depth pays both original clock stages. Its exact dyadic word
is regrouped into the original base-edge blocks before the structural
worker cuts it. Every shared boundary fibre comes from those same cuts;
the complete source and ordered chord actions are derived internally.
-/
def prepareSourceRows
    (payment : HomotopyPayment sampling parameterDegree)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (first : Fibre payment.budget (fun time => ((occurrences.get source).point time)⁻¹)
      (ReciprocalChordSampling.source_parameter_lower sampling upper_eq) ⟨0, by constructor <;> decide⟩)
    (fine : Trace payment.budget (fun time => ((occurrences.get source).point time)⁻¹)
      (ReciprocalChordSampling.source_parameter_lower sampling upper_eq) ⟨0, by constructor <;> decide⟩ first)
    (depth : Nat) (paid : payment.clocks.stage + payment.clocks.stage ≤ depth)
    (word : fine.targets = Subdivision.dyadicTargets depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    SourceFold payment lower_eq upper_eq ⟨0, by constructor <;> decide⟩
      (Subdivision.dyadicTargets payment.clocks.stage
        ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) first fine := by
  let left : Subdivision.Endpoint := ⟨0, by constructor <;> decide⟩
  let right : Subdivision.Endpoint := ⟨1, by constructor <;> decide⟩
  let stage := payment.clocks.stage
  let additional := depth - (stage + stage)
  let targets := Subdivision.dyadicTargets stage left right
  have decompose : depth = stage + (stage + additional) :=
    (Nat.sub_add_cancel paid).symm.trans
      ((Nat.add_comm additional (stage + stage)).trans (Nat.add_assoc stage stage additional))
  have edgeWord := Subdivision.parameterEdgesFrom_dyadicTargets stage left right
  have members (edge : Subdivision.ParameterEdge)
      (member : edge ∈ Subdivision.parameterEdgesFrom left targets) :
      edge ∈ Subdivision.dyadicEdges stage left right :=
    Eq.mp (congrArg (fun edges : List Subdivision.ParameterEdge => edge ∈ edges) edgeWord) member
  have refined : fine.targets = (Subdivision.parameterEdgesFrom left targets).flatMap
      (fun edge => Subdivision.dyadicTargets (stage + additional) edge.left edge.right) :=
    word.trans ((congrArg (fun value : Nat => Subdivision.dyadicTargets value left right) decompose).trans
      ((Subdivision.dyadicTargets_refine stage (stage + additional) left right).trans
        (congrArg (fun edges : List Subdivision.ParameterEdge => edges.flatMap
          (fun edge => Subdivision.dyadicTargets (stage + additional) edge.left edge.right)) edgeWord.symm)))
  have sourceUpper (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      normSq (((occurrences.get source).point time)⁻¹) ≤ payment.budget.upper :=
    (reciprocal_upper occurrences source inside).trans_eq
      (payment.budget.upper_eq.trans (congrArg (fun value : Fraction.Rational => value⁻¹) lower_eq)).symm
  let firstPoint := PointFibre.ofFibre payment.budget ((occurrences.get source).point left.parameter)⁻¹
    (ReciprocalChordSampling.source_parameter_lower sampling upper_eq left.parameter left.inside) first
  exact prepareRows payment lower_eq upper_eq sourceUpper additional
    left targets members firstPoint first rfl fine refined

/-- The same q trace's H preparation, scalar-retagged fine trace and retained original row fold.

The exact tuple retains both budgets' complete data. The canonical fine
trace is the original whole-cache scalar transport, and the original
row bank proves the same complete ordered chord action internally.
-/
@[expose] def SourceTraceRows
    (payment : HomotopyPayment sampling parameterDegree)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (originalBudget : Preparation.Budget upper⁻¹ lower⁻¹ parameterDegree)
    (parameterAt : Fraction.Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((occurrences.get source).point time)⁻¹)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → upper⁻¹ ≤ normSq (parameterAt time))
    (first : Fibre originalBudget parameterAt parameterLower ⟨0, by constructor <;> decide⟩)
    (trace : Trace originalBudget parameterAt parameterLower ⟨0, by constructor <;> decide⟩ first) : Type 3 :=
  let homotopyLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → sampling.floor.val / 4 ≤ normSq (parameterAt time) :=
    fun time inside => (sampling.source_parameter_lower upper_eq time inside).trans_eq
      (congrArg normSq (parameter_eq time).symm)
  let canonicalLower := ReciprocalChordSampling.source_parameter_lower sampling upper_eq
  (homotopy : Trace.InBudget payment.budget homotopyLower trace) ×
    (canonical : {value : Trace payment.budget (fun time => ((occurrences.get source).point time)⁻¹)
        canonicalLower ⟨0, by constructor <;> decide⟩
        (FibreAt.atValue homotopy.1.val (((occurrences.get source).point 0)⁻¹) (parameter_eq 0)
          (canonicalLower 0 (by constructor <;> decide))) //
      value = Trace.atValues canonicalLower parameter_eq
        ⟨0, by constructor <;> decide⟩ homotopy.1.val homotopy.2.val}) ×
    {fold : SourceFold payment lower_eq upper_eq ⟨0, by constructor <;> decide⟩
        (Subdivision.dyadicTargets payment.clocks.stage
          ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
        (FibreAt.atValue homotopy.1.val (((occurrences.get source).point 0)⁻¹) (parameter_eq 0)
          (canonicalLower 0 (by constructor <;> decide))) canonical.val //
      ∀ index, (SourceRows.chordMatching ⟨0, by constructor <;> decide⟩
        (Subdivision.dyadicTargets payment.clocks.stage
          ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) fold.rows).forward index =
            trace.matching.forward index}

namespace SourceTraceRows

/-- Read the same complete first point/fibre cache retained before the source-row recursion. -/
@[expose] def sourcePoint
    (payment : HomotopyPayment sampling parameterDegree)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    {originalBudget : Preparation.Budget upper⁻¹ lower⁻¹ parameterDegree}
    {parameterAt : Fraction.Rational → Canonical}
    {parameter_eq : ∀ time, parameterAt time = ((occurrences.get source).point time)⁻¹}
    {parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → upper⁻¹ ≤ normSq (parameterAt time)}
    {first : Fibre originalBudget parameterAt parameterLower ⟨0, by constructor <;> decide⟩}
    {trace : Trace originalBudget parameterAt parameterLower ⟨0, by constructor <;> decide⟩ first}
    (rows : SourceTraceRows payment lower_eq upper_eq originalBudget
      parameterAt parameter_eq parameterLower first trace) :
    PointFibre payment.budget (((occurrences.get source).point 0)⁻¹) :=
  rows.2.2.val.sourcePoint

end SourceTraceRows

/-- Build original H rows and their complete chord action from the actual retained q trace.

The same q word and original frames prepare one distinct H trace. Its
pointwise scalar retag changes no numerical fibre or Move. The exact
paid word is then cut once per base edge, retaining all original grids,
Moves and source/chord rows with their whole shared boundary fibres.
-/
def prepareSourceTraceRows
    (payment : HomotopyPayment sampling parameterDegree)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (originalBudget : Preparation.Budget upper⁻¹ lower⁻¹ parameterDegree)
    (parameterAt : Fraction.Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((occurrences.get source).point time)⁻¹)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → upper⁻¹ ≤ normSq (parameterAt time))
    (first : Fibre originalBudget parameterAt parameterLower ⟨0, by constructor <;> decide⟩)
    (trace : Trace originalBudget parameterAt parameterLower ⟨0, by constructor <;> decide⟩ first)
    (depth : Nat) (paid : payment.clocks.stage + payment.clocks.stage ≤ depth)
    (word : trace.targets = Subdivision.dyadicTargets depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    SourceTraceRows payment lower_eq upper_eq originalBudget parameterAt parameter_eq parameterLower first trace := by
  have later : payment.clocks.stage ≤ depth :=
    (Nat.le_add_right payment.clocks.stage payment.clocks.stage).trans paid
  let homotopy := prepareSourceTraceOnWord payment lower_eq upper_eq originalBudget
    parameterAt parameter_eq parameterLower first trace depth later word
  let canonicalLower := ReciprocalChordSampling.source_parameter_lower sampling upper_eq
  let canonicalFirst := FibreAt.atValue homotopy.1.val (((occurrences.get source).point 0)⁻¹)
    (parameter_eq 0) (canonicalLower 0 (by constructor <;> decide))
  let canonical := Trace.atValues canonicalLower parameter_eq
    ⟨0, by constructor <;> decide⟩ homotopy.1.val homotopy.2.val
  have canonicalWord := (Trace.atValues_targets canonicalLower parameter_eq homotopy.2.val).trans
    (homotopy.2.property.1.trans word)
  let fold := prepareSourceRows payment lower_eq upper_eq canonicalFirst canonical depth paid canonicalWord
  have matching (index : Fin parameterDegree.value) :
      (SourceRows.chordMatching ⟨0, by constructor <;> decide⟩
        (Subdivision.dyadicTargets payment.clocks.stage
          ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) fold.rows).forward index =
          trace.matching.forward index :=
    (fold.actual_matching index).symm.trans
      ((fold.fine_matching index).symm.trans
        ((Trace.atValues_matching canonicalLower parameter_eq homotopy.2.val index).trans
          (homotopy.2.property.2.2.2 index)))
  exact ⟨homotopy, ⟨canonical, rfl⟩, fold, matching⟩

end HomotopyPayment

end ReciprocalChordSampling

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences

end PuncturedFaces.CellMeshes.Refinement.Exteriors

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
