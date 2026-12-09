module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventZeroFactor
public import Purelib.RootIsolation.Subdivision.Raw.Step
public import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Stability
public import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Refinement.Transport
import Purelib.Polynomial.Winding.Box.Global
import Purelib.Polynomial.Clearance.Box.Boundary.RootRadius
import Purelib.Polynomial.Elimination.Axis.Separated
import Purelib.Polynomial.Dense.Gaussian.Degree
import Purelib.Data.List.Map
import Purelib.Data.List.Append
import Purelib.Data.List.Reverse
import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Refinement
import Purelib.Approximation.Gaussian.Equivalence.Observation
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.LinearAlgebra.SpectralFlow.Clusters.MonicShape

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! Initial finite winding regions for the retained event residual. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Approximation.Gaussian.Name.Coherent.State (CoefficientState)
open Purelib.Approximation.Rational
open Purelib.Data
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic (CoefficientCache)
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius
open Purelib.Polynomial.Dense.Gaussian.Coefficient
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Refinement.Transport (StableRefinement)
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial WindingOneTrack CertifiedName)
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.RootIsolation

/-- The original unresolved residual coefficients, read at their retained event channels.

The scan stores ascending coefficients. Reversing them and omitting the
leading occurrence supplies the original descending non-leading channels of
a monic table without selecting roots or replacing the event owner. The table
represents the residual only when the omitted occurrence is its original monic
head; this operation alone does not certify that condition. -/
@[expose] def EventZeroScan.residualTable {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track}
    {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients) : CoefficientTable :=
  ⟨scan.unresolvedCoefficients.reverse.tail.map (fun coefficient =>
    let channel := Horner.polynomialEval coefficient root.value
    ⟨channel, channel.name.state⟩)⟩

/-- The residual table reads the original unresolved coefficient channels in their retained order. -/
theorem EventZeroScan.residualTable_channels {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track}
    {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients) :
    scan.residualTable.entries.map (fun state : CoefficientState => state.channel) =
      scan.unresolvedCoefficients.reverse.tail.map (fun coefficient =>
        Horner.polynomialEval coefficient root.value) := by
  unfold EventZeroScan.residualTable
  rw [Purelib.Data.List.Map.map_map]
  rfl

/-- A retained event-coefficient witness is close to an original geometric sample.

The two semantic allowances and the finite equivalence request are paid
independently. The sample index refers to the original event parameter, not
to the unrelated indices selected inside the operational comparison. -/
theorem eventCoefficient_state_sample_le {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} (root : CertifiedName track)
    (coefficient : GaussianPolynomial)
    (state : (eventCoefficient root coefficient).channel.name.process.State)
    (sample : Nat) {leftTarget rightTarget accuracy : Data.Rat.Fraction.Rational}
    (leftPositive : 0 < leftTarget) (rightPositive : 0 < rightTarget)
    (accuracyPositive : 0 < accuracy)
    (leftPaid : (eventCoefficient root coefficient).channel.coherent.allowance state < leftTarget)
    (rightPaid : quarterRadius
      (eventCoefficient root coefficient).source.errorScale sample < rightTarget) :
    Data.Gaussian.Norm.Basic.normSq
      (((eventCoefficient root coefficient).channel.name.process.witness state).val -
        coefficient.eval (root.geometric.sample sample)) ≤
      32 * (leftTarget + rightTarget) + 4 * accuracy := by
  let reading := eventCoefficient root coefficient
  let first := Purelib.Approximation.Gaussian.Equivalence.Observation.Reading.retain
    reading.channel state (reading.channel.name.process.witness state).val
    (reading.channel.name.process.witness state).property
  let source := Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.ofApproximation
    reading.source.toApproximation
  let last := Purelib.Approximation.Gaussian.Equivalence.Observation.Reading.retain
    source sample (reading.source.sample sample)
    (reading.source.toApproximation.sample_possible sample)
  let comparison := reading.agreement.compare 0 0 accuracy accuracyPositive
  have bound := first.distance_le last leftPositive rightPositive leftPaid rightPaid comparison
  exact bound

/-- Each residual table occurrence is controlled against its same original event sample.

Both bounds refer to the same ordered index in the original coefficient suffix
and the retained table. The geometric sample and all three requested errors
remain explicit; no comparison of distinct occurrences is substituted. -/
theorem EventZeroScan.residualTable_sample_le {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track}
    {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients)
    (index : Nat) (sourceBound : index < scan.unresolvedCoefficients.reverse.tail.length)
    (entryBound : index < scan.residualTable.entries.length) (sample : Nat)
    {leftTarget rightTarget accuracy : Data.Rat.Fraction.Rational}
    (leftPositive : 0 < leftTarget) (rightPositive : 0 < rightTarget)
    (accuracyPositive : 0 < accuracy)
    (leftPaid : scan.residualTable.entries[index].allowance < leftTarget)
    (rightPaid : quarterRadius
      (eventCoefficient root scan.unresolvedCoefficients.reverse.tail[index]).source.errorScale sample < rightTarget) :
    Data.Gaussian.Norm.Basic.normSq
      (scan.residualTable.entries[index].value -
        scan.unresolvedCoefficients.reverse.tail[index].eval (root.geometric.sample sample)) ≤
      32 * (leftTarget + rightTarget) + 4 * accuracy := by
  have same := Purelib.Data.List.Map.getElem_map
    (fun coefficient =>
      let channel := Horner.polynomialEval coefficient root.value
      (⟨channel, channel.name.state⟩ : CoefficientState))
    scan.unresolvedCoefficients.reverse.tail index sourceBound entryBound
  change scan.residualTable.entries[index] = _ at same
  rw [same] at leftPaid ⊢
  exact eventCoefficient_state_sample_le root _ _ sample leftPositive rightPositive
    accuracyPositive leftPaid rightPaid

/-- Compute one geometric sample index paying every original coefficient scale.

Each bounded search starts at the index already selected for the remaining
occurrences. Thus no coefficient or parameter owner is replaced. -/
@[expose] def eventSampleIndex {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} (root : CertifiedName track)
    (target : Rat.Fraction.Rational) : List GaussianPolynomial → Nat
  | [] => 0
  | coefficient :: rest =>
      Geometric.Search.firstQuarterBelow
        (eventCoefficient root coefficient).source.errorScale
        (eventSampleIndex root target rest) target

/-- The computed common index pays the geometric allowance of each original occurrence. -/
theorem eventSampleIndex_accurate {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} (root : CertifiedName track)
    {target : Rat.Fraction.Rational} (positive : 0 < target) :
    ∀ (coefficients : List GaussianPolynomial) (index : Nat) (bound : index < coefficients.length),
      quarterRadius
        (eventCoefficient root coefficients[index]).source.errorScale
        (eventSampleIndex root target coefficients) < target
  | [], _, bound => by cases bound
  | coefficient :: rest, 0, _ => by
    exact Geometric.Search.firstQuarterBelow_accurate
      _ (eventCoefficient root coefficient).source.errorScale_nonneg _ target positive
  | coefficient :: rest, index + 1, bound => by
    have tailBound : index < rest.length := Nat.lt_of_succ_lt_succ bound
    have tail := eventSampleIndex_accurate root positive rest index tailBound
    have later := Geometric.Search.firstQuarterBelow_ge
      (eventCoefficient root coefficient).source.errorScale (eventSampleIndex root target rest) target
    exact (quarterRadius_antitone
      (eventCoefficient root rest[index]).source.errorScale_nonneg later).trans_lt tail

/-- A positive requested squared error gives a positive common component budget. -/
theorem eventObservationBudget_pos {target : Rat.Fraction.Rational} (positive : 0 < target) :
    0 < target / 68 :=
  Rat.Fraction.Order.Field.div_pos_direct positive
    (Rat.Fraction.Cast.Order.natCast_pos_direct (n := 68) (by decide))

/-- Refine the original residual channels and select one sample for the requested error.

The table uses the existing common coherence request. The second component
is the common geometric index computed from the same ordered original suffix. -/
@[expose] def EventZeroScan.requestedResidual {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track}
    {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients)
    (target : Rat.Fraction.Rational) (positive : 0 < target) : CoefficientTable × Nat :=
  (scan.residualTable.refine (target / 68) (eventObservationBudget_pos positive),
    eventSampleIndex root (target / 68) scan.unresolvedCoefficients.reverse.tail)

/-- The requested residual retains every original non-leading occurrence. -/
theorem EventZeroScan.requestedResidual_length {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track}
    {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients)
    (target : Rat.Fraction.Rational) (positive : 0 < target) :
    (scan.requestedResidual target positive).1.entries.length =
      scan.unresolvedCoefficients.reverse.tail.length := by
  change (scan.residualTable.refine (target / 68) (eventObservationBudget_pos positive)).degree = _
  rw [CoefficientTable.refine_degree]
  unfold EventZeroScan.residualTable CoefficientTable.degree
  exact Data.List.Map.length_map _ _

/-- Each requested residual reading is within the requested squared error of its original event sample.

The state and geometric-index allowances are established from the same finite
request. The index addresses the original coefficient occurrence and the
sample is taken from the original certified event owner. -/
theorem EventZeroScan.requestedResidual_sample_le {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track}
    {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients)
    (target : Rat.Fraction.Rational) (positive : 0 < target)
    (index : Nat) (sourceBound : index < scan.unresolvedCoefficients.reverse.tail.length) :
    Data.Gaussian.Norm.Basic.normSq
      (((scan.requestedResidual target positive).1.entries[index]'(by
        rw [scan.requestedResidual_length]; exact sourceBound)).value -
        scan.unresolvedCoefficients.reverse.tail[index].eval
          (root.geometric.sample (scan.requestedResidual target positive).2)) ≤ target := by
  let budget := target / 68
  have budgetPositive : 0 < budget := eventObservationBudget_pos positive
  have entryBound : index < scan.residualTable.entries.length := by
    change index < (scan.unresolvedCoefficients.reverse.tail.map _).length
    rw [Data.List.Map.length_map]
    exact sourceBound
  have refinedBound : index < (scan.residualTable.refine budget budgetPositive).entries.length := by
    change index < (scan.residualTable.refine budget budgetPositive).degree
    rw [CoefficientTable.refine_degree]
    exact entryBound
  let coefficient := scan.unresolvedCoefficients.reverse.tail[index]
  have original := Data.List.Map.getElem_map (fun coefficient =>
    let channel := Horner.polynomialEval coefficient root.value
    (⟨channel, channel.name.state⟩ : CoefficientState))
      scan.unresolvedCoefficients.reverse.tail index sourceBound entryBound
  change scan.residualTable.entries[index] = _ at original
  have mapBound : index < (scan.residualTable.entries.map fun entry =>
      entry.refine (CoefficientTable.requestTarget scan.residualTable.entries budget)
        (CoefficientTable.requestTarget_pos scan.residualTable.entries budgetPositive)).length := by
    rw [Data.List.Map.length_map]
    exact entryBound
  have refined := Data.List.Map.getElem_map (fun entry =>
    entry.refine (CoefficientTable.requestTarget scan.residualTable.entries budget)
      (CoefficientTable.requestTarget_pos scan.residualTable.entries budgetPositive))
    scan.residualTable.entries index entryBound mapBound
  change (scan.residualTable.refine budget budgetPositive).entries[index] = _ at refined
  have paid := CoefficientTable.refine_allowance_lt scan.residualTable
    (List.getElem_mem entryBound) budget budgetPositive
  rw [original] at paid
  have samplePaid := eventSampleIndex_accurate root budgetPositive
    scan.unresolvedCoefficients.reverse.tail index sourceBound
  let originalState : CoefficientState :=
    ⟨(eventCoefficient root coefficient).channel, (eventCoefficient root coefficient).channel.name.state⟩
  have close := eventCoefficient_state_sample_le root coefficient
    ((originalState.refine
      (CoefficientTable.requestTarget scan.residualTable.entries budget)
      (CoefficientTable.requestTarget_pos scan.residualTable.entries budgetPositive)).state)
    (eventSampleIndex root budget scan.unresolvedCoefficients.reverse.tail)
    budgetPositive budgetPositive budgetPositive paid samplePaid
  change Data.Gaussian.Norm.Basic.normSq
    ((scan.residualTable.refine budget budgetPositive).entries[index].value -
      coefficient.eval (root.geometric.sample
        (eventSampleIndex root budget scan.unresolvedCoefficients.reverse.tail))) ≤ target
  rw [refined, original]
  have grouped : 32 * (budget + budget) + 4 * budget = budget * 68 := by ring1
  apply close.trans_eq
  rw [grouped]
  exact Rat.Fraction.Field.div_mul_cancel_of_ne target 68
    (ne_of_gt (Rat.Fraction.Cast.Order.natCast_pos_direct (n := 68) (by decide)))

/-- The requested residual preserves the original ordered coefficient channels. -/
theorem EventZeroScan.requestedResidual_channels {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track}
    {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients)
    (target : Rat.Fraction.Rational) (positive : 0 < target) :
    CoefficientTable.SameChannels scan.residualTable.entries
      (scan.requestedResidual target positive).1.entries :=
  scan.residualTable.sameChannels_refine (target / 68) (eventObservationBudget_pos positive)

/-- Every retained requested state pays the same finite component budget. -/
theorem EventZeroScan.requestedResidual_allowances {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track}
    {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients)
    (target : Rat.Fraction.Rational) (positive : 0 < target) :
    CoefficientTable.AllowancesLt (scan.requestedResidual target positive).1.entries (target / 68) :=
  scan.residualTable.refine_allowances_lt (target / 68) (eventObservationBudget_pos positive)

/-- Pay the actual observed child's stability target when it dominates the requested component budget.

The inequality concerns the selected child's own boundary clearance, not the
earlier observation's target. Failure to establish it gives no payment or
root-persistence conclusion. -/
@[expose] def EventZeroScan.requestedResidual_childStep {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track}
    {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients)
    (target : Rat.Fraction.Rational) (positive : 0 < target) {region : Box}
    (child : State.Raw.RawWindingState (scan.requestedResidual target positive).1.polynomial region)
    (boundaryMargin : target / 68 ≤
      (scan.requestedResidual target positive).1.stabilityTarget child.box child.clearance) :
    StableRefinement (scan.requestedResidual target positive).1
      ((scan.requestedResidual target positive).1.stabilityTarget child.box child.clearance)
      ((scan.requestedResidual target positive).1.stabilityTarget_pos child.box child.clearance) child.box :=
  ⟨CoefficientTable.AllowancesLt.mono (scan.requestedResidual_allowances target positive) boundaryMargin,
    child.proper, child.clearance,
    (scan.requestedResidual target positive).1.refinementEvaluationBound_stabilityTarget_lt
      child.box child.clearance⟩

/-- A nonempty unresolved suffix has the same last original coefficient as its scan input. -/
theorem EventZeroScan.unresolved_head {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track} :
    {coefficients : List GaussianPolynomial} → (scan : EventZeroScan root coefficients) →
    scan.unresolvedCoefficients.reverse.head? ≠ none →
    scan.unresolvedCoefficients.reverse.head? = coefficients.reverse.head?
  | _, .nil, nonempty => (nonempty rfl).elim
  | _, .unresolved _ _ _, _ => rfl
  | _ :: _, .zero _ _ _ _ _ _ tail, nonempty => by
    have same := tail.unresolved_head nonempty
    change tail.unresolvedCoefficients.reverse.head? = _
    rw [Purelib.Data.List.Reverse.reverse_cons, Purelib.Data.List.Append.head?_append, ← same]
    cases found : tail.unresolvedCoefficients.reverse.head? with
    | none => exact (nonempty found).elim
    | some head => rfl

/-- A nonempty characteristic suffix retains the original monic leading occurrence. -/
theorem EventZeroScan.characteristic_unresolved_head {n : Nat}
    {piece : RawPiece n}
    {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} (view : NormalizedCache cache)
    (scan : EventZeroScan root view.table.coeffs.reverse)
    (nonempty : scan.unresolvedCoefficients.reverse.head? ≠ none) :
    scan.unresolvedCoefficients.reverse.head? = some (normalizedHead view) := by
  rw [scan.unresolved_head nonempty, Purelib.Data.List.Reverse.reverse_reverse]
  obtain ⟨head, tail, shape, _, _⟩ := characteristic_outer_monic piece.entries
  have viewShape : view.table.coeffs = head :: tail := by
    rw [view.table_eq, cache.table_eq, shape]
  rw [normalizedHead_eq, viewShape]
  rfl

/-- Positive residual degree identifies the omitted head with the original monic characteristic head. -/
theorem EventZeroScan.characteristic_residual_head {n : Nat}
    {piece : RawPiece n}
    {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} (view : NormalizedCache cache)
    (scan : EventZeroScan root view.table.coeffs.reverse)
    (positive : 0 < scan.residualTable.degree) :
    scan.unresolvedCoefficients.reverse.head? = some (normalizedHead view) := by
  apply scan.characteristic_unresolved_head view
  intro emptyHead
  cases shape : scan.unresolvedCoefficients.reverse with
  | nil =>
    have zero : scan.residualTable.degree = 0 := by
      unfold EventZeroScan.residualTable CoefficientTable.degree
      rw [shape]
      rfl
    rw [zero] at positive
    omega0
  | cons head tail =>
    rw [shape] at emptyHead
    cases emptyHead

/-- The retained table and original monic head recover every residual event channel in order.

The comparison retains the same algebraic parameter owner and the original
unresolved coefficient occurrences. It identifies channels, not the values
of their potentially different finite observations. -/
theorem EventZeroScan.residualTable_eventJet {n : Nat}
    {piece : RawPiece n}
    {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} (view : NormalizedCache cache)
    (scan : EventZeroScan root view.table.coeffs.reverse)
    (positive : 0 < scan.residualTable.degree) :
    (scan.residualTable.entries.map (fun state : CoefficientState => state.channel)).reverse ++
      [Horner.polynomialEval (normalizedHead view) root.value] =
    (eventJet root scan.unresolvedCoefficients).coefficients := by
  have head := scan.characteristic_residual_head view positive
  rw [scan.residualTable_channels]
  cases shape : scan.unresolvedCoefficients.reverse with
  | nil =>
    rw [shape] at head
    cases head
  | cons first tail =>
    rw [shape] at head
    cases head
    change (tail.map (fun coefficient =>
      Horner.polynomialEval coefficient root.value)).reverse ++
      [Horner.polynomialEval (normalizedHead view) root.value] = _
    rw [← Purelib.Data.List.Reverse.map_reverse]
    change (tail.reverse.map (fun coefficient =>
      Horner.polynomialEval coefficient root.value)) ++
      ([normalizedHead view].map (fun coefficient =>
        Horner.polynomialEval coefficient root.value)) = _
    rw [← Purelib.Data.List.Map.map_append, ← Purelib.Data.List.Reverse.reverse_cons,
      ← shape, Purelib.Data.List.Reverse.reverse_reverse, eventJet_coefficients]

/-- The original residual reading is the monic Horner fold of the retained suffix at each event sample.

The spectral and parameter values are the same original geometric samples.
This does not identify them with the table's independently retained states. -/
theorem EventZeroScan.residual_eventPolynomial_sample {n : Nat}
    {piece : RawPiece n}
    {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} (view : NormalizedCache cache)
    (scan : EventZeroScan root view.table.coeffs.reverse)
    (positive : 0 < scan.residualTable.degree) (spectral : Reading) (sample : Nat) :
    (eventPolynomial root spectral scan.unresolvedCoefficients).source.sample sample =
      scan.unresolvedCoefficients.reverse.tail.foldl (fun accumulator coefficient =>
        accumulator * spectral.source.sample sample + coefficient.eval (root.geometric.sample sample)) 1 := by
  have head := scan.characteristic_residual_head view positive
  rw [eventPolynomial_sample]
  cases shape : scan.unresolvedCoefficients.reverse with
  | nil =>
    rw [shape] at head
    cases head
  | cons first tail =>
    rw [shape] at head
    cases head
    change tail.foldl _ (0 * spectral.source.sample sample +
      (normalizedHead view).eval (root.geometric.sample sample)) = tail.foldl _ 1
    rw [zero_mul, zero_add, normalizedHead_eval]

/-- Construct the original coefficient reading's large nonzero-winding region.

The coefficient count is positive. The existing exact large-square winding
and boundary-clearance constructors do not require the polynomial to be
squarefree. This region concerns the displayed finite reading; persistence
across further coefficient readings requires a separate paid comparison. -/
@[expose] def initialObservedRegion (table : CoefficientTable) (positive : 0 < table.degree) :
    State.Raw.RawWindingState table.polynomial (Box.largeSquareBox table.polynomial) := by
  have degreePositive : 0 < table.polynomial.natDegree := by
    rw [table.polynomial_natDegree]
    exact positive
  have nonzero : Winding.Box.Basic.quadrupledBoxWinding table.polynomial
      (Box.largeSquareBox table.polynomial) ≠ 0 := by
    rw [Winding.Box.Global.quadrupledBoxWinding_largeSquare_eq_degree degreePositive]
    omega0
  exact ⟨_, Box.refines_refl _, Box.largeSquareBox_proper _,
    Clearance.Box.Boundary.RootRadius.largeSquare_boundaryClearance degreePositive, nonzero⟩

/-- Initial observed region of the original event residual table. -/
@[expose] def EventZeroScan.initialRegion {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track}
    {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients)
    (positive : 0 < scan.residualTable.degree) :
    State.Raw.RawWindingState scan.residualTable.polynomial
      (Box.largeSquareBox scan.residualTable.polynomial) :=
  initialObservedRegion scan.residualTable positive

/-- The observed monic polynomial has positive raw winding on its initial square. -/
theorem initialObservedRegion_positive (table : CoefficientTable) (positive : 0 < table.degree) :
    0 < Winding.Box.Basic.quadrupledBoxWinding table.polynomial (initialObservedRegion table positive).box := by
  have degreePositive : 0 < table.polynomial.natDegree := by
    rw [table.polynomial_natDegree]
    exact positive
  change 0 < Winding.Box.Basic.quadrupledBoxWinding table.polynomial (Box.largeSquareBox table.polynomial)
  rw [Winding.Box.Global.quadrupledBoxWinding_largeSquare_eq_degree degreePositive]
  omega0

/-- The original positive-degree observed residual has positive raw winding on its initial square. -/
theorem EventZeroScan.initialRegion_positive {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track}
    {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients)
    (positive : 0 < scan.residualTable.degree) :
    0 < Winding.Box.Basic.quadrupledBoxWinding scan.residualTable.polynomial
      (scan.initialRegion positive).box :=
  initialObservedRegion_positive scan.residualTable positive

/-- Subdivide a positive-winding observed residual region using computed safe cuts.

The first positive-winding child is selected in the existing four-child
order. Exact winding additivity proves the last-child fallback without
assuming that the other children are nonnegative or that roots are simple.
The returned state retains the original child, its positive winding, parent
refinement and contraction. -/
@[expose] def refineObservedRegion (table : CoefficientTable) (ambient : Box)
    (positive : 0 < table.degree)
    (current : State.Raw.RawWindingState table.polynomial ambient)
    (currentPositive : 0 < Winding.Box.Basic.quadrupledBoxWinding table.polynomial current.box) :
    {child : State.Raw.RawWindingState table.polynomial ambient //
      0 < Winding.Box.Basic.quadrupledBoxWinding table.polynomial child.box ∧
      child.box.Refines current.box ∧
      child.box.diagonalSq ≤ (4 / 9 : Rat.Fraction.Rational) * current.box.diagonalSq} := by
  have degreePositive : 0 < table.polynomial.natDegree := by
    rw [table.polynomial_natDegree]
    exact positive
  let elimination := Elimination.Axis.Separated.separatedAxisEliminationCertificate table.polynomial
    (Dense.Gaussian.Degree.Global.isZero_false_of_natDegree_pos degreePositive) degreePositive
  let grid := Subdivision.Raw.Grid.Elimination.safeRawFourGrid elimination current
  let selected : {child : Clearance.Box.Refinement.Contracting.RawChild table.polynomial
      ambient current.box //
      0 < Winding.Box.Basic.quadrupledBoxWinding table.polynomial child.box} := by
    if lowerLeft : 0 < Winding.Box.Basic.quadrupledBoxWinding table.polynomial grid.lowerLeft.box then
      exact ⟨grid.lowerLeft, lowerLeft⟩
    else if upperLeft : 0 < Winding.Box.Basic.quadrupledBoxWinding table.polynomial grid.upperLeft.box then
      exact ⟨grid.upperLeft, upperLeft⟩
    else if lowerRight : 0 < Winding.Box.Basic.quadrupledBoxWinding table.polynomial grid.lowerRight.box then
      exact ⟨grid.lowerRight, lowerRight⟩
    else
      have additive := grid.additive
      have upperRight : 0 < Winding.Box.Basic.quadrupledBoxWinding table.polynomial grid.upperRight.box := by
        omega0
      exact ⟨grid.upperRight, upperRight⟩
  have nonzero : Winding.Box.Basic.quadrupledBoxWinding table.polynomial selected.val.box ≠ 0 := by
    have value := selected.property
    omega0
  let child : State.Raw.RawWindingState table.polynomial
      ambient :=
    ⟨selected.val.box, selected.val.refinesAmbient, selected.val.proper, selected.val.clearance, nonzero⟩
  exact ⟨child, selected.property, selected.val.refinesParent, selected.val.contracts⟩

/-- Subdivide the original event observation on its retained initial ambient square. -/
@[expose] def EventZeroScan.refineRegion {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track}
    {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients)
    (positive : 0 < scan.residualTable.degree)
    (current : State.Raw.RawWindingState scan.residualTable.polynomial
      (Box.largeSquareBox scan.residualTable.polynomial))
    (currentPositive : 0 < Winding.Box.Basic.quadrupledBoxWinding scan.residualTable.polynomial current.box) :
    {child : State.Raw.RawWindingState scan.residualTable.polynomial
      (Box.largeSquareBox scan.residualTable.polynomial) //
      0 < Winding.Box.Basic.quadrupledBoxWinding scan.residualTable.polynomial child.box ∧
      child.box.Refines current.box ∧
      child.box.diagonalSq ≤ (4 / 9 : Rat.Fraction.Rational) * current.box.diagonalSq} :=
  refineObservedRegion scan.residualTable _ positive current currentPositive

/-- A finite allowance check for the original retained coefficient states. -/
@[expose] def allowancesDecision : (entries : List CoefficientState) → (target : Rat.Fraction.Rational) →
    Decidable (CoefficientTable.AllowancesLt entries target)
  | [], _ => isTrue trivial
  | entry :: rest, target => by
    letI := allowancesDecision rest target
    change Decidable (entry.allowance < target ∧
      CoefficientTable.AllowancesLt rest target)
    exact inferInstance

set_option genInjectivity false in
/-- The retained child either pays its coefficient transport or keeps the failed allowance. -/
inductive EventClusterPayment (table : CoefficientTable) {ambient : Box}
    (child : State.Raw.RawWindingState table.polynomial ambient) where
  /-- The original child clearance and target pay one actual coefficient refinement. -/
  | paid (step : StableRefinement
      table (table.stabilityTarget child.box child.clearance)
      (table.stabilityTarget_pos child.box child.clearance) child.box)
  /-- The retained source allowances do not yet pay the computed target. -/
  | unresolved (failed : ¬ CoefficientTable.AllowancesLt
      table.entries (table.stabilityTarget child.box child.clearance))

constructive_injectivity EventClusterPayment

/-- Inspect the retained safe child and compute its coefficient-transport payment.

An unpaid result retains the failed original allowance rather than claiming
that the algebraic event has no root in the selected observed region. -/
@[expose] def payObservedChild (table : CoefficientTable) {ambient : Box}
    (child : State.Raw.RawWindingState table.polynomial ambient) :
    EventClusterPayment table child := by
  let target := table.stabilityTarget child.box child.clearance
  letI := allowancesDecision table.entries target
  if paid : CoefficientTable.AllowancesLt table.entries target then
    exact .paid ⟨paid, child.proper, child.clearance,
      table.refinementEvaluationBound_stabilityTarget_lt child.box child.clearance⟩
  else
    exact .unresolved paid

set_option genInjectivity false in
/-- A fresh finite coefficient observation and its computed cluster payment.

The observation refines the same original ordered channels. Its cluster is
computed afresh, and failure to pay its own clearance remains unresolved. -/
structure ReobservedCluster (table : CoefficientTable) {ambient : Box}
    (source : State.Raw.RawWindingState table.polynomial ambient) where
  /-- The refined coefficient states. -/ observed : CoefficientTable
  /-- The states use exactly the request computed from the retained source clearance. -/
  observed_eq : observed = table.refine (table.stabilityTarget source.box source.clearance)
    (table.stabilityTarget_pos source.box source.clearance)
  /-- The fresh states retain exactly the original ordered channels. -/
  channels : CoefficientTable.SameChannels table.entries observed.entries
  /-- The original displayed degree is retained. -/ degree_eq : observed.degree = table.degree
  /-- The fresh initial positive-winding ambient. -/
  initial : State.Raw.RawWindingState observed.polynomial (Box.largeSquareBox observed.polynomial)
  /-- The selected positive child and its parent contraction. -/
  selected : {child : State.Raw.RawWindingState observed.polynomial (Box.largeSquareBox observed.polynomial) //
    0 < Winding.Box.Basic.quadrupledBoxWinding observed.polynomial child.box ∧
    child.box.Refines initial.box ∧
    child.box.diagonalSq ≤ (4 / 9 : Rat.Fraction.Rational) * initial.box.diagonalSq}
  /-- The payment calculated from the fresh child's own clearance and retained observations. -/
  payment : EventClusterPayment observed selected.val

constructive_injectivity ReobservedCluster

/-- Reobserve the same coefficient channels using a retained child's computed clearance target.

The new polynomial gets its own exact initial and selected regions. No winding
comparison with the old child is claimed when its original payment failed. -/
@[expose] def reobserveCluster (table : CoefficientTable) (positive : 0 < table.degree)
    {ambient : Box} (child : State.Raw.RawWindingState table.polynomial ambient) : ReobservedCluster table child := by
  let target := table.stabilityTarget child.box child.clearance
  let targetPositive := table.stabilityTarget_pos child.box child.clearance
  let observed := table.refine target targetPositive
  have degreeEq : observed.degree = table.degree := table.refine_degree target targetPositive
  have observedPositive : 0 < observed.degree := degreeEq.symm ▸ positive
  let initial := initialObservedRegion observed observedPositive
  let selected := refineObservedRegion observed _ observedPositive initial
    (initialObservedRegion_positive observed observedPositive)
  exact ⟨observed, rfl, table.sameChannels_refine target targetPositive, degreeEq, initial, selected,
    payObservedChild observed selected.val⟩

/-- Check payment on the original event observation. -/
@[expose] def EventZeroScan.childPayment {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track}
    {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients)
    (child : State.Raw.RawWindingState scan.residualTable.polynomial
      (Box.largeSquareBox scan.residualTable.polynomial)) :
    EventClusterPayment scan.residualTable child :=
  payObservedChild scan.residualTable child

/-- Transport one retained observed child through its computed paid refinement. -/
@[expose] def transportObservedChild (table : CoefficientTable) {ambient : Box}
    (child : State.Raw.RawWindingState table.polynomial ambient)
    (step : StableRefinement table
      (table.stabilityTarget child.box child.clearance)
      (table.stabilityTarget_pos child.box child.clearance) child.box) :
    State.Raw.RawWindingState step.nextTable.polynomial ambient := by
  refine ⟨child.box, child.refinesAmbient, child.proper, step.nextClearance, ?_⟩
  rw [step.next_winding_eq]
  exact child.rawWinding_ne

/-- A paid observed transport preserves positive winding. -/
theorem transportObservedChild_positive (table : CoefficientTable) {ambient : Box}
    (child : State.Raw.RawWindingState table.polynomial ambient)
    (step : StableRefinement table
      (table.stabilityTarget child.box child.clearance)
      (table.stabilityTarget_pos child.box child.clearance) child.box)
    (positive : 0 < Winding.Box.Basic.quadrupledBoxWinding table.polynomial child.box) :
    0 < Winding.Box.Basic.quadrupledBoxWinding step.nextTable.polynomial
      (transportObservedChild table child step).box := by
  change 0 < Winding.Box.Basic.quadrupledBoxWinding step.nextTable.polynomial child.box
  rw [step.next_winding_eq]
  exact positive

/-- Subdivide the transported table on the same ambient and retained child box.

The next coefficient table is obtained from the paid step. Its degree and
positive winding are transported before the next safe cuts are computed. -/
@[expose] def refineTransportedChild (table : CoefficientTable) {ambient : Box}
    (positiveDegree : 0 < table.degree)
    (child : State.Raw.RawWindingState table.polynomial ambient)
    (step : StableRefinement table
      (table.stabilityTarget child.box child.clearance)
      (table.stabilityTarget_pos child.box child.clearance) child.box)
    (positive : 0 < Winding.Box.Basic.quadrupledBoxWinding table.polynomial child.box) :
    {next : State.Raw.RawWindingState step.nextTable.polynomial ambient //
      0 < Winding.Box.Basic.quadrupledBoxWinding step.nextTable.polynomial next.box ∧
      next.box.Refines child.box ∧
      next.box.diagonalSq ≤ (4 / 9 : Rat.Fraction.Rational) * child.box.diagonalSq} :=
  refineObservedRegion step.nextTable ambient (by rw [step.next_degree]; exact positiveDegree)
    (transportObservedChild table child step) (transportObservedChild_positive table child step positive)

/-- Paid refinement retains the ordered coefficient channels of the input table. -/
theorem transported_sameChannels (table : CoefficientTable) {ambient : Box}
    (child : State.Raw.RawWindingState table.polynomial ambient)
    (step : StableRefinement table
      (table.stabilityTarget child.box child.clearance)
      (table.stabilityTarget_pos child.box child.clearance) child.box) :
    CoefficientTable.SameChannels table.entries step.nextTable.entries :=
  table.sameChannels_refine _ _

/-- Transport the retained safe child through a paid simultaneous coefficient refinement.

The box and ambient are unchanged, while the existing finite Rouché
comparison supplies the refined clearance and identical nonzero winding. -/
@[expose] def EventZeroScan.transportChild {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track}
    {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients)
    (child : State.Raw.RawWindingState scan.residualTable.polynomial
      (Box.largeSquareBox scan.residualTable.polynomial))
    (step : StableRefinement
      scan.residualTable (scan.residualTable.stabilityTarget child.box child.clearance)
      (scan.residualTable.stabilityTarget_pos child.box child.clearance) child.box) :
    State.Raw.RawWindingState step.nextTable.polynomial
      (Box.largeSquareBox scan.residualTable.polynomial) :=
  transportObservedChild scan.residualTable child step

/-- A paid transport preserves a positive child count on the same box. -/
theorem EventZeroScan.transportChild_positive {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track}
    {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients)
    (child : State.Raw.RawWindingState scan.residualTable.polynomial
      (Box.largeSquareBox scan.residualTable.polynomial))
    (step : StableRefinement
      scan.residualTable (scan.residualTable.stabilityTarget child.box child.clearance)
      (scan.residualTable.stabilityTarget_pos child.box child.clearance) child.box)
    (positive : 0 < Winding.Box.Basic.quadrupledBoxWinding scan.residualTable.polynomial child.box) :
    0 < Winding.Box.Basic.quadrupledBoxWinding step.nextTable.polynomial
      (scan.transportChild child step).box :=
  transportObservedChild_positive scan.residualTable child step positive

end Purelib.LinearAlgebra.SpectralFlow.Clusters

end
