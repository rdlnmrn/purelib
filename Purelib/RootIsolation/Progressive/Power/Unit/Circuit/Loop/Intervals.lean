module

public import Purelib.Approximation.Gaussian.Equivalence.Chain

import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Preparation
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Lift
public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Outputs
public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Intervals
import Purelib.RootIsolation.Progressive.Chamber.Path.Transport
import Purelib.RootIsolation.Progressive.Chamber.Frame
import Purelib.RootIsolation.Power.Unit.Circuit.Chain
import Purelib.Geometry.Gaussian.UnitCircle.Basic
import Purelib.RootIsolation.Progressive.Power.Unit.Vertex.Preparation
import Purelib.RootIsolation.Progressive.Power.Unit.Vertex.Preparation.Bounds
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Rational.Budget.Quotient
import Purelib.RootIsolation.Power.Unit.Circuit.Point
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment.HalfPlane
import Purelib.Geometry.Rational.Polygon.Chain.Edges
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Lift
import Purelib.Polynomial.Winding.Polygon.Comparison
import Purelib.Polynomial.Dense.Gaussian.Constants
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Tactic.QuotientFreeOmega

/-!
# Retained path intervals between original loop source outputs

The bounded source outputs keep their actual prepared endpoint frames.
Interval lookup reuses the original saved edge fold and transports its
same prefix-selected labels, without preparing any root or path again.
-/

open Purelib.Polynomial.Dense.Gaussian.Constants (gaussianConstant)

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs

open Purelib
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Power.Unit.Chain.Basic (UnitChain)
open Purelib.RootIsolation.Progressive.Chamber.Path.Basic (ChamberPath)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Winding.Polygon
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Power.Coordinate (coordinatePositivePower)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {actual : Prepared degree degreeTwo}

/-- Read the actual saved interval between two ordered source-output occurrences.

Both complete endpoint frames and every intervening edge path belong to
the same original loop fold. The operation prepares no root, frame or
numerical path, and it retains stationary source occurrences.
-/
@[expose] def between {firstParameter lastParameter : Data.Gaussian.Basic.Canonical}
    (first : SourceOutputs actual firstParameter) (last : SourceOutputs actual lastParameter)
    (ordered : first.occurrence.val ≤ last.occurrence.val) :
    ChamberPath (actual.frames.chainEntry first.occurrence).frame.val
      (actual.frames.chainEntry last.occurrence).frame.val :=
  UnitChain.EdgeEntries.between actual.frames.chain.val actual.frames.chainEntries actual.frames.last
    actual.path.1.edges (actual.frames.chainIndex first.occurrence) (actual.frames.chainIndex last.occurrence) ordered

/-- The earlier saved output prefix followed by its retained interval is the same later prefix.

The two original stored prefix identities are composed with the ordered
whole-path readback. Neither endpoint preparation is replaced using only
its scalar unit-parameter reading.
-/
theorem between_prefix {firstParameter lastParameter : Data.Gaussian.Basic.Canonical}
    (first : SourceOutputs actual firstParameter) (last : SourceOutputs actual lastParameter)
    (ordered : first.occurrence.val ≤ last.occurrence.val) :
    first.sourcePrefix.append (first.between last ordered) = last.sourcePrefix :=
  (congrArg (fun prefixValue => prefixValue.append (first.between last ordered)) first.sourcePrefixData.property).trans
    ((UnitChain.EdgeEntries.sourcePrefix_between actual.frames.chain.val actual.frames.chainEntries actual.frames.last
      actual.path.1.edges (actual.frames.chainIndex first.occurrence) (actual.frames.chainIndex last.occurrence)
        ordered).trans last.sourcePrefixData.property.symm)

/-- The actual interval carries the earlier retained prefix label to the later one.

All degree casts come from the same original endpoint preparations. The
law composes their saved path action; it asserts no scalar angle, winding
or equality of independent finite root observations.
-/
theorem between_label {firstParameter lastParameter : Data.Gaussian.Basic.Canonical}
    (first : SourceOutputs actual firstParameter) (last : SourceOutputs actual lastParameter)
    (ordered : first.occurrence.val ≤ last.occurrence.val) (index : Fin degree.value) :
    let source := actual.frames.chainEntry first.occurrence
    let target := actual.frames.chainEntry last.occurrence
    last.label index = target.degreeIndex
      ((first.between last ordered).finalIndex (Fin.cast source.frame_degree.symm (first.label index))) := by
  let source := actual.frames.chainEntry first.occurrence
  let target := actual.frames.chainEntry last.occurrence
  let initial := UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries actual.frames.last
  let initialIndex := Fin.cast initial.frame_degree.symm index
  have firstRead : Fin.cast source.frame_degree.symm (first.label index) =
      first.sourcePrefix.finalIndex initialIndex := by
    apply Fin.ext
    change (first.label index).val = (first.sourcePrefix.finalIndex initialIndex).val
    exact congrArg (fun value : Fin degree.value => value.val) (first.prefix_label index)
  have read := congrArg (fun path : ChamberPath initial.frame.val target.frame.val =>
    path.finalIndex initialIndex) (first.between_prefix last ordered)
  have joined := read.symm.trans
    (first.sourcePrefix.finalIndex_append (first.between last ordered) initialIndex)
  exact (last.prefix_label index).trans
    (congrArg target.degreeIndex (joined.trans
      (congrArg (first.between last ordered).finalIndex firstRead.symm)))

/-- Compare the actual saved output programs at consecutive original source occurrences.

The supplied loop retains both endpoint preparations and all edge/root
entries. Its saved target canonical output is passed unchanged through
whole-preparation and scalar-label readbacks. The two requested observation
starts and positive movement allowance remain independent.
-/
def adjacentComparison (value : Prepared degree degreeTwo)
    {firstParameter lastParameter : Canonical}
    (first : SourceOutputs value firstParameter) (last : SourceOutputs value lastParameter)
    (ordered : first.occurrence.val ≤ last.occurrence.val)
    (adjacent : last.occurrence.val = first.occurrence.val + 1) (index : Fin degree.value)
    (targetStart sourceStart : Nat) {epsilon : Fraction.Rational} (positive : 0 < epsilon) :
    Equivalence.Comparison (last.get index).toApproximation (first.get index).toApproximation
      targetStart sourceStart (2 * (epsilon + (128 * normSq (lastParameter - firstParameter) + epsilon))) := by
  let source := value.frames.chainEntry first.occurrence
  let target := value.frames.chainEntry last.occurrence
  let reached := target.degreeIndex
    ((first.between last ordered).finalIndex (Fin.cast source.frame_degree.symm (first.label index)))
  have labelRead : last.label index = reached := first.between_label last ordered index
  have sourceOwnerRead := value.frames.chainEntry_data first.occurrence
  have targetOwnerRead := value.frames.chainEntry_data last.occurrence
  let cachedCanonical := ((value.programs.products.get last.occurrence).canonical.get (last.label index)).output
  have canonicalRead : cachedCanonical.val =
      (target.canonical.root target.roots (last.label index)).geometric :=
    cachedCanonical.property.trans
      (congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
        (saved.2.canonical.root saved.2.roots (last.label index)).geometric) targetOwnerRead).symm
  let canonical : {output : Geometric.GeometricApproximation // output =
      (target.canonical.root target.roots reached).geometric} :=
    ⟨cachedCanonical.val, canonicalRead.trans
      (congrArg (fun current => (target.canonical.root target.roots current).geometric) labelRead)⟩
  let comparison := UnitChain.EdgeEntries.adjacentOutputComparison value.frames.chain.val
    value.frames.chainEntries value.frames.last value.path.1.edges value.roots
    (value.frames.chainIndex first.occurrence) (value.frames.chainIndex last.occurrence)
    ordered adjacent (first.label index) canonical targetStart sourceStart positive
  have sourceOutputRead : first.get index = (source.robustRoots.get (first.label index)).output.val :=
    (first.get_eq index).trans
      (congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
        (saved.2.robustRoots.get (first.label index)).output.val) sourceOwnerRead).symm
  have targetOutputRead : last.get index = (target.robustRoots.get reached).output.val :=
    ((last.get_eq index).trans
      (congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
        (saved.2.robustRoots.get (last.label index)).output.val) targetOwnerRead).symm).trans
      (congrArg (fun current => (target.robustRoots.get current).output.val) labelRead)
  let outputs := comparison.withSamples (last.get index).toApproximation (first.get index).toApproximation
    (fun stage => congrArg (fun output : Geometric.GeometricApproximation => output.sample stage) targetOutputRead)
    (fun stage => congrArg (fun output : Geometric.GeometricApproximation => output.sample stage) sourceOutputRead)
  have firstParameterRead :
      (value.frames.chain.val.sourceVertices.get (value.frames.chainIndex first.occurrence)).value =
        firstParameter :=
    (congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
      saved.1.value) sourceOwnerRead).trans first.parameter_read
  have lastParameterRead :
      (value.frames.chain.val.sourceVertices.get (value.frames.chainIndex last.occurrence)).value =
        lastParameter :=
    (congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
      saved.1.value) targetOwnerRead).trans last.parameter_read
  exact outputs.castTarget
    (congrArg₂ (fun lastValue firstValue : Canonical =>
      2 * (epsilon + (128 * normSq (lastValue - firstValue) + epsilon))) lastParameterRead firstParameterRead)

/-- Synchronize root readings along consecutive retained loop occurrences.

Each edge is paid once from the two existing frames and original root label. A shared vertex uses
the maximum of its incident floors. The resulting chain bounds endpoint chordal quadrance for every
later joint reading, with each edge's actual parameter displacement and allowance.
-/
def adjacentComparisonChain (value : Prepared degree degreeTwo) {count : Nat}
    {parameters : Fin (count + 1) → Canonical}
    (outputs : Data.Vector.DependentVector (fun i => SourceOutputs value (parameters i)))
    (adjacent : ∀ i : Fin count, (outputs.get i.succ).occurrence.val = (outputs.get i.castSucc).occurrence.val + 1)
    (index : Fin degree.value) (targetStarts sourceStarts : Fin count → Nat)
    (allowance : Fin count → Fraction.Rational) (positive : ∀ i, 0 < allowance i) :
    Equivalence.Comparison.Chain (fun i => ((outputs.get i).get index).toApproximation)
    (fun i => 2 * (allowance i + (128 * normSq (parameters i.succ - parameters i.castSucc) + allowance i)))
    targetStarts sourceStarts :=
  ⟨Data.Vector.DependentVector.ofFn fun i => adjacentComparison value (outputs.get i.castSucc) (outputs.get i.succ)
      ((Nat.le_succ _).trans_eq (adjacent i).symm) (adjacent i) index (targetStarts i) (sourceStarts i) (positive i)⟩

/-- Compare the original named samplers at consecutive saved source occurrences.

The saved edge comparison bounds the two original root streams. Separate
finite sampling requests retain both requested starts while transporting
that bound to the names used by subsequent quotient operations.
-/
def adjacentNamedComparison (value : Prepared degree degreeTwo)
    {firstParameter lastParameter : Canonical}
    (first : SourceOutputs value firstParameter) (last : SourceOutputs value lastParameter)
    (ordered : first.occurrence.val ≤ last.occurrence.val)
    (adjacent : last.occurrence.val = first.occurrence.val + 1) (index : Fin degree.value)
    (targetStart sourceStart : Nat) {movementAllowance samplingAllowance : Fraction.Rational}
    (movementPositive : 0 < movementAllowance) (samplingPositive : 0 < samplingAllowance) :
    let bound := 2 * (movementAllowance + (128 * normSq (lastParameter - firstParameter) + movementAllowance))
    Equivalence.Comparison
      (Name.Sampling.approximation (CoherentNamed.ofApproximation (last.get index).toApproximation).name)
      (Name.Sampling.approximation (CoherentNamed.ofApproximation (first.get index).toApproximation).name)
      targetStart sourceStart (2 * (samplingAllowance + 2 * (bound + samplingAllowance))) := by
  let target := (last.get index).toApproximation
  let source := (first.get index).toApproximation
  let targetComparison := (Equivalence.Equivalent.toNamed_sampling target).compare
    targetStart 0 samplingAllowance samplingPositive
  let middleComparison := adjacentComparison value first last ordered adjacent index 0 0 movementPositive
  let sourceComparison := (Equivalence.Equivalent.toNamed_sampling source).symm.compare
    0 sourceStart samplingAllowance samplingPositive
  exact targetComparison.trans (middleComparison.trans sourceComparison)

/-- Retain the original prepared interval and roots between these same source-output occurrences.

The original loop is an explicit retained value. Its source preparations,
saved edge stages and root assignments are supplied together, so a later
rational lift consumes the same cache rather than preparing another frame.
-/
def prepareBetween (value : Prepared degree degreeTwo)
    {firstParameter lastParameter : Data.Gaussian.Basic.Canonical}
    (first : SourceOutputs value firstParameter) (last : SourceOutputs value lastParameter)
    (ordered : first.occurrence.val ≤ last.occurrence.val) :
    UnitChain.EdgeEntries.Interval value.frames.chain.val value.frames.chainEntries value.frames.last
      value.path.1.edges (value.frames.chainIndex first.occurrence) (value.frames.chainIndex last.occurrence) ordered :=
  let vertex := value.frames.vertex last.occurrence
  let target := value.frames.get last.occurrence
  let endpoint : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo := ⟨vertex, target⟩
  UnitChain.EdgeEntries.betweenPrepared value.frames.chain.val value.frames.chainEntries value.frames.last
    value.path.1.edges value.roots (value.frames.chainIndex first.occurrence)
      (value.frames.chainIndex last.occurrence) ordered endpoint (value.frames.chainEntry_data last.occurrence).symm

/-- Whole endpoint-cache transport preserves the scalar label selected by the same path. -/
private theorem path_label_of_heq
    (leftSource rightSource leftTarget rightTarget :
      (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo)
    (sourceRead : leftSource = rightSource) (targetRead : leftTarget = rightTarget)
    (left : ChamberPath leftSource.2.frame.val leftTarget.2.frame.val)
    (right : ChamberPath rightSource.2.frame.val rightTarget.2.frame.val)
    (same : HEq left right) (index : Fin degree.value) :
    leftTarget.2.degreeIndex
      (left.finalIndex (Fin.cast leftSource.2.frame_degree.symm index)) =
        rightTarget.2.degreeIndex
          (right.finalIndex (Fin.cast rightSource.2.frame_degree.symm index)) := by
  cases sourceRead
  cases targetRead
  cases same
  rfl

/-- Same-vertex endpoint-cache transport preserves the scalar label selected by the same path. -/
private theorem path_label_of_same_vertex_heq
    {sourceVertex targetVertex : UnitVertex}
    (leftSource rightSource : UnitVertex.Prepared sourceVertex degree degreeTwo)
    (leftTarget rightTarget : UnitVertex.Prepared targetVertex degree degreeTwo)
    (sourceRead : leftSource = rightSource) (targetRead : leftTarget = rightTarget)
    (left : ChamberPath leftSource.frame.val leftTarget.frame.val)
    (right : ChamberPath rightSource.frame.val rightTarget.frame.val)
    (same : HEq left right) (index : Fin degree.value) :
    leftTarget.degreeIndex (left.finalIndex (Fin.cast leftSource.frame_degree.symm index)) =
      rightTarget.degreeIndex (right.finalIndex (Fin.cast rightSource.frame_degree.symm index)) := by
  cases sourceRead
  cases targetRead
  cases same
  rfl

section

variable {firstParameter lastParameter : Canonical}
  (first : SourceOutputs actual firstParameter) (last : SourceOutputs actual lastParameter)
  (ordered : first.occurrence.val ≤ last.occurrence.val)
  (cache : UnitChain.EdgeEntries.Interval actual.frames.chain.val actual.frames.chainEntries actual.frames.last
    actual.path.1.edges (actual.frames.chainIndex first.occurrence) (actual.frames.chainIndex last.occurrence) ordered)
  (index : Fin degree.value)
  (lifted : UnitChain.Prepared.Lift cache.saved (first.label index))

/-- The actual retained interval lift ends at the later original prefix-selected output label.

Whole endpoint-preparation and path identities relate the same saved
interval to the original loop prefix. Scalar degree casts compose those
readbacks; neither root count nor a presumed angular order selects the label.
-/
theorem interval_target : lifted.target = last.label index := by
  let sourceVertex := actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex first.occurrence)
  let targetVertex := actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex last.occurrence)
  let source := UnitChain.startPreparation cache.chain cache.sources cache.target
  let originalSource := actual.frames.chainEntry first.occurrence
  let originalTarget := actual.frames.chainEntry last.occurrence
  have sourceRead :
      (⟨sourceVertex, source⟩ : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) =
        ⟨sourceVertex, originalSource⟩ :=
    congrArg (fun saved : UnitVertex.Prepared sourceVertex degree degreeTwo =>
      (⟨sourceVertex, saved⟩ : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo)) cache.start_eq
  have targetRead :
      (⟨cache.vertex, cache.target⟩ : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) =
        ⟨targetVertex, originalTarget⟩ := cache.target_eq
  have retained := path_label_of_heq ⟨sourceVertex, source⟩ ⟨sourceVertex, originalSource⟩
    ⟨cache.vertex, cache.target⟩ ⟨targetVertex, originalTarget⟩ sourceRead targetRead
    cache.saved.path (first.between last ordered) cache.path_heq (first.label index)
  exact lifted.target_saved.trans (retained.trans (first.between_label last ordered index).symm)

/-- Every actual earlier output reading joins the same retained interval base with its original positive floor.

The source preparation is transported by its complete cached identity.
The actual stored output and requested observation stage remain unchanged;
the rational base is an owner anchor and is not asserted to be an exact root.
-/
theorem interval_source_join (stage : Nat) :
    Comparison.SegmentHomotopyFormula (coordinatePositivePower (degree.value - 1)) coordinatePolynomial
      ((first.get index).sample stage) lifted.base firstParameter firstParameter ∧
    ∀ time, 0 ≤ time ∧ time ≤ 1 → (1 / 4 : Fraction.Rational) ≤ normSq
      (Affine.line ((first.get index).sample stage) (lifted.base - (first.get index).sample stage) time) := by
  let sourceVertex := actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex first.occurrence)
  let source := UnitChain.startPreparation cache.chain cache.sources cache.target
  have ownerRead := actual.frames.chainEntry_data first.occurrence
  have sampleRead : ((source.robustRoots.get (first.label index)).output.val.sample stage) =
      (first.get index).sample stage :=
    (congrArg (fun saved : UnitVertex.Prepared sourceVertex degree degreeTwo =>
      (saved.robustRoots.get (first.label index)).output.val.sample stage) cache.start_eq).trans
      ((congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
        (saved.2.robustRoots.get (first.label index)).output.val.sample stage) ownerRead).trans
          (congrArg (fun output : Geometric.GeometricApproximation => output.sample stage) (first.get_eq index)).symm)
  have parameterRead : sourceVertex.value = firstParameter :=
    (congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
      saved.1.value) ownerRead).trans first.parameter_read
  exact Eq.mp (congrArg₂ (fun point parameter =>
    Comparison.SegmentHomotopyFormula (coordinatePositivePower (degree.value - 1)) coordinatePolynomial
      point lifted.base parameter parameter ∧
    ∀ time, 0 ≤ time ∧ time ≤ 1 → (1 / 4 : Fraction.Rational) ≤ normSq
      (Affine.line point (lifted.base - point) time)) sampleRead parameterRead) (lifted.source_join stage)

/-- One common nonzero factor retains the same actual earlier source connector.

The original whole-cache, label and scalar sample readbacks transport the
original robust-owner factor homotopy. The independent observation stage
and both retained endpoint values remain unchanged.
-/
theorem interval_source_join_mul (stage : Nat) (factor : Canonical) (nonzero : factor ≠ 0) :
    Comparison.SegmentHomotopyFormula
      (gaussianConstant factor * coordinatePositivePower (degree.value - 1))
      (gaussianConstant factor * coordinatePolynomial)
      ((first.get index).sample stage) lifted.base firstParameter firstParameter := by
  let sourceVertex := actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex first.occurrence)
  let source := UnitChain.startPreparation cache.chain cache.sources cache.target
  have ownerRead := actual.frames.chainEntry_data first.occurrence
  have sampleRead : ((source.robustRoots.get (first.label index)).output.val.sample stage) =
      (first.get index).sample stage :=
    (congrArg (fun saved : UnitVertex.Prepared sourceVertex degree degreeTwo =>
      (saved.robustRoots.get (first.label index)).output.val.sample stage) cache.start_eq).trans
      ((congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
        (saved.2.robustRoots.get (first.label index)).output.val.sample stage) ownerRead).trans
          (congrArg (fun output : Geometric.GeometricApproximation => output.sample stage) (first.get_eq index)).symm)
  have parameterRead : sourceVertex.value = firstParameter :=
    (congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
      saved.1.value) ownerRead).trans first.parameter_read
  exact Eq.mp (congrArg₂ (fun point parameter =>
    Comparison.SegmentHomotopyFormula
      (gaussianConstant factor * coordinatePositivePower (degree.value - 1))
      (gaussianConstant factor * coordinatePolynomial)
      point lifted.base parameter parameter) sampleRead parameterRead)
    (lifted.source_join_mul stage factor nonzero)

/-- The same retained interval endpoint joins every actual later output reading with its original positive floor.

The saved path selects the later original prefix label. Whole target-cache
readbacks preserve that output stream, while its stage remains independent
of the source reading used by the other endpoint connector.
-/
theorem interval_terminal_join (stage : Nat) :
    Comparison.SegmentHomotopyFormula (coordinatePositivePower (degree.value - 1)) coordinatePolynomial
      (Polygon.Chain.terminal lifted.base lifted.vertices) ((last.get index).sample stage)
      lastParameter lastParameter ∧
    ∀ time, 0 ≤ time ∧ time ≤ 1 → (1 / 4 : Fraction.Rational) ≤ normSq
      (Affine.line (Polygon.Chain.terminal lifted.base lifted.vertices)
        ((last.get index).sample stage - Polygon.Chain.terminal lifted.base lifted.vertices) time) := by
  have ownerRead := actual.frames.chainEntry_data last.occurrence
  have sampleRead : (cache.target.robustRoots.get lifted.target).output.val.sample stage =
      (last.get index).sample stage :=
    (congrArg (fun label => (cache.target.robustRoots.get label).output.val.sample stage)
      (interval_target first last ordered cache index lifted)).trans
      ((congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
        (saved.2.robustRoots.get (last.label index)).output.val.sample stage) cache.target_eq).trans
        ((congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
          (saved.2.robustRoots.get (last.label index)).output.val.sample stage) ownerRead).trans
            (congrArg (fun output : Geometric.GeometricApproximation => output.sample stage) (last.get_eq index)).symm))
  have parameterRead : cache.vertex.value = lastParameter :=
    (congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
      saved.1.value) cache.target_eq).trans
        ((congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
          saved.1.value) ownerRead).trans last.parameter_read)
  exact Eq.mp (congrArg₂ (fun point parameter =>
    Comparison.SegmentHomotopyFormula (coordinatePositivePower (degree.value - 1)) coordinatePolynomial
      (Polygon.Chain.terminal lifted.base lifted.vertices) point parameter parameter ∧
    ∀ time, 0 ≤ time ∧ time ≤ 1 → (1 / 4 : Fraction.Rational) ≤ normSq
      (Affine.line (Polygon.Chain.terminal lifted.base lifted.vertices)
        (point - Polygon.Chain.terminal lifted.base lifted.vertices) time)) sampleRead parameterRead)
    (lifted.terminal_join stage)

/-- One common nonzero factor retains the same actual later terminal connector.

The original whole-cache, label and scalar sample readbacks transport the
original robust-owner factor homotopy. The independent observation stage
and both retained endpoint values remain unchanged.
-/
theorem interval_terminal_join_mul (stage : Nat) (factor : Canonical) (nonzero : factor ≠ 0) :
    Comparison.SegmentHomotopyFormula
      (gaussianConstant factor * coordinatePositivePower (degree.value - 1))
      (gaussianConstant factor * coordinatePolynomial)
      (Polygon.Chain.terminal lifted.base lifted.vertices) ((last.get index).sample stage)
      lastParameter lastParameter := by
  have ownerRead := actual.frames.chainEntry_data last.occurrence
  have sampleRead : (cache.target.robustRoots.get lifted.target).output.val.sample stage =
      (last.get index).sample stage :=
    (congrArg (fun label => (cache.target.robustRoots.get label).output.val.sample stage)
      (interval_target first last ordered cache index lifted)).trans
      ((congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
        (saved.2.robustRoots.get (last.label index)).output.val.sample stage) cache.target_eq).trans
        ((congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
          (saved.2.robustRoots.get (last.label index)).output.val.sample stage) ownerRead).trans
            (congrArg (fun output : Geometric.GeometricApproximation => output.sample stage) (last.get_eq index)).symm))
  have parameterRead : cache.vertex.value = lastParameter :=
    (congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
      saved.1.value) cache.target_eq).trans
        ((congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
          saved.1.value) ownerRead).trans last.parameter_read)
  exact Eq.mp (congrArg₂ (fun point parameter =>
    Comparison.SegmentHomotopyFormula
      (gaussianConstant factor * coordinatePositivePower (degree.value - 1))
      (gaussianConstant factor * coordinatePolynomial)
      (Polygon.Chain.terminal lifted.base lifted.vertices) point parameter parameter) sampleRead parameterRead)
    (lifted.terminal_join_mul stage factor nonzero)

end

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs

end

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Frames

open Purelib
open Purelib.Data.List
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (unitCircuitMultiplier)
open Purelib.RootIsolation.Power.Unit.Circuit

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}

-- Source-index transports use the retained circuit word without reducing its construction.
attribute [local irreducible] Chain.unitCircuitChain

/-- Actual saved plus-i, minus-one and minus-i occurrences follow the original first frame in strict source order.

The source-word equality transports the original bounded occurrence
without changing its ordinal value or any saved preparation. Quarter
geometry and the exact original stationary joins establish the order.
-/
theorem source_quarters_order (prepared : Frames degree degreeTwo)
    (upper middle lower : Fin prepared.count.val)
    (upperRead : (prepared.vertex upper).value = unitCircuitMultiplier .second)
    (middleRead : (prepared.vertex middle).value = unitCircuitMultiplier .third)
    (lowerRead : (prepared.vertex lower).value = unitCircuitMultiplier .fourth) :
    prepared.zero.val < upper.val ∧ upper.val < middle.val ∧ middle.val < lower.val := by
  let sources := (Chain.unitCircuitChain degree degreeTwo).sourceVertices
  have countRead : prepared.count.val = sources.length :=
    prepared.count.property.1.trans (congrArg List.length prepared.sources_eq)
  let original := fun index : Fin prepared.count.val => Fin.cast countRead index
  have valueRead (index : Fin prepared.count.val) :
      (sources.get (original index)).value = (prepared.vertex index).value := by
    have bounded : index.val < prepared.sources.val.length := index.isLt.trans_eq prepared.count.property.1
    have actualBound : index.val < sources.length := bounded.trans_eq (congrArg List.length prepared.sources_eq)
    change (sources[index.val]'actualBound).value = (prepared.sources.val[index.val]'bounded).value
    exact (congrArg UnitVertex.value (_root_.getElem_congr
      (valid := fun entries : List UnitVertex => fun position : Nat => position < entries.length)
      (c := prepared.sources.val) (d := sources) (i := index.val) (j := index.val)
      prepared.sources_eq rfl bounded)).symm
  exact Chain.source_quarters_order degree degreeTwo (original upper) (original middle) (original lower)
    ((valueRead upper).trans upperRead) ((valueRead middle).trans middleRead) ((valueRead lower).trans lowerRead)

/-- The original selected quarter occurrences have strict order, including the original first frame at zero.

Only each selector's public accepted-value readback is needed. Every
accepted occurrence of these three axis values is in its original source
block, so this law neither unfolds nor reruns the bounded selector.
-/
theorem prepared_quarters_order (prepared : Frames degree degreeTwo) :
    prepared.zero.val < (prepared.prepareQuarter .second).val.val ∧
      (prepared.prepareQuarter .second).val.val < (prepared.prepareQuarter .third).val.val ∧
      (prepared.prepareQuarter .third).val.val < (prepared.prepareQuarter .fourth).val.val :=
  prepared.source_quarters_order (prepared.prepareQuarter .second).val
    (prepared.prepareQuarter .third).val (prepared.prepareQuarter .fourth).val
    (prepared.prepareQuarter .second).property (prepared.prepareQuarter .third).property
    (prepared.prepareQuarter .fourth).property

open Purelib.RootIsolation.Power.Unit.Chain.Basic (UnitChain)

-- These whole-cache transports retain the original circuit-start vertex as an index.
attribute [local irreducible] Vertex.unitCircuitVertex Point.unitCircuitPoint Subdivision.unitCircuitStepCount

/-- The first prepared cache keeps its entire value under its original exact-unit index transport. -/
private theorem firstAtOne_data (prepared : Frames degree degreeTwo) :
    (⟨Vertex.unitCircuitVertex .first degree degreeTwo 0, prepared.first⟩ :
      (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) =
        ⟨(⟨1, by decide⟩ : UnitVertex), prepared.firstAtOne⟩ := by
  let vertex := Vertex.unitCircuitVertex .first degree degreeTwo 0
  let entry := prepared.first
  have vertexRead : vertex = (⟨1, by decide⟩ : UnitVertex) := by
    apply UnitVertex.eq_of_value_eq
    dsimp only [vertex]
    delta Vertex.unitCircuitVertex
    exact Point.first_zero degree degreeTwo
  exact Eq.rec (motive := fun target same =>
    (⟨vertex, entry⟩ : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) =
      ⟨target, Eq.mp (congrArg (fun actual : UnitVertex => UnitVertex.Prepared actual degree degreeTwo) same)
        entry⟩) rfl vertexRead

/-- The actual bounded zero entry is the same complete saved first cache at exact parameter one.

The original chain lookup, stored source lookup and unit-vertex transports
are composed as dependent-pair equalities. The actual prepared entry stays
fixed in each scalar equality elimination; no root output is constructed.
-/
theorem zero_data (prepared : Frames degree degreeTwo) :
    (⟨prepared.chain.val.sourceVertices.get (prepared.chainIndex prepared.zero),
      prepared.chainEntry prepared.zero⟩ :
      (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) =
        ⟨(⟨1, by decide⟩ : UnitVertex), prepared.firstAtOne⟩ := by
  let vertex := prepared.vertex prepared.zero
  let entry := prepared.get prepared.zero
  have firstRead :
      (⟨vertex, entry⟩ : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) =
        ⟨Vertex.unitCircuitVertex .first degree degreeTwo 0, prepared.first⟩ :=
    Eq.rec (motive := fun target same =>
      (⟨vertex, entry⟩ : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) =
        ⟨target, Eq.mp (congrArg (fun actual : UnitVertex => UnitVertex.Prepared actual degree degreeTwo) same)
          entry⟩) rfl prepared.first_vertex
  exact (prepared.chainEntry_data prepared.zero).trans (firstRead.trans prepared.firstAtOne_data)

/-- The actual full chain start is the same complete saved preparation at exact parameter one.

The original start-preparation equality retains every canonical, robust,
root and product-independent cache. Only the original unit-vertex index is
transported to the already saved firstAtOne view.
-/
theorem start_data (prepared : Frames degree degreeTwo) :
    (⟨Vertex.unitCircuitVertex .first degree degreeTwo 0,
      UnitChain.startPreparation prepared.chain.val prepared.chainEntries prepared.last⟩ :
      (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) =
        ⟨(⟨1, by decide⟩ : UnitVertex), prepared.firstAtOne⟩ :=
  (congrArg (fun entry : UnitVertex.Prepared (Vertex.unitCircuitVertex .first degree degreeTwo 0)
      degree degreeTwo =>
    (⟨Vertex.unitCircuitVertex .first degree degreeTwo 0, entry⟩ :
      (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo)) prepared.start_eq_first).trans
        prepared.firstAtOne_data

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Frames

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (unitCircuitMultiplier)

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {actual : Prepared degree degreeTwo}

/-- Saved plus-i, minus-one and minus-i output banks retain their actual strict quarter-source order.

All occurrences belong to the same prepared loop. The inequalities can
be supplied directly to the existing `between`, `between_prefix` and
`prepareBetween` operations; no separate ordering certificate or source
preparation is required.
-/
theorem quarters_order (upper : SourceOutputs actual (unitCircuitMultiplier .second))
    (middle : SourceOutputs actual (unitCircuitMultiplier .third))
    (lower : SourceOutputs actual (unitCircuitMultiplier .fourth)) :
    actual.frames.zero.val < upper.occurrence.val ∧
      upper.occurrence.val < middle.occurrence.val ∧ middle.occurrence.val < lower.occurrence.val :=
  actual.frames.source_quarters_order upper.occurrence middle.occurrence lower.occurrence
    upper.parameter_read middle.parameter_read lower.parameter_read

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Power.Unit.Chain.Basic (UnitChain)
open Purelib.RootIsolation.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Chamber.Path.Basic (ChamberPath)
open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)
open Purelib.Polynomial.Winding.Polygon
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Power.Coordinate (coordinatePositivePower)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

/-- The exact retained interval from the original zero source to one saved source-output occurrence.

The earlier endpoint is the same original chain entry at zero, with its
existing canonical and robust caches. No additional source-output bank is
introduced at parameter one.
-/
@[expose] def FromZero {parameter : Canonical} (outputs : SourceOutputs actual parameter) : Type _ :=
  UnitChain.EdgeEntries.Interval actual.frames.chain.val actual.frames.chainEntries actual.frames.last
    actual.path.1.edges (actual.frames.chainIndex actual.frames.zero)
      (actual.frames.chainIndex outputs.occurrence) (Nat.zero_le outputs.occurrence.val)

/-- Retain the same saved zero-to-source interval and its original endpoint preparation.

The actual selected target vertex and complete preparation are read once.
The original interval operation reuses the supplied source entries, edge
paths and roots, including every stationary occurrence.
-/
def prepareFromZero (value : Prepared degree degreeTwo) {parameter : Canonical}
    (outputs : SourceOutputs value parameter) : FromZero outputs :=
  let vertex := value.frames.vertex outputs.occurrence
  let target := value.frames.get outputs.occurrence
  let endpoint : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo := ⟨vertex, target⟩
  UnitChain.EdgeEntries.betweenPrepared value.frames.chain.val value.frames.chainEntries value.frames.last
    value.path.1.edges value.roots (value.frames.chainIndex value.frames.zero)
      (value.frames.chainIndex outputs.occurrence) (Nat.zero_le outputs.occurrence.val) endpoint
        (value.frames.chainEntry_data outputs.occurrence).symm

/-- The zero-to-source interval keeps the same entire saved prefix path.

Only its original endpoint indices are transported. Every retained edge
and stationary cons cell remains in the stored source prefix.
-/
theorem fromZero_path {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : FromZero outputs) : HEq cache.saved.path outputs.sourcePrefix :=
  cache.path_heq.trans
    ((UnitChain.EdgeEntries.between_zero_heq actual.frames.chain.val actual.frames.chainEntries actual.frames.last
      actual.path.1.edges (actual.frames.chainIndex actual.frames.zero)
        (actual.frames.chainIndex outputs.occurrence) (Nat.zero_le outputs.occurrence.val) rfl).trans
          (heq_of_eq outputs.sourcePrefixData.property.symm))

/-- The zero-to-source interval starts at the same complete original first cache at parameter one.

Whole dependent-pair equality retains every canonical, robust and root
cache; it changes only the original unit-vertex index.
-/
theorem fromZero_source_data {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : FromZero outputs) :
    (⟨actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex actual.frames.zero),
      UnitChain.startPreparation cache.chain cache.sources cache.target⟩ :
      (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) =
        ⟨(⟨1, by decide⟩ : UnitVertex), actual.frames.firstAtOne⟩ :=
  (congrArg (fun entry : UnitVertex.Prepared
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex actual.frames.zero)) degree degreeTwo =>
    (⟨actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex actual.frames.zero), entry⟩ :
      (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo)) cache.start_eq).trans
        actual.frames.zero_data

/-- The retained zero-prefix lift selects the original saved output label at its target.

The source and target preparations are compared as whole cached values.
The scalar label law follows the same stored prefix action, without
preparing a new frame or asserting an angular or winding value.
-/
theorem fromZero_target {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : FromZero outputs) (index : Fin degree.value) (lifted : UnitChain.Prepared.Lift cache.saved index) :
    lifted.target = outputs.label index := by
  let sourceVertex := actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex actual.frames.zero)
  let targetVertex := actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)
  let originalVertex := Vertex.unitCircuitVertex .first degree degreeTwo 0
  let source := UnitChain.startPreparation cache.chain cache.sources cache.target
  let originalSource := UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries actual.frames.last
  let originalTarget := actual.frames.chainEntry outputs.occurrence
  have sourceRead :
      (⟨sourceVertex, source⟩ : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) =
        ⟨originalVertex, originalSource⟩ :=
    (fromZero_source_data outputs cache).trans actual.frames.start_data.symm
  have targetRead :
      (⟨cache.vertex, cache.target⟩ : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) =
        ⟨targetVertex, originalTarget⟩ := cache.target_eq
  have retained := path_label_of_heq ⟨sourceVertex, source⟩ ⟨originalVertex, originalSource⟩
    ⟨cache.vertex, cache.target⟩ ⟨targetVertex, originalTarget⟩ sourceRead targetRead
    cache.saved.path outputs.sourcePrefix (fromZero_path outputs cache) index
  exact lifted.target_saved.trans (retained.trans (outputs.prefix_label index).symm)

/-- The same zero-prefix terminal anchor joins the actual selected output at any independent observation stage.

The original path label and whole endpoint-cache readbacks retain the same
stream and robust box. The rational anchor is not substituted for an exact
root, and the stage is unrelated to the original parameter-one observation.
-/
theorem fromZero_terminal_join {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : FromZero outputs) (index : Fin degree.value) (lifted : UnitChain.Prepared.Lift cache.saved index)
    (stage : Nat) :
    Comparison.SegmentHomotopyFormula (coordinatePositivePower (degree.value - 1)) coordinatePolynomial
      (Polygon.Chain.terminal lifted.base lifted.vertices) ((outputs.get index).sample stage)
      parameter parameter ∧
    ∀ time, 0 ≤ time ∧ time ≤ 1 → (1 / 4 : Fraction.Rational) ≤ normSq
      (Affine.line (Polygon.Chain.terminal lifted.base lifted.vertices)
        ((outputs.get index).sample stage - Polygon.Chain.terminal lifted.base lifted.vertices) time) := by
  have ownerRead := actual.frames.chainEntry_data outputs.occurrence
  have sampleRead : (cache.target.robustRoots.get lifted.target).output.val.sample stage =
      (outputs.get index).sample stage :=
    (congrArg (fun label => (cache.target.robustRoots.get label).output.val.sample stage)
      (fromZero_target outputs cache index lifted)).trans
      ((congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
        (saved.2.robustRoots.get (outputs.label index)).output.val.sample stage) cache.target_eq).trans
        ((congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
          (saved.2.robustRoots.get (outputs.label index)).output.val.sample stage) ownerRead).trans
            (congrArg (fun output : Geometric.GeometricApproximation => output.sample stage)
              (outputs.get_eq index)).symm))
  have parameterRead : cache.vertex.value = parameter :=
    (congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
      saved.1.value) cache.target_eq).trans
        ((congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
          saved.1.value) ownerRead).trans outputs.parameter_read)
  exact Eq.mp (congrArg₂ (fun point parameter =>
    Comparison.SegmentHomotopyFormula (coordinatePositivePower (degree.value - 1)) coordinatePolynomial
      (Polygon.Chain.terminal lifted.base lifted.vertices) point parameter parameter ∧
    ∀ time, 0 ≤ time ∧ time ≤ 1 → (1 / 4 : Fraction.Rational) ≤ normSq
      (Affine.line (Polygon.Chain.terminal lifted.base lifted.vertices)
        (point - Polygon.Chain.terminal lifted.base lifted.vertices) time)) sampleRead parameterRead)
    (lifted.terminal_join stage)

section

-- Keep the saved endpoint transport opaque while elaborating its scalar anchor readback.
attribute [local irreducible] Frames.firstAtOne

/-- One common nonzero factor retains the same actual zero-prefix terminal connector.

The original whole-cache, label and scalar sample readbacks transport the
original robust-owner factor homotopy. The independent observation stage
and both retained endpoint values remain unchanged.
-/
theorem fromZero_terminal_join_mul {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : FromZero outputs) (index : Fin degree.value) (lifted : UnitChain.Prepared.Lift cache.saved index)
    (stage : Nat) (factor : Canonical) (nonzero : factor ≠ 0) :
    Comparison.SegmentHomotopyFormula
      (gaussianConstant factor * coordinatePositivePower (degree.value - 1))
      (gaussianConstant factor * coordinatePolynomial)
      (Polygon.Chain.terminal lifted.base lifted.vertices) ((outputs.get index).sample stage)
      parameter parameter := by
  have ownerRead := actual.frames.chainEntry_data outputs.occurrence
  have sampleRead : (cache.target.robustRoots.get lifted.target).output.val.sample stage =
      (outputs.get index).sample stage :=
    (congrArg (fun label => (cache.target.robustRoots.get label).output.val.sample stage)
      (fromZero_target outputs cache index lifted)).trans
      ((congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
        (saved.2.robustRoots.get (outputs.label index)).output.val.sample stage) cache.target_eq).trans
        ((congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
          (saved.2.robustRoots.get (outputs.label index)).output.val.sample stage) ownerRead).trans
            (congrArg (fun output : Geometric.GeometricApproximation => output.sample stage)
              (outputs.get_eq index)).symm))
  have parameterRead : cache.vertex.value = parameter :=
    (congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
      saved.1.value) cache.target_eq).trans
        ((congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
          saved.1.value) ownerRead).trans outputs.parameter_read)
  exact Eq.mp (congrArg₂ (fun point parameter =>
    Comparison.SegmentHomotopyFormula
      (gaussianConstant factor * coordinatePositivePower (degree.value - 1))
      (gaussianConstant factor * coordinatePolynomial)
      (Polygon.Chain.terminal lifted.base lifted.vertices) point parameter parameter) sampleRead parameterRead)
    (lifted.terminal_join_mul stage factor nonzero)

/-- The same retained interval base is the original parameter-one robust anchor at the original input label. -/
theorem fromZero_base {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : FromZero outputs) (index : Fin degree.value) (lifted : UnitChain.Prepared.Lift cache.saved index) :
    lifted.base = (actual.frames.firstAtOne.robustRoots.get index).owned.1.owner.owner.box.anchor :=
  lifted.base_saved.trans
    (congrArg (fun saved : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
      (saved.2.robustRoots.get index).owned.1.owner.owner.box.anchor) (fromZero_source_data outputs cache))

end

/-- The actual source-to-terminal suffix retains the original circuit target as a value, not a source occurrence. -/
@[expose] def ToEnd {parameter : Canonical} (outputs : SourceOutputs actual parameter) : Type _ :=
  UnitChain.EdgeEntries.Suffix actual.frames.chain.val actual.frames.chainEntries actual.frames.last
    actual.path.1.edges (actual.frames.chainIndex outputs.occurrence)

/-- Retain the original suffix chain, source and root tails, and the same complete final preparation. -/
def prepareToEnd (value : Prepared degree degreeTwo) {parameter : Canonical}
    (outputs : SourceOutputs value parameter) : ToEnd outputs :=
  UnitChain.EdgeEntries.suffixPrepared value.frames.chain.val value.frames.chainEntries value.frames.last
    value.path.1.edges value.roots (value.frames.chainIndex outputs.occurrence)

/-- Read the original retained phase tail of the same actual source-output suffix.

The complete suffix identity connects the supplied cache to the original
source position. The phase bank is the supplied complete loop bank and the
returned spine is its unchanged suffix, without rebuilding either value.
-/
def retainedToEndPhases (value : Prepared degree degreeTwo) (phases : value.Phases)
    {parameter : Canonical} (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs}) : cache.val.Phases :=
  UnitChain.EdgeEntries.Suffix.retainedPhases value.frames.chain.val value.frames.chainEntries value.frames.last
    value.path.1.edges value.roots (value.frames.chainIndex outputs.occurrence) cache phases

/-- The actual source-output suffix keeps the producer-aligned edge and phase tail. -/
theorem retainedToEndPhases_fromPreparation (value : Prepared degree degreeTwo) (phases : value.Phases)
    {parameter : Canonical} (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (aligned : UnitChain.EdgeEntries.Phases.FromPreparation value.frames.chain.val value.frames.chainEntries
      value.frames.last value.path.1.edges phases) :
    UnitChain.EdgeEntries.Phases.FromPreparation cache.val.chain cache.val.sources cache.val.target
      cache.val.saved.edges (retainedToEndPhases value phases outputs cache) :=
  UnitChain.EdgeEntries.Suffix.retainedPhases_fromPreparation value.frames.chain.val value.frames.chainEntries
    value.frames.last value.path.1.edges value.roots (value.frames.chainIndex outputs.occurrence) cache phases aligned

/-- The suffix target is the same complete original saved first preparation at exact parameter one. -/
theorem toEnd_target_data {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : ToEnd outputs) :
    (⟨Vertex.unitCircuitVertex .first degree degreeTwo 0, cache.target⟩ :
      (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) =
        ⟨(⟨1, by decide⟩ : UnitVertex), actual.frames.firstAtOne⟩ :=
  (congrArg (fun entry : UnitVertex.Prepared (Vertex.unitCircuitVertex .first degree degreeTwo 0)
      degree degreeTwo =>
    (⟨Vertex.unitCircuitVertex .first degree degreeTwo 0, entry⟩ :
      (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo))
    ((cache.target_eq.trans actual.frames.last_eq_first).trans actual.frames.start_eq_first.symm)).trans
      actual.frames.start_data

/-- Every original suffix-terminal reading retains its same robust box's positive quadrance floor. -/
private theorem toEnd_terminal_lower {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : ToEnd outputs) (index : Fin degree.value) (stage : Nat) :
    (1 / 4 : Fraction.Rational) ≤ normSq
      ((cache.target.robustRoots.get (actual.phase.permutation.forward index)).output.val.sample stage) := by
  let vertex := Vertex.unitCircuitVertex .first degree degreeTwo 0
  let selected := actual.phase.permutation.forward index
  have inside := cache.target.output_inside selected stage
  have lower := Power.Unit.Segment.Clearance.unitRobustSegment_coordinate_lower
    (Data.Gaussian.Norm.Nonzero.nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo selected
      inside inside (time := 0) ⟨by decide, by decide⟩
  exact lower.trans_eq (congrArg normSq (Affine.line_zero _ _))

/-- The same suffix-terminal output has its actual unit power equation at the saved full-loop phase index. -/
private def toEnd_terminal_equation {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : ToEnd outputs) (index : Fin degree.value) :
    Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation
        (cache.target.robustRoots.get (actual.phase.permutation.forward index)).output.val.toApproximation)
      degree.value 1 := by
  let root := cache.target.robustRoots.get (actual.phase.permutation.forward index)
  have equation := Provenance.Power.PowerIdentity.transport
    (second := CoherentNamed.ofApproximation root.output.val.toApproximation) root.program.power_identity
    (root.program.geometric_agreesWith root.output.val (fun stage =>
      congrArg (fun value : Geometric.GeometricApproximation => value.sample stage) root.output.property)).symm
  exact Eq.mp (congrArg (fun point : Canonical => Provenance.Power.PowerIdentity
    (CoherentNamed.ofApproximation root.output.val.toApproximation) degree.value point)
      (Point.first_zero degree degreeTwo)) equation

/-- The original suffix's endpoint quotients by its same cached terminal root.

The terminal remains at the actual full-loop phase index, including the
original terminal occurrence. One retained apartification supplies both
quotients. The first quotient agrees operationally with one; the last
has the selected source's original power equation. No continuation or
endpoint-frame identification is asserted.
-/
structure NormalizedToEnd {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : ToEnd outputs) (index : Fin degree.value) where
  /-- The candidate apartness certificate for the phase-selected terminal root. -/
  possible : Process.Apart.Possible.PossibleApart
    (CoherentNamed.ofApproximation
      (cache.target.robustRoots.get (actual.phase.permutation.forward index)).output.val.toApproximation).name.process
  /-- The prepared terminal denominator and its retained whole-ball apartness certificate. -/
  denominatorData : {value : (name : CoherentNamed) × Name.Basic.Named.Apart name.name //
    value = ⟨(cache.target.robustRoots.get (actual.phase.permutation.forward index)).output.val.prepared possible,
      (cache.target.robustRoots.get (actual.phase.permutation.forward index)).output.val.preparedApart possible⟩}
  /-- The retained quotient at the suffix terminal endpoint. -/
  firstData : {value : CoherentNamed // value =
    CoherentNamed.div
      (CoherentNamed.ofApproximation
        (cache.target.robustRoots.get (actual.phase.permutation.forward index)).output.val.toApproximation)
      denominatorData.val.1 denominatorData.val.2}
  /-- The retained quotient at the original selected source endpoint. -/
  lastData : {value : CoherentNamed // value = CoherentNamed.div
    (CoherentNamed.ofApproximation (outputs.get index).toApproximation)
    denominatorData.val.1 denominatorData.val.2}
  /-- The operational agreement of the normalized terminal quotient with one. -/
  firstUnit : NamedEquivalent firstData.val.name (CoherentNamed.Coherence.exact 1).name
  /-- The retained source power equation for the normalized source quotient. -/
  lastEquation : Provenance.Power.PowerIdentity lastData.val degree.value parameter
  /-- The original coherent numerator and its quotient identity with the last endpoint. -/
  sourceData : {source : CoherentNamed //
    source = CoherentNamed.ofApproximation (outputs.get index).toApproximation ∧
    lastData.val = CoherentNamed.div source denominatorData.val.1 denominatorData.val.2}

/-- Normalize the same saved suffix endpoints once using its actual phase-selected terminal root.

The terminal's original robust box proves apartness. Its retained unit
power equation removes precisely the original denominator's degree power,
leaving the selected source's original equation at the other endpoint.
Both quotient programs reuse the stored whole-ball preparation.
-/
def prepareNormalizedToEnd (value : Prepared degree degreeTwo) {parameter : Canonical}
    (outputs : SourceOutputs value parameter) (cache : ToEnd outputs) (index : Fin degree.value) :
    NormalizedToEnd outputs cache index := by
  let terminal := (cache.target.robustRoots.get (value.phase.permutation.forward index)).output.val
  let original := CoherentNamed.ofApproximation terminal.toApproximation
  let source := CoherentNamed.ofApproximation (outputs.get index).toApproximation
  let possible := terminal.possibleApart (1 / 4) (by decide) (toEnd_terminal_lower outputs cache index)
  let denominator := terminal.prepared possible
  let apart := terminal.preparedApart possible
  let first := CoherentNamed.div original denominator apart
  let last := CoherentNamed.div source denominator apart
  have terminalRead : NamedEquivalent original.name denominator.name := terminal.preparedEquivalent possible
  have terminalUnit : Provenance.Power.PowerIdentity denominator degree.value 1 :=
    (toEnd_terminal_equation outputs cache index).transport terminalRead.symm
  have firstProducts : NamedEquivalent (CoherentNamed.mul first denominator).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact 1) denominator).name :=
    (Division.Cancellation.coherentDiv_mul_cancel_ofOutput original denominator apart first rfl).trans
      (terminalRead.trans (Arithmetic.Mul.coherentMul_one_left denominator).symm)
  have firstUnit : NamedEquivalent first.name (CoherentNamed.Coherence.exact 1).name :=
    Division.Cancellation.coherentMul_cancel_right denominator first (CoherentNamed.Coherence.exact 1)
      apart firstProducts
  have powerRead : NamedEquivalent (Name.Coherent.Power.namedPower last degree.value).name
      (Name.Coherent.Power.namedPower source degree.value).name :=
    CoherentNamed.divPower.power_by_unit source denominator apart ⟨last, rfl⟩ degree.value terminalUnit
  exact ⟨possible, ⟨⟨denominator, apart⟩, rfl⟩, ⟨first, rfl⟩, ⟨last, rfl⟩,
    firstUnit, powerRead.trans (outputs.equation index), ⟨source, rfl, rfl⟩⟩

namespace NormalizedToEnd

variable {parameter : Canonical} {outputs : SourceOutputs actual parameter}
  {cache : ToEnd outputs} {index : Fin degree.value}

/-- Read the original saved denominator and its retained apartness certificate. -/
@[expose] def denominator (saved : NormalizedToEnd outputs cache index) :
    (name : CoherentNamed) × Name.Basic.Named.Apart name.name := saved.denominatorData.val

/-- The saved denominator retains the same original unit power as the suffix terminal.

The denominator is the existing prepared view of the phase-selected
terminal output; its retained readback transports that output's equation.
-/
def denominator_unit (saved : NormalizedToEnd outputs cache index) :
    Provenance.Power.PowerIdentity saved.denominator.1 degree.value 1 := by
  let terminal := (cache.target.robustRoots.get (actual.phase.permutation.forward index)).output.val
  let original := CoherentNamed.ofApproximation terminal.toApproximation
  have denominatorRead : saved.denominator.1 = terminal.prepared saved.possible :=
    congrArg Sigma.fst saved.denominatorData.property
  have same : NamedEquivalent original.name saved.denominator.1.name :=
    (terminal.preparedEquivalent saved.possible).transport rfl (congrArg CoherentNamed.name denominatorRead.symm)
  exact (toEnd_terminal_equation outputs cache index).transport same.symm

/-- Normalize one original prefix-selected circuit output by the same saved terminal denominator.

The supplied source bank retains its own occurrence and original label.
No new terminal root, apartness preparation or source output is made.
-/
def normalizedSource (saved : NormalizedToEnd outputs cache index) {sourceParameter : Canonical}
    (source : SourceOutputs actual sourceParameter) : CoherentNamed :=
  CoherentNamed.div (CoherentNamed.ofApproximation (source.get index).toApproximation)
    saved.denominator.1 saved.denominator.2

/-- The normalized source retains the same occurrence's exact unit-family power equation.

The supplied normalized program and denominator unit equation retain the
same source occurrence and denominator comparison.
-/
def normalizedSource_equation (saved : NormalizedToEnd outputs cache index)
    (denominatorUnit : Provenance.Power.PowerIdentity saved.denominator.1 degree.value 1)
    {sourceParameter : Canonical}
    (source : SourceOutputs actual sourceParameter)
    (normalized : {value : CoherentNamed // value = saved.normalizedSource source}) :
    Provenance.Power.PowerIdentity normalized.val degree.value sourceParameter := by
  let original := CoherentNamed.ofApproximation (source.get index).toApproximation
  exact (CoherentNamed.divPower.power_by_unit original saved.denominator.1
    saved.denominator.2 normalized degree.value denominatorUnit).trans (source.equation index)

/-- Compare two retained normalized programs at consecutive original circuit sources.

The numerator comparison follows the saved edge and keeps independent
observation starts. Both quotients use the same saved denominator and
apartness certificate. Separate positive requests pay numerator sampling,
denominator sampling and the guarded quotient comparison. Both supplied
program values remain available alongside that finite comparison.
-/
def adjacentSourceComparison (value : Prepared degree degreeTwo)
    {terminalParameter firstParameter lastParameter : Canonical}
    (terminal : SourceOutputs value terminalParameter) (suffix : ToEnd terminal) (index : Fin degree.value)
    (saved : NormalizedToEnd terminal suffix index)
    (first : SourceOutputs value firstParameter) (last : SourceOutputs value lastParameter)
    (ordered : first.occurrence.val ≤ last.occurrence.val)
    (adjacent : last.occurrence.val = first.occurrence.val + 1)
    (firstNormalized : {value : CoherentNamed // value = saved.normalizedSource first})
    (lastNormalized : {value : CoherentNamed // value = saved.normalizedSource last})
    (targetStart sourceStart : Nat)
    {movementAllowance samplingAllowance denominatorAllowance quotientAllowance : Fraction.Rational}
    (movementPositive : 0 < movementAllowance) (samplingPositive : 0 < samplingAllowance)
    (denominatorPositive : 0 < denominatorAllowance) (quotientPositive : 0 < quotientAllowance) :
    let numeratorBound := 2 * (samplingAllowance + 2 *
      (2 * (movementAllowance + (128 * normSq (lastParameter - firstParameter) + movementAllowance)) +
        samplingAllowance))
    let numerator := CoherentNamed.ofApproximation (first.get index).toApproximation
    let denominator := saved.denominator
    let bound := Approximation.Rational.Budget.Quotient.quotientBound 1
      (Name.Sampling.approximation numerator.name).centerBound
      (Name.Sampling.approximation denominator.1.name).centerBound
      (Name.Coherent.Division.SampleEquivalence.commonLower denominator.2 denominator.2)
      numeratorBound denominatorAllowance
    (target : {program : CoherentNamed // program = lastNormalized.val}) ×
      (source : {program : CoherentNamed // program = firstNormalized.val}) ×
        Equivalence.Comparison (Name.Sampling.approximation target.val.name)
          (Name.Sampling.approximation source.val.name) targetStart sourceStart (4 * bound + quotientAllowance) := by
  let firstNumerator := CoherentNamed.ofApproximation (first.get index).toApproximation
  let lastNumerator := CoherentNamed.ofApproximation (last.get index).toApproximation
  let denominator := saved.denominator
  let numerator := adjacentNamedComparison value first last ordered adjacent index 0 0
    movementPositive samplingPositive
  let denominatorComparison := (NamedEquivalent.refl denominator.1.name).compare
    0 0 denominatorAllowance denominatorPositive
  let compared := Name.Coherent.Division.Equivalence.coherentDiv_comparison lastNumerator firstNumerator
    denominator.1 denominator.1 denominator.2 denominator.2 numerator denominatorComparison
    targetStart sourceStart quotientAllowance quotientPositive
  let retained := compared.withSamples (Name.Sampling.approximation lastNormalized.val.name)
    (Name.Sampling.approximation firstNormalized.val.name)
    (fun stage => congrArg (fun item : CoherentNamed => (Name.Sampling.approximation item.name).sample stage)
      lastNormalized.property)
    (fun stage => congrArg (fun item : CoherentNamed => (Name.Sampling.approximation item.name).sample stage)
      firstNormalized.property)
  exact ⟨⟨lastNormalized.val, rfl⟩, ⟨firstNormalized.val, rfl⟩, retained⟩

/-- Compare two retained anchored products using their normalized source comparison.

Both products and their normalized factors are the supplied original values.
The common anchor is sampled independently at the two observation clocks;
the additional requests pay for that synchronization and for the two
stateful product bridges. The displayed bound uses the actual sampler ceilings.
-/
def anchoredSourceComparison (saved : NormalizedToEnd outputs cache index)
    {firstParameter lastParameter : Canonical}
    (first : SourceOutputs actual firstParameter) (last : SourceOutputs actual lastParameter)
    (firstNormalized : {value : CoherentNamed // value = saved.normalizedSource first})
    (lastNormalized : {value : CoherentNamed // value = saved.normalizedSource last})
    (anchor : CoherentNamed)
    (firstProduct : {value : CoherentNamed // value = CoherentNamed.mul anchor firstNormalized.val})
    (lastProduct : {value : CoherentNamed // value = CoherentNamed.mul anchor lastNormalized.val})
    {normalizedAllowance anchorAllowance bridgeAllowance : Fraction.Rational}
    (normalized : Equivalence.Comparison (Name.Sampling.approximation lastNormalized.val.name)
      (Name.Sampling.approximation firstNormalized.val.name) 0 0 normalizedAllowance)
    (anchorPositive : 0 < anchorAllowance) (bridgePositive : 0 < bridgeAllowance)
    (targetStart sourceStart : Nat) :
    let productBound := 2 * (anchorAllowance * (Name.Sampling.approximation lastNormalized.val.name).centerBound +
      (Name.Sampling.approximation anchor.name).centerBound * normalizedAllowance) +
      anchorAllowance + normalizedAllowance
    (target : {program : CoherentNamed // program = lastProduct.val}) ×
      (source : {program : CoherentNamed // program = firstProduct.val}) ×
        Equivalence.Comparison (Name.Sampling.approximation target.val.name)
          (Name.Sampling.approximation source.val.name) targetStart sourceStart
          (2 * (bridgeAllowance + 2 * (productBound + bridgeAllowance))) := by
  exact Name.Coherent.Arithmetic.Product.Congruence.commonAnchorComparison
    firstNormalized.val lastNormalized.val anchor firstProduct lastProduct normalized
    anchorPositive bridgePositive targetStart sourceStart

/-- Retain the product of one cached normalized circuit source and the original anchor.

The source occurrence, normalized program and terminal denominator are
supplied caches. The anchored product is constructed once, and its power
equation uses those same displayed values.
-/
def prepareNormalizedSourceProduct (saved : NormalizedToEnd outputs cache index)
    (denominatorUnit : Provenance.Power.PowerIdentity saved.denominator.1 degree.value 1)
    {anchorParameter sourceParameter : Canonical} (anchor : CoherentNamed)
    (anchorEquation : Provenance.Power.PowerIdentity anchor degree.value anchorParameter)
    (source : SourceOutputs actual sourceParameter)
    (normalized : {value : CoherentNamed // value = saved.normalizedSource source}) :
    (product : {value : CoherentNamed // value = CoherentNamed.mul anchor normalized.val}) ×
      Provenance.Power.PowerIdentity product.val degree.value (anchorParameter * sourceParameter) := by
  let product := CoherentNamed.mul anchor normalized.val
  have normalizedEquation : Provenance.Power.PowerIdentity normalized.val degree.value sourceParameter :=
    saved.normalizedSource_equation denominatorUnit source normalized
  exact ⟨⟨product, rfl⟩, Provenance.Power.PowerIdentity.mul_of_value ⟨product, rfl⟩
    anchorEquation normalizedEquation⟩

/-- Read the retained quotient at the actual suffix terminal, the reversed interval's first endpoint. -/
@[expose] def first (saved : NormalizedToEnd outputs cache index) : CoherentNamed := saved.firstData.val

/-- Read the retained quotient at the original selected source, the reversed interval's last endpoint. -/
@[expose] def last (saved : NormalizedToEnd outputs cache index) : CoherentNamed := saved.lastData.val

/-- Read the original coherent numerator used to construct the saved source quotient. -/
@[expose] def numerator (saved : NormalizedToEnd outputs cache index) : CoherentNamed :=
  saved.sourceData.val

/-- The retained numerator names the same original bounded source output. -/
theorem numerator_eq (saved : NormalizedToEnd outputs cache index) :
    saved.numerator = CoherentNamed.ofApproximation (outputs.get index).toApproximation :=
  saved.sourceData.property.1

/-- The saved source quotient uses that same retained numerator and denominator. -/
theorem last_eq_numerator (saved : NormalizedToEnd outputs cache index) :
    saved.last = CoherentNamed.div saved.numerator saved.denominator.1 saved.denominator.2 :=
  saved.sourceData.property.2

/-- The saved suffix-source quotient is the same normalized original source program. -/
theorem last_eq_normalizedSource (saved : NormalizedToEnd outputs cache index) :
    saved.last = saved.normalizedSource outputs := saved.lastData.property

/-- The actual normalized terminal quotient agrees operationally with the Gaussian identity. -/
def first_unit (saved : NormalizedToEnd outputs cache index) :
    NamedEquivalent saved.first.name (CoherentNamed.Coherence.exact 1).name := saved.firstUnit

/-- The actual normalized selected-source quotient retains its original source power equation. -/
def last_equation (saved : NormalizedToEnd outputs cache index) :
    Provenance.Power.PowerIdentity saved.last degree.value parameter := saved.lastEquation

end NormalizedToEnd

/-- Prepare the original terminal normalization once for every source label.

Each entry retains its phase-selected terminal root and its own denominator.
The ordered bank can be shared by all source occurrences of the same loop.
-/
def prepareNormalizations {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : ToEnd outputs) :
    DependentVector fun index : Fin degree.value => NormalizedToEnd outputs cache index :=
  DependentVector.ofFn fun index => prepareNormalizedToEnd actual outputs cache index

/-- Retain the unit equations of an existing bank of terminal denominators.

Each equation belongs to the corresponding supplied normalization, so the
same evidence can be reused at every source occurrence.
-/
def prepareDenominatorUnits {parameter : Canonical} {outputs : SourceOutputs actual parameter}
    {cache : ToEnd outputs}
    (normalizations : DependentVector fun index : Fin degree.value => NormalizedToEnd outputs cache index) :
    DependentVector fun index : Fin degree.value =>
      Provenance.Power.PowerIdentity (normalizations.get index).denominator.1 degree.value 1 :=
  DependentVector.ofFn fun index => (normalizations.get index).denominator_unit

/-- Normalize all labels of one original source using a supplied terminal bank.

Every quotient uses the matching saved denominator and original source
output. The returned values retain their defining equations for later use.
-/
def prepareNormalizedSources {terminalParameter sourceParameter : Canonical}
    {terminal : SourceOutputs actual terminalParameter} {cache : ToEnd terminal}
    (normalizations : DependentVector fun index : Fin degree.value => NormalizedToEnd terminal cache index)
    (source : SourceOutputs actual sourceParameter) :
    DependentVector fun index : Fin degree.value =>
      {value : CoherentNamed // value = (normalizations.get index).normalizedSource source} :=
  DependentVector.ofFn fun index => ⟨(normalizations.get index).normalizedSource source, rfl⟩

/-- Retain one supplied output while transporting its canonical readback between two same-index preparations.

Both complete preparations and the output are value arguments. Only their
whole-cache equality changes the canonical field identity; the supplied
output is returned unchanged, without reading either preparation again.
-/
private def terminalCanonicalOfValues {vertex : UnitVertex}
    (reference target : UnitVertex.Prepared vertex degree degreeTwo) (same : target = reference)
    (index : Fin degree.value) (output : Geometric.GeometricApproximation)
    (read : output = (reference.canonical.root reference.roots index).geometric) :
    {value : Geometric.GeometricApproximation //
      value = (target.canonical.root target.roots index).geometric} :=
  ⟨output, read.trans
    (congrArg (fun entry : UnitVertex.Prepared vertex degree degreeTwo =>
      (entry.canonical.root entry.roots index).geometric) same.symm)⟩

/-- The canonical field transport retains its supplied scalar output value. -/
private theorem terminalCanonicalOfValues_value {vertex : UnitVertex}
    (reference target : UnitVertex.Prepared vertex degree degreeTwo) (same : target = reference)
    (index : Fin degree.value) (output : Geometric.GeometricApproximation)
    (read : output = (reference.canonical.root reference.roots index).geometric) :
    (terminalCanonicalOfValues reference target same index output read).val = output := rfl

/-- Read the actual firstAtOne canonical output at the same suffix-terminal root index.

The original scalar output readback identifies the first canonical stream.
The free-value worker transports its identity to the same terminal cache,
without reducing the computed firstAtOne product owner or preparing data.
-/
def terminalCanonical (value : Prepared degree degreeTwo) {parameter : Canonical}
    (outputs : SourceOutputs value parameter) (cache : ToEnd outputs) (index : Fin degree.value) :
    {output : Geometric.GeometricApproximation //
      output = (cache.target.canonical.root cache.target.roots index).geometric} :=
  let reference := (value.programs.products.first.canonical.get index).output
  terminalCanonicalOfValues value.frames.first cache.target
    (cache.target_eq.trans value.frames.last_eq_first) index (value.output index)
    ((value.output_eq_first index).trans reference.property)

/-- The terminal canonical view retains the same entire actual firstAtOne output stream. -/
theorem terminalCanonical_output (value : Prepared degree degreeTwo) {parameter : Canonical}
    (outputs : SourceOutputs value parameter) (cache : ToEnd outputs) (index : Fin degree.value) :
    (terminalCanonical value outputs cache index).val = value.output index := by
  unfold terminalCanonical
  exact terminalCanonicalOfValues_value _ _ _ _ _ _

/-- The whole retained prepared path acts by its same original saved phase permutation. -/
private theorem whole_degree_action (index : Fin degree.value) :
    actual.frames.last.degreeIndex (actual.path.1.path.finalIndex
      (Fin.cast (UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
        actual.frames.last).frame_degree.symm index)) = actual.phase.permutation.forward index := by
  let lifted : UnitChain.Prepared.Lift actual.path.1 index :=
    UnitChain.Prepared.prepareLift actual.path.1 actual.roots index
  exact lifted.target_saved.symm.trans (actual.lift_target index lifted)

/-- The actual saved suffix carries its prefix-selected label to the original full-loop phase label. -/
theorem suffix_label {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (index : Fin degree.value) :
    let source := actual.frames.chainEntry outputs.occurrence
    actual.frames.last.degreeIndex
      ((UnitChain.EdgeEntries.suffix actual.frames.chain.val actual.frames.chainEntries actual.frames.last
        actual.path.1.edges (actual.frames.chainIndex outputs.occurrence)).finalIndex
          (Fin.cast source.frame_degree.symm (outputs.label index))) = actual.phase.permutation.forward index := by
  let source := actual.frames.chainEntry outputs.occurrence
  let initial := UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries actual.frames.last
  let initialIndex := Fin.cast initial.frame_degree.symm index
  let suffix := UnitChain.EdgeEntries.suffix actual.frames.chain.val actual.frames.chainEntries actual.frames.last
    actual.path.1.edges (actual.frames.chainIndex outputs.occurrence)
  have firstRead : Fin.cast source.frame_degree.symm (outputs.label index) =
      outputs.sourcePrefix.finalIndex initialIndex := by
    apply Fin.ext
    change (outputs.label index).val = (outputs.sourcePrefix.finalIndex initialIndex).val
    exact congrArg (fun value : Fin degree.value => value.val) (outputs.prefix_label index)
  have split := congrArg (fun path : ChamberPath initial.frame.val actual.frames.last.frame.val =>
    path.finalIndex initialIndex) outputs.prefix_split
  have assembled := split.symm.trans
    ((outputs.sourcePrefix.finalIndex_append suffix initialIndex).trans
      (congrArg suffix.finalIndex firstRead.symm))
  exact (congrArg actual.frames.last.degreeIndex assembled).symm.trans (whole_degree_action index)

section

attribute [local irreducible] Chain.unitCircuitChain Vertex.unitCircuitVertex Point.unitCircuitPoint
  Subdivision.unitCircuitStepCount

/-- The exact saved suffix path reaches the original full-loop phase label.

The source, target and path are transported from the retained suffix to the
original loop suffix before reading their scalar degree occurrence.
-/
theorem toEnd_path_label {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : ToEnd outputs) (index : Fin degree.value) :
    cache.target.degreeIndex (cache.saved.path.finalIndex
      (Fin.cast (UnitChain.startPreparation cache.chain cache.sources cache.target).frame_degree.symm
        (outputs.label index))) = actual.phase.permutation.forward index := by
  let suffix := UnitChain.EdgeEntries.suffix actual.frames.chain.val actual.frames.chainEntries
    actual.frames.last actual.path.1.edges (actual.frames.chainIndex outputs.occurrence)
  have retained := path_label_of_same_vertex_heq
    (UnitChain.startPreparation cache.chain cache.sources cache.target)
    (actual.frames.chainEntry outputs.occurrence)
    cache.target actual.frames.last cache.start_eq cache.target_eq
    cache.saved.path suffix cache.path_heq (outputs.label index)
  exact retained.trans (outputs.suffix_label index)

end

/-- The reversed saved suffix returns the actual terminal label to its source occurrence.

The terminal label is the original loop phase action at the supplied input
index. Reversing the same saved chamber path returns its retained
prefix-selected source label; no observation stage or new path is chosen.
-/
theorem toEnd_reverse_path_label {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : ToEnd outputs) (index : Fin degree.value) :
    (UnitChain.startPreparation cache.chain cache.sources cache.target).degreeIndex
      (cache.saved.path.reverse.finalIndex
        (Fin.cast cache.target.frame_degree.symm (actual.phase.permutation.forward index))) =
      outputs.label index := by
  let source := UnitChain.startPreparation cache.chain cache.sources cache.target
  let initial := Fin.cast source.frame_degree.symm (outputs.label index)
  let final := cache.saved.path.finalIndex initial
  have forward := outputs.toEnd_path_label cache index
  have finalRead : Fin.cast cache.target.frame_degree.symm (actual.phase.permutation.forward index) = final := by
    apply Fin.ext
    have values := congrArg Fin.val forward
    change (Fin.cast cache.target.frame_degree final).val = (actual.phase.permutation.forward index).val at values
    exact (Fin.val_cast cache.target.frame_degree.symm (actual.phase.permutation.forward index)).trans
      (values.symm.trans (Fin.val_cast cache.target.frame_degree final))
  have reversed : cache.saved.path.reverse.finalIndex
      (Fin.cast cache.target.frame_degree.symm (actual.phase.permutation.forward index)) = initial :=
    (congrArg cache.saved.path.reverse.finalIndex finalRead).trans (cache.saved.path.finalIndex_reverse initial)
  have initialRead : source.degreeIndex initial = outputs.label index := by
    apply Fin.ext
    change (Fin.cast source.frame_degree (Fin.cast source.frame_degree.symm (outputs.label index))).val = _
    exact (Fin.val_cast source.frame_degree initial).trans
      (Fin.val_cast source.frame_degree.symm (outputs.label index))
  exact (congrArg source.degreeIndex reversed).trans initialRead

/-- The original suffix edge fold reaches the saved full-loop phase label.

The fold uses the same retained edge entries and endpoint preparations as the
saved suffix path. Its action supplies the invariant for a traversal of those
entries in their original order.
-/
theorem toEnd_edges_label {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : ToEnd outputs) (index : Fin degree.value) :
    cache.target.degreeIndex ((UnitChain.EdgeEntries.path cache.chain cache.sources cache.target
      cache.saved.edges).finalIndex
        (Fin.cast (UnitChain.startPreparation cache.chain cache.sources cache.target).frame_degree.symm
          (outputs.label index))) = actual.phase.permutation.forward index := by
  have savedAction := congrArg (fun path => cache.target.degreeIndex
    (path.finalIndex (Fin.cast (UnitChain.startPreparation cache.chain cache.sources cache.target).frame_degree.symm
      (outputs.label index)))) cache.saved.path_eq
  exact savedAction.symm.trans (outputs.toEnd_path_label cache index)

/-- The retained suffix lift ends at the same actual full-loop phase label, including the final saved edge. -/
theorem toEnd_target {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : ToEnd outputs) (index : Fin degree.value)
    (lifted : UnitChain.Prepared.Lift cache.saved (outputs.label index)) :
    lifted.target = actual.phase.permutation.forward index :=
  lifted.target_saved.trans (outputs.toEnd_path_label cache index)

/-- Every actual selected-source output joins the same suffix base in its original saved robust box. -/
theorem toEnd_source_join {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : ToEnd outputs) (index : Fin degree.value)
    (lifted : UnitChain.Prepared.Lift cache.saved (outputs.label index)) (stage : Nat) :
    Comparison.SegmentHomotopyFormula (coordinatePositivePower (degree.value - 1)) coordinatePolynomial
      ((outputs.get index).sample stage) lifted.base parameter parameter ∧
    ∀ time, 0 ≤ time ∧ time ≤ 1 → (1 / 4 : Fraction.Rational) ≤ normSq
      (Affine.line ((outputs.get index).sample stage) (lifted.base - (outputs.get index).sample stage) time) := by
  let sourceVertex := actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)
  let source := UnitChain.startPreparation cache.chain cache.sources cache.target
  have ownerRead := actual.frames.chainEntry_data outputs.occurrence
  have sampleRead : (source.robustRoots.get (outputs.label index)).output.val.sample stage =
      (outputs.get index).sample stage :=
    (congrArg (fun entry : UnitVertex.Prepared sourceVertex degree degreeTwo =>
      (entry.robustRoots.get (outputs.label index)).output.val.sample stage) cache.start_eq).trans
      ((congrArg (fun entry : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
        (entry.2.robustRoots.get (outputs.label index)).output.val.sample stage) ownerRead).trans
          (congrArg (fun output : Geometric.GeometricApproximation => output.sample stage)
            (outputs.get_eq index)).symm)
  have parameterRead : sourceVertex.value = parameter :=
    (congrArg (fun entry : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
      entry.1.value) ownerRead).trans outputs.parameter_read
  exact Eq.mp (congrArg₂ (fun point parameter =>
    Comparison.SegmentHomotopyFormula (coordinatePositivePower (degree.value - 1)) coordinatePolynomial
      point lifted.base parameter parameter ∧
    ∀ time, 0 ≤ time ∧ time ≤ 1 → (1 / 4 : Fraction.Rational) ≤ normSq
      (Affine.line point (lifted.base - point) time)) sampleRead parameterRead) (lifted.source_join stage)

/-- One common nonzero factor retains the same actual selected suffix source connector.

The original whole-cache, label and scalar sample readbacks transport the
original robust-owner factor homotopy. The independent observation stage
and both retained endpoint values remain unchanged.
-/
theorem toEnd_source_join_mul {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : ToEnd outputs) (index : Fin degree.value)
    (lifted : UnitChain.Prepared.Lift cache.saved (outputs.label index)) (stage : Nat)
    (factor : Canonical) (nonzero : factor ≠ 0) :
    Comparison.SegmentHomotopyFormula
      (gaussianConstant factor * coordinatePositivePower (degree.value - 1))
      (gaussianConstant factor * coordinatePolynomial)
      ((outputs.get index).sample stage) lifted.base parameter parameter := by
  let sourceVertex := actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)
  let source := UnitChain.startPreparation cache.chain cache.sources cache.target
  have ownerRead := actual.frames.chainEntry_data outputs.occurrence
  have sampleRead : (source.robustRoots.get (outputs.label index)).output.val.sample stage =
      (outputs.get index).sample stage :=
    (congrArg (fun entry : UnitVertex.Prepared sourceVertex degree degreeTwo =>
      (entry.robustRoots.get (outputs.label index)).output.val.sample stage) cache.start_eq).trans
      ((congrArg (fun entry : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
        (entry.2.robustRoots.get (outputs.label index)).output.val.sample stage) ownerRead).trans
          (congrArg (fun output : Geometric.GeometricApproximation => output.sample stage)
            (outputs.get_eq index)).symm)
  have parameterRead : sourceVertex.value = parameter :=
    (congrArg (fun entry : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
      entry.1.value) ownerRead).trans outputs.parameter_read
  exact Eq.mp (congrArg₂ (fun point parameter =>
    Comparison.SegmentHomotopyFormula
      (gaussianConstant factor * coordinatePositivePower (degree.value - 1))
      (gaussianConstant factor * coordinatePolynomial)
      point lifted.base parameter parameter) sampleRead parameterRead)
    (lifted.source_join_mul stage factor nonzero)

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs

end

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Frames

open Purelib
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter unitCircuitMultiplier)
open Purelib.RootIsolation.Power.Unit.Circuit

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}

/-- A supplied whole source-word identity transports an indexed scalar property at the same original occurrence.

The source and original lists, retained count and index are free values.
The original scalar property is transported before any actual frame or
circuit source producer is supplied, so both casts stay at this boundary.
-/
private theorem source_property_transport (sources original : List UnitVertex) (same : sources = original)
    (count : Nat) (countRead : count = sources.length)
    (property : Nat → Canonical → Prop)
    (originalRead : ∀ index : Fin original.length, property index.val (original.get index).value)
    (index : Fin count) :
    property index.val (sources.get (Fin.cast countRead index)).value := by
  cases same
  cases countRead
  exact originalRead index

/-- An actual saved quarter occurrence occupies its original join or next zero-source position.

The original source-word equality transports the same bounded occurrence.
Only scalar values and bounds are read; every prepared frame and source
cache remains unchanged at its original ordinal position.
-/
theorem source_quarter_locations (prepared : Frames degree degreeTwo) (quarter : UnitCircuitQuarter)
    (index : Fin prepared.count.val) (reading : (prepared.vertex index).value = unitCircuitMultiplier quarter) :
    let n := Subdivision.unitCircuitStepCount degree degreeTwo
    match quarter with
    | .first => True
    | .second => index.val = n ∨ index.val = n + 1
    | .third => index.val = 2 * n + 1 ∨ index.val = 2 * n + 2
    | .fourth => index.val = 3 * n + 2 ∨ index.val = 3 * n + 3 := by
  exact source_property_transport prepared.sources.val
    (Chain.unitCircuitChain degree degreeTwo).sourceVertices prepared.sources_eq
    prepared.count.val prepared.count.property.1
    (fun position point => point = unitCircuitMultiplier quarter →
      let n := Subdivision.unitCircuitStepCount degree degreeTwo
      match quarter with
      | .first => True
      | .second => position = n ∨ position = n + 1
      | .third => position = 2 * n + 1 ∨ position = 2 * n + 2
      | .fourth => position = 3 * n + 2 ∨ position = 3 * n + 3)
    (fun original originalReading => by
      have found := Chain.source_quarter_locations quarter degree degreeTwo original originalReading
      cases quarter <;> exact found) index reading

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Frames

end

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs

open Purelib
open Purelib.Data.List
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter unitCircuitMultiplier)
open Purelib.RootIsolation.Power.Unit.Circuit

/-- The actual retained quarter-output bank keeps its exact original duplicated corner positions.

The same source occurrence and its original parameter readback select
these scalar positions. No root label, phase action or chosen replacement
quarter supplies the position, and the two stationary owners remain distinct.
-/
theorem quarter_locations {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {actual : Prepared degree degreeTwo} (quarter : UnitCircuitQuarter)
    (outputs : SourceOutputs actual (unitCircuitMultiplier quarter)) :
    let n := Subdivision.unitCircuitStepCount degree degreeTwo
    match quarter with
    | .first => True
    | .second => outputs.occurrence.val = n ∨ outputs.occurrence.val = n + 1
    | .third => outputs.occurrence.val = 2 * n + 1 ∨ outputs.occurrence.val = 2 * n + 2
    | .fourth => outputs.occurrence.val = 3 * n + 2 ∨ outputs.occurrence.val = 3 * n + 3 := by
  cases quarter with
  | first => exact True.intro
  | second => exact actual.frames.source_quarter_locations .second outputs.occurrence outputs.parameter_read
  | third => exact actual.frames.source_quarter_locations .third outputs.occurrence outputs.parameter_read
  | fourth => exact actual.frames.source_quarter_locations .fourth outputs.occurrence outputs.parameter_read

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs

end

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Frames

open Purelib
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter unitCircuitMultiplier)
open Purelib.RootIsolation.Power.Unit.Chain.Basic (UnitChain)
open Purelib.RootIsolation.Power.Unit.Circuit

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}

/-- Each actual saved source retains the original quarter-rotation bound at its same source-word position.

The complete chain identity transports the original bounded index and
scalar source value together. Only that value is read; no original frame,
root, phase program or source cache is replaced or prepared.
-/
theorem chain_source_rotation_bound (prepared : Frames degree degreeTwo) (quarter : UnitCircuitQuarter)
    (index : Fin prepared.chain.val.sourceVertices.length)
    (inside : let n := Subdivision.unitCircuitStepCount degree degreeTwo
      (match quarter with
      | .first => 0
      | .second => n
      | .third => 2 * n + 1
      | .fourth => 3 * n + 2) ≤ index.val ∧
      index.val ≤ (match quarter with
      | .first => n + 1
      | .second => 2 * n + 2
      | .third => 3 * n + 3
      | .fourth => 4 * n + 3)) :
    (1 : Rational) ≤ (Quarter.unitCircuitRotation quarter *
      (prepared.chain.val.sourceVertices.get index).value).re := by
  revert inside
  exact source_property_transport prepared.chain.val.sourceVertices
    (Chain.unitCircuitChain degree degreeTwo).sourceVertices
    (congrArg UnitChain.sourceVertices prepared.chain.property)
    prepared.chain.val.sourceVertices.length rfl
    (fun position point =>
      (let n := Subdivision.unitCircuitStepCount degree degreeTwo;
        (match quarter with
        | .first => 0
        | .second => n
        | .third => 2 * n + 1
        | .fourth => 3 * n + 2) ≤ position ∧
        position ≤ (match quarter with
        | .first => n + 1
        | .second => 2 * n + 2
        | .third => 3 * n + 3
        | .fourth => 4 * n + 3)) →
      (1 : Rational) ≤ (Quarter.unitCircuitRotation quarter * point).re)
    (fun original originalInside => by
      cases quarter with
      | first => exact Chain.source_rotation_bound .first degree degreeTwo original originalInside
      | second => exact Chain.source_rotation_bound .second degree degreeTwo original originalInside
      | third => exact Chain.source_rotation_bound .third degree degreeTwo original originalInside
      | fourth => exact Chain.source_rotation_bound .fourth degree degreeTwo original originalInside) index

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Frames

end

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs

open Purelib
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter unitCircuitMultiplier)
open Purelib.RootIsolation.Power.Unit.Chain.Basic (UnitChain)
open Purelib.RootIsolation.Power.Unit.Circuit

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {actual : Prepared degree degreeTwo}

/-- Either original adjacent corner position keeps the same closed scalar bounds. -/
private theorem corner_bounds (cut index : Nat) (reading : index = cut ∨ index = cut + 1) :
    cut ≤ index ∧ index ≤ cut + 1 := by
  rcases reading with same | same
  · cases same
    exact ⟨Nat.le_refl _, Nat.le_succ _⟩
  · cases same
    exact ⟨Nat.le_succ _, Nat.le_refl _⟩

/-- Every actual zero-to-upper parameter occurrence has positive original first-quarter real projection.

The retained interval supplies its original bounded source witness. The
actual upper source readback derives the last bound, including either
stationary corner occurrence, before the original scalar estimate is used.
-/
theorem fromZero_upper_parameter_bound
    (upper : SourceOutputs actual (unitCircuitMultiplier .second)) (cache : FromZero upper)
    (point : Canonical) (member : List.Mem point cache.chain.liftParameterVertices) :
    (1 : Rational) ≤ (Quarter.unitCircuitRotation .first * point).re := by
  let n := Subdivision.unitCircuitStepCount degree degreeTwo
  have ends := corner_bounds n upper.occurrence.val (quarter_locations .second upper)
  obtain ⟨position, _later, earlier, reading⟩ := UnitChain.EdgeEntries.Interval.parameter_mem cache point member
  change position.val ≤ upper.occurrence.val at earlier
  have original := actual.frames.chain_source_rotation_bound .first position
    ⟨Nat.zero_le _, earlier.trans ends.2⟩
  exact Eq.mpr (congrArg (fun value : Canonical =>
    (1 : Rational) ≤ (Quarter.unitCircuitRotation .first * value).re) reading) original

/-- Every actual upper-to-midpoint parameter occurrence has positive original second-quarter real projection.

Both actual source-output banks derive their original duplicated corner
bounds. The same retained interval witness remains between those cuts,
so no chosen quarter or endpoint chord replaces the parameter word.
-/
theorem upper_midpoint_parameter_bound
    (upper : SourceOutputs actual (unitCircuitMultiplier .second))
    (middle : SourceOutputs actual (unitCircuitMultiplier .third))
    (ordered : upper.occurrence.val ≤ middle.occurrence.val)
    (cache : UnitChain.EdgeEntries.Interval actual.frames.chain.val actual.frames.chainEntries actual.frames.last
      actual.path.1.edges (actual.frames.chainIndex upper.occurrence)
        (actual.frames.chainIndex middle.occurrence) ordered)
    (point : Canonical) (member : List.Mem point cache.chain.liftParameterVertices) :
    (1 : Rational) ≤ (Quarter.unitCircuitRotation .second * point).re := by
  let n := Subdivision.unitCircuitStepCount degree degreeTwo
  have first := corner_bounds n upper.occurrence.val (quarter_locations .second upper)
  have last := corner_bounds (2 * n + 1) middle.occurrence.val (quarter_locations .third middle)
  obtain ⟨position, later, earlier, reading⟩ := UnitChain.EdgeEntries.Interval.parameter_mem cache point member
  change upper.occurrence.val ≤ position.val at later
  change position.val ≤ middle.occurrence.val at earlier
  have original := actual.frames.chain_source_rotation_bound .second position
    ⟨first.1.trans later, earlier.trans last.2⟩
  exact Eq.mpr (congrArg (fun value : Canonical =>
    (1 : Rational) ≤ (Quarter.unitCircuitRotation .second * value).re) reading) original

/-- Every actual midpoint-to-lower parameter occurrence has positive original third-quarter real projection.

The midpoint and lower readbacks retain their actual finite positions.
The saved interval, all stationary copies and their original source
values pass through the same bounded membership law unchanged.
-/
theorem midpoint_lower_parameter_bound
    (middle : SourceOutputs actual (unitCircuitMultiplier .third))
    (lower : SourceOutputs actual (unitCircuitMultiplier .fourth))
    (ordered : middle.occurrence.val ≤ lower.occurrence.val)
    (cache : UnitChain.EdgeEntries.Interval actual.frames.chain.val actual.frames.chainEntries actual.frames.last
      actual.path.1.edges (actual.frames.chainIndex middle.occurrence)
        (actual.frames.chainIndex lower.occurrence) ordered)
    (point : Canonical) (member : List.Mem point cache.chain.liftParameterVertices) :
    (1 : Rational) ≤ (Quarter.unitCircuitRotation .third * point).re := by
  let n := Subdivision.unitCircuitStepCount degree degreeTwo
  have first := corner_bounds (2 * n + 1) middle.occurrence.val (quarter_locations .third middle)
  have last := corner_bounds (3 * n + 2) lower.occurrence.val (quarter_locations .fourth lower)
  obtain ⟨position, later, earlier, reading⟩ := UnitChain.EdgeEntries.Interval.parameter_mem cache point member
  change middle.occurrence.val ≤ position.val at later
  change position.val ≤ lower.occurrence.val at earlier
  have original := actual.frames.chain_source_rotation_bound .third position
    ⟨first.1.trans later, earlier.trans last.2⟩
  exact Eq.mpr (congrArg (fun value : Canonical =>
    (1 : Rational) ≤ (Quarter.unitCircuitRotation .third * value).re) reading) original

/-- Every actual lower-to-terminal parameter occurrence has positive original fourth-quarter real projection.

The retained suffix supplies either its same later source witness or its
actual finish. The latter uses the original first-zero readback explicitly;
it is not inserted into the original source word as a new occurrence.
-/
theorem toEnd_lower_parameter_bound
    (lower : SourceOutputs actual (unitCircuitMultiplier .fourth)) (cache : ToEnd lower)
    (point : Canonical) (member : List.Mem point cache.chain.liftParameterVertices) :
    (1 : Rational) ≤ (Quarter.unitCircuitRotation .fourth * point).re := by
  let n := Subdivision.unitCircuitStepCount degree degreeTwo
  have first := corner_bounds (3 * n + 2) lower.occurrence.val (quarter_locations .fourth lower)
  rcases UnitChain.EdgeEntries.Suffix.parameter_mem cache point member with atFinish | ⟨position, later, reading⟩
  · have pointRead : point = 1 := atFinish.trans (Point.first_zero degree degreeTwo)
    exact Eq.mpr (congrArg (fun value : Canonical =>
      (1 : Rational) ≤ (Quarter.unitCircuitRotation .fourth * value).re) pointRead) (by decide)
  · change lower.occurrence.val ≤ position.val at later
    have lengthRead : actual.frames.chain.val.sourceVertices.length = 4 * n + 4 :=
      (congrArg List.length (congrArg UnitChain.sourceVertices actual.frames.chain.property)).trans
        (Chain.source_length degree degreeTwo)
    have last : position.val ≤ 4 * n + 3 := by
      have bounded := position.isLt
      omega0
    have original := actual.frames.chain_source_rotation_bound .fourth position ⟨first.1.trans later, last⟩
    exact Eq.mpr (congrArg (fun value : Canonical =>
      (1 : Rational) ≤ (Quarter.unitCircuitRotation .fourth * value).re) reading) original

open Purelib.Geometry.Rational

/-- The original lower-quarter suffix contains a directed edge occurrence.

The retained suffix starts at the fourth-quarter source and ends at the
separately retained terminal one. These distinct exact parameters rule out
an empty original vertex word without changing the suffix or its edges.
-/
theorem toEnd_lower_edges_positive
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (cache : ToEnd lower) :
    0 < (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      cache.chain.liftParameterVertices).length := by
  let start := (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
  have vertexRead := congrArg Sigma.fst (actual.frames.chainEntry_data lower.occurrence)
  have sourceRead : start = Quarter.unitCircuitMultiplier .fourth :=
    (congrArg UnitVertex.value vertexRead).trans lower.parameter_read
  have nonempty : cache.chain.liftParameterVertices ≠ [] := by
    intro empty
    have terminal := UnitChain.liftParameterVertices_terminal cache.chain
    rw [empty] at terminal
    change start = _ at terminal
    have targetRead : start = (1 : Canonical) := terminal.trans (Point.first_zero degree degreeTwo)
    have different : Quarter.unitCircuitMultiplier .fourth ≠ (1 : Canonical) := by decide
    exact different (sourceRead.symm.trans targetRead)
  have positive : 0 < cache.chain.liftParameterVertices.length := List.length_pos_iff.mpr nonempty
  exact positive.trans_eq (Polygon.Chain.edges_length start cache.chain.liftParameterVertices).symm

/-- The first reversed suffix edge starts at the actual separately retained terminal parameter.

The bounded edge position is the final occurrence of the original
directed word. Its terminal is read through the same suffix chain, not
inserted into the original source-occurrence table.
-/
theorem toEnd_reversed_first_parameter {parameter : Canonical}
    (outputs : SourceOutputs actual parameter) (cache : ToEnd outputs)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      cache.chain.liftParameterVertices).length) (first : index.val = 0) :
    ((Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      cache.chain.liftParameterVertices).get index.rev).2 = 1 := by
  let start := (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
  let edges := Polygon.Chain.edges start cache.chain.liftParameterVertices
  have last : index.rev.val + 1 = edges.length := by
    have positive : 0 < edges.length := first ▸ index.isLt
    calc
      index.rev.val + 1 = (edges.length - (index.val + 1)) + 1 := congrArg (· + 1) (Fin.val_rev index)
      _ = (edges.length - 1) + 1 := by rewrite [first]; rfl
      _ = edges.length := Nat.sub_add_cancel (Nat.succ_le_of_lt positive)
  have path := Polygon.Chain.edges_endpoints start cache.chain.liftParameterVertices
  have terminal := UnitChain.liftParameterVertices_terminal cache.chain
  exact (path.get_last index.rev last).trans (terminal.trans (Point.first_zero degree degreeTwo))

/-- The last reversed suffix edge finishes at the actual retained source parameter.

Its reversed position is the first original edge occurrence. The source
vertex and its displayed parameter are read from the same output bank.
-/
theorem toEnd_reversed_last_parameter {parameter : Canonical}
    (outputs : SourceOutputs actual parameter) (cache : ToEnd outputs)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      cache.chain.liftParameterVertices).length)
    (last : index.val + 1 = (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      cache.chain.liftParameterVertices).length) :
    ((Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      cache.chain.liftParameterVertices).get index.rev).1 = parameter := by
  let start := (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
  let edges := Polygon.Chain.edges start cache.chain.liftParameterVertices
  have first : index.rev.val = 0 := by
    calc
      index.rev.val = edges.length - (index.val + 1) := Fin.val_rev index
      _ = edges.length - edges.length := congrArg (edges.length - ·) last
      _ = 0 := Nat.sub_self _
  have path := Polygon.Chain.edges_endpoints start cache.chain.liftParameterVertices
  have vertexRead := congrArg Sigma.fst (actual.frames.chainEntry_data outputs.occurrence)
  have sourceRead : start = parameter := (congrArg UnitVertex.value vertexRead).trans outputs.parameter_read
  exact (path.get_first index.rev first).trans sourceRead

/-- Consecutive reversed reads of one original edge word share their actual directed endpoint. -/
private theorem reversed_parameter_edges_adjacent (first : Canonical) (vertices : List Canonical)
    (index next : Fin (Polygon.Chain.edges first vertices).length) (following : next.val = index.val + 1) :
    ((Polygon.Chain.edges first vertices).get index.rev).1 =
      ((Polygon.Chain.edges first vertices).get next.rev).2 := by
  let edges := Polygon.Chain.edges first vertices
  have reverseFollowing : next.rev.val + 1 = index.rev.val := by
    have bounded := next.isLt
    change next.val < edges.length at bounded
    rewrite [Fin.val_rev, Fin.val_rev]
    omega0
  have inside : next.rev.val + 1 < edges.length := reverseFollowing.symm ▸ index.rev.isLt
  have path := Polygon.Chain.edges_endpoints first vertices
  have adjacent := path.get_adjacent next.rev.val inside
  have nextRead : (⟨next.rev.val + 1, inside⟩ : Fin edges.length) = index.rev := Fin.ext reverseFollowing
  exact (congrArg Prod.fst (congrArg edges.get nextRead)).symm.trans adjacent.symm

/-- Consecutive reversed edges of the retained suffix meet at the same original parameter occurrence.

The two bounded indices remain positions in the original suffix word;
stationary edges and repeated parameter values are not discarded.
-/
theorem toEnd_reversed_adjacent {parameter : Canonical}
    (outputs : SourceOutputs actual parameter) (cache : ToEnd outputs)
    (index next : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      cache.chain.liftParameterVertices).length) (following : next.val = index.val + 1) :
    ((Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      cache.chain.liftParameterVertices).get index.rev).1 =
    ((Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      cache.chain.liftParameterVertices).get next.rev).2 :=
  reversed_parameter_edges_adjacent _ cache.chain.liftParameterVertices index next following

/-- Consecutive reversed edges of an original interval meet at the same retained parameter occurrence. -/
theorem interval_reversed_adjacent
    (first last : Fin actual.frames.chain.val.sourceVertices.length) (ordered : first.val ≤ last.val)
    (cache : UnitChain.EdgeEntries.Interval actual.frames.chain.val actual.frames.chainEntries actual.frames.last
      actual.path.1.edges first last ordered)
    (index next : Fin (Polygon.Chain.edges (actual.frames.chain.val.sourceVertices.get first).value
      cache.chain.liftParameterVertices).length) (following : next.val = index.val + 1) :
    ((Polygon.Chain.edges (actual.frames.chain.val.sourceVertices.get first).value
      cache.chain.liftParameterVertices).get index.rev).1 =
    ((Polygon.Chain.edges (actual.frames.chain.val.sourceVertices.get first).value
      cache.chain.liftParameterVertices).get next.rev).2 :=
  reversed_parameter_edges_adjacent _ cache.chain.liftParameterVertices index next following

/-- Both endpoints of every edge retain a common quadrance bound from their original vertex word. -/
private theorem parameter_edge_norms :
    ∀ (first : Canonical) (vertices : List Canonical),
      normSq first ≤ (1 : Rational) →
      (∀ point, List.Mem point vertices → normSq point ≤ 1) →
      ∀ edge, List.Mem edge (Polygon.Chain.edges first vertices) →
        normSq edge.1 ≤ 1 ∧ normSq edge.2 ≤ 1
  | _, [], _, _, _, member => nomatch member
  | first, next :: remaining, firstBound, bounds, edge, member => by
      rcases Membership.mem_cons.mp member with same | later
      · cases same
        exact ⟨firstBound, bounds next (.head _)⟩
      · exact parameter_edge_norms next remaining (bounds next (.head _))
          (fun point member => bounds point (.tail next member)) edge later

/-- A reversed chord of an original retained interval stays within the unit disk.

The interval's original source witnesses supply both endpoint certificates;
the edge index and the complete retained parameter word are unchanged.
-/
theorem interval_reversed_chord_norm_le
    (first last : Fin actual.frames.chain.val.sourceVertices.length) (ordered : first.val ≤ last.val)
    (cache : UnitChain.EdgeEntries.Interval actual.frames.chain.val actual.frames.chainEntries actual.frames.last
      actual.path.1.edges first last ordered)
    (index : Fin (Polygon.Chain.edges (actual.frames.chain.val.sourceVertices.get first).value
      cache.chain.liftParameterVertices).length)
    {time : Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    let edge := (Polygon.Chain.edges (actual.frames.chain.val.sourceVertices.get first).value
      cache.chain.liftParameterVertices).get index.rev
    normSq (Affine.line edge.2 (edge.1 - edge.2) time) ≤ 1 := by
  let vertex := actual.frames.chain.val.sourceVertices.get first
  let edge := (Polygon.Chain.edges vertex.value cache.chain.liftParameterVertices).get index.rev
  have firstBound : normSq vertex.value ≤ (1 : Rational) :=
    vertex.unit.le
  have bounds : ∀ point, List.Mem point cache.chain.liftParameterVertices →
      normSq point ≤ (1 : Rational) := by
    intro point member
    obtain ⟨position, _, _, reading⟩ := UnitChain.EdgeEntries.Interval.parameter_mem cache point member
    exact ((congrArg normSq reading).trans
      (actual.frames.chain.val.sourceVertices.get position).unit).le
  have endpoints := parameter_edge_norms vertex.value cache.chain.liftParameterVertices firstBound bounds edge
    (List.getElem_mem index.rev.isLt)
  exact Affine.Segment.normSq_line_le_of_endpoint_bounds edge.2 edge.1 endpoints.2 endpoints.1 inside

/-- A reversed chord of a retained terminal suffix stays within the unit disk.

The separately retained terminal point and all original source occurrences
keep their own unit certificates, including repeated corner positions.
-/
theorem toEnd_reversed_chord_norm_le {parameter : Canonical}
    (outputs : SourceOutputs actual parameter) (cache : ToEnd outputs)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      cache.chain.liftParameterVertices).length)
    {time : Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      cache.chain.liftParameterVertices).get index.rev
    normSq (Affine.line edge.2 (edge.1 - edge.2) time) ≤ 1 := by
  let vertex := actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)
  let edge := (Polygon.Chain.edges vertex.value cache.chain.liftParameterVertices).get index.rev
  have bounds : ∀ point, List.Mem point cache.chain.liftParameterVertices →
      normSq point ≤ (1 : Rational) := by
    intro point member
    rcases UnitChain.EdgeEntries.Suffix.parameter_mem cache point member with atFinish | ⟨position, _, reading⟩
    · have same : point = 1 := atFinish.trans (Point.first_zero degree degreeTwo)
      exact ((congrArg normSq same).trans Data.Gaussian.Norm.Basic.normSq_one).le
    · exact ((congrArg normSq reading).trans
        (actual.frames.chain.val.sourceVertices.get position).unit).le
  have endpoints := parameter_edge_norms vertex.value cache.chain.liftParameterVertices vertex.unit.le bounds edge
    (List.getElem_mem index.rev.isLt)
  exact Affine.Segment.normSq_line_le_of_endpoint_bounds edge.2 edge.1 endpoints.2 endpoints.1 inside

/-- Each original parameter edge keeps both endpoint projections from the same complete vertex word. -/
private theorem parameter_edge_projections (rotation : Canonical) :
    ∀ (first : Canonical) (vertices : List Canonical),
      (1 : Rational) ≤ (rotation * first).re →
      (∀ point, List.Mem point vertices → (1 : Rational) ≤ (rotation * point).re) →
      ∀ edge, List.Mem edge (Polygon.Chain.edges first vertices) →
        (1 : Rational) ≤ (rotation * edge.1).re ∧ (1 : Rational) ≤ (rotation * edge.2).re
  | _, [], _, _, _, member => nomatch member
  | first, next :: remaining, firstBound, bounds, edge, member => by
      rcases Membership.mem_cons.mp member with same | later
      · cases same
        exact ⟨firstBound, bounds next (.head _)⟩
      · exact parameter_edge_projections rotation next remaining (bounds next (.head _))
          (fun point member => bounds point (.tail next member)) edge later

/-- A reversed edge chord inherits a common half-plane from its original vertex word. -/
private theorem reversed_parameter_chord_bound (rotation first : Canonical) (vertices : List Canonical)
    (firstBound : (1 : Rational) ≤ (rotation * first).re)
    (bounds : ∀ point, List.Mem point vertices → (1 : Rational) ≤ (rotation * point).re)
    (index : Fin (Polygon.Chain.edges first vertices).length) {time : Rational}
    (inside : 0 ≤ time ∧ time ≤ 1) :
    let edge := (Polygon.Chain.edges first vertices).get index.rev
    (1 : Rational) ≤ (rotation * Affine.line edge.2 (edge.1 - edge.2) time).re := by
  let edge := (Polygon.Chain.edges first vertices).get index.rev
  have endpoints := parameter_edge_projections rotation first vertices firstBound bounds edge
    (List.getElem_mem index.rev.isLt)
  exact Affine.Segment.line_rotated_real_lower rotation edge.2 edge.1 endpoints.2 endpoints.1 inside

/-- A reversed zero-to-upper chord retains the original first-quarter half-plane.

The bounded position reads the original interval's edge in reverse order.
Both endpoint values, including stationary occurrences, come from its
retained parameter word.
-/
theorem fromZero_upper_reversed_chord_bound
    (upper : SourceOutputs actual (unitCircuitMultiplier .second)) (cache : FromZero upper)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex actual.frames.zero)).value
      cache.chain.liftParameterVertices).length)
    {time : Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex actual.frames.zero)).value
      cache.chain.liftParameterVertices).get index.rev
    (1 : Rational) ≤ (Quarter.unitCircuitRotation .first *
      Affine.line edge.2 (edge.1 - edge.2) time).re := by
  let first := (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex actual.frames.zero)).value
  have vertexRead := congrArg Sigma.fst actual.frames.zero_data
  have pointRead : first = 1 := congrArg UnitVertex.value vertexRead
  have firstBound : (1 : Rational) ≤ (Quarter.unitCircuitRotation .first * first).re :=
    Eq.mpr (congrArg (fun point : Canonical =>
      (1 : Rational) ≤ (Quarter.unitCircuitRotation .first * point).re) pointRead) (by decide)
  exact reversed_parameter_chord_bound (Quarter.unitCircuitRotation .first) first
    cache.chain.liftParameterVertices firstBound (fun point member =>
      fromZero_upper_parameter_bound upper cache point member) index inside

/-- A reversed upper-to-midpoint chord retains the original second-quarter half-plane.

The edge and both of its endpoints remain in the same retained interval;
the supplied occurrence order is unchanged by the reversed readback.
-/
theorem upper_midpoint_reversed_chord_bound
    (upper : SourceOutputs actual (unitCircuitMultiplier .second))
    (middle : SourceOutputs actual (unitCircuitMultiplier .third))
    (ordered : upper.occurrence.val ≤ middle.occurrence.val)
    (cache : UnitChain.EdgeEntries.Interval actual.frames.chain.val actual.frames.chainEntries actual.frames.last
      actual.path.1.edges (actual.frames.chainIndex upper.occurrence)
        (actual.frames.chainIndex middle.occurrence) ordered)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex upper.occurrence)).value
      cache.chain.liftParameterVertices).length)
    {time : Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex upper.occurrence)).value
      cache.chain.liftParameterVertices).get index.rev
    (1 : Rational) ≤ (Quarter.unitCircuitRotation .second *
      Affine.line edge.2 (edge.1 - edge.2) time).re := by
  let first := (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex upper.occurrence)).value
  have vertexRead := congrArg Sigma.fst (actual.frames.chainEntry_data upper.occurrence)
  have pointRead : first = unitCircuitMultiplier .second :=
    (congrArg UnitVertex.value vertexRead).trans upper.parameter_read
  have firstBound : (1 : Rational) ≤ (Quarter.unitCircuitRotation .second * first).re :=
    Eq.mpr (congrArg (fun point : Canonical =>
      (1 : Rational) ≤ (Quarter.unitCircuitRotation .second * point).re) pointRead) (by decide)
  exact reversed_parameter_chord_bound (Quarter.unitCircuitRotation .second) first
    cache.chain.liftParameterVertices firstBound (fun point member =>
      upper_midpoint_parameter_bound upper middle ordered cache point member) index inside

/-- A reversed midpoint-to-lower chord retains the original third-quarter half-plane.

The edge and both of its endpoints remain in the same retained interval;
the supplied occurrence order is unchanged by the reversed readback.
-/
theorem midpoint_lower_reversed_chord_bound
    (middle : SourceOutputs actual (unitCircuitMultiplier .third))
    (lower : SourceOutputs actual (unitCircuitMultiplier .fourth))
    (ordered : middle.occurrence.val ≤ lower.occurrence.val)
    (cache : UnitChain.EdgeEntries.Interval actual.frames.chain.val actual.frames.chainEntries actual.frames.last
      actual.path.1.edges (actual.frames.chainIndex middle.occurrence)
        (actual.frames.chainIndex lower.occurrence) ordered)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex middle.occurrence)).value
      cache.chain.liftParameterVertices).length)
    {time : Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex middle.occurrence)).value
      cache.chain.liftParameterVertices).get index.rev
    (1 : Rational) ≤ (Quarter.unitCircuitRotation .third *
      Affine.line edge.2 (edge.1 - edge.2) time).re := by
  let first := (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex middle.occurrence)).value
  have vertexRead := congrArg Sigma.fst (actual.frames.chainEntry_data middle.occurrence)
  have pointRead : first = unitCircuitMultiplier .third :=
    (congrArg UnitVertex.value vertexRead).trans middle.parameter_read
  have firstBound : (1 : Rational) ≤ (Quarter.unitCircuitRotation .third * first).re :=
    Eq.mpr (congrArg (fun point : Canonical =>
      (1 : Rational) ≤ (Quarter.unitCircuitRotation .third * point).re) pointRead) (by decide)
  exact reversed_parameter_chord_bound (Quarter.unitCircuitRotation .third) first
    cache.chain.liftParameterVertices firstBound (fun point member =>
      midpoint_lower_parameter_bound middle lower ordered cache point member) index inside

/-- A chord of the same reversed lower-to-terminal parameter word keeps its original quarter half-plane.

The bounded position reads the complementary original edge through Fin.rev
and swaps its endpoints. Every stationary parameter occurrence is retained.
The first reversed edge starts at the original separately saved terminal;
that endpoint is not inserted into the retained source-occurrence table.
-/
theorem toEnd_lower_reversed_chord_bound
    (lower : SourceOutputs actual (unitCircuitMultiplier .fourth)) (cache : ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      cache.chain.liftParameterVertices).length)
    {time : Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      cache.chain.liftParameterVertices).get index.rev
    (1 : Rational) ≤ (Quarter.unitCircuitRotation .fourth *
      Affine.line edge.2 (edge.1 - edge.2) time).re := by
  let first := (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
  let vertices := cache.chain.liftParameterVertices
  let edge := (Polygon.Chain.edges first vertices).get index.rev
  have vertexRead := congrArg Sigma.fst (actual.frames.chainEntry_data lower.occurrence)
  have pointRead : first = unitCircuitMultiplier .fourth :=
    (congrArg UnitVertex.value vertexRead).trans lower.parameter_read
  have firstBound : (1 : Rational) ≤ (Quarter.unitCircuitRotation .fourth * first).re :=
    Eq.mpr (congrArg (fun point : Canonical =>
      (1 : Rational) ≤ (Quarter.unitCircuitRotation .fourth * point).re) pointRead) (by decide)
  have endpoints := parameter_edge_projections (Quarter.unitCircuitRotation .fourth) first vertices firstBound
    (fun point member => toEnd_lower_parameter_bound lower cache point member) edge
    (List.getElem_mem index.rev.isLt)
  exact Affine.Segment.line_rotated_real_lower
    (Quarter.unitCircuitRotation .fourth) edge.2 edge.1 endpoints.2 endpoints.1 inside
end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs

end
