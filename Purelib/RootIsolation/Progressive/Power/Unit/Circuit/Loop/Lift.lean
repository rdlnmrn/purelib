module

public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Preparation
public import Purelib.RootIsolation.Progressive.Power.PreparedPath.Lift.Endpoints
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Monodromy
import Purelib.RootIsolation.Progressive.Power.Unit.Frame.Preparation
import Purelib.RootIsolation.Progressive.Power.Unit.Vertex.Preparation
import Purelib.RootIsolation.Progressive.Power.Unit.Vertex.Preparation.Comparison
import Purelib.RootIsolation.Progressive.Power.Unit.Frame
import Purelib.RootIsolation.Progressive.Chamber.Path.Transport
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Product
import Purelib.RootIsolation.Power.Unit.Circuit.Chain
import Purelib.RootIsolation.Power.Unit.Circuit.Winding
import Purelib.RootIsolation.Power.Unit.Chain.Winding
import Purelib.Polynomial.Winding.Polygon.Coordinate
import Purelib.Data.Int.Arithmetic
import Purelib.RootIsolation.Power.Unit.Circuit.Vertex
import Purelib.RootIsolation.Power.Unit.Circuit.Point
import Purelib.RootIsolation.Power.Unit.Circuit.Subdivision
import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Algebra.Field.ExplicitField
import Purelib.Geometry.Rational.Polygon.Chain.Edges
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Polynomial.Winding.Polygon.Power
import Purelib.Polynomial.Winding.Polygon.Comparison.Readings
import Purelib.Polynomial.Winding.Polygon.Product.Constant
import Purelib.Polynomial.Winding.Polygon.Comparison
import Purelib.Polynomial.Winding.Edge.Product
import Purelib.Polynomial.Dense.Gaussian.Constants
import Purelib.Polynomial.Dense.Evaluation
import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Lift
import Purelib.Data.Gaussian.Power
import Purelib.Algebra.Semiring.Normalization
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Approximation.Gaussian.Geometric.Reciprocal
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Division.Cancellation

open Purelib.Polynomial.Dense

/-!
# Actual cached circuit-lift endpoint names

The rational endpoint anchor belongs to the same retained robust owner as
its stored geometric root program. Original output comparisons connect
that program to the saved circuit reading; the endpoint is the source
program multiplied by the same saved phase, not the exact rational anchor.
-/

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Unit.Chain.Basic
open Purelib.RootIsolation.Power.Unit.Circuit
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Polynomial.Winding.Polygon
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Power.Coordinate (coordinatePositivePower)

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}

-- Preserve the original large circuit constants while transporting scalar indices.
attribute [local irreducible] Chain.unitCircuitChain Vertex.unitCircuitVertex Point.unitCircuitPoint
  Subdivision.unitCircuitStepCount

/-- The cached reference lift ends at the same original degree occurrence selected by its saved circuit phase.

The proof composes only scalar action readbacks: original chain identity,
canonical circuit reindexing and the saved loop's pointwise agreement. It
asserts no equality between the stored chamber path and the rational lift.
-/
theorem lift_target (actual : Prepared degree degreeTwo) (index : Fin degree.value)
    (lifted : UnitChain.Prepared.Lift actual.path.1 index) :
    lifted.target = actual.phase.permutation.forward index := by
  let vertex := Vertex.unitCircuitVertex .first degree degreeTwo 0
  let originalIndex := Fin.cast (Monodromy.frame_degree degree degreeTwo).symm index
  have sourceIndex : Fin.cast (Frame.robustChamberFrame_degree
      (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo).symm index = originalIndex := Fin.ext rfl
  have chainRead := congrArg (fun chain : UnitChain degree degreeTwo vertex vertex =>
    Fin.cast (Frame.robustChamberFrame_degree (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo)
      (chain.toPath.finalIndex (Fin.cast (Frame.robustChamberFrame_degree
        (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo).symm index))) actual.frames.chain.property
  have canonicalRead : Fin.cast
      (Frame.robustChamberFrame_degree (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo)
      ((Chain.unitCircuitChain degree degreeTwo).toPath.finalIndex
        (Fin.cast (Frame.robustChamberFrame_degree (nonzero_of_normSq_eq_one vertex.unit)
          vertex.unit degree degreeTwo).symm index)) =
        Fin.cast (Monodromy.frame_degree degree degreeTwo)
          ((unitCircuitLoop degree degreeTwo).monodromy.forward originalIndex) := by
    apply Fin.ext
    exact congrArg (fun current => ((unitCircuitLoop degree degreeTwo).monodromy.forward current).val) sourceIndex
  have reindexed : Fin.cast (Monodromy.frame_degree degree degreeTwo)
      ((unitCircuitLoop degree degreeTwo).monodromy.forward originalIndex) =
        (Monodromy.permutation degree degreeTwo).forward index :=
    (Monodromy.permutation_forward degree degreeTwo originalIndex).symm.trans
      (congrArg (Monodromy.permutation degree degreeTwo).forward (Fin.ext rfl))
  exact lifted.target_eq.trans
    (chainRead.trans (canonicalRead.trans (reindexed.trans (actual.phase.permutation_agrees index).symm)))

/-- Transport the same saved forward comparison to an explicitly identified terminal index. -/
private def readingAtTarget (actual : Prepared degree degreeTwo) (index target : Fin degree.value)
    (same : target = actual.phase.permutation.forward index) :
    NamedEquivalent (actual.reading target).name
      (CoherentNamed.mul (actual.reading index) actual.programs.values.value.val).name :=
  (actual.reading_forward index).transport
    (congrArg (fun current : Fin degree.value => (actual.reading current).name) same.symm) rfl

/-- Compose supplied canonical endpoint comparisons over the same two robust output caches. -/
private def outputPhase {vertex : UnitVertex}
    (source terminal reference : UnitVertex.Prepared vertex degree degreeTwo)
    (first last : Fin degree.value)
    (sourceOutput : {value : Geometric.GeometricApproximation // value =
      (reference.canonical.root reference.roots first).geometric})
    (terminalOutput : {value : Geometric.GeometricApproximation // value =
      (reference.canonical.root reference.roots last).geometric})
    (phase : CoherentNamed)
    (action : NamedEquivalent (CoherentNamed.ofApproximation terminalOutput.val.toApproximation).name
      (CoherentNamed.mul (CoherentNamed.ofApproximation sourceOutput.val.toApproximation) phase).name) :
    NamedEquivalent
      (CoherentNamed.ofApproximation (terminal.robustRoots.get last).output.val.toApproximation).name
      (CoherentNamed.mul
        (CoherentNamed.ofApproximation (source.robustRoots.get first).output.val.toApproximation) phase).name := by
  let sourceName := CoherentNamed.ofApproximation (source.robustRoots.get first).output.val.toApproximation
  let sourceReading := CoherentNamed.ofApproximation sourceOutput.val.toApproximation
  have sourceRead := source.output_equivalent reference first sourceOutput
  have terminalRead := terminal.output_equivalent reference last terminalOutput
  exact terminalRead.trans (action.trans
    (Congruence.coherentMul_respects sourceReading sourceName phase phase
      sourceRead.symm (NamedEquivalent.refl _)))

/-- The actual terminal robust-root program agrees with its actual source program multiplied by the saved phase.

Both robust root entries and both canonical outputs are supplied values
from the original saved circuit. Scalar track identities allow their two
comparison operations to keep the actual caches even if the independent
preparations differ. The rational owner anchors are never named as roots.
-/
def lift_output_phase (actual : Prepared degree degreeTwo) (index : Fin degree.value)
    (lifted : UnitChain.Prepared.Lift actual.path.1 index) :
    NamedEquivalent
      (CoherentNamed.ofApproximation
        (actual.frames.last.robustRoots.get lifted.target).output.val.toApproximation).name
      (CoherentNamed.mul (CoherentNamed.ofApproximation
        ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
          actual.frames.last).robustRoots.get index).output.val.toApproximation)
        actual.programs.values.value.val).name :=
  outputPhase
    (UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries actual.frames.last)
    actual.frames.last actual.frames.first index lifted.target
    (actual.programs.products.first.canonical.get index).output
    (actual.programs.products.first.canonical.get lifted.target).output
    actual.programs.values.value.val
    (readingAtTarget actual index lifted.target (actual.lift_target index lifted))

/-- Finite powers of the same cached endpoint outputs retain the corresponding original circuit-phase power.

The original source and terminal programs remain distinct supplied values.
This is an operational endpoint comparison; raising rational polygon
vertices and silently replacing the powered edges by chords is not asserted.
-/
def lift_output_power (actual : Prepared degree degreeTwo) (index : Fin degree.value)
    (lifted : UnitChain.Prepared.Lift actual.path.1 index) (count : Nat) :
    NamedEquivalent
      (Coherent.Power.namedPower (CoherentNamed.ofApproximation
        (actual.frames.last.robustRoots.get lifted.target).output.val.toApproximation) count).name
      (CoherentNamed.mul (Coherent.Power.namedPower (CoherentNamed.ofApproximation
        ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
          actual.frames.last).robustRoots.get index).output.val.toApproximation) count)
        (Coherent.Power.namedPower actual.programs.values.value.val count)).name := by
  let source := CoherentNamed.ofApproximation
    ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
      actual.frames.last).robustRoots.get index).output.val.toApproximation
  let terminal := CoherentNamed.ofApproximation
    (actual.frames.last.robustRoots.get lifted.target).output.val.toApproximation
  let phase := actual.programs.values.value.val
  exact (Coherent.Power.namedPower_respects terminal (CoherentNamed.mul source phase)
    (actual.lift_output_phase index lifted) count).trans (Coherent.Power.namedPower_mul source phase count)

/-- Every reading of the same retained source root has the original positive quarter quadrance floor.

The source connector already proves this floor along its whole affine
segment. Evaluating its scalar readback at zero keeps the actual source
program and its own requested stage, without naming the rational anchor as a root.
-/
theorem source_lower (actual : Prepared degree degreeTwo) (index : Fin degree.value)
    (lifted : UnitChain.Prepared.Lift actual.path.1 index) (stage : Nat) :
    (1 / 4 : Fraction.Rational) ≤ normSq
      (((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
        actual.frames.last).robustRoots.get index).output.val.sample stage) := by
  have atZero := (lifted.source_join stage).2 0 ⟨Fraction.Order.Basic.le_refl 0, by decide⟩
  exact Eq.mp (congrArg (fun value : Canonical => (1 / 4 : Fraction.Rational) ≤ normSq value)
    (Affine.line_zero _ _)) atZero

/-- The actual quotient and its finite named power over one retained nonzero source output.

The original source supplies its candidate-apartness value. The stored
quotient is exactly the terminal output divided by that source's original
apartification, and the second program is its actual finite named power.
Both operational comparisons keep these programs and the same circuit phase.
-/
@[expose] def NormalizedOutput (actual : Prepared degree degreeTwo) (index : Fin degree.value)
    (lifted : UnitChain.Prepared.Lift actual.path.1 index) (count : Nat) :=
  let source := ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
    actual.frames.last).robustRoots.get index).output.val
  let terminal := CoherentNamed.ofApproximation
    (actual.frames.last.robustRoots.get lifted.target).output.val.toApproximation
  (possible : Process.Apart.Possible.PossibleApart
    (CoherentNamed.ofApproximation source.toApproximation).name.process) ×
      (quotient : {value : CoherentNamed // value = CoherentNamed.div terminal (source.prepared possible)
        (source.preparedApart possible)}) ×
          (power : {value : CoherentNamed // value = Coherent.Power.namedPower quotient.val count}) ×
            NamedEquivalent quotient.val.name actual.programs.values.value.val.name ×
              NamedEquivalent power.val.name (Coherent.Power.namedPower actual.programs.values.value.val count).name

/-- Normalize the actual terminal root by its same nonzero source and retain the displayed finite power once.

The source's original quarter floor constructs its apartification without
another root preparation. Division cancellation composes the saved endpoint
phase law with that same denominator; all programs precede any comparison request.
-/
def prepareNormalizedOutput (actual : Prepared degree degreeTwo) (index : Fin degree.value)
    (lifted : UnitChain.Prepared.Lift actual.path.1 index) (count : Nat) :
    NormalizedOutput actual index lifted count := by
  let source := ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
    actual.frames.last).robustRoots.get index).output.val
  let sourceName := CoherentNamed.ofApproximation source.toApproximation
  let terminal := CoherentNamed.ofApproximation
    (actual.frames.last.robustRoots.get lifted.target).output.val.toApproximation
  let phase := actual.programs.values.value.val
  let possible := source.possibleApart (1 / 4) (by decide) (actual.source_lower index lifted)
  let denominator := source.prepared possible
  let apart := source.preparedApart possible
  let quotient := CoherentNamed.div terminal denominator apart
  let powered := Coherent.Power.namedPower quotient count
  have sourceRead : NamedEquivalent sourceName.name denominator.name := source.preparedEquivalent possible
  have products : NamedEquivalent (CoherentNamed.mul quotient denominator).name
      (CoherentNamed.mul phase denominator).name :=
    (Division.Cancellation.coherentDiv_mul_cancel terminal denominator apart).trans
      ((actual.lift_output_phase index lifted).trans
        ((Congruence.coherentMul_respects sourceName denominator phase phase sourceRead (NamedEquivalent.refl _)).trans
          (Laws.coherentMul_comm denominator phase)))
  have normalized : NamedEquivalent quotient.name phase.name :=
    Division.Cancellation.coherentMul_cancel_right denominator quotient phase apart products
  have powerRead : NamedEquivalent powered.name (Coherent.Power.namedPower phase count).name :=
    Coherent.Power.namedPower_respects quotient phase normalized count
  exact ⟨possible, ⟨quotient, rfl⟩, ⟨powered, rfl⟩, normalized, powerRead⟩

namespace NormalizedOutput

variable {actual : Prepared degree degreeTwo} {index : Fin degree.value}
  {lifted : UnitChain.Prepared.Lift actual.path.1 index} {count : Nat}

/-- Read the same retained original terminal-by-source quotient program. -/
@[expose] def quotient (saved : NormalizedOutput actual index lifted count) : CoherentNamed := saved.2.1.val

/-- Read the same finite named power retained before later requests. -/
@[expose] def power (saved : NormalizedOutput actual index lifted count) : CoherentNamed := saved.2.2.1.val

/-- The retained quotient agrees with the original saved circuit-phase program. -/
def equivalent (saved : NormalizedOutput actual index lifted count) :
    NamedEquivalent saved.quotient.name actual.programs.values.value.val.name := saved.2.2.2.1

/-- The retained finite power agrees with the corresponding original saved circuit-phase power. -/
def power_equivalent (saved : NormalizedOutput actual index lifted count) :
    NamedEquivalent saved.power.name (Coherent.Power.namedPower actual.programs.values.value.val count).name :=
  saved.2.2.2.2

/-- Decode the independent original source and terminal stages of the supplied quotient's actual observation.

The retained quotient and its identity are forwarded to the geometric
clock decoder. No root, apartification or quotient program is prepared.
-/
def clocks (saved : NormalizedOutput actual index lifted count) (stage : Nat) : Nat × Nat :=
  let source := ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
    actual.frames.last).robustRoots.get index).output.val
  let terminal := (actual.frames.last.robustRoots.get lifted.target).output.val
  source.preparedQuotientClocks terminal saved.1 saved.2.1 stage

/-- The decoded source reading is nonzero in its same original robust owner. -/
theorem source_nonzero (saved : NormalizedOutput actual index lifted count) (stage : Nat) :
    ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
      actual.frames.last).robustRoots.get index).output.val.sample (saved.clocks stage).1 ≠ 0 :=
  ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
    actual.frames.last).robustRoots.get index).output.val.sample_nonzero saved.1 (saved.clocks stage).1

/-- The actual quotient reading is the terminal reading scaled by its own decoded source reference inverse.

The two original stream indices come from that quotient's paired state.
Neither is silently replaced by the quotient observation index.
-/
theorem quotient_sample (saved : NormalizedOutput actual index lifted count) (stage : Nat) :
    (Sampling.approximation saved.quotient.name).sample stage =
      (actual.frames.last.robustRoots.get lifted.target).output.val.sample (saved.clocks stage).2 *
        (((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
          actual.frames.last).robustRoots.get index).output.val.sample (saved.clocks stage).1)⁻¹ := by
  let source := ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
    actual.frames.last).robustRoots.get index).output.val
  let terminal := (actual.frames.last.robustRoots.get lifted.target).output.val
  exact (source.preparedQuotientClocks_sample terminal saved.1 saved.2.1 stage).trans
    (Algebra.Field.ExplicitField.div_eq_mul_inv _ _)

/-- The same decoded source reference normalizes the first connector's initial endpoint to one. -/
theorem source_normalized (saved : NormalizedOutput actual index lifted count) (stage : Nat) :
    let reference := ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
      actual.frames.last).robustRoots.get index).output.val.sample (saved.clocks stage).1
    reference * reference⁻¹ = 1 :=
  Gaussian.Basic.Canonical.mul_inv_cancel _ (saved.source_nonzero stage)

/-- The original source connector keeps its paid floor after scaling by the decoded source reference.

The connector uses the actual source stage of the quotient observation.
Its direction runs from that source reading to the cached lift base.
-/
theorem source_join_scaled (saved : NormalizedOutput actual index lifted count) (stage : Nat)
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    let reference := ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
      actual.frames.last).robustRoots.get index).output.val.sample (saved.clocks stage).1
    (1 / 4 : Fraction.Rational) / normSq reference ≤ normSq
      (Affine.line (reference * reference⁻¹) (lifted.base * reference⁻¹ - reference * reference⁻¹) time) := by
  let reference := ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
    actual.frames.last).robustRoots.get index).output.val.sample (saved.clocks stage).1
  exact Affine.Segment.normSq_line_mul_inv_lower reference lifted.base reference (saved.source_nonzero stage)
    time (1 / 4) ((lifted.source_join (saved.clocks stage).1).2 time inside)

/-- The original terminal connector keeps its paid floor with the same source reference and independent terminal stage.

The scaled connector starts at the actual cached lift endpoint and ends
at the same terminal reading which appears in quotient_sample.
-/
theorem terminal_join_scaled (saved : NormalizedOutput actual index lifted count) (stage : Nat)
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    let reference := ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
      actual.frames.last).robustRoots.get index).output.val.sample (saved.clocks stage).1
    let endpoint := Polygon.Chain.terminal lifted.base lifted.vertices
    let terminal := (actual.frames.last.robustRoots.get lifted.target).output.val.sample (saved.clocks stage).2
    (1 / 4 : Fraction.Rational) / normSq reference ≤ normSq
      (Affine.line (endpoint * reference⁻¹) (terminal * reference⁻¹ - endpoint * reference⁻¹) time) := by
  let reference := ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
    actual.frames.last).robustRoots.get index).output.val.sample (saved.clocks stage).1
  exact Affine.Segment.normSq_line_mul_inv_lower (Polygon.Chain.terminal lifted.base lifted.vertices)
    ((actual.frames.last.robustRoots.get lifted.target).output.val.sample (saved.clocks stage).2)
    reference (saved.source_nonzero stage) time (1 / 4)
    ((lifted.terminal_join (saved.clocks stage).2).2 time inside)

/-- The scaled terminal connector ends at that same actual quotient observation.

Its independent terminal stage and the single decoded source reference
are the ones retained in the original quotient's paired process state.
-/
theorem terminal_normalized (saved : NormalizedOutput actual index lifted count) (stage : Nat) :
    let reference := ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
      actual.frames.last).robustRoots.get index).output.val.sample (saved.clocks stage).1
    let endpoint := Polygon.Chain.terminal lifted.base lifted.vertices
    let terminal := (actual.frames.last.robustRoots.get lifted.target).output.val.sample (saved.clocks stage).2
    Affine.line (endpoint * reference⁻¹) (terminal * reference⁻¹ - endpoint * reference⁻¹) 1 =
      (Sampling.approximation saved.quotient.name).sample stage :=
  (Affine.line_one _ _).trans (saved.quotient_sample stage).symm

/-- Every same signed raw lift-edge occurrence keeps its quarter floor under the identical source scaling.

The membership and unit time refer to the original affine edge. No edge
is replaced by a chord between powered or otherwise transformed vertices.
-/
theorem coordinate_lower_scaled (saved : NormalizedOutput actual index lifted count) (stage : Nat)
    (edge : Canonical × Canonical) (member : List.Mem edge (Polygon.Chain.edges lifted.base lifted.vertices))
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    let reference := ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
      actual.frames.last).robustRoots.get index).output.val.sample (saved.clocks stage).1
    (1 / 4 : Fraction.Rational) / normSq reference ≤ normSq
      (Affine.line (edge.1 * reference⁻¹) (edge.2 * reference⁻¹ - edge.1 * reference⁻¹) time) := by
  let reference := ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
    actual.frames.last).robustRoots.get index).output.val.sample (saved.clocks stage).1
  exact Affine.Segment.normSq_line_mul_inv_lower edge.1 edge.2 reference (saved.source_nonzero stage)
    time (1 / 4) (lifted.coordinate_lower edge member inside)

set_option genInjectivity false in
/-- One actual normalized open reference chain at a retained quotient observation.

The original source and terminal streams, their independent decoded
clocks and both scalar readings are retained values. Its one stored vertex
list includes both connectors and every original lift occurrence, scaled
by the same source reference inverse. The last field retains its positive
uniform coordinate floor; no closure or winding value is assumed.
-/
structure ReferenceChain (saved : NormalizedOutput actual index lifted count) (stage : Nat) : Type where
  /-- The retained original source stream and its loop-preparation identity. -/
  sourceData : {value : Geometric.GeometricApproximation // value =
    ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
      actual.frames.last).robustRoots.get index).output.val}
  /-- The retained original terminal stream and its lift-target identity. -/
  terminalData : {value : Geometric.GeometricApproximation //
    value = (actual.frames.last.robustRoots.get lifted.target).output.val}
  /-- The retained pair of independent source and terminal clocks. -/
  observedData : {value : Nat × Nat // value = saved.clocks stage}
  /-- The actual nonzero source observation used as the common reference. -/
  referenceData : {value : Canonical // value = sourceData.val.sample observedData.val.1}
  /-- The actual terminal observation used for the final connector. -/
  finishData : {value : Canonical // value = terminalData.val.sample observedData.val.2}
  /-- The stored complete normalized open target list. -/
  verticesData : {value : List Canonical // value =
    (lifted.base :: (lifted.vertices ++ [finishData.val])).map (fun point => point * referenceData.val⁻¹)}
  /-- The retained positive coordinate floor for every actual normalized edge. -/
  floorData : {value : Fraction.Rational // value = (1 / 4 : Fraction.Rational) / normSq referenceData.val ∧ 0 < value}

/-- Dividing the positive quarter floor by a nonzero reference quadrance stays positive. -/
private theorem quarter_div_normSq_pos (reference : Canonical) (nonzero : reference ≠ 0) :
    0 < (1 / 4 : Fraction.Rational) / normSq reference :=
  Fraction.Order.Field.div_pos_direct (by decide) (Gaussian.Norm.Basic.normSq_pos nonzero)

/-- Scale the raw lift word once using a single hoisted reference inverse. -/
private def scaleReferenceVertices (base : Canonical) (rawVertices : List Canonical)
    (finish reference : Canonical) :
    {value : List Canonical //
      value = (base :: (rawVertices ++ [finish])).map (fun point => point * reference⁻¹)} :=
  let inverse := reference⁻¹
  ⟨(base :: (rawVertices ++ [finish])).map (fun point => point * inverse), rfl⟩

/-- Retain the positive quarter-over-quadrance floor from one nonzero reference reading. -/
private def makeReferenceFloor (reference : Canonical) (nonzero : reference ≠ 0) :
    {value : Fraction.Rational // value = (1 / 4 : Fraction.Rational) / normSq reference ∧ 0 < value} :=
  let floor := (1 / 4 : Fraction.Rational) / normSq reference
  ⟨floor, rfl, quarter_div_normSq_pos reference nonzero⟩

section

attribute [local irreducible] Frames.first Frames.chainEntries UnitChain.startPreparation NormalizedOutput.clocks

set_option cleanup.letToHave false in
/-- Materialize the same normalized open vertex word once from the actual loop, lift and quotient caches.

The source and terminal clocks are decoded once. The two actual readings,
the reference inverse and the positive coordinate floor precede the list
map, whose callback captures only that one scalar inverse.
-/
def prepareReferenceChain (actual : Prepared degree degreeTwo) (index : Fin degree.value)
    (lifted : UnitChain.Prepared.Lift actual.path.1 index) (count : Nat)
    (saved : NormalizedOutput actual index lifted count) (stage : Nat) : ReferenceChain saved stage :=
  let source := ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
    actual.frames.last).robustRoots.get index).output.val
  let terminal := (actual.frames.last.robustRoots.get lifted.target).output.val
  let observed := saved.clocks stage
  let reference := source.sample observed.1
  let finish := terminal.sample observed.2
  ⟨⟨source, rfl⟩, ⟨terminal, rfl⟩, ⟨observed, rfl⟩, ⟨reference, rfl⟩, ⟨finish, rfl⟩,
    scaleReferenceVertices lifted.base lifted.vertices finish reference,
    makeReferenceFloor reference (saved.source_nonzero stage)⟩

end

namespace ReferenceChain

open Purelib.Polynomial
open Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.Prepared

variable {saved : NormalizedOutput actual index lifted count} {stage : Nat}

/-- Read the same retained original source stream. -/
@[expose] def source (chain : ReferenceChain saved stage) : Geometric.GeometricApproximation := chain.sourceData.val

/-- Read the same retained original terminal stream. -/
@[expose] def terminal (chain : ReferenceChain saved stage) : Geometric.GeometricApproximation := chain.terminalData.val

/-- Read the one retained pair of independent source and terminal clocks. -/
@[expose] def clocks (chain : ReferenceChain saved stage) : Nat × Nat := chain.observedData.val

/-- Read the actual nonzero source observation used as the common reference. -/
@[expose] def reference (chain : ReferenceChain saved stage) : Canonical := chain.referenceData.val

/-- Read the actual terminal observation used for the final connector. -/
@[expose] def finish (chain : ReferenceChain saved stage) : Canonical := chain.finishData.val

/-- Read the stored complete normalized open target list. -/
@[expose] def vertices (chain : ReferenceChain saved stage) : List Canonical := chain.verticesData.val

/-- Read the retained positive coordinate floor for every actual normalized edge. -/
@[expose] def floor (chain : ReferenceChain saved stage) : Fraction.Rational := chain.floorData.val

/-- The stored source is the original source output of the supplied loop preparation. -/
theorem source_eq (chain : ReferenceChain saved stage) : chain.source =
    ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
      actual.frames.last).robustRoots.get index).output.val := chain.sourceData.property

/-- The stored terminal stream is the original output at the retained lift target. -/
theorem terminal_eq (chain : ReferenceChain saved stage) : chain.terminal =
    (actual.frames.last.robustRoots.get lifted.target).output.val := chain.terminalData.property

/-- The stored clocks are the actual quotient observation's decoded pair. -/
theorem clocks_eq (chain : ReferenceChain saved stage) : chain.clocks = NormalizedOutput.clocks saved stage :=
  chain.observedData.property

/-- The reference is exactly the source reading at its same decoded original clock. -/
theorem reference_read (chain : ReferenceChain saved stage) : chain.reference =
    ((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
      actual.frames.last).robustRoots.get index).output.val.sample (NormalizedOutput.clocks saved stage).1 :=
  chain.referenceData.property.trans
    (congrArg₂ (fun input : Geometric.GeometricApproximation => fun observed : Nat × Nat => input.sample observed.1)
      chain.source_eq chain.clocks_eq)

/-- The final reading is exactly the terminal sample at its independent decoded clock. -/
theorem finish_read (chain : ReferenceChain saved stage) : chain.finish =
    (actual.frames.last.robustRoots.get lifted.target).output.val.sample (NormalizedOutput.clocks saved stage).2 :=
  chain.finishData.property.trans
    (congrArg₂ (fun input : Geometric.GeometricApproximation => fun observed : Nat × Nat => input.sample observed.2)
      chain.terminal_eq chain.clocks_eq)

/-- The retained target list is the same full raw lift with both connectors, scaled by its one actual reference. -/
theorem vertices_eq (chain : ReferenceChain saved stage) : chain.vertices =
    (lifted.base :: ((Lift.vertices lifted) ++ [chain.finish])).map (fun point => point * chain.reference⁻¹) :=
  chain.verticesData.property

/-- The retained coordinate floor is the original quarter floor divided by the actual reference quadrance. -/
theorem floor_eq (chain : ReferenceChain saved stage) : chain.floor =
    (1 / 4 : Fraction.Rational) / normSq chain.reference := chain.floorData.property.1

/-- The stored coordinate floor is strictly positive. -/
theorem floor_positive (chain : ReferenceChain saved stage) : 0 < chain.floor :=
  chain.floorData.property.2

/-- The retained reference is nonzero by the original source's paid all-stage bound. -/
theorem reference_nonzero (chain : ReferenceChain saved stage) : chain.reference ≠ 0 :=
  fun zero => saved.source_nonzero stage (chain.reference_read.symm.trans zero)

/-- The normalized initial source coordinate is exactly one. -/
theorem start_one (chain : ReferenceChain saved stage) : chain.reference * chain.reference⁻¹ = 1 :=
  Eq.mpr (congrArg (fun reference : Canonical => reference * reference⁻¹ = 1) chain.reference_read)
    (saved.source_normalized stage)

/-- The normalized open chain retains every original directed edge occurrence and both connector edges. -/
theorem edges_eq (chain : ReferenceChain saved stage) :
    Polygon.Chain.edges 1 chain.vertices =
      (Polygon.Chain.edges chain.reference (lifted.base :: ((Lift.vertices lifted) ++ [chain.finish]))).map
        (fun edge => (edge.1 * chain.reference⁻¹, edge.2 * chain.reference⁻¹)) :=
  (congrArg₂ Polygon.Chain.edges chain.start_one.symm chain.vertices_eq).trans
    (Polygon.Chain.edges_map (fun point => point * chain.reference⁻¹) chain.reference
      (lifted.base :: ((Lift.vertices lifted) ++ [chain.finish])))

/-- The normalized terminal is the actual quotient sample at the original observation stage. -/
theorem endpoint (chain : ReferenceChain saved stage) :
    Polygon.Chain.terminal 1 chain.vertices = (Sampling.approximation saved.quotient.name).sample stage := by
  let read := fun point : Canonical => point * chain.reference⁻¹
  have rawEnd : Polygon.Chain.terminal chain.reference
      (lifted.base :: ((Lift.vertices lifted) ++ [chain.finish])) = chain.finish :=
    Polygon.Chain.terminal_append_singleton lifted.base chain.finish (Lift.vertices lifted)
  have mapped := (Polygon.Chain.terminal_map read chain.reference
    (lifted.base :: ((Lift.vertices lifted) ++ [chain.finish]))).trans (congrArg read rawEnd)
  have retained := (congrArg₂ Polygon.Chain.terminal chain.start_one.symm chain.vertices_eq).trans mapped
  have original : (Sampling.approximation saved.quotient.name).sample stage =
      (actual.frames.last.robustRoots.get lifted.target).output.val.sample (NormalizedOutput.clocks saved stage).2 *
        (((UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
          actual.frames.last).robustRoots.get index).output.val.sample (NormalizedOutput.clocks saved stage).1)⁻¹ :=
    (saved.terminal_normalized stage).symm.trans (Affine.line_one _ _)
  have actual : (Sampling.approximation saved.quotient.name).sample stage = chain.finish * chain.reference⁻¹ :=
    original.trans (congrArg₂ (fun last reference : Canonical => last * reference⁻¹)
      chain.finish_read.symm chain.reference_read.symm)
  exact retained.trans actual.symm

/-- Mapped connector and middle-edge bounds give the same scaled floor on every actual edge occurrence.

All endpoints, the middle word and both coordinate bounds are scalar
arguments. Mapping membership recovers the original occurrence before
its bound is scaled by the fixed nonzero reference.
-/
private theorem scaledConnectorLower (reference base finish : Canonical) (vertices normalized : List Canonical)
    (rawFloor floor : Fraction.Rational) (nonzero : reference ≠ 0)
    (edgesRead : Polygon.Chain.edges 1 normalized =
      (Polygon.Chain.edges reference (base :: (vertices ++ [finish]))).map
        (fun edge : Canonical × Canonical => (edge.1 * reference⁻¹, edge.2 * reference⁻¹)))
    (floorRead : floor = rawFloor / normSq reference)
    (sourceLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      rawFloor ≤ normSq (Affine.line reference (base - reference) time))
    (middleLower : ∀ edge, List.Mem edge (Polygon.Chain.edges base vertices) →
      ∀ time, 0 ≤ time ∧ time ≤ 1 →
        rawFloor ≤ normSq (Affine.line edge.1 (edge.2 - edge.1) time))
    (terminalLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      rawFloor ≤ normSq (Affine.line (Polygon.Chain.terminal base vertices)
        (finish - Polygon.Chain.terminal base vertices) time))
    (edge : Canonical × Canonical) (member : List.Mem edge (Polygon.Chain.edges 1 normalized))
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    floor ≤ normSq (Affine.line edge.1 (edge.2 - edge.1) time) := by
  have mappedMember := Eq.mp (congrArg (List.Mem edge) edgesRead) member
  rcases (Data.List.Map.mem_map).mp mappedMember with ⟨raw, rawMember, same⟩
  have word : Polygon.Chain.edges reference (base :: (vertices ++ [finish])) =
      (reference, base) :: (Polygon.Chain.edges base vertices ++
        [(Polygon.Chain.terminal base vertices, finish)]) :=
    congrArg (List.cons (reference, base)) (Polygon.Chain.edges_append base vertices [finish])
  have rawLower : rawFloor ≤ normSq (Affine.line raw.1 (raw.2 - raw.1) time) := by
    have decoded := Eq.mp (congrArg (List.Mem raw) word) rawMember
    cases decoded with
    | head => exact sourceLower time inside
    | tail _ tail =>
        cases (Data.List.Membership.mem_append).mp tail with
        | inl original => exact middleLower raw original time inside
        | inr final =>
            have terminalRead := (Data.List.Membership.mem_singleton).mp final
            cases terminalRead
            exact terminalLower time inside
  have scaled := Affine.Segment.normSq_line_mul_inv_lower raw.1 raw.2 reference
    nonzero time rawFloor rawLower
  have originalFloor := Eq.mpr (congrArg (fun value : Fraction.Rational => value ≤ normSq
    (Affine.line (raw.1 * reference⁻¹) (raw.2 * reference⁻¹ - raw.1 * reference⁻¹) time)) floorRead) scaled
  have reading := congrArg (fun actualEdge : Canonical × Canonical =>
    normSq (Affine.line actualEdge.1 (actualEdge.2 - actualEdge.1) time)) same
  exact originalFloor.trans_eq reading

/-- Every edge of the actual normalized open word has its retained positive coordinate floor.

Mapping membership recovers an original occurrence. That occurrence is
one of the two original connector segments or an edge of the same saved
raw lift. Their actual independent stages and shared reference are kept.
-/
theorem coordinate_lower (chain : ReferenceChain saved stage) (edge : Canonical × Canonical)
    (member : List.Mem edge (Polygon.Chain.edges 1 chain.vertices))
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    chain.floor ≤ normSq (Affine.line edge.1 (edge.2 - edge.1) time) :=
  scaledConnectorLower chain.reference lifted.base chain.finish (Lift.vertices lifted) chain.vertices
    (1 / 4) chain.floor chain.reference_nonzero chain.edges_eq chain.floor_eq
    (fun time inside => Eq.mpr (congrArg (fun reference : Canonical => (1 / 4 : Fraction.Rational) ≤
      normSq (Affine.line reference (lifted.base - reference) time)) chain.reference_read)
        ((lifted.source_join (NormalizedOutput.clocks saved stage).1).2 time inside))
    (fun edge member _time inside => Lift.coordinate_lower lifted edge member inside)
    (fun time inside => Eq.mpr (congrArg (fun last : Canonical => (1 / 4 : Fraction.Rational) ≤
      normSq (Affine.line (Polygon.Chain.terminal lifted.base (Lift.vertices lifted))
        (last - Polygon.Chain.terminal lifted.base (Lift.vertices lifted)) time)) chain.finish_read)
          ((lifted.terminal_join (NormalizedOutput.clocks saved stage).2).2 time inside))
    edge member time inside

/-- Every positive coordinate power winds along the same actual normalized affine chain with its open endpoint terms.

The retained floor constructs the original finite power-product formulas
on all actual edges. Polynomial evaluation stays on those affine edges;
the theorem does not replace them with chords between powered vertices.
-/
theorem power_winding (chain : ReferenceChain saved stage) (exponent : Nat) :
    Winding.Polygon.Basic.chainRaw (coordinatePositivePower exponent) 1 chain.vertices =
      ((exponent + 1 : Nat) : Int) * Winding.Polygon.Basic.chainRaw coordinatePolynomial 1 chain.vertices -
        Winding.Polygon.Power.vertexPowerCorrection2 exponent 1 +
          Winding.Polygon.Power.vertexPowerCorrection2 exponent (Polygon.Chain.terminal 1 chain.vertices) :=
  Winding.Polygon.Power.chainRaw_coordinatePositivePower 1 chain.vertices chain.floor chain.floor_positive
    (fun edge member time inside => chain.coordinate_lower edge member time inside) exponent

/-- The two observed connectors extend the same cached lift homotopy in their actual occurrence order.

The source and terminal readings use the original independent quotient
clocks. Two stationary target occurrences record those connectors, so the
parameter word retains its original synchronization and multiplicity.
-/
theorem raw_homotopy (chain : ReferenceChain saved stage) :
    Comparison.ChainHomotopyFormula (coordinatePositivePower (degree.value - 1)) coordinatePolynomial
      chain.reference (lifted.base :: ((Lift.vertices lifted) ++ [chain.finish]))
      (Vertex.unitCircuitVertex .first degree degreeTwo 0).value
      ((Vertex.unitCircuitVertex .first degree degreeTwo 0).value ::
        (actual.frames.chain.val.liftParameterVertices ++
          [(Vertex.unitCircuitVertex .first degree degreeTwo 0).value])) := by
  let vertex := (Vertex.unitCircuitVertex .first degree degreeTwo 0).value
  have initial : Comparison.SegmentHomotopyFormula (coordinatePositivePower (degree.value - 1))
      coordinatePolynomial chain.reference lifted.base vertex vertex :=
    Eq.mpr (congrArg (fun reference : Canonical => Comparison.SegmentHomotopyFormula
      (coordinatePositivePower (degree.value - 1)) coordinatePolynomial reference lifted.base vertex vertex)
        chain.reference_read)
      (lifted.source_join (NormalizedOutput.clocks saved stage).1).1
  have final : Comparison.SegmentHomotopyFormula (coordinatePositivePower (degree.value - 1))
      coordinatePolynomial (Polygon.Chain.terminal lifted.base (Lift.vertices lifted)) chain.finish vertex vertex :=
    Eq.mpr (congrArg (fun finish : Canonical => Comparison.SegmentHomotopyFormula
      (coordinatePositivePower (degree.value - 1)) coordinatePolynomial
        (Polygon.Chain.terminal lifted.base (Lift.vertices lifted)) finish vertex vertex) chain.finish_read)
      (lifted.terminal_join (NormalizedOutput.clocks saved stage).2).1
  have parameterEndpoint := actual.frames.chain.val.liftParameterVertices_terminal
  have tail : Comparison.ChainHomotopyFormula (coordinatePositivePower (degree.value - 1)) coordinatePolynomial
      (Polygon.Chain.terminal lifted.base (Lift.vertices lifted)) [chain.finish]
      (Polygon.Chain.terminal vertex actual.frames.chain.val.liftParameterVertices) [vertex] :=
    Eq.mpr (congrArg (fun target : Canonical => Comparison.ChainHomotopyFormula
      (coordinatePositivePower (degree.value - 1)) coordinatePolynomial
        (Polygon.Chain.terminal lifted.base (Lift.vertices lifted)) [chain.finish] target [vertex]) parameterEndpoint)
      (.cons final (.nil chain.finish vertex))
  exact .cons initial ((Lift.homotopy lifted).append tail)

/-- Multiplying a normalized point's power by the actual reference power restores the original point's power. -/
private theorem normalizedPower (reference point : Canonical) (nonzero : reference ≠ 0) (exponent : Nat) :
    (point * reference⁻¹) ^ exponent * reference ^ exponent = point ^ exponent := by
  calc
    (point * reference⁻¹) ^ exponent * reference ^ exponent =
        ((point * reference⁻¹) * reference) ^ exponent :=
      (Algebra.Semiring.Normalization.product_pow _ _ _).symm
    _ = point ^ exponent := congrArg (fun value : Canonical => value ^ exponent) (by
      rewrite [Gaussian.Basic.mul_assoc, Gaussian.Basic.Canonical.inv_mul_cancel reference nonzero,
        Gaussian.Basic.mul_one]
      rfl)

/-- The same raw point's normalized m-power retains the finite inverse reference-power factor.

The reference is the actual source reading. Its power is not replaced by
one; the formula applies at every rational point of every actual raw edge.
-/
theorem power_reading (chain : ReferenceChain saved stage) (point : Canonical) :
    (coordinatePositivePower (degree.value - 1)).eval (point * chain.reference⁻¹) =
      point ^ degree.value * (chain.reference ^ degree.value)⁻¹ := by
  rewrite [Dense.Gaussian.Power.Coordinate.coordinatePositivePower_eval,
    Nat.sub_add_cancel (Nat.succ_le_of_lt degree.positive),
    Algebra.Semiring.Normalization.product_pow,
    ← Gaussian.Power.inv_pow chain.reference chain.reference_nonzero degree.value]
  rfl

/-- The weighted m-power on the same stored normalized word has the original unscaled parameter homotopy.

The weight is exactly the finite source sample raised to the original
degree. Equal-image transport preserves both original Rouché formulas;
no common-scalar invariance or exact-root identity is assumed.
-/
theorem weighted_homotopy (chain : ReferenceChain saved stage) :
    Comparison.ChainHomotopyFormula
      (coordinatePositivePower (degree.value - 1) *
        Gaussian.Constants.gaussianConstant (chain.reference ^ degree.value)) coordinatePolynomial
      1 chain.vertices (Vertex.unitCircuitVertex .first degree degreeTwo 0).value
      ((Vertex.unitCircuitVertex .first degree degreeTwo 0).value ::
        (actual.frames.chain.val.liftParameterVertices ++
          [(Vertex.unitCircuitVertex .first degree degreeTwo 0).value])) := by
  have images (first last : Canonical) (time : Fraction.Rational) :
      (coordinatePositivePower (degree.value - 1) *
        Gaussian.Constants.gaussianConstant (chain.reference ^ degree.value)).eval
        (Affine.line (first * chain.reference⁻¹) (last * chain.reference⁻¹ - first * chain.reference⁻¹) time) =
          (coordinatePositivePower (degree.value - 1)).eval (Affine.line first (last - first) time) := by
    simp only [-eq_self, -iff_self, Dense.Basic.DensePolynomial.eval_mul,
      Gaussian.Constants.gaussianConstant_eval, Affine.Segment.line_mul_right,
      Dense.Gaussian.Power.Coordinate.coordinatePositivePower_eval,
      Nat.sub_add_cancel (Nat.succ_le_of_lt degree.positive)]
    exact normalizedPower chain.reference _ chain.reference_nonzero degree.value
  have mapped := chain.raw_homotopy.map_source_readings (fun point => point * chain.reference⁻¹) images
  exact Eq.mp (congrArg₂ (fun first vertices => Comparison.ChainHomotopyFormula
    (coordinatePositivePower (degree.value - 1) *
      Gaussian.Constants.gaussianConstant (chain.reference ^ degree.value)) coordinatePolynomial
    first vertices (Vertex.unitCircuitVertex .first degree degreeTwo 0).value
      ((Vertex.unitCircuitVertex .first degree degreeTwo 0).value ::
        (actual.frames.chain.val.liftParameterVertices ++
          [(Vertex.unitCircuitVertex .first degree degreeTwo 0).value])))
    chain.start_one chain.vertices_eq.symm) mapped

/-- The normalized m-power and original parameter circuit differ by their actual open endpoint corrections.

Both observed connectors and their stationary parameter occurrences remain
in order. The finite source-power factor contributes the original product
correction at each open endpoint; the retained homotopy contributes its
own two endpoint corrections. No closure of the reference word is used.
-/
theorem power_circuit (chain : ReferenceChain saved stage) :
    let polynomial := coordinatePositivePower (degree.value - 1)
    let constant := Gaussian.Constants.gaussianConstant (chain.reference ^ degree.value)
    let weighted := polynomial * constant
    let vertex := (Vertex.unitCircuitVertex .first degree degreeTwo 0).value
    let parameterWord := vertex :: (actual.frames.chain.val.liftParameterVertices ++ [vertex])
    Winding.Polygon.Basic.chainRaw polynomial 1 chain.vertices =
      4 -
        Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2
          (weighted.eval 1) (coordinatePolynomial.eval vertex) +
        Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2
          (weighted.eval (Polygon.Chain.terminal 1 chain.vertices))
          (coordinatePolynomial.eval (Polygon.Chain.terminal vertex parameterWord)) +
        (Winding.Edge.Product.vertexProductCorrection2 polynomial constant 1 : Int) -
          Winding.Edge.Product.vertexProductCorrection2 polynomial constant
            (Polygon.Chain.terminal 1 chain.vertices) := by
  let polynomial := coordinatePositivePower (degree.value - 1)
  let constant := Gaussian.Constants.gaussianConstant (chain.reference ^ degree.value)
  let vertex := (Vertex.unitCircuitVertex .first degree degreeTwo 0).value
  let parameterWord := vertex :: (actual.frames.chain.val.liftParameterVertices ++ [vertex])
  have parameterWinding : Winding.Polygon.Basic.chainRaw coordinatePolynomial vertex parameterWord = 4 := by
    have closed := UnitChain.closedLiftParameterRaw_eq_parameterRaw actual.frames.chain.val
    have originalRead := congrArg (fun retained : UnitChain degree degreeTwo
        (Vertex.unitCircuitVertex .first degree degreeTwo 0) (Vertex.unitCircuitVertex .first degree degreeTwo 0) =>
      UnitChain.parameterRaw coordinatePolynomial retained) actual.frames.chain.property
    have four := (closed.trans originalRead).trans
      (RootIsolation.Power.Unit.Circuit.Winding.unitCircuitChain_parameterRaw_eq_four degree degreeTwo)
    change (Dense.Gaussian.Path.Segment.segment coordinatePolynomial vertex vertex).doubledWinding +
      Winding.Polygon.Basic.closedRaw coordinatePolynomial vertex actual.frames.chain.val.liftParameterVertices = 4
    rewrite [Winding.Polygon.Coordinate.coordinate_segment_self_doubledWinding]
    exact (Data.Int.Arithmetic.zero_add _).trans four
  have product := Winding.Polygon.Product.chainRaw_mul_constant polynomial
    (chain.reference ^ degree.value)
    (Gaussian.Power.pow_ne_zero_direct chain.reference chain.reference_nonzero degree.value)
    1 chain.vertices (fun edge member => Winding.Polygon.Power.edgePowerClearance chain.floor chain.floor_positive
      edge (fun time inside => chain.coordinate_lower edge member time inside) (degree.value - 1))
  have homotopy := Comparison.chainRaw_eq_of_homotopy (polynomial * constant) coordinatePolynomial
    1 chain.vertices vertex parameterWord chain.weighted_homotopy
  change Winding.Polygon.Basic.chainRaw polynomial 1 chain.vertices = _
  rewrite [product] at homotopy
  have isolate (source target first last productFirst productLast : Int)
      (equation : target = source - productFirst + productLast + first - last) :
      source = target - first + last + productFirst - productLast := by
    rewrite [equation]
    ring1
  exact isolate _ _ _ _ _ _ (parameterWinding.symm.trans homotopy)

end ReferenceChain

end NormalizedOutput

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared
