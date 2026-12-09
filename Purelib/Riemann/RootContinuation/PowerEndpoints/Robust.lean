module

public import Purelib.Riemann.RootContinuation.PowerEndpoints
import Purelib.Riemann.RootContinuation.CoherentRoot.FactorRegion.Comparison
import Purelib.RootIsolation.Progressive.Power.Unit.Frame.Overlap.Preparation
import Purelib.RootIsolation.Power.Unit.Source.Refinement
import Purelib.RootIsolation.Power.Isolation.Track
import Purelib.Geometry.Rational.Box.Refinement

open Purelib.RootIsolation.Progressive.Power.Unit.Move

/-!
# Endpoint programs on the original isolation-to-robust overlap

The exact saved bridge and its selected source state supply endpoint programs
and comparisons with the original canonical and robust certified roots.
-/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.RootIsolation.Owner.Bridge.Basic (OwnerBridge)
open Purelib.Approximation.Gaussian
open Purelib.Polynomial.Power.Gaussian (rootPolynomial)
open Purelib.Polynomial.Power.Gaussian (reference_degree)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- The bounded robust target occurrence selected by the original overlap phase. -/
@[expose] public def EdgeRobustEndpoints.targetIndex
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases) (sourceIndex : first.frame.val.Index) : Fin degree.value :=
  Fin.cast ((congrArg ChamberFrame.degree last.canonical.frame_eq).trans
    (Frame.Basic.chamberFrame_degree (nonzero_of_normSq_eq_one target.unit) degree degreeTwo))
    (phases.rebaseIndex sourceIndex)

/-- Both actual robust-overlap endpoints and their saved canonical/robust root comparisons.

The bridge, source occurrence, canonical Family root and robust root are
selected from the same supplied edge, phase and target-vertex caches.
-/
@[expose] public def EdgeRobustEndpoints
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases) (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat) :=
  let bridge := phases.robustBridge sourceIndex
  let targetIndex := EdgeRobustEndpoints.targetIndex first last edge phases sourceIndex
  let canonicalRoot := last.canonical.root last.roots targetIndex
  let robustRoot := last.robustRoots.get targetIndex
  (inputs : InteriorStep.Inputs bridge) ×
    (initial : InteriorStep.Cached bridge inputs 0 InteriorStep.zero_inside) ×
      (terminal : InteriorStep.Cached bridge inputs 1 InteriorStep.one_inside) ×
        (initialProgram : InteriorStep.Cached.Program initial) ×
          (terminalProgram : InteriorStep.Cached.Program terminal) ×
            FactorRegion initialProgram.root last.canonical.frame.polynomial
              (DensePolynomial.constant 1) leftStart ×
              FactorRegion terminalProgram.root last.canonical.frame.polynomial
                (DensePolynomial.constant 1) rightStart ×
                Equivalence.Equivalent initialProgram.root.approximation canonicalRoot.approximation ×
                  Equivalence.Equivalent terminalProgram.root.approximation robustRoot.program.approximation ×
                    Equivalence.NamedEquivalent initialProgram.root.value.name canonicalRoot.value.name ×
                      Equivalence.NamedEquivalent terminalProgram.root.value.name
                        robustRoot.output.val.toApproximation.toNamed

/-- Read the retained relation between the terminal program and the selected robust root. -/
public def EdgeRobustEndpoints.terminalRootEquivalent
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases) (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (robust : EdgeRobustEndpoints first last edge phases sourceIndex leftStart rightStart) :
    let root := last.robustRoots.get (EdgeRobustEndpoints.targetIndex first last edge phases sourceIndex)
    Equivalence.NamedEquivalent robust.2.2.2.2.1.root.value.name root.output.val.toApproximation.toNamed :=
  robust.2.2.2.2.2.2.2.2.2.2

/-- Every clock of the retained robust bridge reads the same target polynomial. -/
public theorem robustBridge_polynomialAt
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases)
    (aligned : (⟨edge, phases⟩ : (prepared : Path.Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (sourceIndex : first.frame.val.Index) (time : Rational) :
    (phases.robustBridge sourceIndex).connection.polynomialAt time = rootPolynomial target.value degree := by
  let retained : {value : (prepared : Path.Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases //
      value = Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates} := ⟨⟨edge, phases⟩, aligned⟩
  let nonzero := nonzero_of_normSq_eq_one target.unit
  let isolatedIndex := Fin.cast (congrArg ChamberFrame.degree last.canonical.frame_eq)
    (phases.rebaseIndex sourceIndex)
  let targetIndex := EdgeRobustEndpoints.targetIndex first last edge phases sourceIndex
  let savedSource := last.sourceStates.get targetIndex
  have sameBridge := Path.Preparation.Prepared.Phases.prepared_robustBridge
    first.sourceOwners last.sourceStates retained sourceIndex
  have read := congrArg (fun actual : OwnerBridge last.canonical.frame.polynomial last.frame.val.polynomial =>
    actual.connection.polynomialAt time) sameBridge
  exact read.trans ((OwnerBridge.cast_polynomialAt _ _ _ time).trans
    (Unit.Frame.Overlap.Preparation.fromSource_polynomialAt nonzero target.unit degree degreeTwo
      isolatedIndex savedSource time))

/-- Prepare the saved robust phase's endpoints using its original source and target root caches.

The exact phase producer identity supplies the same source state used by
the bridge. Its two nesting proofs compare the new endpoint programs to
the existing canonical Family and robust root without selecting new owners.
-/
public def prepareEdgeRobustEndpoints
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases)
    (aligned : (⟨edge, phases⟩ : (prepared : Path.Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat) :
    EdgeRobustEndpoints first last edge phases sourceIndex leftStart rightStart := by
  let retained : {value : (prepared : Path.Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases //
      value = Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates} := ⟨⟨edge, phases⟩, aligned⟩
  let nonzero := nonzero_of_normSq_eq_one target.unit
  let bridge := phases.robustBridge sourceIndex
  let isolatedIndex := Fin.cast (congrArg ChamberFrame.degree last.canonical.frame_eq)
    (phases.rebaseIndex sourceIndex)
  let targetIndex := EdgeRobustEndpoints.targetIndex first last edge phases sourceIndex
  let savedSource := last.sourceStates.get targetIndex
  let canonicalRoot := last.canonical.root last.roots targetIndex
  let robustRoot := last.robustRoots.get targetIndex
  have sameBridge := Path.Preparation.Prepared.Phases.prepared_robustBridge
    first.sourceOwners last.sourceStates retained sourceIndex
  have bridgeBox : bridge.box = savedSource.val.box := by
    have read := congrArg (fun actual : OwnerBridge last.canonical.frame.polynomial last.frame.val.polynomial =>
      actual.box) sameBridge
    exact read.trans ((OwnerBridge.cast_box _ _ _).trans
      (Unit.Frame.Overlap.Preparation.fromSource_box nonzero target.unit degree degreeTwo isolatedIndex savedSource))
  have bridgePolynomial (time : Rational) :
      bridge.connection.polynomialAt time = rootPolynomial target.value degree :=
    robustBridge_polynomialAt first last edge phases aligned sourceIndex time
  let inputs : InteriorStep.Inputs bridge := by
    intro time _
    rewrite [bridgePolynomial time]
    exact last.canonical.input
  have targetRead : last.canonical.frame.polynomial = rootPolynomial target.value degree :=
    (congrArg ChamberFrame.polynomial last.canonical.frame_eq).trans
      (Frame.Basic.chamberFrame_polynomial nonzero degree degreeTwo)
  have robustRead : last.frame.val.polynomial = rootPolynomial target.value degree :=
    (congrArg ChamberFrame.polynomial last.frame.property).trans
      (Unit.Frame.robustChamberFrame_polynomial nonzero target.unit degree degreeTwo)
  let firstReading : {value : GaussianPolynomial // value = last.canonical.frame.polynomial} :=
    ⟨last.canonical.frame.polynomial, rfl⟩
  let lastReading : {value : GaussianPolynomial // value = last.frame.val.polynomial} :=
    ⟨last.canonical.frame.polynomial, targetRead.trans robustRead.symm⟩
  let initial := InteriorStep.Cached.buildFromPolynomials bridge inputs firstReading lastReading
    0 InteriorStep.zero_inside
  let terminal := InteriorStep.Cached.buildFromPolynomials bridge inputs firstReading lastReading
    1 InteriorStep.one_inside
  let initialProgram := InteriorStep.Cached.Program.accelerate initial
  let terminalProgram := InteriorStep.Cached.Program.accelerate terminal
  have initialPoly : initial.polynomial.val = rootPolynomial target.value degree :=
    initial.polynomial.property.trans (bridgePolynomial 0)
  have terminalPoly : terminal.polynomial.val = rootPolynomial target.value degree :=
    terminal.polynomial.property.trans (bridgePolynomial 1)
  have initialBox : initialProgram.track.initial.box = bridge.box :=
    initialProgram.initial_box.trans initial.initial_box
  have terminalBox : terminalProgram.track.initial.box = bridge.box :=
    terminalProgram.initial_box.trans terminal.initial_box
  have canonicalStrict : bridge.box.StrictInterior (last.canonical.track targetIndex).val.initial.box := by
    rewrite [bridgeBox, savedSource.property, (last.canonical.track targetIndex).property]
    exact (Power.Isolation.Track.isolatedTrack nonzero degree degreeTwo targetIndex).strict _ _ _
  have robustWithin : bridge.box.Refines robustRoot.owned.2.val.initial.box := by
    rewrite [bridgeBox, robustRoot.owned.initial_box_original, savedSource.property]
    exact Power.Unit.Source.Refinement.unitRobustSourceState_refinesBox nonzero target.unit degree degreeTwo targetIndex
  have targetNonzero : last.canonical.frame.polynomial.isZero = false := by
    rewrite [targetRead]
    exact last.canonical.input.nonzero
  let leftRegion := FactorRegion.ofRootWithUnitCofactorFromValues initial.polynomial.val rfl
    initial.owner.val.box rfl initialProgram.root last.canonical.frame.polynomial
    (targetRead.trans initialPoly.symm) targetNonzero leftStart none
  let rightRegion := FactorRegion.ofRootWithUnitCofactorFromValues terminal.polynomial.val rfl
    terminal.owner.val.box rfl terminalProgram.root last.canonical.frame.polynomial
    (targetRead.trans terminalPoly.symm) targetNonzero rightStart none
  have leftInside : leftRegion.current.box.Refines (last.canonical.track targetIndex).val.initial.box := by
    have inner : leftRegion.current.box.Refines initialProgram.track.initial.box := by
      rewrite [leftRegion.current_eq, initialProgram.root.stateAt_eq]
      exact state_refines_of_le initialProgram.track (Nat.zero_le leftRegion.index)
    rewrite [initialBox] at inner
    exact inner.trans (Box.Refinement.StrictInterior.refines canonicalStrict)
  have rightInside : rightRegion.current.box.Refines robustRoot.owned.2.val.initial.box := by
    have inner : rightRegion.current.box.Refines terminalProgram.track.initial.box := by
      rewrite [rightRegion.current_eq, terminalProgram.root.stateAt_eq]
      exact state_refines_of_le terminalProgram.track (Nat.zero_le rightRegion.index)
    rewrite [terminalBox] at inner
    exact inner.trans robustWithin
  let leftComparison := (leftRegion.compare_of_eq targetRead last.canonical.input canonicalRoot
    (.inl ⟨leftInside⟩)).symm
  let rightComparison := (rightRegion.compare_of_eq targetRead last.canonical.input robustRoot.program
    (.inl ⟨rightInside⟩)).symm
  let leftNamed := initialProgram.root.named_equivalent canonicalRoot leftComparison
  let rightNamed := (terminalProgram.root.named_equivalent robustRoot.program rightComparison).trans
    (robustRoot.program.geometric_agreesWith robustRoot.output.val (fun stage =>
      congrArg (fun value : Geometric.GeometricApproximation => value.sample stage) robustRoot.output.property))
  exact ⟨inputs, initial, terminal, initialProgram, terminalProgram, leftRegion, rightRegion,
    leftComparison, rightComparison, leftNamed, rightNamed⟩

/-- Callable type for comparing one actual robust clock with its saved initial root. -/
@[expose] public def CompareRobustClockInitial : Type _ :=
  ∀ {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases)
    (_aligned : (⟨edge, phases⟩ : (prepared : Path.Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (robust : EdgeRobustEndpoints first last edge phases sourceIndex leftStart rightStart)
    (time : Rational) (inside : InteriorStep.Inside time)
    (current : InteriorStep.Cached (phases.robustBridge sourceIndex) robust.1 time inside)
    (program : InteriorStep.Cached.Program current),
    Equivalence.NamedEquivalent program.root.value.name robust.2.2.2.1.root.value.name

/-- Compare an actual robust clock program with the saved initial program.

The supplied endpoint packet contributes its original inputs and initial
factor region; the supplied clock program keeps its own actual root cache.
-/
public def compareRobustClockInitial : CompareRobustClockInitial := by
  intro source target degree degreeTwo small first last edge phases aligned sourceIndex leftStart rightStart
    robust time inside current program
  let initial := robust.2.1
  let initialProgram := robust.2.2.2.1
  let region := robust.2.2.2.2.2.1
  have targetRead : last.canonical.frame.polynomial = rootPolynomial target.value degree :=
    (congrArg ChamberFrame.polynomial last.canonical.frame_eq).trans
      (Frame.Basic.chamberFrame_polynomial (nonzero_of_normSq_eq_one target.unit) degree degreeTwo)
  have currentPoly : current.polynomial.val = rootPolynomial target.value degree :=
    current.polynomial.property.trans
      (robustBridge_polynomialAt first last edge phases aligned sourceIndex time)
  have initialBox : initialProgram.track.initial.box = (phases.robustBridge sourceIndex).box :=
    initialProgram.initial_box.trans initial.initial_box
  have currentBox : program.track.initial.box = (phases.robustBridge sourceIndex).box :=
    program.initial_box.trans current.initial_box
  have sameBox : initialProgram.track.initial.box = program.track.initial.box :=
    initialBox.trans currentBox.symm
  let compared := region.compare_of_eq_same_initial (targetRead.trans currentPoly.symm)
    current.input program.root sameBox
  exact program.root.named_equivalent initialProgram.root compared


/-- Compare two actual robust clock programs through their shared saved initial program. -/
public def compareRobustClocks
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases)
    (aligned : (⟨edge, phases⟩ : (prepared : Path.Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (robust : EdgeRobustEndpoints first last edge phases sourceIndex leftStart rightStart)
    (firstTime : Rational) (firstInside : InteriorStep.Inside firstTime)
    (firstCache : InteriorStep.Cached (phases.robustBridge sourceIndex) robust.1 firstTime firstInside)
    (firstProgram : InteriorStep.Cached.Program firstCache)
    (secondTime : Rational) (secondInside : InteriorStep.Inside secondTime)
    (secondCache : InteriorStep.Cached (phases.robustBridge sourceIndex) robust.1 secondTime secondInside)
    (secondProgram : InteriorStep.Cached.Program secondCache) :
    Equivalence.NamedEquivalent firstProgram.root.value.name secondProgram.root.value.name :=
  let firstCompared := compareRobustClockInitial first last edge phases aligned sourceIndex leftStart rightStart
    robust firstTime firstInside firstCache firstProgram
  let secondCompared := compareRobustClockInitial first last edge phases aligned sourceIndex leftStart rightStart
    robust secondTime secondInside secondCache secondProgram
  firstCompared.trans secondCompared.symm

/-- Join the same saved rebase terminal and robust initial programs at their original canonical Family root.

The phase producer readback identifies the selected isolation occurrence
with the robust bridge's source occurrence. Both endpoint packets retain
their actual programs and compare them to that same saved canonical root.
-/
public def edgeRebaseRobustHandoff
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Path.Preparation.Prepared.Roots edge last.roots)
    (phases : edge.Phases)
    (aligned : (⟨edge, phases⟩ : (prepared : Path.Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (sourceIndex : first.frame.val.Index) (rebaseLeft rebaseRight robustLeft robustRight : Nat)
    (rebase : EdgeRebaseEndpoints first last edge roots phases sourceIndex rebaseLeft rebaseRight)
    (robust : EdgeRobustEndpoints first last edge phases sourceIndex robustLeft robustRight) :
    Equivalence.NamedEquivalent rebase.terminalProgram.root.value.name robust.2.2.2.1.root.value.name := by
  let retained : {value : (prepared : Path.Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases //
      value = Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates} := ⟨⟨edge, phases⟩, aligned⟩
  let degreeIndex := Fin.cast (reference_degree target.value degree) (phases.moveIndex sourceIndex)
  let selected := Fin.cast (reference_degree target.value degree)
    (Unit.Rebase.Matching.Preparation.selected (edge.get degreeIndex).selection)
  let actual := Fin.cast ((congrArg ChamberFrame.degree last.canonical.frame_eq).trans
    (Frame.Basic.chamberFrame_degree (nonzero_of_normSq_eq_one target.unit) degree degreeTwo))
      (phases.rebaseIndex sourceIndex)
  have selectedRead : selected = actual := by
    have original := Path.Preparation.Prepared.Phases.prepared_rebaseIndex
      first.sourceOwners last.sourceStates retained sourceIndex
    apply Fin.ext
    exact (congrArg Fin.val original).symm
  have rebaseNamed : Equivalence.NamedEquivalent rebase.terminalProgram.root.value.name
      (last.canonical.root last.roots selected).value.name := rebase.rightNamed
  have rebaseActual : Equivalence.NamedEquivalent rebase.terminalProgram.root.value.name
      (last.canonical.root last.roots actual).value.name :=
    Eq.mp (congrArg (fun index : Fin degree.value =>
      Equivalence.NamedEquivalent rebase.terminalProgram.root.value.name
        (last.canonical.root last.roots index).value.name) selectedRead) rebaseNamed
  have robustNamed : Equivalence.NamedEquivalent robust.2.2.2.1.root.value.name
      (last.canonical.root last.roots actual).value.name := robust.2.2.2.2.2.2.2.2.2.1
  exact rebaseActual.trans robustNamed.symm

/-- Prepare the robust endpoint and join the supplied saved rebase terminal.

The packet and join use the same phase, selected index and original rebase
packet. The returned packet owns the actual programs used by the join.
-/
public def prepareEdgeRobustHandoff
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Path.Preparation.Prepared.Roots edge last.roots)
    (phases : edge.Phases)
    (aligned : (⟨edge, phases⟩ : (prepared : Path.Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (sourceIndex : first.frame.val.Index) (rebaseLeft rebaseRight robustLeft robustRight : Nat)
    (rebase : EdgeRebaseEndpoints first last edge roots phases sourceIndex rebaseLeft rebaseRight) :
    (packet : EdgeRobustEndpoints first last edge phases sourceIndex robustLeft robustRight) ×
      Equivalence.NamedEquivalent rebase.terminalProgram.root.value.name packet.2.2.2.1.root.value.name :=
  let packet := prepareEdgeRobustEndpoints first last edge phases aligned sourceIndex robustLeft robustRight
  ⟨packet, edgeRebaseRobustHandoff first last edge roots phases aligned sourceIndex
    rebaseLeft rebaseRight robustLeft robustRight rebase packet⟩

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
