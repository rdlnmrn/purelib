module

public import Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
import Purelib.Riemann.RootContinuation.CoherentRoot.FactorRegion
import Purelib.Riemann.RootContinuation.CoherentRoot.Comparison
import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Overlap.Preparation
import Purelib.Geometry.Rational.Box.Refinement
public import Purelib.RootIsolation.Progressive.Power.Unit.Move.Path.Products
import Purelib.RootIsolation.Progressive.Power.Unit.Move.Interpolation
import Purelib.RootIsolation.Progressive.Power.Unit.Move.Track.Preparation
import Purelib.RootIsolation.Exact.LargeSquare
import Purelib.RootIsolation.Progressive.Power.Unit.Frame.Preparation
public import Purelib.RootIsolation.Progressive.Power.Unit.Vertex.Preparation
import Purelib.Polynomial.Power.Gaussian.Reference

open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path

open Purelib.RootIsolation.Progressive.Power.Unit.Move

/-!
# Saved unit-move endpoint comparisons

The original bridge and saved root certificates supply both endpoint
programs and their comparisons without rebuilding the saved roots.
-/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib
open Purelib.Data.Nat.Positive (RootDegree)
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
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)

set_option genInjectivity false in
/-- Protected factor region and operational comparisons for one retained endpoint program.

This compact nominal record groups the unit-cofactor protection region, the
approximation equivalence, and the named equivalence for a single endpoint side.
-/
public structure EndpointComparison
    {factor : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack factor ambient}
    (regionRoot : CertifiedName track) (sourcePolynomial : GaussianPolynomial) (start : Nat)
    (leftApproximation rightApproximation : Sequence.ApproximationData)
    (leftName rightName : Name.Basic.Named) where
  /-- Protected unit-cofactor factor region for this endpoint side. -/
  region : FactorRegion regionRoot sourcePolynomial (DensePolynomial.constant 1) start
  /-- Operational approximation equivalence between the endpoint program and saved root. -/
  equivalent : Equivalence.Equivalent leftApproximation rightApproximation
  /-- Named equivalence between the endpoint program name and the saved root output name. -/
  named : Equivalence.NamedEquivalent leftName rightName

set_option genInjectivity false in
/-- The complete original move-endpoint data and both saved-root handoffs.

This nominal record retains the original bridge and input family, both point
caches and numerical programs, both protected regions and both kinds of
comparison against the original saved root outputs.
-/
public structure EdgeMoveEndpoints
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    (index : Fin degree.value) (leftStart rightStart : Nat) where
  /-- Retained owner bridge paired with its move-bridge identity. -/
  actualBridge : {value : OwnerBridge (Source source.unit degree degreeTwo).polynomial
      (Unit.Move.Frame.unitTransportedFrame source.unit target.unit degree degreeTwo small).polynomial //
    value = (Move source.unit target.unit degree degreeTwo small).bridge
      (Fin.cast (Unit.Move.Frame.unitMoveCountEq source.unit target.unit degree degreeTwo).symm
        (Fin.cast (reference_degree target.value degree).symm index))}
  /-- Squarefree input family along the retained move bridge. -/
  actualInputs : InteriorStep.Inputs actualBridge.val
  /-- Cached initial bridge endpoint at parameter zero. -/
  firstPoint : InteriorStep.Cached actualBridge.val actualInputs 0 InteriorStep.zero_inside
  /-- Cached terminal bridge endpoint at parameter one. -/
  lastPoint : InteriorStep.Cached actualBridge.val actualInputs 1 InteriorStep.one_inside
  /-- Accelerated root program at the initial bridge endpoint. -/
  firstProgram : InteriorStep.Cached.Program firstPoint
  /-- Accelerated root program at the terminal bridge endpoint. -/
  lastProgram : InteriorStep.Cached.Program lastPoint
  /-- Protected factor region and operational comparisons at the initial move endpoint. -/
  left : EndpointComparison (first.robustRoots.get index).program firstPoint.polynomial.val leftStart
    firstProgram.root.approximation (first.robustRoots.get index).program.approximation
    firstProgram.root.value.name (first.robustRoots.get index).output.val.toApproximation.toNamed
  /-- Protected factor region and operational comparisons at the terminal move endpoint. -/
  right : EndpointComparison (roots.get index).program lastPoint.polynomial.val rightStart
    lastProgram.root.approximation (roots.get index).program.approximation
    lastProgram.root.value.name (roots.get index).output.val.toApproximation.toNamed

namespace EdgeMoveEndpoints

variable {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
  {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
  {first : UnitVertex.Prepared source degree degreeTwo}
  {last : UnitVertex.Prepared target degree degreeTwo}
  {edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
    first.frame last.canonical last.frame}
  {roots : Preparation.Prepared.Roots edge last.roots}
  {index : Fin degree.value} {leftStart rightStart : Nat}

/-- Protected factor region linking the source robust root to the initial endpoint polynomial. -/
@[expose] public def leftRegion
    (endpoints : EdgeMoveEndpoints first last edge roots index leftStart rightStart) :
    FactorRegion (first.robustRoots.get index).program endpoints.firstPoint.polynomial.val
      (DensePolynomial.constant 1) leftStart :=
  endpoints.left.region

/-- Protected factor region linking the moved root to the terminal endpoint polynomial. -/
@[expose] public def rightRegion
    (endpoints : EdgeMoveEndpoints first last edge roots index leftStart rightStart) :
    FactorRegion (roots.get index).program endpoints.lastPoint.polynomial.val
      (DensePolynomial.constant 1) rightStart :=
  endpoints.right.region

/-- Operational approximation equivalence at the initial endpoint. -/
@[expose] public def leftEquivalent
    (endpoints : EdgeMoveEndpoints first last edge roots index leftStart rightStart) :
    Equivalence.Equivalent endpoints.firstProgram.root.approximation
      (first.robustRoots.get index).program.approximation :=
  endpoints.left.equivalent

/-- Operational approximation equivalence at the terminal endpoint. -/
@[expose] public def rightEquivalent
    (endpoints : EdgeMoveEndpoints first last edge roots index leftStart rightStart) :
    Equivalence.Equivalent endpoints.lastProgram.root.approximation (roots.get index).program.approximation :=
  endpoints.right.equivalent

/-- Named equivalence linking the initial endpoint program to the saved source root output. -/
@[expose] public def leftNamed
    (endpoints : EdgeMoveEndpoints first last edge roots index leftStart rightStart) :
    Equivalence.NamedEquivalent endpoints.firstProgram.root.value.name
      (first.robustRoots.get index).output.val.toApproximation.toNamed :=
  endpoints.left.named

/-- Named equivalence linking the terminal endpoint program to the saved moved root output. -/
@[expose] public def rightNamed
    (endpoints : EdgeMoveEndpoints first last edge roots index leftStart rightStart) :
    Equivalence.NamedEquivalent endpoints.lastProgram.root.value.name
      (roots.get index).output.val.toApproximation.toNamed :=
  endpoints.right.named

end EdgeMoveEndpoints

/-- Prepare the original move endpoints and compare them with both actual saved root outputs.

The supplied edge and root bank retain the current source occurrence and
its transported root. Both protection starts remain independent. Each
returned operational relation concerns its own endpoint and its original
saved output, with arbitrary later comparison requests.
-/
public def prepareEdgeMoveEndpoints
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    (index : Fin degree.value) (leftStart rightStart : Nat) :
    EdgeMoveEndpoints first last edge roots index leftStart rightStart :=
  let entry := edge.get index
  let sourceRoot := first.robustRoots.get index
  let movedRoot := roots.get index
  let coefficientIndex := Fin.cast (reference_degree target.value degree).symm index
  let sourceIndex := Fin.cast (Unit.Move.Frame.unitMoveCountEq source.unit target.unit degree degreeTwo).symm
    coefficientIndex
  let bridge := entry.bridge
  let inputs : InteriorStep.Inputs bridge.val := by
    intro clock inUnit
    rewrite [bridge.property]
    exact Unit.Move.Interpolation.unitMoveBridge_input source.unit target.unit degree degreeTwo small
      sourceIndex clock inUnit
  let sourceReading : {value : GaussianPolynomial // value = (Source source.unit degree degreeTwo).polynomial} :=
    ⟨first.frame.val.polynomial, congrArg ChamberFrame.polynomial first.frame.property⟩
  have targetPolynomialRead : last.canonical.frame.polynomial = rootPolynomial target.value degree :=
    (congrArg ChamberFrame.polynomial last.canonical.frame_eq).trans
      (Frame.Basic.chamberFrame_polynomial (nonzero_of_normSq_eq_one target.unit) degree degreeTwo)
  let targetReading : {value : GaussianPolynomial // value =
      (Unit.Move.Frame.unitTransportedFrame source.unit target.unit degree degreeTwo small).polynomial} :=
    ⟨last.canonical.frame.polynomial, targetPolynomialRead.trans
      (Unit.Move.Frame.unitTransportedFrame_polynomial source.unit target.unit degree degreeTwo small).symm⟩
  let initial := InteriorStep.Cached.buildFromPolynomials bridge.val inputs sourceReading targetReading
    0 InteriorStep.zero_inside
  let terminal := InteriorStep.Cached.buildFromPolynomials bridge.val inputs sourceReading targetReading
    1 InteriorStep.one_inside
  let initialProgram := InteriorStep.Cached.Program.accelerate initial
  let terminalProgram := InteriorStep.Cached.Program.accelerate terminal
  have sourceDegreeRead :
      Fin.cast (Unit.Frame.robustChamberFrame_degree (nonzero_of_normSq_eq_one source.unit)
        source.unit degree degreeTwo) sourceIndex = index := by
    apply Fin.ext
    rfl
  have movedDegreeRead : Unit.Move.Track.unitMoveSourceDegreeIndex source.unit target.unit
      degree degreeTwo coefficientIndex = index := by
    apply Fin.ext
    rfl
  have bridgeBox : bridge.val.box = RootIsolation.Power.Unit.Box.unitRobustBox
      (nonzero_of_normSq_eq_one source.unit) source.unit degree degreeTwo index := by
    have read := congrArg (fun current : OwnerBridge (Source source.unit degree degreeTwo).polynomial
      (Unit.Move.Frame.unitTransportedFrame source.unit target.unit degree degreeTwo small).polynomial =>
        current.box) bridge.property
    change bridge.val.box = (Unit.Move.Overlap.unitMoveBridge source.unit target.unit degree degreeTwo small
      sourceIndex).box at read
    exact read.trans ((Unit.Move.Overlap.unitMoveBridge_box source.unit target.unit degree degreeTwo small
      sourceIndex).trans ((Unit.Frame.robustChamberFrame_owner_box (nonzero_of_normSq_eq_one source.unit)
        source.unit degree degreeTwo sourceIndex).trans
          (congrArg (RootIsolation.Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one source.unit)
            source.unit degree degreeTwo) sourceDegreeRead)))
  have initialBox : initialProgram.track.initial.box = bridge.val.box :=
    initialProgram.initial_box.trans initial.initial_box
  have terminalBox : terminalProgram.track.initial.box = bridge.val.box :=
    terminalProgram.initial_box.trans terminal.initial_box
  have sourceBox : sourceRoot.owned.2.val.initial.box = bridge.val.box :=
    sourceRoot.owned.initial_box_original.trans bridgeBox.symm
  have sourceWithin : sourceRoot.owned.2.val.initial.box.Refines initialProgram.track.initial.box := by
    rewrite [sourceBox, initialBox]
    exact Box.refines_refl _
  have rawBox : (Unit.Move.Track.unitTransportedRawState source.unit target.unit degree degreeTwo small
      (Unit.Move.Track.unitMoveSourceDegreeIndex source.unit target.unit degree degreeTwo coefficientIndex)).box =
        bridge.val.box :=
    (Unit.Move.Track.unitTransportedRawState_box source.unit target.unit degree degreeTwo small _).trans
      ((congrArg (RootIsolation.Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one source.unit)
        source.unit degree degreeTwo) movedDegreeRead).trans bridgeBox.symm)
  have movedWithinBridge : entry.track.val.initial.box.Refines bridge.val.box := by
    have canonical := Unit.Move.Track.Preparation.track_initial_refines_raw source.unit target.unit
      degree degreeTwo small coefficientIndex
    have canonicalPaid : (Unit.Move.Track.unitTransportedFrameTrack source.unit target.unit
        degree degreeTwo small coefficientIndex).initial.box.Refines bridge.val.box :=
      Eq.mp (congrArg (fun box : Box => (Unit.Move.Track.unitTransportedFrameTrack source.unit target.unit
        degree degreeTwo small coefficientIndex).initial.box.Refines box) rawBox) canonical
    exact Eq.mpr (congrArg (fun track : WindingOneTrack (rootPolynomial target.value degree)
      (Polynomial.Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (rootPolynomial target.value degree)) =>
        track.initial.box.Refines bridge.val.box) entry.track.property) canonicalPaid
  have movedWithin : entry.track.val.initial.box.Refines terminalProgram.track.initial.box := by
    rewrite [terminalBox]
    exact movedWithinBridge
  have initialPolynomial : initial.polynomial.val = rootPolynomial source.value degree :=
    initial.polynomial.property.trans (bridge.val.connection.at_zero.trans
      (Unit.Frame.robustChamberFrame_polynomial (nonzero_of_normSq_eq_one source.unit)
        source.unit degree degreeTwo))
  have terminalPolynomial : terminal.polynomial.val = rootPolynomial target.value degree :=
    terminal.polynomial.property.trans (bridge.val.connection.at_one.trans
      (Unit.Move.Frame.unitTransportedFrame_polynomial source.unit target.unit degree degreeTwo small))
  let targetAmbient := last.canonical.isolation.support
  have isolationRead : last.canonical.isolation = last.canonical.input.isolation :=
    last.canonical.isolation_eq.trans
      (congrArg (fun input : FTA.Squarefree.Input (rootPolynomial target.value degree) => input.isolation)
        last.canonical.input_eq.symm)
  have targetAmbientRead : targetAmbient = Polynomial.Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox
      (rootPolynomial target.value degree) :=
    (congrArg (fun output : Exact.Basic.Output (rootPolynomial target.value degree)
      (Polynomial.Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (rootPolynomial target.value degree))
      (rootPolynomial target.value degree).natDegree => output.support) isolationRead).trans
        (Exact.LargeSquare.isolateLargeSquare_support last.canonical.input.degreeAtLeastTwo
          last.canonical.input.squarefree last.canonical.input.elimination)
  let leftRegion := FactorRegion.ofRootWithUnitCofactorFromValues sourceReading.val
    (sourceReading.property.trans (Unit.Frame.robustChamberFrame_polynomial
      (nonzero_of_normSq_eq_one source.unit) source.unit degree degreeTwo))
    sourceRoot.owned.1.owner.owner.box rfl sourceRoot.program initial.polynomial.val
    initialPolynomial initial.input.nonzero leftStart none
  let rightRegion := FactorRegion.ofRootWithUnitCofactorFromValues targetReading.val
    (targetReading.property.trans
      (Unit.Move.Frame.unitTransportedFrame_polynomial source.unit target.unit degree degreeTwo small))
    targetAmbient targetAmbientRead movedRoot.program terminal.polynomial.val
    terminalPolynomial terminal.input.nonzero rightStart none
  have leftRegionWithin : leftRegion.current.box.Refines initialProgram.track.initial.box := by
    have inner : leftRegion.current.box.Refines sourceRoot.owned.2.val.initial.box := by
      rewrite [leftRegion.current_eq, sourceRoot.program.stateAt_eq]
      exact state_refines_of_le sourceRoot.owned.2.val (Nat.zero_le leftRegion.index)
    exact inner.trans sourceWithin
  have rightRegionWithin : rightRegion.current.box.Refines terminalProgram.track.initial.box := by
    have inner : rightRegion.current.box.Refines entry.track.val.initial.box := by
      rewrite [rightRegion.current_eq, movedRoot.program.stateAt_eq]
      exact state_refines_of_le entry.track.val (Nat.zero_le rightRegion.index)
    exact inner.trans movedWithin
  let leftCompared := leftRegion.compare_of_eq rfl initial.input initialProgram.root (.inl ⟨leftRegionWithin⟩)
  let rightCompared := rightRegion.compare_of_eq rfl terminal.input terminalProgram.root (.inl ⟨rightRegionWithin⟩)
  let leftNamed := (initialProgram.root.named_equivalent sourceRoot.program leftCompared).trans
    (sourceRoot.program.geometric_agreesWith sourceRoot.output.val (fun stage =>
      congrArg (fun value : Geometric.GeometricApproximation => value.sample stage) sourceRoot.output.property))
  let rightNamed := (terminalProgram.root.named_equivalent movedRoot.program rightCompared).trans
    (movedRoot.program.geometric_agreesWith movedRoot.output.val (fun stage =>
      congrArg (fun value : Geometric.GeometricApproximation => value.sample stage) movedRoot.output.property))
  ⟨bridge, inputs, initial, terminal, initialProgram, terminalProgram,
    ⟨leftRegion, leftCompared, leftNamed⟩, ⟨rightRegion, rightCompared, rightNamed⟩⟩

/-- A bridge with equal endpoint indices retains its value under heterogeneous transport. -/
private theorem bridge_eq_cast_of_heq {left right newRight : GaussianPolynomial}
    (first : OwnerBridge left right) (second : OwnerBridge left newRight)
    (same : HEq first second) (rightSame : newRight = right) :
    first = second.cast rfl rightSame := by
  cases rightSame
  exact eq_of_heq same

set_option genInjectivity false in
/-- The saved rebase phase endpoints and their original moved/selected root comparisons.

The phase and bridge are the original retained values, and the moved and
selected target roots come from the supplied saved edge and target Family.
The two finite protection starts are independent.
-/
public structure EdgeRebaseEndpoints
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    (phases : edge.Phases) (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat) where
  /-- Squarefree input family along the retained rebase bridge. -/
  inputs : InteriorStep.Inputs (phases.rebaseBridge sourceIndex)
  /-- Cached initial rebase endpoint at parameter zero. -/
  initial : InteriorStep.Cached (phases.rebaseBridge sourceIndex) inputs 0 InteriorStep.zero_inside
  /-- Cached terminal rebase endpoint at parameter one. -/
  terminal : InteriorStep.Cached (phases.rebaseBridge sourceIndex) inputs 1 InteriorStep.one_inside
  /-- Accelerated root program at the initial rebase endpoint. -/
  initialProgram : InteriorStep.Cached.Program initial
  /-- Accelerated root program at the terminal rebase endpoint. -/
  terminalProgram : InteriorStep.Cached.Program terminal
  /-- Protected factor region and operational comparisons at the initial rebase endpoint. -/
  left : EndpointComparison initialProgram.root last.canonical.frame.polynomial leftStart
    initialProgram.root.approximation
    (roots.get (Fin.cast (reference_degree target.value degree) (phases.moveIndex sourceIndex))).program.approximation
    initialProgram.root.value.name
    (roots.get (Fin.cast (reference_degree target.value degree)
      (phases.moveIndex sourceIndex))).output.val.toApproximation.toNamed
  /-- Protected factor region and operational comparisons at the terminal rebase endpoint. -/
  right : EndpointComparison terminalProgram.root last.canonical.frame.polynomial rightStart
    terminalProgram.root.approximation
    (last.canonical.root last.roots (Fin.cast (reference_degree target.value degree)
      (Unit.Rebase.Matching.Preparation.selected
        (edge.get (Fin.cast (reference_degree target.value degree)
          (phases.moveIndex sourceIndex))).selection))).approximation
    terminalProgram.root.value.name
    (last.canonical.root last.roots (Fin.cast (reference_degree target.value degree)
      (Unit.Rebase.Matching.Preparation.selected
        (edge.get (Fin.cast (reference_degree target.value degree)
          (phases.moveIndex sourceIndex))).selection))).value.name

namespace EdgeRebaseEndpoints

variable {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
  {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
  {first : UnitVertex.Prepared source degree degreeTwo}
  {last : UnitVertex.Prepared target degree degreeTwo}
  {edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
    first.frame last.canonical last.frame}
  {roots : Preparation.Prepared.Roots edge last.roots}
  {phases : edge.Phases} {sourceIndex : first.frame.val.Index} {leftStart rightStart : Nat}

/-- Protected factor region for the initial rebase program over the target frame polynomial. -/
@[expose] public def leftRegion
    (endpoints : EdgeRebaseEndpoints first last edge roots phases sourceIndex leftStart rightStart) :
    FactorRegion endpoints.initialProgram.root last.canonical.frame.polynomial
      (DensePolynomial.constant 1) leftStart :=
  endpoints.left.region

/-- Protected factor region for the terminal rebase program over the target frame polynomial. -/
@[expose] public def rightRegion
    (endpoints : EdgeRebaseEndpoints first last edge roots phases sourceIndex leftStart rightStart) :
    FactorRegion endpoints.terminalProgram.root last.canonical.frame.polynomial
      (DensePolynomial.constant 1) rightStart :=
  endpoints.right.region

/-- Operational approximation equivalence linking the initial rebase program to the moved root. -/
@[expose] public def leftEquivalent
    (endpoints : EdgeRebaseEndpoints first last edge roots phases sourceIndex leftStart rightStart) :
    Equivalence.Equivalent endpoints.initialProgram.root.approximation
      (roots.get (Fin.cast (reference_degree target.value degree)
        (phases.moveIndex sourceIndex))).program.approximation :=
  endpoints.left.equivalent

/-- Operational approximation equivalence linking the terminal rebase program to the selected target root. -/
@[expose] public def rightEquivalent
    (endpoints : EdgeRebaseEndpoints first last edge roots phases sourceIndex leftStart rightStart) :
    Equivalence.Equivalent endpoints.terminalProgram.root.approximation
      (last.canonical.root last.roots (Fin.cast (reference_degree target.value degree)
        (Unit.Rebase.Matching.Preparation.selected
          (edge.get (Fin.cast (reference_degree target.value degree)
            (phases.moveIndex sourceIndex))).selection))).approximation :=
  endpoints.right.equivalent

/-- Named equivalence linking the initial rebase program to the saved moved root output. -/
@[expose] public def leftNamed
    (endpoints : EdgeRebaseEndpoints first last edge roots phases sourceIndex leftStart rightStart) :
    Equivalence.NamedEquivalent endpoints.initialProgram.root.value.name
      (roots.get (Fin.cast (reference_degree target.value degree)
        (phases.moveIndex sourceIndex))).output.val.toApproximation.toNamed :=
  endpoints.left.named

/-- Named equivalence linking the terminal rebase program to the selected target root name. -/
@[expose] public def rightNamed
    (endpoints : EdgeRebaseEndpoints first last edge roots phases sourceIndex leftStart rightStart) :
    Equivalence.NamedEquivalent endpoints.terminalProgram.root.value.name
      (last.canonical.root last.roots (Fin.cast (reference_degree target.value degree)
        (Unit.Rebase.Matching.Preparation.selected
          (edge.get (Fin.cast (reference_degree target.value degree)
            (phases.moveIndex sourceIndex))).selection))).value.name :=
  endpoints.right.named

end EdgeRebaseEndpoints

/-- Every rational clock of the retained rebase bridge has the same target power polynomial. -/
public theorem rebaseBridge_polynomialAt
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases)
    (aligned : (⟨edge, phases⟩ : (prepared : Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (sourceIndex : first.frame.val.Index) (time : Rational) :
    (phases.rebaseBridge sourceIndex).connection.polynomialAt time = rootPolynomial target.value degree := by
  let retained : {value : (prepared : Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases //
      value = Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates} := ⟨⟨edge, phases⟩, aligned⟩
  let bridge := phases.rebaseBridge sourceIndex
  let degreeIndex := Fin.cast (reference_degree target.value degree) (phases.moveIndex sourceIndex)
  let entry := edge.get degreeIndex
  have sameBridge := Preparation.Prepared.Phases.prepared_rebaseBridge
    first.sourceOwners last.sourceStates retained sourceIndex
  have bridgeEq := bridge_eq_cast_of_heq bridge
    (Unit.Rebase.Overlap.Preparation.fromSelection entry.selection).val sameBridge
    (congrArg ChamberFrame.polynomial last.canonical.frame_eq).symm
  change bridge.connection.polynomialAt time = rootPolynomial target.value degree
  rewrite [bridgeEq, OwnerBridge.cast_polynomialAt]
  exact Unit.Rebase.Overlap.Preparation.fromSelection_polynomialAt entry.selection time

/-- Build the original rebase phase's two cached endpoints and compare their saved roots.

The exact producer alignment links the retained phase bridge to the same
entry selection and assignment. The existing saved certificates provide
both nesting witnesses, so no new selection or target root is constructed.
-/
public def prepareEdgeRebaseEndpoints
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    (phases : edge.Phases)
    (aligned : (⟨edge, phases⟩ : (prepared : Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat) :
    EdgeRebaseEndpoints first last edge roots phases sourceIndex leftStart rightStart := by
  let retained : {value : (prepared : Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases //
      value = Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates} := ⟨⟨edge, phases⟩, aligned⟩
  let bridge := phases.rebaseBridge sourceIndex
  let degreeIndex := Fin.cast (reference_degree target.value degree) (phases.moveIndex sourceIndex)
  let entry := edge.get degreeIndex
  let moved := roots.get degreeIndex
  let selectedIndex := Fin.cast (reference_degree target.value degree)
    (Unit.Rebase.Matching.Preparation.selected entry.selection)
  let targetRoot := last.canonical.root last.roots selectedIndex
  have sameBridge := Preparation.Prepared.Phases.prepared_rebaseBridge
    first.sourceOwners last.sourceStates retained sourceIndex
  have bridgeEq := bridge_eq_cast_of_heq bridge
    (Unit.Rebase.Overlap.Preparation.fromSelection entry.selection).val sameBridge
    (congrArg ChamberFrame.polynomial last.canonical.frame_eq).symm
  have bridgeBox : bridge.box = entry.selection.val.refined.box := by
    rewrite [bridgeEq, OwnerBridge.cast_box]
    exact Unit.Rebase.Overlap.Preparation.fromSelection_box entry.selection
  have bridgePolynomial (time : Rational) :
      bridge.connection.polynomialAt time = rootPolynomial target.value degree :=
    rebaseBridge_polynomialAt first last edge phases aligned sourceIndex time
  let inputs : InteriorStep.Inputs bridge := by
    intro time _
    rewrite [bridgePolynomial time]
    exact last.canonical.input
  have targetRead : last.canonical.frame.polynomial = rootPolynomial target.value degree :=
    (congrArg ChamberFrame.polynomial last.canonical.frame_eq).trans
      (Frame.Basic.chamberFrame_polynomial (nonzero_of_normSq_eq_one target.unit) degree degreeTwo)
  let firstReading : {value : GaussianPolynomial // value =
      (Unit.Move.Frame.unitTransportedFrame source.unit target.unit degree degreeTwo small).polynomial} :=
    ⟨last.canonical.frame.polynomial,
    targetRead.trans (Unit.Move.Frame.unitTransportedFrame_polynomial
      source.unit target.unit degree degreeTwo small).symm⟩
  let lastReading : {value : GaussianPolynomial // value = last.canonical.frame.polynomial} :=
    ⟨last.canonical.frame.polynomial, rfl⟩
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
  have movedStrict : bridge.box.StrictInterior entry.track.val.initial.box := by
    rewrite [bridgeBox, ← moved.assignment_refined]
    exact moved.assignment.selection.refined_strict_source
  have selectedStrict : bridge.box.StrictInterior (last.canonical.track selectedIndex).val.initial.box := by
    rewrite [bridgeBox, ← moved.assignment_refined]
    have h := moved.assignment.selection.refined_strict
    rewrite [← moved.canonicalIndex] at h
    exact h
  have targetNonzero : last.canonical.frame.polynomial.isZero = false := by
    rewrite [targetRead]
    exact last.canonical.input.nonzero
  let leftRegion := FactorRegion.ofRootWithUnitCofactorFromValues initial.polynomial.val rfl
    initial.owner.val.box rfl initialProgram.root last.canonical.frame.polynomial
    (targetRead.trans initialPoly.symm) targetNonzero leftStart none
  let rightRegion := FactorRegion.ofRootWithUnitCofactorFromValues terminal.polynomial.val rfl
    terminal.owner.val.box rfl terminalProgram.root last.canonical.frame.polynomial
    (targetRead.trans terminalPoly.symm) targetNonzero rightStart none
  have leftInside : leftRegion.current.box.Refines entry.track.val.initial.box := by
    have inner : leftRegion.current.box.Refines initialProgram.track.initial.box := by
      rewrite [leftRegion.current_eq, initialProgram.root.stateAt_eq]
      exact state_refines_of_le initialProgram.track (Nat.zero_le leftRegion.index)
    rewrite [initialBox] at inner
    exact inner.trans (Box.Refinement.StrictInterior.refines movedStrict)
  have rightInside : rightRegion.current.box.Refines (last.canonical.track selectedIndex).val.initial.box := by
    have inner : rightRegion.current.box.Refines terminalProgram.track.initial.box := by
      rewrite [rightRegion.current_eq, terminalProgram.root.stateAt_eq]
      exact state_refines_of_le terminalProgram.track (Nat.zero_le rightRegion.index)
    rewrite [terminalBox] at inner
    exact inner.trans (Box.Refinement.StrictInterior.refines selectedStrict)
  let leftComparison := (leftRegion.compare_of_eq targetRead last.canonical.input moved.program
    (.inl ⟨leftInside⟩)).symm
  let rightComparison := (rightRegion.compare_of_eq targetRead last.canonical.input targetRoot
    (.inl ⟨rightInside⟩)).symm
  let leftNamed := (initialProgram.root.named_equivalent moved.program leftComparison).trans
    (moved.program.geometric_agreesWith moved.output.val (fun stage =>
      congrArg (fun value : Geometric.GeometricApproximation => value.sample stage) moved.output.property))
  let rightNamed := terminalProgram.root.named_equivalent targetRoot rightComparison
  exact ⟨inputs, initial, terminal, initialProgram, terminalProgram,
    ⟨leftRegion, leftComparison, leftNamed⟩, ⟨rightRegion, rightComparison, rightNamed⟩⟩

/-- The aligned move phase selects the original degree label at the same source index.

The source index is the inverse degree cast of the supplied original label.
The complete retained producer identity links the phase matching to the
same edge entry; the final step compares only the finite index values.
-/
public theorem edgeMoveIndex_eq_label
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases)
    (aligned : (⟨edge, phases⟩ : (prepared : Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (label : Fin degree.value) :
    Fin.cast (reference_degree target.value degree)
      (phases.moveIndex (Fin.cast first.frame_degree.symm label)) = label := by
  let retained : {value : (prepared : Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases //
      value = Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates} := ⟨⟨edge, phases⟩, aligned⟩
  have original := Preparation.Prepared.Phases.prepared_moveIndex
    first.sourceOwners last.sourceStates retained (Fin.cast first.frame_degree.symm label)
  have degreeRead : Fin.cast ((congrArg ChamberFrame.degree first.frame.property).trans
      (Unit.Frame.robustChamberFrame_degree (nonzero_of_normSq_eq_one source.unit)
        source.unit degree degreeTwo)) (Fin.cast first.frame_degree.symm label) = label := by
    apply Fin.ext
    rfl
  exact original.trans degreeRead

/-- Join the actual move terminal program to the actual rebase initial program.

The original selected moved root is the common endpoint. Both input packets
retain their own programs and certified comparison to that saved root; the
phase's exact producer identity supplies the required bounded-index equality.
-/
public def edgeMoveRebaseHandoff
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    (phases : edge.Phases)
    (aligned : (⟨edge, phases⟩ : (prepared : Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (label : Fin degree.value) (moveLeft moveRight rebaseLeft rebaseRight : Nat)
    (move : EdgeMoveEndpoints first last edge roots label moveLeft moveRight)
    (rebase : EdgeRebaseEndpoints first last edge roots phases
      (Fin.cast first.frame_degree.symm label) rebaseLeft rebaseRight) :
    Equivalence.NamedEquivalent move.lastProgram.root.value.name rebase.initialProgram.root.value.name := by
  let selected := Fin.cast (reference_degree target.value degree)
    (phases.moveIndex (Fin.cast first.frame_degree.symm label))
  have sameIndex : selected = label := edgeMoveIndex_eq_label first last edge phases aligned label
  have firstNamed : Equivalence.NamedEquivalent move.lastProgram.root.value.name
      (roots.get label).output.val.toApproximation.toNamed := move.rightNamed
  have secondNamed : Equivalence.NamedEquivalent rebase.initialProgram.root.value.name
      (roots.get selected).output.val.toApproximation.toNamed := rebase.leftNamed
  have secondAtLabel : Equivalence.NamedEquivalent rebase.initialProgram.root.value.name
      (roots.get label).output.val.toApproximation.toNamed :=
    Eq.mp (congrArg (fun position : Fin degree.value =>
      Equivalence.NamedEquivalent rebase.initialProgram.root.value.name
        (roots.get position).output.val.toApproximation.toNamed) sameIndex) secondNamed
  exact firstNamed.trans secondAtLabel.symm

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
