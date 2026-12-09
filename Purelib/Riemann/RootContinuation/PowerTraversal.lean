module

public import Purelib.Riemann.RootContinuation.PowerSubdivision.Points

/-!
# Shared paid points on an original move subdivision

The original dyadic target word drives a linear traversal. Every interior
point is built once and passed as the next source; the two end programs
are the exact cached programs from the original move packet.
-/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.RootIsolation.Owner.Bridge.Basic (OwnerBridge)
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The exact cached anchored point at one retained subdivision endpoint. -/
@[expose] public def EndpointPoint {left right : GaussianPolynomial}
    (bridge : OwnerBridge left right) (inputs : InteriorStep.Inputs bridge)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (endpoint : Subdivision.Endpoint) :=
  AnchoredPoint bridge inputs endpoint.parameter endpoint.inside denominator apart anchor

/-- The existing paid comparison of two exact adjacent anchored products. -/
@[expose] public def NeighborPayment {left right : GaussianPolynomial}
    {bridge : OwnerBridge left right} {inputs : InteriorStep.Inputs bridge}
    {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
    {source target : Subdivision.Endpoint}
    (first : EndpointPoint bridge inputs denominator apart anchor source)
    (last : EndpointPoint bridge inputs denominator apart anchor target)
    (requested : Rational) (targetStart sourceStart : Nat) :=
  (targetProduct : {value : CoherentNamed // value = last.2.2.2.2.val}) ×
    (sourceProduct : {value : CoherentNamed // value = first.2.2.2.2.val}) ×
      Equivalence.Comparison (Name.Sampling.approximation targetProduct.val.name)
        (Name.Sampling.approximation sourceProduct.val.name) targetStart sourceStart requested

/-- Build a point using the supplied bridge, inputs and endpoint coefficient readings. -/
public def pointFromReadings {left right : GaussianPolynomial}
    (bridge : OwnerBridge left right) (inputs : InteriorStep.Inputs bridge)
    (first : {value : GaussianPolynomial // value = left})
    (last : {value : GaussianPolynomial // value = right})
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (clock : Subdivision.Endpoint) : EndpointPoint bridge inputs denominator apart anchor clock :=
  let cache := InteriorStep.Cached.buildFromPolynomials bridge inputs first last clock.parameter clock.inside
  let program := InteriorStep.Cached.Program.accelerate cache
  AnchoredPoint.ofProgram cache program denominator apart anchor

/-- Pay one product comparison using the supplied point-root comparison.

The same denominator and anchor are used on both sides. The resulting finite
payment retains both supplied product owners and the independent starts.
-/
public def anchoredPaymentOfRoot {left right : GaussianPolynomial}
    {bridge : OwnerBridge left right} {inputs : InteriorStep.Inputs bridge}
    {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
    {source target : Subdivision.Endpoint}
    (first : EndpointPoint bridge inputs denominator apart anchor source)
    (last : EndpointPoint bridge inputs denominator apart anchor target)
    (rootComparison : Equivalence.NamedEquivalent last.2.1.root.value.name first.2.1.root.value.name)
    (requested : Rational) (positive : 0 < requested) (targetStart sourceStart : Nat) :
    NeighborPayment first last requested targetStart sourceStart := by
  let relation := AnchoredPoint.product_equivalent last first rootComparison
  let paid := relation.compare targetStart sourceStart requested positive
  exact ⟨⟨last.2.2.2.2.val, rfl⟩, ⟨first.2.2.2.2.val, rfl⟩, paid⟩

section

universe u

/-- Ordered point and payment tails over the original list of target occurrences.

Each recursive tail is indexed by the exact next point supplied as its
previous target. This retains one point value at a shared boundary.
-/
@[expose] public def AnchoredSteps {left right : GaussianPolynomial}
    (bridge : OwnerBridge left right) (inputs : InteriorStep.Inputs bridge)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (targetStart sourceStart : Nat) :
    (current : Subdivision.Endpoint) → EndpointPoint bridge inputs denominator apart anchor current →
      List Subdivision.Endpoint → Type (max 1 u)
  | _, _, [] => PUnit
  | _, point, next :: remaining =>
      (nextPoint : EndpointPoint bridge inputs denominator apart anchor next) ×
        NeighborPayment point nextPoint requested targetStart sourceStart ×
          AnchoredSteps bridge inputs denominator apart anchor requested targetStart sourceStart
            next nextPoint remaining

end

/-- The final retained point in an ordered tail is the supplied original terminal point. -/
@[expose] public def AnchoredSteps.endsWith {left right : GaussianPolynomial}
    {bridge : OwnerBridge left right} {inputs : InteriorStep.Inputs bridge}
    {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
    {requested : Rational} {targetStart sourceStart : Nat}
    (terminal : EndpointPoint bridge inputs denominator apart anchor
      (⟨1, InteriorStep.one_inside⟩ : Subdivision.Endpoint)) :
    ∀ (current : Subdivision.Endpoint) (point : EndpointPoint bridge inputs denominator apart anchor current)
      (targets : List Subdivision.Endpoint),
      AnchoredSteps bridge inputs denominator apart anchor requested targetStart sourceStart
        current point targets → Prop
  | _, point, [], _ => HEq point terminal
  | _, _, next :: remaining, steps => endsWith terminal next steps.1 remaining steps.2.2

/-- Reindexing a supplied point along endpoint identity keeps its complete original value. -/
private theorem endpointPoint_transport_heq {left right : GaussianPolynomial}
    {bridge : OwnerBridge left right} {inputs : InteriorStep.Inputs bridge}
    {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
    {first last : Subdivision.Endpoint} (same : first = last)
    (point : EndpointPoint bridge inputs denominator apart anchor last) :
    HEq (Eq.mpr (congrArg (EndpointPoint bridge inputs denominator apart anchor) same) point) point := by
  cases same
  rfl

section

universe u

variable {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
  {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
  (first : UnitVertex.Prepared source degree degreeTwo)
  (last : UnitVertex.Prepared target degree degreeTwo)
  (move : Unit.Move.Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
    first.frame last.canonical last.frame)
  (roots : Unit.Move.Path.Preparation.Prepared.Roots move last.roots)
  (label : Fin degree.value) (leftStart rightStart : Nat)

set_option genInjectivity false in
/-- The saved original endpoint programs, dyadic target word and all ordered paid point steps. -/
public structure MovePointPath
    (packet : EdgeMoveEndpoints first last move roots label leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (initial _rootTargetStart _rootSourceStart targetStart sourceStart : Nat)
    (clocks : EdgeMoveClocks first last move roots label leftStart rightStart packet
      denominator apart anchor requested initial) : Type (max 1 u) where
  /-- Dyadic target word paired with its subdivision identity. -/
  targets : {value : List Subdivision.Endpoint //
    value = Subdivision.dyadicTargets clocks.2.1.stage
      ⟨0, InteriorStep.zero_inside⟩ ⟨1, InteriorStep.one_inside⟩}
  /-- Initial anchored point paired with its cached endpoint-program identity. -/
  initialPoint : {value : EndpointPoint packet.actualBridge.val packet.actualInputs denominator apart anchor
      ⟨0, InteriorStep.zero_inside⟩ //
    value = AnchoredPoint.ofProgram packet.firstPoint packet.firstProgram denominator apart anchor}
  /-- Terminal anchored point paired with its cached endpoint-program identity. -/
  terminalPoint : {value : EndpointPoint packet.actualBridge.val packet.actualInputs denominator apart anchor
      ⟨1, InteriorStep.one_inside⟩ //
    value = AnchoredPoint.ofProgram packet.lastPoint packet.lastProgram denominator apart anchor}
  /-- Ordered paid anchored steps paired with their terminal-point agreement. -/
  steps : {steps : AnchoredSteps.{u} packet.actualBridge.val packet.actualInputs denominator apart anchor
      requested targetStart sourceStart ⟨0, InteriorStep.zero_inside⟩ initialPoint.val targets.val //
    AnchoredSteps.endsWith.{u} terminalPoint.val ⟨0, InteriorStep.zero_inside⟩ initialPoint.val targets.val steps}

end

-- The comparisons retain the product starts. The root starts control the
-- intermediate root comparisons used to construct each product comparison.

/-- A remaining original edge word is covered by the supplied original edge list. -/
@[expose] public def TargetCoverage (whole : List Subdivision.ParameterEdge)
    (current : Subdivision.Endpoint) (targets : List Subdivision.Endpoint) : Prop :=
  ∀ edge, edge ∈ Subdivision.parameterEdgesFrom current targets → edge ∈ whole

/-- The retained point steps end in the supplied original terminal point. -/
@[expose] public def RetainedSteps {left right : GaussianPolynomial}
    {bridge : OwnerBridge left right} {inputs : InteriorStep.Inputs bridge}
    {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
    (requested : Rational) (targetStart sourceStart : Nat)
    (terminal : EndpointPoint bridge inputs denominator apart anchor
      (⟨1, InteriorStep.one_inside⟩ : Subdivision.Endpoint))
    (current : Subdivision.Endpoint) (point : EndpointPoint bridge inputs denominator apart anchor current)
    (targets : List Subdivision.Endpoint) :=
  {steps : AnchoredSteps bridge inputs denominator apart anchor requested targetStart sourceStart
    current point targets // AnchoredSteps.endsWith terminal current point targets steps}

/-- A supplied point factory retains the same original point family. -/
@[expose] public def PointFactory {left right : GaussianPolynomial}
    (bridge : OwnerBridge left right) (inputs : InteriorStep.Inputs bridge)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed) :=
  (endpoint : Subdivision.Endpoint) → EndpointPoint bridge inputs denominator apart anchor endpoint

/-- A supplied paid edge operation consumes the two actual cached points. -/
@[expose] public def NeighborFactory {left right : GaussianPolynomial}
    (bridge : OwnerBridge left right) (inputs : InteriorStep.Inputs bridge)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (targetStart sourceStart : Nat) (whole : List Subdivision.ParameterEdge) :=
  ∀ (current next : Subdivision.Endpoint)
    (point : EndpointPoint bridge inputs denominator apart anchor current)
    (nextPoint : EndpointPoint bridge inputs denominator apart anchor next),
    (⟨current, next⟩ : Subdivision.ParameterEdge) ∈ whole →
      NeighborPayment point nextPoint requested targetStart sourceStart

/-- Closed callable signature for the structurally recursive original-target traversal. -/
@[expose] public def BuildAnchoredSteps : Type _ :=
  ∀ {left right : GaussianPolynomial} {bridge : OwnerBridge left right} {inputs : InteriorStep.Inputs bridge}
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (targetStart sourceStart : Nat) (whole : List Subdivision.ParameterEdge)
    (_pointAt : PointFactory bridge inputs denominator apart anchor)
    (_pay : NeighborFactory bridge inputs denominator apart anchor requested targetStart sourceStart whole)
    (terminal : EndpointPoint bridge inputs denominator apart anchor
      (⟨1, InteriorStep.one_inside⟩ : Subdivision.Endpoint))
    (current : Subdivision.Endpoint) (point : EndpointPoint bridge inputs denominator apart anchor current)
    (targets : List Subdivision.Endpoint),
    targets ≠ [] → Subdivision.finalTarget current targets = ⟨1, InteriorStep.one_inside⟩ →
    TargetCoverage whole current targets →
    RetainedSteps requested targetStart sourceStart terminal current point targets

/-- Consume original targets once, sharing each just-created point with the next original edge. -/
public def buildAnchoredSteps : BuildAnchoredSteps := by
  intro left right bridge inputs denominator apart anchor requested targetStart sourceStart whole
    pointAt pay terminal current point targets
  induction targets generalizing current point with
  | nil =>
      intro nonempty _ _
      exact False.elim (nonempty rfl)
  | cons next remaining inductionHypothesis =>
      intro _ final covered
      cases remaining with
      | nil =>
          have nextRead : next = (⟨1, InteriorStep.one_inside⟩ : Subdivision.Endpoint) := final
          let nextPoint : EndpointPoint bridge inputs denominator apart anchor next :=
            Eq.mpr (congrArg (EndpointPoint bridge inputs denominator apart anchor) nextRead) terminal
          have member : (⟨current, next⟩ : Subdivision.ParameterEdge) ∈ whole :=
            covered _ (List.Mem.head _)
          let paid := pay current next point nextPoint member
          have finalRead : HEq nextPoint terminal := endpointPoint_transport_heq nextRead terminal
          exact ⟨⟨nextPoint, paid, PUnit.unit⟩, finalRead⟩
      | cons following rest =>
          let nextPoint := pointAt next
          have member : (⟨current, next⟩ : Subdivision.ParameterEdge) ∈ whole :=
            covered _ (List.Mem.head _)
          let paid := pay current next point nextPoint member
          have tailCovered : TargetCoverage whole next (following :: rest) := by
            intro nextEdge inTail
            apply covered nextEdge
            exact List.Mem.tail (⟨current, next⟩ : Subdivision.ParameterEdge) inTail
          have tailFinal : Subdivision.finalTarget next (following :: rest) =
              (⟨1, InteriorStep.one_inside⟩ : Subdivision.Endpoint) := final
          let tail := inductionHypothesis next nextPoint (by intro same; cases same) tailFinal tailCovered
          exact ⟨⟨nextPoint, paid, tail.val⟩, tail.property⟩

section

universe u

set_option genInjectivity false in
/-- Actual endpoint programs, ordered clock word and shared paid point steps. -/
public structure AnchoredPointPath {left right : GaussianPolynomial}
    (bridge : OwnerBridge left right) (inputs : InteriorStep.Inputs bridge)
    (initial : InteriorStep.Cached bridge inputs 0 InteriorStep.zero_inside)
    (initialProgram : InteriorStep.Cached.Program initial)
    (terminal : InteriorStep.Cached bridge inputs 1 InteriorStep.one_inside)
    (terminalProgram : InteriorStep.Cached.Program terminal)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (targetStart sourceStart : Nat) (targets : List Subdivision.Endpoint) : Type (max 1 u) where
  /-- Retained target clock list paired with its supplied list identity. -/
  retainedTargets : {value : List Subdivision.Endpoint // value = targets}
  /-- Initial anchored point paired with its cached endpoint-program identity. -/
  startPoint : {value : EndpointPoint bridge inputs denominator apart anchor ⟨0, InteriorStep.zero_inside⟩ //
    value = AnchoredPoint.ofProgram initial initialProgram denominator apart anchor}
  /-- Terminal anchored point paired with its cached endpoint-program identity. -/
  endPoint : {value : EndpointPoint bridge inputs denominator apart anchor ⟨1, InteriorStep.one_inside⟩ //
    value = AnchoredPoint.ofProgram terminal terminalProgram denominator apart anchor}
  /-- Ordered paid anchored steps paired with their terminal-point agreement. -/
  steps : {steps : AnchoredSteps.{u} bridge inputs denominator apart anchor requested targetStart sourceStart
      ⟨0, InteriorStep.zero_inside⟩ startPoint.val retainedTargets.val //
    AnchoredSteps.endsWith.{u} endPoint.val ⟨0, InteriorStep.zero_inside⟩ startPoint.val
      retainedTargets.val steps}

end

/-- Prepare the same ordered path from actual bridge, endpoint and payment values.

The coefficient readings are supplied as values, so preparing the point
factory does not reconstruct the bridge or extract endpoint data per clock.
The supplied payment consumes the two actual points at each original edge.
-/
public def prepareAnchoredPointPath {left right : GaussianPolynomial}
    (bridge : OwnerBridge left right) (inputs : InteriorStep.Inputs bridge)
    (firstReading : {value : GaussianPolynomial // value = left})
    (lastReading : {value : GaussianPolynomial // value = right})
    (initial : InteriorStep.Cached bridge inputs 0 InteriorStep.zero_inside)
    (initialProgram : InteriorStep.Cached.Program initial)
    (terminal : InteriorStep.Cached bridge inputs 1 InteriorStep.one_inside)
    (terminalProgram : InteriorStep.Cached.Program terminal)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (targetStart sourceStart stage : Nat)
    (targets : {value : List Subdivision.Endpoint // value = Subdivision.dyadicTargets stage
      ⟨0, InteriorStep.zero_inside⟩ ⟨1, InteriorStep.one_inside⟩})
    (pay : NeighborFactory bridge inputs denominator apart anchor requested targetStart sourceStart
      (Subdivision.dyadicEdges stage ⟨0, InteriorStep.zero_inside⟩ ⟨1, InteriorStep.one_inside⟩)) :
    AnchoredPointPath bridge inputs initial initialProgram terminal terminalProgram denominator apart anchor
      requested targetStart sourceStart targets.val := by
  let zero : Subdivision.Endpoint := ⟨0, InteriorStep.zero_inside⟩
  let one : Subdivision.Endpoint := ⟨1, InteriorStep.one_inside⟩
  let start : EndpointPoint bridge inputs denominator apart anchor zero :=
    AnchoredPoint.ofProgram initial initialProgram denominator apart anchor
  let finish : EndpointPoint bridge inputs denominator apart anchor one :=
    AnchoredPoint.ofProgram terminal terminalProgram denominator apart anchor
  have count : 0 < targets.val.length := by
    rewrite [targets.property, Subdivision.dyadicTargets_length]
    exact Nat.pow_pos (by decide)
  have nonempty : targets.val ≠ [] := by
    intro same
    have impossible : targets.val.length = 0 := congrArg List.length same
    exact Nat.ne_of_gt count impossible
  have final : Subdivision.finalTarget zero targets.val = one := by
    rewrite [targets.property]
    exact Subdivision.dyadicTargets_finalTarget stage zero one
  let whole := Subdivision.dyadicEdges stage zero one
  let pointAt : PointFactory bridge inputs denominator apart anchor :=
    fun clock => pointFromReadings bridge inputs firstReading lastReading denominator apart anchor clock
  have covered : TargetCoverage whole zero targets.val := by
    intro segment member
    change segment ∈ Subdivision.dyadicEdges stage zero one
    rewrite [← Subdivision.parameterEdgesFrom_dyadicTargets stage zero one, ← targets.property]
    exact member
  let steps := buildAnchoredSteps denominator apart anchor requested targetStart sourceStart whole
    pointAt pay finish zero start targets.val nonempty final covered
  exact ⟨⟨targets.val, rfl⟩, ⟨start, rfl⟩, ⟨finish, rfl⟩, steps⟩

/-- Complete callable type for linear construction on the original dyadic word. -/
@[expose] public def PrepareMovePointPath : Type _ :=
  ∀ {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (move : Unit.Move.Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Unit.Move.Path.Preparation.Prepared.Roots move last.roots)
    (label : Fin degree.value) (leftStart rightStart : Nat)
    (packet : EdgeMoveEndpoints first last move roots label leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (initial rootTargetStart rootSourceStart targetStart sourceStart : Nat)
    (clocks : EdgeMoveClocks first last move roots label leftStart rightStart packet
      denominator apart anchor requested initial),
    MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor requested
      initial rootTargetStart rootSourceStart targetStart sourceStart clocks

/-- Construct the same ordered points and comparisons from the supplied packet and clock payment. -/
public def prepareMovePointPath : PrepareMovePointPath := by
  intro source target degree degreeTwo small first last move roots label leftStart rightStart packet
    denominator apart anchor requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks
  let zero : Subdivision.Endpoint := ⟨0, InteriorStep.zero_inside⟩
  let one : Subdivision.Endpoint := ⟨1, InteriorStep.one_inside⟩
  let terminal : EndpointPoint packet.actualBridge.val packet.actualInputs denominator apart anchor one :=
    AnchoredPoint.ofProgram packet.lastPoint packet.lastProgram denominator apart anchor
  let start : EndpointPoint packet.actualBridge.val packet.actualInputs denominator apart anchor zero :=
    AnchoredPoint.ofProgram packet.firstPoint packet.firstProgram denominator apart anchor
  let targets := Subdivision.dyadicTargets clocks.2.1.stage zero one
  have positive : 0 < targets.length :=
    (show 0 < (2 : Nat) ^ clocks.2.1.stage from Nat.pow_pos (by decide)).trans_eq
      (Subdivision.dyadicTargets_length clocks.2.1.stage zero one).symm
  have nonempty : targets ≠ [] := by
    intro same
    have impossible : targets.length = 0 := congrArg List.length same
    exact Nat.ne_of_gt positive impossible
  have final : Subdivision.finalTarget zero targets = one :=
    Subdivision.dyadicTargets_finalTarget clocks.2.1.stage zero one
  let whole := Subdivision.dyadicEdges clocks.2.1.stage zero one
  let pointAt : PointFactory packet.actualBridge.val packet.actualInputs denominator apart anchor :=
    fun endpoint => prepareMovePoint first last move roots label leftStart rightStart packet
      denominator apart anchor endpoint
  let pay : NeighborFactory packet.actualBridge.val packet.actualInputs denominator apart anchor requested
      targetStart sourceStart whole := by
    intro current next point nextPoint member
    exact compareMovePoints first last move roots label leftStart rightStart packet
      denominator apart anchor requested initial clocks ⟨current, next⟩ member point nextPoint
      rootTargetStart rootSourceStart targetStart sourceStart
  have covered : TargetCoverage whole zero targets := by
    intro edge member
    change edge ∈ Subdivision.dyadicEdges clocks.2.1.stage zero one
    rewrite [← Subdivision.parameterEdgesFrom_dyadicTargets clocks.2.1.stage zero one]
    exact member
  let steps := buildAnchoredSteps denominator apart anchor requested targetStart sourceStart whole
    pointAt pay terminal zero start targets nonempty final covered
  exact ⟨⟨targets, rfl⟩, ⟨start, rfl⟩, ⟨terminal, rfl⟩, steps⟩

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
