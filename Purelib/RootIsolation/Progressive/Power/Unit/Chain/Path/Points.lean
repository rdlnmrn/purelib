module

public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Clocks
public import Purelib.Riemann.RootContinuation.PowerTraversal
import Purelib.Riemann.RootContinuation.PowerSubdivision.Points
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.RootIsolation.Owner.Bridge.Basic

/-!
# Shared paid subdivision points on a saved chain head

The existing head packet and its paid clock selection supply the original
bridge, programs and ordered dyadic point path. No phase or clock is prepared.
-/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Owner.Bridge.Basic (OwnerBridge)

/-- The callable type for the original first coherent value at a saved head. -/
@[expose] public def MoveEndpointsHead.FirstValue : Type _ :=
  ∀ {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start finish : UnitVertex}
    (chain : UnitChain degree degreeTwo start finish) (positive : 0 < chain.sourceVertices.length)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (phases : Phases chain entries terminal edges) (label : Fin degree.value)
    (leftStart rightStart : Nat)
    (move : MoveEndpointsHead chain entries terminal edges roots phases positive label leftStart rightStart),
    {value : CoherentNamed // value.name = move.1}

/-- Read the original first program and its exact name from a retained edge packet. -/
private def packetFirstValue
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo) (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots) (label : Fin degree.value)
    (leftStart rightStart : Nat) (name : Named)
    (retained : {packet : Interior.EdgeMoveEndpoints first last edge roots label leftStart rightStart //
      packet.firstProgram.root.value.name = name}) : {value : CoherentNamed // value.name = name} :=
  ⟨retained.val.firstProgram.root.value, retained.property⟩

/-- Read the actual coherent first program value from the supplied saved move packet.

The stored payload supplies the whole original coherent value, including its
operations and laws. Its saved name equality links that value to the existing
source handoff. No endpoint program is prepared again.
-/
public def MoveEndpointsHead.firstValue : MoveEndpointsHead.FirstValue := by
  intro degree degreeTwo start finish chain positive
  cases chain with
  | nil vertex => exact (Nat.not_lt_zero _ positive).elim
  | cons small remaining =>
      intro entries terminal edges roots phases label leftStart rightStart move
      exact packetFirstValue entries.1 (startPreparation remaining entries.2 terminal)
        edges.1 roots.1 label leftStart rightStart move.1 move.2.2.2

/-- The selected value is exactly the first program value retained in the head packet. -/
public theorem MoveEndpointsHead.firstValue_cons
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start middle finish : UnitVertex}
    (small : UnitMoveSmall start.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (positive : 0 < (UnitChain.cons small remaining).sourceVertices.length)
    (entries : SourcePreparations (UnitChain.cons small remaining))
    (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (UnitChain.cons small remaining) entries terminal)
    (roots : RootEntries (UnitChain.cons small remaining) entries terminal edges)
    (phases : Phases (UnitChain.cons small remaining) entries terminal edges)
    (label : Fin degree.value) (leftStart rightStart : Nat)
    (move : MoveEndpointsHead (UnitChain.cons small remaining) entries terminal edges roots phases
      positive label leftStart rightStart) :
    (MoveEndpointsHead.firstValue (UnitChain.cons small remaining) positive entries terminal edges roots phases
      label leftStart rightStart move).val = move.2.2.2.val.firstProgram.root.value := (rfl)

/-- The exact ordered point path of the same retained head packet and clocks. -/
@[expose] public def MovePointPathHead {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (edges : EdgeEntries chain entries terminal) → (roots : RootEntries chain entries terminal edges) →
      (phases : Phases chain entries terminal edges) → (positive : 0 < chain.sourceVertices.length) →
      (label : Fin degree.value) → (moveLeft moveRight : Nat) →
      (move : MoveEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight) →
      (denominator : CoherentNamed) → (apart : Named.Apart denominator.name) → (anchor : CoherentNamed) →
      (requested : Rational) → (initial : Nat) →
      (clocks : MoveClocksHead chain entries terminal edges roots phases positive label moveLeft moveRight move
        denominator apart anchor requested initial) →
      (rootTargetStart rootSourceStart targetStart sourceStart : Nat) → Type _
  | _, _, .nil _, _, _, _, _, _, positive, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      (Nat.not_lt_zero _ positive).elim
  | _, _, .cons _ remaining, entries, terminal, edges, roots, _, _, label, moveLeft, moveRight, move,
      denominator, apart, anchor, requested, initial, clocks, rootTargetStart, rootSourceStart,
      targetStart, sourceStart =>
    let target := startPreparation remaining entries.2 terminal
    Interior.MovePointPath entries.1 target edges.1 roots.1 label moveLeft moveRight move.2.2.2.val
      denominator apart anchor requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks

/-- Closed callable type for the same head packet's point-path construction. -/
@[expose] public def PrepareMovePointPathHead : Type _ :=
  ∀ {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start finish : UnitVertex}
    (chain : UnitChain degree degreeTwo start finish) (positive : 0 < chain.sourceVertices.length)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (phases : Phases chain entries terminal edges) (label : Fin degree.value)
    (moveLeft moveRight : Nat)
    (move : MoveEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (initial : Nat)
    (clocks : MoveClocksHead chain entries terminal edges roots phases positive label moveLeft moveRight move
      denominator apart anchor requested initial)
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat),
    MovePointPathHead chain entries terminal edges roots phases positive label moveLeft moveRight move
      denominator apart anchor requested initial clocks rootTargetStart rootSourceStart targetStart sourceStart

/-- Prepare shared dyadic points using the same supplied head packet and paid clocks.

The actual point path consumes the original packet and callback exactly once.
The endpoint programs, bridge, source/target values and paid stage remain
those retained by the supplied head and clock preparation.
-/
public def prepareMovePointPathHead : PrepareMovePointPathHead := by
  intro degree degreeTwo start finish chain positive entries terminal edges roots phases label
    moveLeft moveRight move denominator apart anchor requested initial clocks
    rootTargetStart rootSourceStart targetStart sourceStart
  cases chain with
  | nil vertex => exact (Nat.not_lt_zero _ positive).elim
  | cons small remaining =>
      let target := startPreparation remaining entries.2 terminal
      exact Interior.prepareMovePointPath entries.1 target edges.1 roots.1 label moveLeft moveRight
        move.2.2.2.val denominator apart anchor requested initial
        rootTargetStart rootSourceStart targetStart sourceStart clocks

/-- The exact initial root, normalized quotient, and product from a retained point path. -/
@[expose] public def MovePointPathHead.InitialValues : Type _ :=
  ∀ {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start finish : UnitVertex}
    (chain : UnitChain degree degreeTwo start finish) (positive : 0 < chain.sourceVertices.length)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (phases : Phases chain entries terminal edges) (label : Fin degree.value) (moveLeft moveRight : Nat)
    (move : MoveEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (initial : Nat)
    (clocks : MoveClocksHead chain entries terminal edges roots phases positive label moveLeft moveRight move
      denominator apart anchor requested initial)
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat)
    (_path : MovePointPathHead chain entries terminal edges roots phases positive label moveLeft moveRight move
      denominator apart anchor requested initial clocks rootTargetStart rootSourceStart targetStart sourceStart),
    (first : {value : CoherentNamed // value.name = move.1}) ×
      (normalized : {value : CoherentNamed // value = CoherentNamed.div first.val denominator apart}) ×
        {value : CoherentNamed // value = CoherentNamed.mul anchor normalized.val}

/-- Read a stored point's original root, quotient and product at its saved name.

The point readback supplies the same original program, and the name readback
moves only the equality in the first field. Both numerical payloads are
read from the supplied point.
-/
private def initialPointValues {left right : CoefficientPolynomial}
    {bridge : OwnerBridge left right} {inputs : InteriorStep.Inputs bridge}
    {time : Rational} {inside : InteriorStep.Inside time}
    (cached : InteriorStep.Cached bridge inputs time inside)
    (program : InteriorStep.Cached.Program cached)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (point : {value : Interior.AnchoredPoint bridge inputs time inside denominator apart anchor //
      value = Interior.AnchoredPoint.ofProgram cached program denominator apart anchor})
    (name : Named) (read : program.root.value.name = name) :
    (first : {value : CoherentNamed // value.name = name}) ×
      (normalized : {value : CoherentNamed // value = CoherentNamed.div first.val denominator apart}) ×
        {value : CoherentNamed // value = CoherentNamed.mul anchor normalized.val} := by
  let value := point.val
  have selected := congrArg
    (fun entry : Interior.AnchoredPoint bridge inputs time inside denominator apart anchor =>
      entry.2.1.root.value.name) point.property
  have source := congrArg CoherentNamed.name
    (Interior.AnchoredPoint.ofProgram_rootValue cached program denominator apart anchor)
  exact ⟨⟨value.2.1.root.value, selected.trans (source.trans read)⟩, value.2.2.2.1, value.2.2.2.2⟩

/-- Read the root, quotient and product owned by the stored initial point of an edge.

The point's original move packet supplies the name readback. Both numerical
payloads are read directly from the supplied point.
-/
private def packetInitialValues
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo) (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots) (label : Fin degree.value)
    (leftStart rightStart : Nat) (name : Named)
    (retained : {packet : Interior.EdgeMoveEndpoints first last edge roots label leftStart rightStart //
      packet.firstProgram.root.value.name = name})
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (point : {value : Interior.EndpointPoint retained.val.actualBridge.val retained.val.actualInputs
      denominator apart anchor ⟨0, InteriorStep.zero_inside⟩ //
        value = Interior.AnchoredPoint.ofProgram retained.val.firstPoint retained.val.firstProgram
          denominator apart anchor}) :
    (root : {value : CoherentNamed // value.name = name}) ×
      (normalized : {value : CoherentNamed // value = CoherentNamed.div root.val denominator apart}) ×
        {value : CoherentNamed // value = CoherentNamed.mul anchor normalized.val} :=
  initialPointValues retained.val.firstPoint retained.val.firstProgram denominator apart anchor point
    name retained.property

/-- Read the actual initial point's root, normalized quotient and product without rebuilding them. -/
public def MovePointPathHead.initialValues : MovePointPathHead.InitialValues := by
  intro degree degreeTwo start finish chain positive
  cases chain with
  | nil vertex => exact (Nat.not_lt_zero _ positive).elim
  | cons small remaining =>
      intro entries terminal edges roots phases label moveLeft moveRight move denominator apart anchor
        requested initial clocks rootTargetStart rootSourceStart targetStart sourceStart path
      exact packetInitialValues entries.1 (startPreparation remaining entries.2 terminal)
        edges.1 roots.1 label moveLeft moveRight move.1 move.2.2.2 denominator apart anchor path.initialPoint

/-- Read the initial anchored product directly from the cached first point. -/
@[expose] public def MovePointPathHead.initialProduct
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start middle finish : UnitVertex}
    (small : UnitMoveSmall start.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (positive : 0 < (UnitChain.cons small remaining).sourceVertices.length)
    (entries : SourcePreparations (UnitChain.cons small remaining))
    (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (UnitChain.cons small remaining) entries terminal)
    (roots : RootEntries (UnitChain.cons small remaining) entries terminal edges)
    (phases : Phases (UnitChain.cons small remaining) entries terminal edges)
    (label : Fin degree.value) (moveLeft moveRight : Nat)
    (move : MoveEndpointsHead (UnitChain.cons small remaining) entries terminal edges roots phases
      positive label moveLeft moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (initial : Nat)
    (clocks : MoveClocksHead (UnitChain.cons small remaining) entries terminal edges roots phases
      positive label moveLeft moveRight move denominator apart anchor requested initial)
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat)
    (path : MovePointPathHead (UnitChain.cons small remaining) entries terminal edges roots phases
      positive label moveLeft moveRight move denominator apart anchor requested initial clocks
      rootTargetStart rootSourceStart targetStart sourceStart) : CoherentNamed :=
  path.initialPoint.val.2.2.2.2.val

/-- The initial-value view retains exactly the supplied path's original product. -/
public theorem MovePointPathHead.initialValues_product_cons
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start middle finish : UnitVertex}
    (small : UnitMoveSmall start.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (positive : 0 < (UnitChain.cons small remaining).sourceVertices.length)
    (entries : SourcePreparations (UnitChain.cons small remaining))
    (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (UnitChain.cons small remaining) entries terminal)
    (roots : RootEntries (UnitChain.cons small remaining) entries terminal edges)
    (phases : Phases (UnitChain.cons small remaining) entries terminal edges)
    (label : Fin degree.value) (moveLeft moveRight : Nat)
    (move : MoveEndpointsHead (UnitChain.cons small remaining) entries terminal edges roots phases
      positive label moveLeft moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (initial : Nat)
    (clocks : MoveClocksHead (UnitChain.cons small remaining) entries terminal edges roots phases
      positive label moveLeft moveRight move denominator apart anchor requested initial)
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat)
    (path : MovePointPathHead (UnitChain.cons small remaining) entries terminal edges roots phases
      positive label moveLeft moveRight move denominator apart anchor requested initial clocks
      rootTargetStart rootSourceStart targetStart sourceStart) :
    (MovePointPathHead.initialValues (UnitChain.cons small remaining) positive entries terminal edges roots phases
      label moveLeft moveRight move denominator apart anchor requested initial clocks
      rootTargetStart rootSourceStart targetStart sourceStart path).2.2.val =
      MovePointPathHead.initialProduct small remaining positive entries terminal edges roots phases
        label moveLeft moveRight move denominator apart anchor requested initial clocks
        rootTargetStart rootSourceStart targetStart sourceStart path := (rfl)

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
