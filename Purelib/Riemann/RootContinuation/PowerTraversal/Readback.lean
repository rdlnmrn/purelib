module

public import Purelib.Riemann.RootContinuation.PowerTraversal
public import Purelib.Approximation.Gaussian.Equivalence.Chain
public import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
import Purelib.Polynomial.Power.Gaussian.Reference

/-! # Bounded readback of the original paid points and their neighboring comparisons -/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Provenance.Power (PowerIdentity)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Power.Gaussian (reference_degree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.RootIsolation.Owner.Bridge.Basic (OwnerBridge)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

namespace AnchoredSteps

variable {left right : GaussianPolynomial} {bridge : OwnerBridge left right}
  {inputs : InteriorStep.Inputs bridge}
  {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
  {requested : Rational} {targetStart sourceStart : Nat}

/-- Read the complete original point at its bounded occurrence, including the original source.

A successor occurrence follows the stored tail indexed by the exact
point already supplied to the neighboring comparison.
-/
@[expose] public def pointAt :
    ∀ (current : Subdivision.Endpoint) (point : EndpointPoint bridge inputs denominator apart anchor current)
      (targets : List Subdivision.Endpoint),
      AnchoredSteps bridge inputs denominator apart anchor requested targetStart sourceStart current point targets →
      (index : Fin (targets.length + 1)) →
      EndpointPoint bridge inputs denominator apart anchor ((current :: targets).get index)
  | _, point, _, _, ⟨0, _⟩ => point
  | _, _, [], _, ⟨index + 1, bound⟩ => (Nat.not_lt_zero index (Nat.lt_of_succ_lt_succ bound)).elim
  | _, _, next :: remaining, steps, ⟨index + 1, bound⟩ =>
    pointAt next steps.1 remaining steps.2.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- The zeroth occurrence is the same complete original source point. -/
public theorem pointAt_zero (current : Subdivision.Endpoint)
    (point : EndpointPoint bridge inputs denominator apart anchor current) (targets : List Subdivision.Endpoint)
    (steps : AnchoredSteps bridge inputs denominator apart anchor requested targetStart sourceStart
      current point targets) :
    pointAt current point targets steps ⟨0, Nat.zero_lt_succ _⟩ = point := by
  cases targets with
  | nil => rfl
  | cons head tail => rfl

/-- Read the actual paid comparison between the two consecutive original point occurrences.

Both point programs come from the same retained tail. The comparison's
request and independently paid starts are preserved.
-/
public def paymentAt :
    ∀ (current : Subdivision.Endpoint) (point : EndpointPoint bridge inputs denominator apart anchor current)
      (targets : List Subdivision.Endpoint)
      (steps : AnchoredSteps bridge inputs denominator apart anchor requested targetStart sourceStart
        current point targets) (index : Fin targets.length),
      NeighborPayment (pointAt current point targets steps index.castSucc)
        (pointAt current point targets steps index.succ) requested targetStart sourceStart
  | _, _, [], _, index => Fin.elim0 index
  | current, point, next :: remaining, steps, ⟨0, _⟩ =>
    let index : Fin (next :: remaining).length := ⟨0, Nat.zero_lt_succ _⟩
    have first : pointAt current point (next :: remaining) steps index.castSucc = point :=
      pointAt_zero current point (next :: remaining) steps
    have last : pointAt current point (next :: remaining) steps index.succ = steps.1 :=
      pointAt_zero next steps.1 remaining steps.2.2
    Eq.mpr (congrArg₂ (fun source target => NeighborPayment source target requested targetStart sourceStart)
      first last) steps.2.1
  | _, _, next :: remaining, steps, ⟨index + 1, bound⟩ =>
    paymentAt next steps.1 remaining steps.2.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

end AnchoredSteps

namespace MovePointPath

variable {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
  {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
  {first : UnitVertex.Prepared source degree degreeTwo} {last : UnitVertex.Prepared target degree degreeTwo}
  {move : Unit.Move.Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
    first.frame last.canonical last.frame}
  {roots : Unit.Move.Path.Preparation.Prepared.Roots move last.roots}
  {label : Fin degree.value} {leftStart rightStart : Nat}
  {packet : EdgeMoveEndpoints first last move roots label leftStart rightStart}
  {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
  {requested : Rational} {initial rootTargetStart rootSourceStart targetStart sourceStart : Nat}
  {clocks : EdgeMoveClocks first last move roots label leftStart rightStart packet
    denominator apart anchor requested initial}

/-- Read an original paid move point on the path's own retained forward clock word. -/
@[expose] public def pointAt
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks)
    (index : Fin (path.targets.val.length + 1)) :
    EndpointPoint packet.actualBridge.val packet.actualInputs denominator apart anchor
      ((⟨0, InteriorStep.zero_inside⟩ :: path.targets.val).get index) :=
  AnchoredSteps.pointAt _ path.initialPoint.val path.targets.val path.steps.val index

/-- Read the paid comparison of the same original move points at consecutive saved forward clocks. -/
public def paymentAt
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks)
    (index : Fin path.targets.val.length) :
    NeighborPayment (path.pointAt index.castSucc) (path.pointAt index.succ) requested targetStart sourceStart :=
  AnchoredSteps.paymentAt _ path.initialPoint.val path.targets.val path.steps.val index

open Purelib.Approximation.Gaussian

/-- Synchronize adjacent payments at the original anchored product readings of a saved move.

Each payment comes from the saved path. The source and target of adjoining edges read the same
point at their common occurrence, including when the path has just its initial occurrence.
-/
public def comparisonChain
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks) :
    Equivalence.Comparison.Chain (fun i => Name.Sampling.approximation (path.pointAt i).2.2.2.2.val.name)
      (fun _ => requested) (fun _ => targetStart) (fun _ => sourceStart) :=
  ⟨Purelib.Data.Vector.DependentVector.ofFn fun i =>
    let paid := path.paymentAt i
    Eq.mp (congrArg₂ (fun (target source : CoherentNamed) =>
      Equivalence.Comparison (Name.Sampling.approximation target.name) (Name.Sampling.approximation source.name)
        targetStart sourceStart requested) paid.1.property paid.2.1.property) paid.2.2⟩

/-- Each actual stored anchored product retains its exact power at the original forward chord clock.

The complete numerical program and product are the ones read by the
bounded point lookup, with the same move bridge and original label.
-/
public def pointPower
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks)
    (index : Fin (path.targets.val.length + 1))
    (denominatorUnit : PowerIdentity denominator degree.value 1) (anchorParameter : Canonical)
    (anchorEquation : PowerIdentity anchor degree.value anchorParameter) :
    let clock := (⟨0, InteriorStep.zero_inside⟩ :: path.targets.val).get index
    let point := path.pointAt index
    PowerIdentity point.2.2.2.2.val degree.value
      (anchorParameter * Affine.line source.value (target.value - source.value) clock.parameter) :=
  let point := path.pointAt index
  let coefficient := Fin.cast (reference_degree target.value degree).symm label
  let sourceIndex := Fin.cast (Unit.Move.Frame.unitMoveCountEq source.unit target.unit degree degreeTwo).symm
    coefficient
  anchoredProgram_power_identity source.unit target.unit degree degreeTwo small sourceIndex
    packet.actualBridge point.2.1
    denominator apart denominatorUnit point.2.2.2.1 anchor anchorEquation point.2.2.2.2

end MovePointPath

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
