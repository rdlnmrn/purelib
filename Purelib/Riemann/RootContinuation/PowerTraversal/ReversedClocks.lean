module

public import Purelib.Riemann.RootContinuation.PowerTraversal
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Reversal
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Refinement
import Purelib.Data.List.Reverse
import Purelib.Data.List.Map

/-! # Original move clocks in the directed reverse comparison row -/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.RootIsolation.Owner.Bridge.Basic (OwnerBridge)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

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

open Purelib.Data.List

/-- The move's original complete forward clock word retains its existing saved target list. -/
@[expose] public def clockWord
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks) :
    Subdivision.EndpointWord clocks.2.1.stage Subdivision.Endpoint.first Subdivision.Endpoint.last :=
  ⟨Subdivision.Endpoint.first :: path.targets.val,
    congrArg (List.cons Subdivision.Endpoint.first) path.targets.property⟩

/-- Complementing the original reverse visits gives the very same increasing unit clock word. -/
public theorem reversedClockWord_eq
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks) :
    path.clockWord.val.reverse.map Subdivision.Endpoint.complement = path.clockWord.val :=
  (congrArg (fun entries : List Subdivision.Endpoint => entries.reverse.map Subdivision.Endpoint.complement)
    path.clockWord.property).trans
    ((Subdivision.dyadicUnitWord_reverse_complement clocks.2.1.stage).trans path.clockWord.property.symm)

/-- The actual reverse occurrence reads its original forward clock at the complementary position. -/
public theorem reversedClock_parameter
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks)
    (position : Fin path.clockWord.val.length) :
    (path.clockWord.get position).parameter = 1 - (path.clockWord.get position.rev).parameter := by
  let entries := path.clockWord.val
  let complement := Subdivision.Endpoint.complement
  have reverseBound := position.isLt.trans_eq (Reverse.length_reverse entries).symm
  have mappedBound := reverseBound.trans_eq (Map.length_map complement entries.reverse).symm
  have same := getElem_congr path.reversedClockWord_eq (rfl : position.val = position.val) mappedBound
  have mapped := Map.getElem_map complement entries.reverse position.val reverseBound mappedBound
  have reversed := Reverse.getElem_reverse entries position.val position.isLt reverseBound position.rev.isLt
  have original : path.clockWord.get position = complement (path.clockWord.get position.rev) :=
    same.symm.trans (mapped.trans (congrArg complement reversed))
  exact (congrArg Subdivision.Endpoint.parameter original).trans
    ((path.clockWord.get position.rev).complement_parameter)

/-- The numerical row's paid depth refines the actual reversed and complemented move target word.

The refinement follows consecutive occurrences of the original move path.
The chosen numerical word preserves its own retained depth and both unit
endpoints. No undirected lookup of equal coordinates is used.
-/
public theorem reversedTargets_refine
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks)
    {depth : Nat} (word : Subdivision.EndpointWord depth Subdivision.Endpoint.first Subdivision.Endpoint.last)
    (later : clocks.2.1.stage ≤ depth) :
    word.val.tail =
      (Subdivision.parameterEdgesFrom Subdivision.Endpoint.first
        (path.clockWord.val.reverse.map Subdivision.Endpoint.complement).tail).flatMap
        (fun edge => Subdivision.dyadicTargets (depth - clocks.2.1.stage) edge.left edge.right) := by
  let firstTime := Subdivision.Endpoint.first
  let lastTime := Subdivision.Endpoint.last
  let paid := clocks.2.1.stage
  let additional := depth - paid
  let refinePart := fun edge : Subdivision.ParameterEdge =>
    Subdivision.dyadicTargets additional edge.left edge.right
  have depthRead : paid + additional = depth :=
    (Nat.add_comm _ _).trans (Nat.sub_add_cancel later)
  have coarse : (path.clockWord.val.reverse.map Subdivision.Endpoint.complement).tail =
      Subdivision.dyadicTargets paid firstTime lastTime :=
    congrArg List.tail (path.reversedClockWord_eq.trans path.clockWord.property)
  have originalEdges :=
    (congrArg (Subdivision.parameterEdgesFrom firstTime) coarse).trans
      (Subdivision.parameterEdgesFrom_dyadicTargets paid firstTime lastTime)
  exact (congrArg List.tail word.property).trans
    ((congrArg (fun size => Subdivision.dyadicTargets size firstTime lastTime) depthRead.symm).trans
      ((Subdivision.dyadicTargets_refine paid additional firstTime lastTime).trans
        (congrArg (fun edges => edges.flatMap refinePart) originalEdges.symm)))

end MovePointPath

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
