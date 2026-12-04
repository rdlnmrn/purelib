module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.WordLift
public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.Filling

/-! # Actual half-choice exchange ingredients

The exchange retains both lifts of one signed original edge occurrence. Its
midpoint and center stars use the target incidence and actual link orders.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation (Corner Gluing OccurrenceIncidence LinkOrder)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
  (targetIncidence interiorMidpointLink centerLink interiorMidpointOrder child childCount boolIndex
   firstMidpointCorner secondMidpointCorner centerCorner targetSlot_child targetRawSlot
   targetRawSlot_spoke targetRawSlot_half slotReversed)
open Turning.Seam (FaceWord)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Direction)

variable {vertexCount remaining : Nat} {owner : Stokes.Triangulation vertexCount (remaining + 1)}
  {gluing : Gluing owner} {inputs : VectorData FaceData (remaining + 1)} {parameter : Rational}

/-- The two choices of an original signed cell form an endpoint-indexed closed target word. -/
@[expose] def halfExchange (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) (reversed : Bool) :
    Word (targetIncidence incidence)
      (selectedChild (incidence.corner (.interior cell reversed)).face)
      (selectedChild (incidence.corner (.interior cell reversed)).face) :=
  (cellLift incidence cell reversed false).append (cellLift incidence cell reversed true).reverse

/-- The midpoint path reads the two actual spokes and two original-cell halves in order. -/
theorem midpoint_crossings (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) :
    (Word.ofPath ((interiorMidpointLink incidence cell).closedPath rfl)).crossings =
      [(spokeCell incidence (incidence.corner (.interior cell false)) true, false),
       (halfCell incidence cell true, false),
       (spokeCell incidence (incidence.corner (.interior cell true)) true, false),
       (halfCell incidence cell false, true)] := by
  rewrite [Word.ofPath_crossings]
  apply ((interiorMidpointLink incidence cell).closedPath rfl).crossings_eq_of_source_slots
  rewrite [(interiorMidpointLink incidence cell).closedPath_sources rfl]
  have first (reversed : Bool) :
      (targetIncidence incidence).slot (firstMidpointCorner incidence
        (incidence.corner (.interior cell reversed))) =
          .interior (spokeCell incidence (incidence.corner (.interior cell reversed)) true) false := by
    have result := targetSlot_child incidence (incidence.corner (.interior cell reversed)) false 1
    change _ = targetRawSlot incidence (.spoke (incidence.corner (.interior cell reversed)) true false) at result
    exact result.trans (targetRawSlot_spoke incidence _ _ _)
  have second (reversed : Bool) :
      (targetIncidence incidence).slot (secondMidpointCorner incidence
        (incidence.corner (.interior cell reversed))) =
          .interior (halfCell incidence cell (!reversed)) reversed := by
    have result := targetSlot_child incidence (incidence.corner (.interior cell reversed)) true 0
    change _ = targetRawSlot incidence (.half (incidence.slot (incidence.corner (.interior cell reversed)))
      (if slotReversed (incidence.slot (incidence.corner (.interior cell reversed))) then !true else true)) at result
    rewrite [incidence.slot_corner] at result
    cases reversed <;> exact result.trans (targetRawSlot_half incidence _ _ _)
  change [(targetIncidence incidence).slot (firstMidpointCorner incidence _),
    (targetIncidence incidence).slot (secondMidpointCorner incidence _),
    (targetIncidence incidence).slot (firstMidpointCorner incidence _),
    (targetIncidence incidence).slot (secondMidpointCorner incidence _)] = _
  rewrite [first, second, first, second]
  rfl

/-- The center path reads the six original corner spokes in their retained order. -/
theorem center_crossings (incidence : OccurrenceIncidence gluing)
    (face : Fin (remaining + 1)) :
    (Word.ofPath ((centerLink incidence face).closedPath rfl)).crossings =
      [(spokeCell incidence ⟨face, 0⟩ false, true),
       (spokeCell incidence ⟨face, 2⟩ true, true),
       (spokeCell incidence ⟨face, 2⟩ false, true),
       (spokeCell incidence ⟨face, 1⟩ true, true),
       (spokeCell incidence ⟨face, 1⟩ false, true),
       (spokeCell incidence ⟨face, 0⟩ true, true)] := by
  rewrite [Word.ofPath_crossings]
  apply ((centerLink incidence face).closedPath rfl).crossings_eq_of_source_slots
  rewrite [(centerLink incidence face).closedPath_sources rfl]
  have entry (corner : Corner owner) (side : Bool) :
      (targetIncidence incidence).slot (centerCorner incidence corner (if side then 1 else 0)) =
        .interior (spokeCell incidence corner side) true := by
    have result := targetSlot_child incidence corner side 2
    cases side <;>
      change _ = targetRawSlot incidence (.spoke corner _ true) at result <;>
      exact result.trans (targetRawSlot_spoke incidence _ _ _)
  have first (corner : Corner owner) := entry corner false
  have second (corner : Corner owner) := entry corner true
  change ∀ corner, (targetIncidence incidence).slot (centerCorner incidence corner 0) =
    .interior (spokeCell incidence corner false) true at first
  change ∀ corner, (targetIncidence incidence).slot (centerCorner incidence corner 1) =
    .interior (spokeCell incidence corner true) true at second
  change [(targetIncidence incidence).slot (centerCorner incidence ⟨face, 0⟩ 0),
    (targetIncidence incidence).slot (centerCorner incidence ⟨face, 2⟩ 1),
    (targetIncidence incidence).slot (centerCorner incidence ⟨face, 2⟩ 0),
    (targetIncidence incidence).slot (centerCorner incidence ⟨face, 1⟩ 1),
    (targetIncidence incidence).slot (centerCorner incidence ⟨face, 1⟩ 0),
    (targetIncidence incidence).slot (centerCorner incidence ⟨face, 0⟩ 1)] = _
  rewrite [first, second, first, second, first, second]
  rfl

/-- The center cycle based at its selected child, using the actual connector and final spoke. -/
@[expose] def centerCycle (incidence : OccurrenceIncidence gluing) (face : Fin (remaining + 1)) :
    Word (targetIncidence incidence) (selectedChild face) (selectedChild face) :=
  (faceConnector incidence face 0 1).append (midpointWord incidence ⟨face, 0⟩).reverse

/-- The selected-child center cycle is exactly the actual six-corner link word. -/
theorem centerCycle_eq_path (incidence : OccurrenceIncidence gluing) (face : Fin (remaining + 1)) :
    centerCycle incidence face = Word.ofPath ((centerLink incidence face).closedPath rfl) := by
  apply FaceWord.ext_crossings
  refine Eq.trans ?_ (center_crossings incidence face).symm
  change ((((((vertexWord incidence ⟨face, 0⟩).reverse.append
    (midpointWord incidence ⟨face, 2⟩).reverse).append
    (vertexWord incidence ⟨face, 2⟩).reverse).append
    (midpointWord incidence ⟨face, 1⟩).reverse).append
    (vertexWord incidence ⟨face, 1⟩).reverse).append
    (midpointWord incidence ⟨face, 0⟩).reverse).crossings = _
  have mid (corner : Corner owner) :
      (midpointWord incidence corner).reverse.crossings = [(spokeCell incidence corner true, true)] := by
    rewrite [FaceWord.crossings_reverse]
    change ((spokeWord incidence corner true).cast _ _).crossings.reverse.map _ = _
    rewrite [FaceWord.cast_crossings, spokeWord_crossings]
    rfl
  have vert (corner : Corner owner) :
      (vertexWord incidence corner).reverse.crossings = [(spokeCell incidence corner false, true)] := by
    rewrite [FaceWord.crossings_reverse]
    change ((spokeWord incidence corner false).cast _ _).crossings.reverse.map _ = _
    rewrite [FaceWord.cast_crossings, spokeWord_crossings]
    rfl
  repeat rewrite (config := {transparency := .default}) [FaceWord.crossings_append]
  exact congrArg₂ (fun left right => left ++ right)
    (congrArg₂ (fun left right => left ++ right)
      (congrArg₂ (fun left right => left ++ right)
        (congrArg₂ (fun left right => left ++ right)
          (congrArg₂ (fun left right => left ++ right) (vert ⟨face, 0⟩) (mid ⟨face, 2⟩))
          (vert ⟨face, 2⟩)) (mid ⟨face, 1⟩)) (vert ⟨face, 1⟩)) (mid ⟨face, 0⟩)

/-- Cross an original cell half between the actual children of its two oriented occurrences. -/
@[expose] def halfCross (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) (reversed second : Bool) :
    Word (targetIncidence incidence)
      (child (incidence.corner (.interior cell reversed)) (boolIndex (if reversed then !second else second)))
      (child (incidence.corner (.interior cell (!reversed))) (boolIndex (if !reversed then !second else second))) :=
  (halfWord incidence cell reversed second).cast
    (half_face incidence cell reversed second) (half_face incidence cell (!reversed) second)

/-- The directed half retains its original refined cell and its signed orientation. -/
theorem halfCross_crossings (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) (reversed second : Bool) :
    (halfCross incidence cell reversed second).crossings = [(halfCell incidence cell second, reversed)] :=
  (FaceWord.cast_crossings _ _ _).trans (halfWord_crossings incidence cell reversed second)

/-- Reversing a half crossing uses the same original half and the opposite occurrence. -/
theorem halfCross_reverse (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) (second : Bool) :
    (halfCross incidence cell false second).reverse = halfCross incidence cell true second := by
  apply FaceWord.ext_crossings
  exact (FaceWord.crossings_reverse _).trans
    ((congrArg (fun entries => entries.reverse.map (fun entry => (entry.1, !entry.2)))
      (halfCross_crossings incidence cell false second)).trans
      (halfCross_crossings incidence cell true second).symm)

/-- The four actual midpoint crossings start at the first child of the forward occurrence. -/
@[expose] def midpointCycle (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) :
    Word (targetIncidence incidence) (child (incidence.corner (.interior cell false)) 0)
      (child (incidence.corner (.interior cell false)) 0) :=
  (midpointWord incidence (incidence.corner (.interior cell false))).append
    ((halfCross incidence cell false true).append
      ((midpointWord incidence (incidence.corner (.interior cell true))).append
        (halfCross incidence cell true false)))

/-- The four-crossing midpoint cycle is exactly the actual closed midpoint-link word. -/
theorem midpointCycle_eq_path (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) :
    midpointCycle incidence cell = Word.ofPath ((interiorMidpointLink incidence cell).closedPath rfl) := by
  apply FaceWord.ext_crossings
  refine Eq.trans ?_ (midpoint_crossings incidence cell).symm
  have mid (corner : Corner owner) :
      (midpointWord incidence corner).crossings = [(spokeCell incidence corner true, false)] := by
    change ((spokeWord incidence corner true).cast _ _).crossings = _
    exact (FaceWord.cast_crossings _ _ _).trans (spokeWord_crossings incidence corner true)
  have half (reversed second : Bool) : (halfCross incidence cell reversed second).crossings =
      [(halfCell incidence cell second, reversed)] := by
    exact (FaceWord.cast_crossings _ _ _).trans (halfWord_crossings incidence cell reversed second)
  change ((midpointWord incidence (incidence.corner (.interior cell false))).append
    ((halfCross incidence cell false true).append
      ((midpointWord incidence (incidence.corner (.interior cell true))).append
        (halfCross incidence cell true false)))).crossings = _
  refine (FaceWord.crossings_append _ _).trans (congrArg₂ (fun left right => left ++ right) (mid _) ?_)
  refine (FaceWord.crossings_append _ _).trans (congrArg₂ (fun left right => left ++ right) (half false true) ?_)
  exact (FaceWord.crossings_append _ _).trans
    (congrArg₂ (fun left right => left ++ right) (mid _) (half true false))

/-- Going to both children of one corner encloses the connector's local center sector. -/
@[expose] def connectorTurn (incidence : OccurrenceIncidence gluing)
    (face : Fin (remaining + 1)) (position : Fin 3) :
    Word (targetIncidence incidence) (selectedChild face) (selectedChild face) :=
  (faceConnector incidence face position 0).append
    ((midpointWord incidence ⟨face, position⟩).append (faceConnector incidence face position 1).reverse)

/-- Cancel the ordered outward spoke and the same spoke in the return route. -/
private def cancelDetour
    {first middle last : Fin (childCount owner)}
    (incidence : OccurrenceIncidence gluing) (route : Word (targetIncidence incidence) first middle)
    (segment : Word (targetIncidence incidence) last middle) :
    Word.Homotopy ((route.append segment.reverse).append (segment.append route.reverse)) (.nil first) :=
  (FaceWord.Homotopy.of_eq (FaceWord.append_assoc route segment.reverse (segment.append route.reverse))).trans
    ((FaceWord.Homotopy.append (.refl route) (FaceWord.Homotopy.cancel_reverse segment route.reverse)).trans
      (.cancel route))

/-- Position zero traverses the inverse of the genuine full center cycle. -/
theorem connectorTurn_zero (incidence : OccurrenceIncidence gluing) (face : Fin (remaining + 1)) :
    connectorTurn incidence face 0 = (centerCycle incidence face).reverse := by
  change (midpointWord incidence ⟨face, 0⟩).append (faceConnector incidence face 0 1).reverse =
    ((faceConnector incidence face 0 1).append (midpointWord incidence ⟨face, 0⟩).reverse).reverse
  exact ((FaceWord.reverse_append _ _).trans
    (congrArg (fun word => word.append (faceConnector incidence face 0 1).reverse)
      (FaceWord.reverse_reverse (midpointWord incidence ⟨face, 0⟩)))).symm

/-- The position-one connector's extra spoke cancels by an actual retrace. -/
opaque connectorTurn_one (incidence : OccurrenceIncidence gluing) (face : Fin (remaining + 1)) :
    Word.Homotopy (connectorTurn incidence face 1) (.nil (selectedChild face)) := by
  let route := ((vertexWord incidence ⟨face, 0⟩).reverse.append
    (midpointWord incidence ⟨face, 2⟩).reverse).append (vertexWord incidence ⟨face, 2⟩).reverse
  have same : connectorTurn incidence face 1 =
      (route.append (midpointWord incidence ⟨face, 1⟩).reverse).append
        ((midpointWord incidence ⟨face, 1⟩).append route.reverse) := rfl
  exact (FaceWord.Homotopy.of_eq same).trans (cancelDetour incidence route (midpointWord incidence ⟨face, 1⟩))

/-- The position-two connector's extra spoke cancels by an actual retrace. -/
opaque connectorTurn_two (incidence : OccurrenceIncidence gluing) (face : Fin (remaining + 1)) :
    Word.Homotopy (connectorTurn incidence face 2) (.nil (selectedChild face)) := by
  let route := (vertexWord incidence ⟨face, 0⟩).reverse
  have same : connectorTurn incidence face 2 =
      (route.append (midpointWord incidence ⟨face, 2⟩).reverse).append
        ((midpointWord incidence ⟨face, 2⟩).append route.reverse) := rfl
  exact (FaceWord.Homotopy.of_eq same).trans (cancelDetour incidence route (midpointWord incidence ⟨face, 2⟩))

/-- Join a based four-edge cycle to its source connector by cancelling their shared route and spoke. -/
private opaque midpointJoin {α : Sort u} {tag : α} {cellCount faceCount : Nat}
    {face : Fin cellCount → Bool → Fin faceCount} {base a b c d : Fin faceCount}
    (enter : FaceWord tag face base a) (leave : FaceWord tag face base b)
    (source : FaceWord tag face a b) (upper : FaceWord tag face b c)
    (target : FaceWord tag face c d) (lower : FaceWord tag face a d) :
    FaceWord.Homotopy
      ((enter.append
          (((source.append (upper.append (target.append lower.reverse))).reverse).append enter.reverse)).append
        (enter.append (source.append leave.reverse)))
      (enter.append (lower.append (target.reverse.append (upper.reverse.append leave.reverse)))) := by
  let cycle := source.append (upper.append (target.append lower.reverse))
  let pathPrefix := enter.append (lower.append (target.reverse.append upper.reverse))
  have reversed : cycle.reverse = lower.append (target.reverse.append (upper.reverse.append source.reverse)) := by
    simp only [cycle, FaceWord.reverse_append, FaceWord.reverse_reverse, FaceWord.append_assoc, -eq_self, -iff_self]
    rfl
  have joined := FaceWord.Homotopy.join_routes enter enter leave cycle.reverse source
  have regrouped : enter.append ((cycle.reverse.append source).append leave.reverse) =
      pathPrefix.append (source.reverse.append (source.append leave.reverse)) := by
    simp only [reversed, pathPrefix, FaceWord.append_assoc, -eq_self, -iff_self]
    rfl
  have result := (FaceWord.Homotopy.of_eq regrouped).trans
    (FaceWord.Homotopy.append (.refl pathPrefix) (FaceWord.Homotopy.cancel_reverse source leave.reverse))
  have final : pathPrefix.append leave.reverse =
      enter.append (lower.append (target.reverse.append (upper.reverse.append leave.reverse))) := by
    simp only [pathPrefix, FaceWord.append_assoc, -eq_self, -iff_self]
    rfl
  exact joined.trans (result.trans (FaceWord.Homotopy.of_eq final))

/-- Insert the target connector turn into a based path by its actual two route retraces. -/
private opaque targetJoin {α : Sort u} {tag : α} {cellCount faceCount : Nat}
    {face : Fin cellCount → Bool → Fin faceCount} {base a b c d targetBase : Fin faceCount}
    (enter : FaceWord tag face base a) (leave : FaceWord tag face base b)
    (targetFirst : FaceWord tag face targetBase c) (targetSecond : FaceWord tag face targetBase d)
    (upper : FaceWord tag face b c) (target : FaceWord tag face c d) (lower : FaceWord tag face a d) :
    let route := (enter.append lower).append targetSecond.reverse
    FaceWord.Homotopy
      ((route.append ((targetFirst.append (target.append targetSecond.reverse)).append route.reverse)).append
        (enter.append (lower.append (target.reverse.append (upper.reverse.append leave.reverse)))))
      (enter.append (lower.append (targetSecond.reverse.append
        (targetFirst.append (upper.reverse.append leave.reverse))))) := by
  let route := (enter.append lower).append targetSecond.reverse
  let old := targetSecond.append target.reverse
  let rest := upper.reverse.append leave.reverse
  let turn := targetFirst.append (target.append targetSecond.reverse)
  have turnEq : (old.append targetFirst.reverse).reverse = turn := by
    simp only [old, turn, FaceWord.reverse_append, FaceWord.reverse_reverse,
      FaceWord.append_assoc, -eq_self, -iff_self]
    rfl
  have inserted : route.append (old.append rest) =
      (enter.append lower).append
        (targetSecond.reverse.append (targetSecond.reverse.reverse.append (target.reverse.append rest))) := by
    simp only [route, old, FaceWord.reverse_reverse, FaceWord.append_assoc, -eq_self, -iff_self]
    rfl
  have returned : (enter.append lower).append (target.reverse.append rest) =
      enter.append (lower.append (target.reverse.append (upper.reverse.append leave.reverse))) := by
    simp only [rest, FaceWord.append_assoc, -eq_self, -iff_self]
    rfl
  have cancel := FaceWord.Homotopy.cancel_between (enter.append lower) targetSecond.reverse
    (target.reverse.append rest)
  have insertedCancel : FaceWord.Homotopy (route.append (old.append rest))
      (enter.append (lower.append (target.reverse.append (upper.reverse.append leave.reverse)))) :=
    (FaceWord.Homotopy.of_eq inserted).trans (cancel.trans (FaceWord.Homotopy.of_eq returned))
  have correction : route.append (turn.append route.reverse) =
      route.append (((old.append targetFirst.reverse).reverse).append route.reverse) :=
    congrArg (fun word => route.append (word.append route.reverse)) turnEq.symm
  have final : route.append (targetFirst.append rest) =
      enter.append (lower.append (targetSecond.reverse.append
        (targetFirst.append (upper.reverse.append leave.reverse)))) := by
    simp only [route, rest, FaceWord.append_assoc, -eq_self, -iff_self]
    rfl
  exact (FaceWord.Homotopy.append (.refl (route.append (turn.append route.reverse))) insertedCancel.symm).trans
    ((FaceWord.Homotopy.append (FaceWord.Homotopy.of_eq correction) (.refl _)).trans
      ((FaceWord.Homotopy.exchange route old targetFirst rest).trans (FaceWord.Homotopy.of_eq final)))

/-- The ordered target-correction, midpoint and source-correction boundaries of a forward cell. -/
@[expose] def forwardBoundary (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) :
    Word (targetIncidence incidence) (selectedChild (incidence.corner (.interior cell false)).face)
      (selectedChild (incidence.corner (.interior cell false)).face) :=
  let source := incidence.corner (.interior cell false)
  let target := incidence.corner (.interior cell true)
  let enter := faceConnector incidence source.face source.position 0
  let lower := halfCross incidence cell false false
  let route := (enter.append lower).append (faceConnector incidence target.face target.position 1).reverse
  (route.append ((connectorTurn incidence target.face target.position).append route.reverse)).append
    ((enter.append ((midpointCycle incidence cell).reverse.append enter.reverse)).append
      (connectorTurn incidence source.face source.position))

/-- The actual ordered three-part boundary retraces to the exact forward half exchange. -/
opaque forwardBoundary_homotopy (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) :
    Word.Homotopy (forwardBoundary incidence cell) (halfExchange incidence cell false) := by
  let source := incidence.corner (.interior cell false)
  let target := incidence.corner (.interior cell true)
  let enter := faceConnector incidence source.face source.position 0
  let leave := faceConnector incidence source.face source.position 1
  let targetFirst := faceConnector incidence target.face target.position 0
  let targetSecond := faceConnector incidence target.face target.position 1
  let sourceSpoke := midpointWord incidence source
  let targetSpoke := midpointWord incidence target
  let upper := halfCross incidence cell false true
  let lower := halfCross incidence cell false false
  let route := (enter.append lower).append targetSecond.reverse
  have cycleEq : midpointCycle incidence cell =
      sourceSpoke.append (upper.append (targetSpoke.append lower.reverse)) := by
    exact congrArg (fun word => sourceSpoke.append (upper.append (targetSpoke.append word)))
      (halfCross_reverse incidence cell false).symm
  have changeCycle : enter.append ((midpointCycle incidence cell).reverse.append enter.reverse) =
      enter.append ((sourceSpoke.append (upper.append (targetSpoke.append lower.reverse))).reverse.append
        enter.reverse) :=
    congrArg (fun word => enter.append (word.reverse.append enter.reverse)) cycleEq
  have joined := midpointJoin enter leave sourceSpoke upper targetSpoke lower
  have sourceJoin := (FaceWord.Homotopy.append (FaceWord.Homotopy.of_eq changeCycle) (.refl _)).trans joined
  have targetJoinResult := targetJoin enter leave targetFirst targetSecond upper targetSpoke lower
  have targetEq :
      enter.append (lower.append (targetSecond.reverse.append
        (targetFirst.append (upper.reverse.append leave.reverse)))) = halfExchange incidence cell false := by
    change enter.append (lower.append (targetSecond.reverse.append
      (targetFirst.append (upper.reverse.append leave.reverse)))) =
        (enter.append (lower.append targetSecond.reverse)).append
          (leave.append (upper.append targetFirst.reverse)).reverse
    have part : (upper.append targetFirst.reverse).reverse = targetFirst.append upper.reverse :=
      (FaceWord.reverse_append upper targetFirst.reverse).trans
        (congrArg (fun word => word.append upper.reverse) (FaceWord.reverse_reverse targetFirst))
    have flipped : (leave.append (upper.append targetFirst.reverse)).reverse =
        targetFirst.append (upper.reverse.append leave.reverse) :=
      (FaceWord.reverse_append leave (upper.append targetFirst.reverse)).trans
        ((congrArg (fun word => word.append leave.reverse) part).trans
          (FaceWord.append_assoc targetFirst upper.reverse leave.reverse))
    calc
      _ = (enter.append (lower.append targetSecond.reverse)).append
          (targetFirst.append (upper.reverse.append leave.reverse)) := by
            exact ((FaceWord.append_assoc enter (lower.append targetSecond.reverse) _).trans
              (congrArg (FaceWord.append enter) (FaceWord.append_assoc lower targetSecond.reverse _))).symm
      _ = _ := congrArg (fun word => (enter.append (lower.append targetSecond.reverse)).append word) flipped.symm
  exact (FaceWord.Homotopy.append (.refl (route.append
      ((connectorTurn incidence target.face target.position).append route.reverse))) sourceJoin).trans
    (targetJoinResult.trans (FaceWord.Homotopy.of_eq targetEq))

/-- Reverse the ordered forward boundary and base it at the opposite original occurrence. -/
@[expose] def backwardBoundary (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) :
    Word (targetIncidence incidence) (selectedChild (incidence.corner (.interior cell true)).face)
      (selectedChild (incidence.corner (.interior cell true)).face) :=
  let route := (cellLift incidence cell false false).reverse
  route.append ((forwardBoundary incidence cell).reverse.append route.reverse)

/-- Reversal and a genuine retrace give the exact opposite-orientation half exchange. -/
opaque backwardBoundary_homotopy (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) :
    Word.Homotopy (backwardBoundary incidence cell) (halfExchange incidence cell true) := by
  let first := cellLift incidence cell false false
  let second := cellLift incidence cell false true
  have reversedExchange : (halfExchange incidence cell false).reverse = second.append first.reverse := by
    change (first.append second.reverse).reverse = _
    exact (FaceWord.reverse_append first second.reverse).trans
      (congrArg (fun word => word.append first.reverse) (FaceWord.reverse_reverse second))
  have targetEq : first.reverse.append second = halfExchange incidence cell true := by
    change first.reverse.append second =
      (cellLift incidence cell true false).append (cellLift incidence cell true true).reverse
    have firstEq : first.reverse = cellLift incidence cell true false :=
      cellLift_reverse_forward incidence cell false
    have secondEq : (cellLift incidence cell true true).reverse = second :=
      (congrArg FaceWord.reverse (cellLift_reverse_forward incidence cell true).symm).trans
        (FaceWord.reverse_reverse second)
    exact congrArg₂ FaceWord.append firstEq secondEq.symm
  have rotated := FaceWord.Homotopy.conjugate_rotation first.reverse second
  exact ((forwardBoundary_homotopy incidence cell).reverse.whisker first.reverse).trans
    (((FaceWord.Homotopy.of_eq reversedExchange).whisker first.reverse).trans
      (rotated.trans (FaceWord.Homotopy.of_eq targetEq)))

variable (incidence : OccurrenceIncidence gluing)
  (orders : Fin vertexCount → LinkOrder owner)
  (links : ∀ index, incidence.VertexLink index (orders index))
  (original : Matching incidence inputs) (saved : Locals original.bank)
  (positive : 0 < parameter)
  (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
  (factorPositive : ∀ index, 0 < (maps.get index).factor)

/-- Construct the genuine midpoint star from its four ordered target corners and scans. -/
@[expose] def midpointStar (cell : Fin owner.internalEdges.length) (base : Direction parameter) :=
  let common := commonParameter incidence orders links original saved positive maps factorPositive
  let target := matching incidence original saved
  let bank := SeamBank.ofMatching target (fun face => common.maps.get face) common.factor_positive
  let link := interiorMidpointLink incidence cell
  SeamPath.Star.ofLink target positive common.maps common.factor_positive link rfl bank
    (SeamPath.Transport.ofPath bank (link.closedPath rfl)) base

/-- Construct the genuine face-center star from its six ordered target corners and scans. -/
@[expose] def centerStar (face : Fin (remaining + 1)) (base : Direction parameter) :=
  let common := commonParameter incidence orders links original saved positive maps factorPositive
  let target := matching incidence original saved
  let bank := SeamBank.ofMatching target (fun face => common.maps.get face) common.factor_positive
  let link := centerLink incidence face
  SeamPath.Star.ofLink target positive common.maps common.factor_positive link rfl bank
    (SeamPath.Transport.ofPath bank (link.closedPath rfl)) base

/-- Fill the reversed midpoint-link boundary with its own retained scan. -/
@[expose] def midpointFilling (cell : Fin owner.internalEdges.length) (base : Direction parameter) :=
  Filling.star (interiorMidpointLink incidence cell) rfl
    (midpointStar incidence orders links original saved positive maps factorPositive cell base)

/-- Fill the reversed center-link boundary with its own retained scan. -/
@[expose] def centerFilling (face : Fin (remaining + 1)) (base : Direction parameter) :=
  Filling.star (centerLink incidence face) rfl
    (centerStar incidence orders links original saved positive maps factorPositive face base)

/-- The selected-child center cycle has the same genuine scanned star filling. -/
@[expose] def centerCycleFilling (face : Fin (remaining + 1)) (base : Direction parameter) :=
  Filling.boundary (centerFilling incidence orders links original saved positive maps factorPositive face base)
    (FaceWord.Homotopy.of_eq (congrArg FaceWord.reverse (centerCycle_eq_path incidence face).symm))

/-- The four-crossing midpoint cycle has the same genuine scanned star filling. -/
@[expose] def midpointCycleFilling (cell : Fin owner.internalEdges.length) (base : Direction parameter) :=
  Filling.boundary (midpointFilling incidence orders links original saved positive maps factorPositive cell base)
    (FaceWord.Homotopy.of_eq (congrArg FaceWord.reverse (midpointCycle_eq_path incidence cell).symm))

/-- Fill a connector turn, retaining the actual center star precisely at position zero.

The other positions use their constructed retrace homotopies and have no star
occurrences. The center scan uses the original face and the target matching.
-/
@[expose] def connectorFilling (face : Fin (remaining + 1)) (position : Fin 3) (base : Direction parameter) :
    let common := commonParameter incidence orders links original saved positive maps factorPositive
    Filling (positive := positive)
      (SeamBank.ofMatching (matching incidence original saved) (fun face => common.maps.get face)
        common.factor_positive) (connectorTurn incidence face position) := by
  by_cases zero : position = 0
  · subst position
    exact Filling.boundary (centerCycleFilling incidence orders links original saved positive maps factorPositive
      face base) (FaceWord.Homotopy.of_eq (connectorTurn_zero incidence face).symm)
  · by_cases one : position = 1
    · subst position
      exact Filling.boundary (Filling.empty _) (connectorTurn_one incidence face).symm
    · have choices : position = 0 ∨ position = 1 ∨ position = 2 :=
        (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position
      have two := (choices.resolve_left zero).resolve_left one
      subst position
      exact Filling.boundary (Filling.empty _) (connectorTurn_two incidence face).symm

/-- Construct the ordered target-correction, midpoint and source-correction filling. -/
@[expose] def forwardBoundaryFilling (cell : Fin owner.internalEdges.length)
    (targetBase midpointBase sourceBase : Direction parameter) :
    let common := commonParameter incidence orders links original saved positive maps factorPositive
    Filling (positive := positive)
      (SeamBank.ofMatching (matching incidence original saved) (fun face => common.maps.get face)
        common.factor_positive) (forwardBoundary incidence cell) :=
  let source := incidence.corner (.interior cell false)
  let target := incidence.corner (.interior cell true)
  let enter := faceConnector incidence source.face source.position 0
  let route := (enter.append (halfCross incidence cell false false)).append
    (faceConnector incidence target.face target.position 1).reverse
  Filling.append
    (Filling.whisker route (connectorFilling incidence orders links original saved positive maps factorPositive
      target.face target.position targetBase))
    (Filling.append
      (Filling.whisker enter (midpointCycleFilling incidence orders links original saved positive maps factorPositive
        cell midpointBase))
      (connectorFilling incidence orders links original saved positive maps factorPositive
        source.face source.position sourceBase))

/-- Fill the exact forward half-exchange word by the constructed ordered star boundary. -/
@[expose] def forwardFilling (cell : Fin owner.internalEdges.length)
    (targetBase midpointBase sourceBase : Direction parameter) :=
  Filling.boundary (forwardBoundaryFilling incidence orders links original saved positive maps factorPositive
    cell targetBase midpointBase sourceBase) (forwardBoundary_homotopy incidence cell)

/-- Reverse the constructed ordered filling and retain the same actual half-route base change. -/
@[expose] def backwardBoundaryFilling (cell : Fin owner.internalEdges.length)
    (targetBase midpointBase sourceBase : Direction parameter) :=
  Filling.whisker (cellLift incidence cell false false).reverse
    (Filling.reverse (forwardBoundaryFilling incidence orders links original saved positive maps factorPositive
      cell targetBase midpointBase sourceBase))

/-- Fill the exact opposite-orientation half exchange using the reversed ordered stars. -/
@[expose] def backwardFilling (cell : Fin owner.internalEdges.length)
    (targetBase midpointBase sourceBase : Direction parameter) :=
  Filling.boundary (backwardBoundaryFilling incidence orders links original saved positive maps factorPositive
    cell targetBase midpointBase sourceBase) (backwardBoundary_homotopy incidence cell)

/-- Construct the exact half-exchange filling for either signed original cell occurrence.

The forward filling retains the target correction, midpoint star and source
correction in that order. The opposite direction reverses that same filling
and bases it along the original first-half route.
-/
@[expose] def halfExchangeFilling (cell : Fin owner.internalEdges.length) (reversed : Bool)
    (targetBase midpointBase sourceBase : Direction parameter) :
    let common := commonParameter incidence orders links original saved positive maps factorPositive
    Filling (positive := positive)
      (SeamBank.ofMatching (matching incidence original saved) (fun face => common.maps.get face)
        common.factor_positive) (halfExchange incidence cell reversed) := by
  cases reversed
  · exact forwardFilling incidence orders links original saved positive maps factorPositive
      cell targetBase midpointBase sourceBase
  · exact backwardFilling incidence orders links original saved positive maps factorPositive
      cell targetBase midpointBase sourceBase

/-- The forward filling keeps the target correction, actual midpoint order and source correction in order. -/
theorem forwardFilling_starReadings (cell : Fin owner.internalEdges.length)
    (targetBase midpointBase sourceBase : Direction parameter) :
    let source := incidence.corner (.interior cell false)
    let target := incidence.corner (.interior cell true)
    (forwardFilling incidence orders links original saved positive maps factorPositive
      cell targetBase midpointBase sourceBase).starReadings =
      (connectorFilling incidence orders links original saved positive maps factorPositive
        target.face target.position targetBase).starReadings ++
      ([(OccurrenceRefinement.midpoint (.interior cell), false, interiorMidpointOrder incidence cell)] ++
        (connectorFilling incidence orders links original saved positive maps factorPositive
          source.face source.position sourceBase).starReadings) := rfl

/-- Reversing the exchange reverses the same star occurrences and their signs while retaining each order. -/
theorem backwardFilling_starReadings (cell : Fin owner.internalEdges.length)
    (targetBase midpointBase sourceBase : Direction parameter) :
    (backwardFilling incidence orders links original saved positive maps factorPositive
      cell targetBase midpointBase sourceBase).starReadings =
      (forwardFilling incidence orders links original saved positive maps factorPositive
        cell targetBase midpointBase sourceBase).starReadings.reverse.map
        (fun entry => (entry.1, !entry.2.1, entry.2.2)) := rfl

end Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

end
