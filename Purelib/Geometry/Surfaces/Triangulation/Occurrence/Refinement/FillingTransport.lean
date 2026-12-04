module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.HalfExchange

/-! # Transport of supplied occurrence filling boundaries

A retrace derivation of original words lifts through their actual ordered
replacement words in the retained subdivision.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing Incidence LinkOrder OccurrenceIncidence)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
  (targetIncidence refinePath incoming outgoing child crossing_refined_slots oldVertexLink oldVertexLink_first
   oldVertexOrder vertex refinePath_closed_crossings)
open Turning.Seam (FaceWord)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Direction)

variable {vertexCount remaining : Nat} {owner : Stokes.Triangulation vertexCount (remaining + 1)}
  {gluing : Gluing owner}

/-- Lift an original finite retrace derivation through the actual fixed-half word replacement.

The target derivation retains the selected child endpoints and the ordered
replacement of every signed original crossing. It uses no matrix comparison.
-/
@[expose] def liftHomotopy (incidence : OccurrenceIncidence gluing) (second : Bool)
    : {first last : Fin (remaining + 1)} → {left right : Word incidence first last} →
      Word.Homotopy left right →
        Word.Homotopy (liftWord incidence second left) (liftWord incidence second right)
  | _, _, _, _, .refl _ => .refl _
  | _, _, _, _, .symm relation => (liftHomotopy incidence second relation).symm
  | _, _, _, _, .trans first last =>
      (liftHomotopy incidence second first).trans (liftHomotopy incidence second last)
  | _, _, _, _, .append first last =>
      (FaceWord.Homotopy.of_eq (liftWord_append incidence second _ _)).trans
        (((liftHomotopy incidence second first).append (liftHomotopy incidence second last)).trans
          (FaceWord.Homotopy.of_eq (liftWord_append incidence second _ _).symm))
  | _, _, _, _, .reverse relation =>
      (FaceWord.Homotopy.of_eq (liftWord_reverse incidence second _)).trans
        ((liftHomotopy incidence second relation).reverse.trans
          (FaceWord.Homotopy.of_eq (liftWord_reverse incidence second _).symm))
  | _, _, _, _, .cancel route =>
      (FaceWord.Homotopy.of_eq (liftWord_retrace incidence second route)).trans (.cancel _)

/-- Refining one original crossing reads its actual vertex spoke and oriented half in order.

The half is selected from the crossing's own orientation, while the spoke
retains its original source corner. Both target cells belong to the same
retained subdivision incidence.
-/
theorem refineCrossing_crossings (incidence : OccurrenceIncidence gluing)
    {first last : Corner owner} (crossing : Incidence.Crossing incidence first last) :
    (Word.ofPath (refinePath incidence (.cons crossing (.nil last)))).crossings =
      [(spokeCell incidence first false, false),
       (halfCell incidence crossing.cell crossing.reversed, crossing.reversed)] := by
  rewrite [Word.ofPath_crossings]
  apply (refinePath incidence (.cons crossing (.nil last))).crossings_eq_of_source_slots
  change [(targetIncidence incidence).slot (incoming incidence first),
    (targetIncidence incidence).slot (outgoing incidence first)] = _
  have slots := crossing_refined_slots incidence crossing
  exact congrArg₂ (fun first last => [first, last]) slots.1 slots.2

/-- Connect a selected face child to the incoming child of its original corner. -/
@[expose] def incomingConnector (incidence : OccurrenceIncidence gluing) (corner : Corner owner) :
    Word (targetIncidence incidence) (selectedChild corner.face) (incoming incidence corner).face :=
  faceConnector incidence corner.face corner.previous.position 1

/-- Remove a final reversed route followed by the same forward route. -/
private def cancelLast {α : Sort u} {tag : α} {count faces : Nat}
    {face : Fin count → Bool → Fin faces} {first middle last : Fin faces}
    (before : FaceWord tag face first middle) (route : FaceWord tag face last middle) :
    FaceWord.Homotopy ((before.append route.reverse).append route) before := by
  have pair : FaceWord.Homotopy (route.reverse.append route) (.nil middle) :=
    (FaceWord.Homotopy.of_eq (congrArg (FaceWord.append route.reverse)
      (FaceWord.reverse_reverse route).symm)).trans (.cancel route.reverse)
  exact (FaceWord.Homotopy.of_eq (FaceWord.append_assoc before route.reverse route)).trans
    (((FaceWord.Homotopy.refl before).append pair).trans (FaceWord.Homotopy.of_eq (FaceWord.append_nil before)))

/-- Following the incoming connector and the actual vertex spoke reaches the outgoing connector.

The relation cancels the same retained vertex spoke for each of the three
original corner positions; it does not replace a spoke by its matrix.
-/
def incomingConnector_spoke (incidence : OccurrenceIncidence gluing) (corner : Corner owner) :
    Word.Homotopy ((incomingConnector incidence corner).append (vertexWord incidence corner))
      (faceConnector incidence corner.face corner.position 0) := by
  cases corner with
  | mk face position =>
    by_cases zero : position = 0
    · subst position
      exact cancelLast (.nil _) (vertexWord incidence ⟨face, 0⟩)
    · by_cases one : position = 1
      · subst position
        exact cancelLast (faceConnector incidence face 1 0) (vertexWord incidence ⟨face, 1⟩)
      · have positions : position = 0 ∨ position = 1 ∨ position = 2 :=
          (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position
        have two := (positions.resolve_left zero).resolve_left one
        subst position
        exact cancelLast (faceConnector incidence face 2 0) (vertexWord incidence ⟨face, 2⟩)

/-- The oriented half of a crossing starts at its outgoing and ends at its target incoming child. -/
@[expose] def crossingHalf (incidence : OccurrenceIncidence gluing)
    {first last : Corner owner} (crossing : Incidence.Crossing incidence first last) :
    Word (targetIncidence incidence) (child first 0) (child last.previous 1) := by
  have source : child (incidence.corner (.interior crossing.cell crossing.reversed)) 0 =
      child first 0 := congrArg (fun corner => child corner 0) crossing.source_eq
  have target : child (incidence.corner (.interior crossing.cell (!crossing.reversed))) 1 =
      child last.previous 1 := by
    have aligned := congrArg (fun corner => child corner.previous 1) crossing.target_eq
    rewrite [Corner.previous_next] at aligned
    exact aligned
  cases orientation : crossing.reversed with
  | false =>
    exact (halfCross incidence crossing.cell false false).cast (by rw [orientation] at source; exact source)
      (by rw [orientation] at target; exact target)
  | true =>
    exact (halfCross incidence crossing.cell true true).cast (by rw [orientation] at source; exact source)
      (by rw [orientation] at target; exact target)

/-- The selected crossing half retains the original signed cell and bank order. -/
theorem crossingHalf_crossings (incidence : OccurrenceIncidence gluing)
    {first last : Corner owner} (crossing : Incidence.Crossing incidence first last) :
    (crossingHalf incidence crossing).crossings =
      [(halfCell incidence crossing.cell crossing.reversed, crossing.reversed)] := by
    cases crossing with
    | mk cell orientation source target =>
      cases orientation with
      | false =>
        change ((halfCross incidence cell false false).cast _ _).crossings = _
        rewrite [FaceWord.cast_crossings, halfCross_crossings]
        rfl
      | true =>
        change ((halfCross incidence cell true true).cast _ _).crossings = _
        rewrite [FaceWord.cast_crossings, halfCross_crossings]
        rfl

/-- The actual refined crossing is its original vertex spoke followed by its actual oriented half. -/
theorem refineCrossing_eq (incidence : OccurrenceIncidence gluing)
    {first last : Corner owner} (crossing : Incidence.Crossing incidence first last) :
    Word.ofPath (refinePath incidence (.cons crossing (.nil last))) =
      (vertexWord incidence first).append (crossingHalf incidence crossing) := by
  have spoke : (vertexWord incidence first).crossings = [(spokeCell incidence first false, false)] := by
    change ((spokeWord incidence first false).cast _ _).crossings = _
    exact (FaceWord.cast_crossings _ _ _).trans (spokeWord_crossings incidence first false)
  have right := (FaceWord.crossings_append (vertexWord incidence first) (crossingHalf incidence crossing)).trans
    (congrArg₂ (fun left right => left ++ right) spoke (crossingHalf_crossings incidence crossing))
  apply FaceWord.ext_crossings
  exact (refineCrossing_crossings incidence crossing).trans right.symm

/-- Base one actual refined crossing at the selected children of its original endpoint faces. -/
@[expose] def basedRefinedCrossing (incidence : OccurrenceIncidence gluing)
    {first last : Corner owner} (crossing : Incidence.Crossing incidence first last) :
    Word (targetIncidence incidence) (selectedChild first.face) (selectedChild last.face) :=
  (incomingConnector incidence first).append
    ((Word.ofPath (refinePath incidence (.cons crossing (.nil last)))).append
      (incomingConnector incidence last).reverse)

/-- Base the same actual half crossing at the selected children of its original endpoint faces. -/
@[expose] def basedCrossingHalf (incidence : OccurrenceIncidence gluing)
    {first last : Corner owner} (crossing : Incidence.Crossing incidence first last) :
    Word (targetIncidence incidence) (selectedChild first.face) (selectedChild last.face) :=
  (faceConnector incidence first.face first.position 0).append
    ((crossingHalf incidence crossing).append (incomingConnector incidence last).reverse)

/-- The based refined crossing retraces to the based orientation-selected half crossing.

This relation uses the actual original corner, its refined vertex spoke and
its orientation-selected half, with the same selected source and target faces.
-/
def basedRefinedCrossing_homotopy (incidence : OccurrenceIncidence gluing)
    {first last : Corner owner} (crossing : Incidence.Crossing incidence first last) :
    Word.Homotopy (basedRefinedCrossing incidence crossing) (basedCrossingHalf incidence crossing) := by
  let enter := incomingConnector incidence first
  let spoke := vertexWord incidence first
  let half := crossingHalf incidence crossing
  let leave := (incomingConnector incidence last).reverse
  have replaced := congrArg (fun word => enter.append (word.append leave)) (refineCrossing_eq incidence crossing)
  have regrouped : enter.append ((spoke.append half).append leave) =
      (enter.append spoke).append (half.append leave) :=
    (congrArg (FaceWord.append enter) (FaceWord.append_assoc spoke half leave)).trans
      (FaceWord.append_assoc enter spoke (half.append leave)).symm
  exact (FaceWord.Homotopy.of_eq replaced).trans
    ((FaceWord.Homotopy.of_eq regrouped).trans
      ((incomingConnector_spoke incidence first).append (FaceWord.Homotopy.refl (half.append leave))))

/-- The orientation-selected cell lift retains the endpoints of its actual original crossing. -/
@[expose] def crossingLift (incidence : OccurrenceIncidence gluing)
    {first last : Corner owner} (crossing : Incidence.Crossing incidence first last) :
    Word (targetIncidence incidence) (selectedChild first.face) (selectedChild last.face) :=
  (cellLift incidence crossing.cell crossing.reversed crossing.reversed).cast
    (congrArg (fun corner => selectedChild corner.face) crossing.source_eq)
    (congrArg (fun corner => selectedChild corner.face) crossing.target_eq)

/-- The next corner's incoming connector reads the original corner's second child route. -/
private theorem incomingConnector_next_crossings (incidence : OccurrenceIncidence gluing)
    (corner : Corner owner) :
    (incomingConnector incidence corner.next).crossings =
      (faceConnector incidence corner.face corner.position 1).crossings := by
  change (faceConnector incidence corner.face corner.next.previous.position 1).crossings = _
  exact congrArg (fun position => (faceConnector incidence corner.face position 1).crossings)
    (congrArg Corner.position (Corner.previous_next corner))

/-- Reversing that connector reverses its same ordered spoke occurrences. -/
private theorem incomingConnector_next_reverse (incidence : OccurrenceIncidence gluing)
    (corner : Corner owner) :
    (incomingConnector incidence corner.next).reverse.crossings =
      (faceConnector incidence corner.face corner.position 1).crossings.reverse.map
        (fun occurrence => (occurrence.1, !occurrence.2)) :=
  (FaceWord.crossings_reverse _).trans (congrArg
    (fun entries => entries.reverse.map (fun occurrence => (occurrence.1, !occurrence.2)))
      (incomingConnector_next_crossings incidence corner))

/-- The based actual half crossing is the cell lift with the crossing's own orientation choice. -/
theorem basedCrossingHalf_eq (incidence : OccurrenceIncidence gluing)
    {first last : Corner owner} (crossing : Incidence.Crossing incidence first last) :
    basedCrossingHalf incidence crossing = crossingLift incidence crossing := by
  cases crossing with
  | mk cell reversed source target =>
    cases source
    cases target
    cases reversed <;>
      apply FaceWord.ext_crossings <;>
      simp only [basedCrossingHalf, crossingLift, cellLift] <;>
      repeat' first
      | rewrite (config := {transparency := .default}) [FaceWord.cast_crossings]
      | rewrite (config := {transparency := .default}) [FaceWord.crossings_append]
      | rewrite (config := {transparency := .default}) [crossingHalf_crossings]
      | rewrite (config := {transparency := .default}) [halfWord_crossings]
    all_goals
      first
      | rewrite (config := {transparency := .default})
          [incomingConnector_next_reverse incidence (incidence.corner (.interior cell true))]
      | rewrite (config := {transparency := .default})
          [incomingConnector_next_reverse incidence (incidence.corner (.interior cell false))]
      rewrite (config := {transparency := .default}) [FaceWord.crossings_reverse]
      rfl
/-- The actual refined crossing retraces to its orientation-selected lifted cell.

The source and target remain the selected children of the original crossing's
face occurrences. The relation records the actual vertex-spoke cancellation.
-/
def basedRefinedCrossing_lift (incidence : OccurrenceIncidence gluing)
    {first last : Corner owner} (crossing : Incidence.Crossing incidence first last) :
    Word.Homotopy (basedRefinedCrossing incidence crossing) (crossingLift incidence crossing) :=
  (basedRefinedCrossing_homotopy incidence crossing).trans
    (FaceWord.Homotopy.of_eq (basedCrossingHalf_eq incidence crossing))

/-- Refine a corner path and base it at the selected children of its original endpoint faces. -/
@[expose] def basedRefinedPath (incidence : OccurrenceIncidence gluing)
    {first last : Corner owner} (path : Incidence.Path incidence first last) :
    Word (targetIncidence incidence) (selectedChild first.face) (selectedChild last.face) :=
  (incomingConnector incidence first).append
    ((Word.ofPath (refinePath incidence path)).append (incomingConnector incidence last).reverse)

/-- Lift each original corner-path crossing using the half selected by its own signed orientation. -/
@[expose] def orientedPathLift (incidence : OccurrenceIncidence gluing) :
    {first last : Corner owner} → Incidence.Path incidence first last →
      Word (targetIncidence incidence) (selectedChild first.face) (selectedChild last.face)
  | _, _, .nil corner => .nil (selectedChild corner.face)
  | _, _, .cons crossing tail => (crossingLift incidence crossing).append (orientedPathLift incidence tail)

/-- The path lift reads every original signed crossing's actual replacement block in order. -/
theorem orientedPathLift_crossings (incidence : OccurrenceIncidence gluing)
    {first last : Corner owner} (path : Incidence.Path incidence first last) :
    (orientedPathLift incidence path).crossings =
      path.crossings.flatMap (fun entry => (cellLift incidence entry.1 entry.2 entry.2).crossings) := by
  induction path with
  | nil corner => rfl
  | cons crossing tail retained =>
    change ((crossingLift incidence crossing).append (orientedPathLift incidence tail)).crossings = _
    exact (FaceWord.crossings_append _ _).trans
      (congrArg₂ (fun before after => before ++ after) (FaceWord.cast_crossings _ _ _) retained)

/-- Refining a cons path preserves its first actual refined crossing and retained tail. -/
theorem refinePath_cons_word (incidence : OccurrenceIncidence gluing)
    {first next last : Corner owner} (crossing : Incidence.Crossing incidence first next)
    (tail : Incidence.Path incidence next last) :
    Word.ofPath (refinePath incidence (.cons crossing tail)) =
      (Word.ofPath (refinePath incidence (.cons crossing (.nil next)))).append
        (Word.ofPath (refinePath incidence tail)) := by
  let single := refinePath incidence (.cons crossing (.nil next))
  let rest := refinePath incidence tail
  have entries : (refinePath incidence (.cons crossing tail)).crossings = single.crossings ++ rest.crossings := rfl
  apply FaceWord.ext_crossings
  exact (Word.ofPath_crossings _).trans (entries.trans
    ((congrArg₂ (fun left right => left ++ right) (Word.ofPath_crossings single).symm
      (Word.ofPath_crossings rest).symm).trans (FaceWord.crossings_append _ _).symm))

/-- A based refined path retraces to the ordered orientation-selected cell lifts.

Each induction step uses the actual retained original crossing, its checked
based relation and cancellation of the shared incoming-corner connector.
-/
@[expose] def basedRefinedPath_lift (incidence : OccurrenceIncidence gluing) :
    {first last : Corner owner} → (path : Incidence.Path incidence first last) →
      Word.Homotopy (basedRefinedPath incidence path) (orientedPathLift incidence path)
  | _, _, .nil corner => .cancel (incomingConnector incidence corner)
  | first, last, .cons (next := next) crossing tail => by
      let enter := incomingConnector incidence first
      let shared := incomingConnector incidence next
      let leave := incomingConnector incidence last
      let single := Word.ofPath (refinePath incidence (.cons crossing (.nil next)))
      let rest := Word.ofPath (refinePath incidence tail)
      have same := congrArg (fun word => enter.append (word.append leave.reverse))
        (refinePath_cons_word incidence crossing tail)
      exact (FaceWord.Homotopy.of_eq same).trans
        ((FaceWord.Homotopy.join_routes enter shared leave single rest).symm.trans
          ((basedRefinedCrossing_lift incidence crossing).append (basedRefinedPath_lift incidence tail)))

/-- Fill the exchange from an occurrence-selected half to the original first half.

The forward occurrence is a retrace. The opposite occurrence uses the
reversal of the actual midpoint and center half-exchange filling, retaining
its signed target star occurrences and their order.
-/
@[expose] def orientedHalfFilling {inputs : VectorData FaceData (remaining + 1)} {parameter : Rational}
    (incidence : OccurrenceIncidence gluing) (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor)
    (cell : Fin owner.internalEdges.length) (reversed : Bool)
    (targetBase midpointBase sourceBase : Direction parameter) :
    let common := commonParameter incidence orders links original saved positive maps factorPositive
    Filling (positive := positive)
      (SeamBank.ofMatching (matching incidence original saved) (fun face => common.maps.get face)
        common.factor_positive)
      ((cellLift incidence cell reversed reversed).append (cellLift incidence cell reversed false).reverse) := by
  cases reversed with
  | false => exact .retrace (cellLift incidence cell false false)
  | true =>
    let exchange := halfExchangeFilling incidence orders links original saved positive maps factorPositive
      cell true targetBase midpointBase sourceBase
    have reversedWord : (halfExchange incidence cell true).reverse =
        (cellLift incidence cell true true).append (cellLift incidence cell true false).reverse := by
      change ((cellLift incidence cell true false).append (cellLift incidence cell true true).reverse).reverse = _
      exact (FaceWord.reverse_append _ _).trans
        (congrArg (fun word => word.append (cellLift incidence cell true false).reverse)
          (FaceWord.reverse_reverse (cellLift incidence cell true true)))
    exact .boundary (.reverse exchange) (FaceWord.Homotopy.of_eq reversedWord)

section Join

variable {vertices faces : Nat} {surface : Stokes.Triangulation vertices faces}
  {surfaceGluing : Gluing surface} {surfaceIncidence : OccurrenceIncidence surfaceGluing}
  {surfaceInputs : VectorData FaceData faces} {parameter : Rational}
  {surfaceMatching : Matching surfaceIncidence surfaceInputs} {positive : 0 < parameter}
  {maps : DependentVector (fun index => Pair.ParameterMap Rational (surfaceInputs index).form.determinant parameter)}
  {factorPositive : ∀ index, 0 < (maps.get index).factor}
  {bank : SeamBank surfaceMatching (fun face => maps.get face) factorPositive}

/-- Join two actual route-comparison fillings through their retained shared route. -/
private def joinFillings {first middle last : Fin faces}
    {left right : Word surfaceIncidence first middle} {next other : Word surfaceIncidence middle last}
    (before : Filling (positive := positive) bank (left.append right.reverse))
    (after : Filling (positive := positive) bank (next.append other.reverse)) :
    Filling (positive := positive) bank ((left.append next).append (right.append other).reverse) := by
  let attached := Filling.append before (Filling.whisker right after)
  have joined := FaceWord.Homotopy.join_routes (.nil first) right right left (next.append other.reverse)
  have reordered : ((left.append (next.append other.reverse)).append right.reverse) =
      ((left.append next).append (right.append other).reverse) := by
    exact (FaceWord.append_assoc left (next.append other.reverse) right.reverse).trans
      ((congrArg (FaceWord.append left) (FaceWord.append_assoc next other.reverse right.reverse)).trans
        ((FaceWord.append_assoc left next (other.reverse.append right.reverse)).symm.trans
          (congrArg (FaceWord.append (left.append next)) (FaceWord.reverse_append right other).symm)))
  exact .boundary attached (joined.trans (FaceWord.Homotopy.of_eq reordered))

end Join

/-- Lift an actual original crossing through its fixed first half and retained face endpoints. -/
@[expose] def fixedCrossingLift (incidence : OccurrenceIncidence gluing)
    {first last : Corner owner} (crossing : Incidence.Crossing incidence first last) :
    Word (targetIncidence incidence) (selectedChild first.face) (selectedChild last.face) :=
  (cellLift incidence crossing.cell crossing.reversed false).cast
    (congrArg (fun corner => selectedChild corner.face) crossing.source_eq)
    (congrArg (fun corner => selectedChild corner.face) crossing.target_eq)

/-- Fill the actual crossing's orientation-selected route against its fixed-half route. -/
@[expose] def crossingCorrection {inputs : VectorData FaceData (remaining + 1)} {parameter : Rational}
    (incidence : OccurrenceIncidence gluing) (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor)
    (targetBase midpointBase sourceBase : Direction parameter)
    {first last : Corner owner} (crossing : Incidence.Crossing incidence first last) :
    let common := commonParameter incidence orders links original saved positive maps factorPositive
    Filling (positive := positive)
      (SeamBank.ofMatching (matching incidence original saved) (fun face => common.maps.get face)
        common.factor_positive)
      ((crossingLift incidence crossing).append (fixedCrossingLift incidence crossing).reverse) := by
  cases crossing with
  | mk cell reversed source target =>
    cases source
    cases target
    exact orientedHalfFilling incidence orders links original saved positive maps factorPositive
      cell reversed targetBase midpointBase sourceBase

/-- Lift a corner path through the fixed first half of each retained original crossing. -/
@[expose] def fixedPathLift (incidence : OccurrenceIncidence gluing) :
    {first last : Corner owner} → Incidence.Path incidence first last →
      Word (targetIncidence incidence) (selectedChild first.face) (selectedChild last.face)
  | _, _, .nil corner => .nil (selectedChild corner.face)
  | _, _, .cons crossing tail => (fixedCrossingLift incidence crossing).append (fixedPathLift incidence tail)

/-- The fixed lift of one actual original crossing is the lift of its occurrence word. -/
theorem fixedCrossingLift_eq (incidence : OccurrenceIncidence gluing)
    {first last : Corner owner} (crossing : Incidence.Crossing incidence first last) :
    fixedCrossingLift incidence crossing = liftWord incidence false (Word.ofCrossing crossing) := by
  apply FaceWord.ext_crossings
  have right := (liftWord_crossings incidence false (Word.ofCrossing crossing)).trans
    (congrArg (fun entries => entries.flatMap (fun entry => (cellLift incidence entry.1 entry.2 false).crossings))
      (Word.ofCrossing_crossings crossing))
  change (liftWord incidence false (Word.ofCrossing crossing)).crossings =
    (cellLift incidence crossing.cell crossing.reversed false).crossings ++ [] at right
  exact (FaceWord.cast_crossings _ _ _).trans ((List.append_nil _).symm.trans right.symm)

/-- The fixed path lift is the fixed lift of the same original occurrence word. -/
theorem fixedPathLift_eq (incidence : OccurrenceIncidence gluing)
    {first last : Corner owner} (path : Incidence.Path incidence first last) :
    fixedPathLift incidence path = liftWord incidence false (Word.ofPath path) := by
  induction path with
  | nil corner => rfl
  | cons crossing tail retained =>
    change (fixedCrossingLift incidence crossing).append (fixedPathLift incidence tail) =
      liftWord incidence false ((Word.ofCrossing crossing).append (Word.ofPath tail))
    exact (congrArg₂ FaceWord.append (fixedCrossingLift_eq incidence crossing) retained).trans
      (liftWord_append incidence false _ _).symm

/-- Fill the orientation-selected path against its fixed-first-half lift.

The recursive construction consumes each actual original crossing and joins
its midpoint and center correction to the retained tail in crossing order.
-/
def pathCorrection {inputs : VectorData FaceData (remaining + 1)} {parameter : Rational}
    (incidence : OccurrenceIncidence gluing) (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor)
    (targetBase midpointBase sourceBase : Direction parameter) :
    {first last : Corner owner} → (path : Incidence.Path incidence first last) →
      let common := commonParameter incidence orders links original saved positive maps factorPositive
      Filling (positive := positive)
        (SeamBank.ofMatching (matching incidence original saved) (fun face => common.maps.get face)
          common.factor_positive)
        ((orientedPathLift incidence path).append (fixedPathLift incidence path).reverse)
  | _, _, .nil corner => .empty (selectedChild corner.face)
  | _, _, .cons crossing tail =>
      joinFillings
        (crossingCorrection incidence orders links original saved positive maps factorPositive
          targetBase midpointBase sourceBase crossing)
        (pathCorrection incidence orders links original saved positive maps factorPositive
          targetBase midpointBase sourceBase tail)

/-- Fill the actual refined path against the fixed lift of its original occurrence word.

The filling uses the ordered crossing corrections and the actual retrace
relation from the based refined path to the orientation-selected path.
-/
def refinedPathCorrection {inputs : VectorData FaceData (remaining + 1)} {parameter : Rational}
    (incidence : OccurrenceIncidence gluing) (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor)
    (targetBase midpointBase sourceBase : Direction parameter)
    {first last : Corner owner} (path : Incidence.Path incidence first last) :
    let common := commonParameter incidence orders links original saved positive maps factorPositive
    Filling (positive := positive)
      (SeamBank.ofMatching (matching incidence original saved) (fun face => common.maps.get face)
        common.factor_positive)
      ((basedRefinedPath incidence path).append (liftWord incidence false (Word.ofPath path)).reverse) :=
  .boundary
    (pathCorrection incidence orders links original saved positive maps factorPositive
      targetBase midpointBase sourceBase path)
    ((basedRefinedPath_lift incidence path).symm.append
      (FaceWord.Homotopy.of_eq (congrArg FaceWord.reverse (fixedPathLift_eq incidence path))))

section Readings

variable {inputs : VectorData FaceData (remaining + 1)} {parameter : Rational}
  (incidence : OccurrenceIncidence gluing) (orders : Fin vertexCount → LinkOrder owner)
  (links : ∀ index, incidence.VertexLink index (orders index))
  (original : Matching incidence inputs) (saved : Locals original.bank) (positive : 0 < parameter)
  (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
  (factorPositive : ∀ index, 0 < (maps.get index).factor)
  (targetBase midpointBase sourceBase : Direction parameter)

/-- An actual crossing correction reads the same signed stars as its retained cell correction. -/
theorem crossingCorrection_starReadings {first last : Corner owner}
    (crossing : Incidence.Crossing incidence first last) :
    (crossingCorrection incidence orders links original saved positive maps factorPositive
      targetBase midpointBase sourceBase crossing).starReadings =
    (orientedHalfFilling incidence orders links original saved positive maps factorPositive
      crossing.cell crossing.reversed targetBase midpointBase sourceBase).starReadings := by
  cases crossing with
  | mk cell reversed source target =>
    cases source
    cases target
    rfl

/-- The empty original path contributes no correction stars. -/
theorem pathCorrection_nil_starReadings (corner : Corner owner) :
    (pathCorrection incidence orders links original saved positive maps factorPositive
      targetBase midpointBase sourceBase (.nil corner)).starReadings = [] := (rfl)

/-- A path correction reads the current actual crossing's stars before its retained tail's stars. -/
theorem pathCorrection_cons_starReadings {first next last : Corner owner}
    (crossing : Incidence.Crossing incidence first next) (tail : Incidence.Path incidence next last) :
    (pathCorrection incidence orders links original saved positive maps factorPositive
      targetBase midpointBase sourceBase (.cons crossing tail)).starReadings =
    (crossingCorrection incidence orders links original saved positive maps factorPositive
      targetBase midpointBase sourceBase crossing).starReadings ++
    (pathCorrection incidence orders links original saved positive maps factorPositive
      targetBase midpointBase sourceBase tail).starReadings := (rfl)

/-- The correction filling reads every original crossing's signed stars in the original path order. -/
theorem pathCorrection_starReadings {first last : Corner owner} (path : Incidence.Path incidence first last) :
    (pathCorrection incidence orders links original saved positive maps factorPositive
      targetBase midpointBase sourceBase path).starReadings =
    path.crossings.flatMap (fun entry =>
      (orientedHalfFilling incidence orders links original saved positive maps factorPositive
        entry.1 entry.2 targetBase midpointBase sourceBase).starReadings) := by
  induction path with
  | nil corner =>
    exact pathCorrection_nil_starReadings incidence orders links original saved positive maps
      factorPositive targetBase midpointBase sourceBase corner
  | cons crossing tail retained =>
    exact (pathCorrection_cons_starReadings incidence orders links original saved positive maps factorPositive
      targetBase midpointBase sourceBase crossing tail).trans
      (congrArg₂ (fun before after => before ++ after)
        (crossingCorrection_starReadings incidence orders links original saved positive maps factorPositive
          targetBase midpointBase sourceBase crossing) retained)

/-- Changing to the actual refined-path boundary retains the same ordered correction stars. -/
theorem refinedPathCorrection_starReadings {first last : Corner owner} (path : Incidence.Path incidence first last) :
    (refinedPathCorrection incidence orders links original saved positive maps factorPositive
      targetBase midpointBase sourceBase path).starReadings =
    (pathCorrection incidence orders links original saved positive maps factorPositive
      targetBase midpointBase sourceBase path).starReadings := (rfl)

end Readings

/-- Connect the selected original face child to the actual expanded old-link base. -/
@[expose] def oldLinkConnector (incidence : OccurrenceIncidence gluing)
    {vertex : Fin vertexCount} {order : LinkOrder owner} (link : incidence.VertexLink vertex order) :
    Word (targetIncidence incidence) (selectedChild link.first.face)
      (oldVertexLink incidence order vertex link).first.face :=
  (incomingConnector incidence link.first).cast rfl
    (congrArg Corner.face (oldVertexLink_first incidence order vertex link).symm)

/-- The actual expanded old-link boundary has the same based word as the refined original path.

The comparison preserves the original link's occurrence order and uses the
actual expanded link and its selected original-face connector.
-/
theorem oldLink_based_eq (incidence : OccurrenceIncidence gluing)
    {vertex : Fin vertexCount} {order : LinkOrder owner} (link : incidence.VertexLink vertex order)
    (closed : order.closed = true) :
    (oldLinkConnector incidence link).append
        ((Word.ofPath ((oldVertexLink incidence order vertex link).closedPath closed)).append
          (oldLinkConnector incidence link).reverse) =
      basedRefinedPath incidence (link.closedPath closed) := by
  let route := incomingConnector incidence link.first
  let targetRoute := oldLinkConnector incidence link
  let old := Word.ofPath ((oldVertexLink incidence order vertex link).closedPath closed)
  let refined := Word.ofPath (refinePath incidence (link.closedPath closed))
  have routes : targetRoute.crossings = route.crossings := FaceWord.cast_crossings _ _ _
  have old_eq : old.crossings = refined.crossings :=
    (Word.ofPath_crossings _).trans ((refinePath_closed_crossings incidence order vertex link closed).symm.trans
      (Word.ofPath_crossings _).symm)
  have returns : targetRoute.reverse.crossings = route.reverse.crossings :=
    (FaceWord.crossings_reverse _).trans ((congrArg
      (fun entries => entries.reverse.map (fun occurrence => (occurrence.1, !occurrence.2))) routes).trans
        (FaceWord.crossings_reverse _).symm)
  have middle : (old.append targetRoute.reverse).crossings = (refined.append route.reverse).crossings :=
    (FaceWord.crossings_append _ _).trans ((congrArg₂ (fun before after => before ++ after) old_eq returns).trans
      (FaceWord.crossings_append _ _).symm)
  apply FaceWord.ext_crossings
  exact (FaceWord.crossings_append _ _).trans ((congrArg₂ (fun before after => before ++ after) routes middle).trans
    (FaceWord.crossings_append _ _).symm)

/-- Construct the actual expanded old-vertex star with its own refined closed-link scan. -/
@[expose] def oldLinkStarFilling {inputs : VectorData FaceData (remaining + 1)} {parameter : Rational}
    (incidence : OccurrenceIncidence gluing) (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor)
    {vertex : Fin vertexCount} {order : LinkOrder owner} (link : incidence.VertexLink vertex order)
    (closed : order.closed = true) (base : Direction parameter) :=
  let common := commonParameter incidence orders links original saved positive maps factorPositive
  let target := matching incidence original saved
  let targetBank := SeamBank.ofMatching target (fun face => common.maps.get face) common.factor_positive
  let expanded := oldVertexLink incidence order vertex link
  Filling.star expanded closed (SeamPath.Star.ofLink target positive common.maps common.factor_positive
    expanded closed targetBank (SeamPath.Transport.ofPath targetBank (expanded.closedPath closed)) base)

/-- Transport an original inverse-star boundary to a genuine refined filling.

The construction retains the original link and its actual expanded star,
then attaches the ordered midpoint and center path corrections. Its boundary
is the fixed-half lift of that same original inverse occurrence word.
-/
def oldStarLift {inputs : VectorData FaceData (remaining + 1)} {parameter : Rational}
    (incidence : OccurrenceIncidence gluing) (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor)
    {vertex : Fin vertexCount} {order : LinkOrder owner} (link : incidence.VertexLink vertex order)
    (closed : order.closed = true) (base targetBase midpointBase sourceBase : Direction parameter) :
    let common := commonParameter incidence orders links original saved positive maps factorPositive
    Filling (positive := positive)
      (SeamBank.ofMatching (matching incidence original saved) (fun face => common.maps.get face)
        common.factor_positive)
      (liftWord incidence false (Word.ofPath (link.closedPath closed)).reverse) := by
  let route := oldLinkConnector incidence link
  let expanded := Word.ofPath ((oldVertexLink incidence order vertex link).closedPath closed)
  let based := route.append (expanded.append route.reverse)
  let lifted := liftWord incidence false (Word.ofPath (link.closedPath closed))
  let star := oldLinkStarFilling incidence orders links original saved positive maps factorPositive link closed base
  let correction := refinedPathCorrection incidence orders links original saved positive maps factorPositive
    targetBase midpointBase sourceBase (link.closedPath closed)
  have starBoundary : (route.append (expanded.reverse.append route.reverse)) = based.reverse := by
    have same : based.reverse = route.append (expanded.reverse.append route.reverse) :=
      (FaceWord.reverse_append route (expanded.append route.reverse)).trans
        ((congrArg (fun word => word.append route.reverse) (FaceWord.reverse_append expanded route.reverse)).trans
          ((congrArg (fun word => (word.append expanded.reverse).append route.reverse)
            (FaceWord.reverse_reverse route)).trans
              (FaceWord.append_assoc route expanded.reverse route.reverse)))
    exact same.symm
  have correctionBoundary :
      (basedRefinedPath incidence (link.closedPath closed)).append lifted.reverse =
        based.append lifted.reverse :=
    congrArg (fun word => word.append lifted.reverse) (oldLink_based_eq incidence link closed).symm
  have relation : Word.Homotopy
      ((route.append (expanded.reverse.append route.reverse)).append
        ((basedRefinedPath incidence (link.closedPath closed)).append lifted.reverse))
      (liftWord incidence false (Word.ofPath (link.closedPath closed)).reverse) :=
    ((FaceWord.Homotopy.of_eq starBoundary).append (FaceWord.Homotopy.of_eq correctionBoundary)).trans
      ((FaceWord.Homotopy.cancel_reverse based lifted.reverse).trans
        (FaceWord.Homotopy.of_eq (liftWord_reverse incidence false (Word.ofPath (link.closedPath closed))).symm))
  exact .boundary (.append (.whisker route star) correction) relation

/-- Transport an actual supplied occurrence filling through the retained subdivision.

The recursion follows the original filling constructors, uses each supplied
star's own original link and order, and preserves its fixed-half lifted word.
Star cases attach the actual expanded old-vertex star and ordered midpoint
and center corrections, while boundary cases lift their original retraces.
-/
def liftFilling {inputs : VectorData FaceData (remaining + 1)} {parameter : Rational}
    (incidence : OccurrenceIncidence gluing) (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor)
    (sourceBank : SeamBank original (fun face => maps.get face) factorPositive)
    (targetBase midpointBase sourceBase : Direction parameter) :
    {base : Fin (remaining + 1)} → {word : Word incidence base base} →
      Filling (positive := positive) sourceBank word →
      let common := commonParameter incidence orders links original saved positive maps factorPositive
      Filling (positive := positive)
        (SeamBank.ofMatching (matching incidence original saved) (fun face => common.maps.get face)
          common.factor_positive) (liftWord incidence false word)
  | _, _, .empty base => .empty (selectedChild base)
  | _, _, .retrace route =>
      .boundary (.retrace (liftWord incidence false route))
        (FaceWord.Homotopy.of_eq (liftWord_retrace incidence false route)).symm
  | _, _, .star (base := base) link closed _ =>
      oldStarLift incidence orders links original saved positive maps factorPositive link closed
        base targetBase midpointBase sourceBase
  | _, _, .append before after =>
      .boundary
        (.append (liftFilling incidence orders links original saved positive maps factorPositive sourceBank
          targetBase midpointBase sourceBase before)
          (liftFilling incidence orders links original saved positive maps factorPositive sourceBank
            targetBase midpointBase sourceBase after))
        (FaceWord.Homotopy.of_eq (liftWord_append incidence false _ _)).symm
  | _, _, .reverse retained =>
      .boundary (.reverse (liftFilling incidence orders links original saved positive maps factorPositive sourceBank
        targetBase midpointBase sourceBase retained))
        (FaceWord.Homotopy.of_eq (liftWord_reverse incidence false _)).symm
  | _, _, .whisker (word := word) route retained => by
      have same := (liftWord_append incidence false route (word.append route.reverse)).trans
        (congrArg (FaceWord.append (liftWord incidence false route))
          ((liftWord_append incidence false word route.reverse).trans
            (congrArg (FaceWord.append (liftWord incidence false word))
              (liftWord_reverse incidence false route))))
      exact .boundary
        (.whisker (liftWord incidence false route)
          (liftFilling incidence orders links original saved positive maps factorPositive sourceBank
            targetBase midpointBase sourceBase retained))
        (FaceWord.Homotopy.of_eq same).symm
  | _, _, .boundary retained relation =>
      .boundary (liftFilling incidence orders links original saved positive maps factorPositive sourceBank
        targetBase midpointBase sourceBase retained) (liftHomotopy incidence false relation)

section LiftReadings

variable {inputs : VectorData FaceData (remaining + 1)} {parameter : Rational}
  (incidence : OccurrenceIncidence gluing) (orders : Fin vertexCount → LinkOrder owner)
  (links : ∀ index, incidence.VertexLink index (orders index))
  (original : Matching incidence inputs) (saved : Locals original.bank) (positive : 0 < parameter)
  (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
  (factorPositive : ∀ index, 0 < (maps.get index).factor)
  (sourceBank : SeamBank original (fun face => maps.get face) factorPositive)
  (targetBase midpointBase sourceBase : Direction parameter)

/-- A transported original star reads its actual old vertex followed by the ordered path corrections. -/
theorem oldStarLift_starReadings {oldVertex : Fin vertexCount} {order : LinkOrder owner}
    (link : incidence.VertexLink oldVertex order) (closed : order.closed = true) (base : Direction parameter) :
    (oldStarLift incidence orders links original saved positive maps factorPositive link closed
      base targetBase midpointBase sourceBase).starReadings =
      [(vertex owner oldVertex, false, oldVertexOrder incidence order)] ++
        (refinedPathCorrection incidence orders links original saved positive maps factorPositive
          targetBase midpointBase sourceBase (link.closedPath closed)).starReadings := (rfl)

/-- A supplied star is transported through its own original link and base direction. -/
theorem liftFilling_starReadings {oldVertex : Fin vertexCount} {order : LinkOrder owner}
    (link : incidence.VertexLink oldVertex order) (closed : order.closed = true) {base : Direction parameter}
    (star : SeamPath.Star original positive maps factorPositive link closed sourceBank base) :
    (liftFilling incidence orders links original saved positive maps factorPositive sourceBank
      targetBase midpointBase sourceBase (.star link closed star)).starReadings =
    (oldStarLift incidence orders links original saved positive maps factorPositive link closed
      base targetBase midpointBase sourceBase).starReadings := (rfl)

/-- A transported empty filling has no star occurrences. -/
theorem liftFilling_empty_starReadings (base : Fin (remaining + 1)) :
    (liftFilling incidence orders links original saved positive maps factorPositive sourceBank
      targetBase midpointBase sourceBase (.empty base)).starReadings = [] := (rfl)

/-- A transported original retrace has no star occurrences. -/
theorem liftFilling_retrace_starReadings {first last : Fin (remaining + 1)} (route : Word incidence first last) :
    (liftFilling incidence orders links original saved positive maps factorPositive sourceBank
      targetBase midpointBase sourceBase (.retrace route)).starReadings = [] := (rfl)

/-- Appending supplied fillings retains their transported signed-star order. -/
theorem liftFilling_append_starReadings {base : Fin (remaining + 1)} {left right : Word incidence base base}
    (before : Filling (positive := positive) sourceBank left)
    (after : Filling (positive := positive) sourceBank right) :
    (liftFilling incidence orders links original saved positive maps factorPositive sourceBank
      targetBase midpointBase sourceBase (.append before after)).starReadings =
    (liftFilling incidence orders links original saved positive maps factorPositive sourceBank
      targetBase midpointBase sourceBase before).starReadings ++
    (liftFilling incidence orders links original saved positive maps factorPositive sourceBank
      targetBase midpointBase sourceBase after).starReadings := (rfl)

/-- Reversing a supplied filling reverses its transported star order and every sign. -/
theorem liftFilling_reverse_starReadings {base : Fin (remaining + 1)} {word : Word incidence base base}
    (retained : Filling (positive := positive) sourceBank word) :
    (liftFilling incidence orders links original saved positive maps factorPositive sourceBank
      targetBase midpointBase sourceBase (.reverse retained)).starReadings =
    (liftFilling incidence orders links original saved positive maps factorPositive sourceBank
      targetBase midpointBase sourceBase retained).starReadings.reverse.map
        (fun entry => (entry.1, !entry.2.1, entry.2.2)) := (rfl)

/-- Transporting a whiskered filling retains its inner ordered signed stars. -/
theorem liftFilling_whisker_starReadings {first last : Fin (remaining + 1)} (route : Word incidence first last)
    {word : Word incidence last last} (retained : Filling (positive := positive) sourceBank word) :
    (liftFilling incidence orders links original saved positive maps factorPositive sourceBank
      targetBase midpointBase sourceBase (.whisker route retained)).starReadings =
    (liftFilling incidence orders links original saved positive maps factorPositive sourceBank
      targetBase midpointBase sourceBase retained).starReadings := (rfl)

/-- A supplied boundary relation retains the transported filling's ordered signed stars. -/
theorem liftFilling_boundary_starReadings {base : Fin (remaining + 1)} {left right : Word incidence base base}
    (retained : Filling (positive := positive) sourceBank left) (relation : Word.Homotopy left right) :
    (liftFilling incidence orders links original saved positive maps factorPositive sourceBank
      targetBase midpointBase sourceBase (.boundary retained relation)).starReadings =
    (liftFilling incidence orders links original saved positive maps factorPositive sourceBank
      targetBase midpointBase sourceBase retained).starReadings := (rfl)

end LiftReadings

end Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

end
