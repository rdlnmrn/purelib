module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryProtected.Survival
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
-- Reduce the original ordered boxLines to its four side cases.
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Successive recovery runs

A later run starts with the exact terminal faces and refinement of the previous
run. Coordinate-edge survival does not identify the indexed face occurrences.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original refinement retained by a terminal result. -/
@[expose] def RecoveryIteration.Terminal.refinement {original : CoordinateTriangle} {first last : Canonical}
    (terminal : RecoveryIteration.Terminal original first last) : Refinement original terminal.faces :=
  match terminal with
  | .zero _ previous _ | .exhausted _ previous _ _ _ | .recovered _ previous _ _ => previous

/-- Whether a terminal result actually recovered its target.

Zero and exhausted terminals are inconclusive, even if the target happens to
appear among their coordinate edges.
-/
@[expose] def RecoveryIteration.Terminal.IsRecovered {original : CoordinateTriangle}
    {first last : Canonical} (terminal : RecoveryIteration.Terminal original first last) : Prop :=
  match terminal with
  | .recovered _ _ _ _ => True
  | .zero _ _ _ | .exhausted _ _ _ _ _ => False

/-- A recovered terminal retains both directed target occurrences. -/
theorem RecoveryIteration.Terminal.recovered_mem {original : CoordinateTriangle}
    {first last : Canonical} (terminal : RecoveryIteration.Terminal original first last)
    (recovered : terminal.IsRecovered) :
    (first, last) ∈ faceEdges terminal.faces ∧ (last, first) ∈ faceEdges terminal.faces := by
  cases terminal with
  | zero _ _ _ => exact False.elim recovered
  | exhausted _ _ _ _ _ => exact False.elim recovered
  | recovered _ _ forward reverse => exact ⟨forward, reverse⟩

/-- Continue from the exact terminal faces and refinement of a retained run.

The first terminal can be zero or exhausted; the subsequent run does not turn
such an inconclusive result into evidence that the first target was recovered.
-/
def RecoveryIteration.continue {original : CoordinateTriangle} {first last : Canonical}
    {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) (nextFirst nextLast : Canonical) :
    RecoveryIteration original nextFirst nextLast run.terminal.faces run.terminal.refinement :=
  iterateRecovery original nextFirst nextLast run.terminal.faces run.terminal.refinement

/-- A directed coordinate edge survives two actual retained runs when clear of both targets.

The second run consumes the first terminal's exact refinement. The result is
coordinate membership in the final face list and does not identify face indices
or imply that either target was recovered.
-/
theorem RecoveryIteration.continue_protected_mem {original : CoordinateTriangle}
    {first last : Canonical} {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) (nextFirst nextLast a b : Canonical)
    (firstClear : ¬ StrictEdgeCrossing first last a b)
    (nextClear : ¬ StrictEdgeCrossing nextFirst nextLast a b) :
    ((a, b) ∈ faceEdges faces → (a, b) ∈ faceEdges (run.continue nextFirst nextLast).terminal.faces) ∧
    ((b, a) ∈ faceEdges faces → (b, a) ∈ faceEdges (run.continue nextFirst nextLast).terminal.faces) := by
  have firstSurvival := run.protected_mem a b firstClear
  have nextSurvival := (run.continue nextFirst nextLast).protected_mem a b nextClear
  exact ⟨fun member => nextSurvival.1 (firstSurvival.1 member),
    fun member => nextSurvival.2 (firstSurvival.2 member)⟩

/-- A recovered target survives a later noncrossing run in both orientations.

The hypothesis distinguishes recovery from zero and exhausted terminals. The
later run starts with the first terminal's actual faces and refinement.
-/
theorem RecoveryIteration.continue_recovered_mem {original : CoordinateTriangle}
    {first last : Canonical} {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) (nextFirst nextLast : Canonical)
    (recovered : run.terminal.IsRecovered) (clear : ¬ StrictEdgeCrossing nextFirst nextLast first last) :
    (first, last) ∈ faceEdges (run.continue nextFirst nextLast).terminal.faces ∧
      (last, first) ∈ faceEdges (run.continue nextFirst nextLast).terminal.faces := by
  have originalEdges := run.terminal.recovered_mem recovered
  have survival := (run.continue nextFirst nextLast).protected_mem first last clear
  exact ⟨survival.1 originalEdges.1, survival.2 originalEdges.2⟩

/-- Decide whether the retained terminal is the recovered constructor. -/
def RecoveryIteration.Terminal.recoveredDecision {original : CoordinateTriangle}
    {first last : Canonical} (terminal : RecoveryIteration.Terminal original first last) :
    Decidable terminal.IsRecovered := by
  cases terminal with
  | zero _ _ _ => exact isFalse (fun impossible => impossible)
  | exhausted _ _ _ _ _ => exact isFalse (fun impossible => impossible)
  | recovered _ _ _ _ => exact isTrue trivial

set_option genInjectivity false in
/-- Successive recovery attempts with exact intermediate refinements.

Each stage retains its actual run and its cached terminal, with an equality
linking them. A successful stage passes that terminal refinement to the next.
A zero or exhausted terminal stops the sequence with the
unvisited targets retained, without asserting that the target was recovered.
-/
inductive RecoverySequence (original : CoordinateTriangle) :
    (targets : List (Canonical × Canonical)) → (faces : List CoordinateTriangle) →
      Refinement original faces → Type where
  /-- No targets remain. -/
  | nil {faces} (previous : Refinement original faces) : RecoverySequence original [] faces previous
  /-- An inconclusive terminal retains the run and all unvisited targets. -/
  | stopped {first last targets faces} {previous : Refinement original faces}
      (run : RecoveryIteration original first last faces previous)
      (terminal : RecoveryIteration.Terminal original first last) (same : terminal = run.terminal)
      (inconclusive : ¬ terminal.IsRecovered) :
      RecoverySequence original ((first, last) :: targets) faces previous
  /-- Continue only after recovery, using that run's exact terminal refinement. -/
  | cons {first last targets faces} {previous : Refinement original faces}
      (run : RecoveryIteration original first last faces previous)
      (terminal : RecoveryIteration.Terminal original first last) (same : terminal = run.terminal)
      (recovered : terminal.IsRecovered)
      (tail : RecoverySequence original targets terminal.faces terminal.refinement) :
      RecoverySequence original ((first, last) :: targets) faces previous

constructive_injectivity RecoverySequence

/-- Attempt the targets in order, stopping at the first inconclusive terminal. -/
def RecoverySequence.build (original : CoordinateTriangle) :
    (targets : List (Canonical × Canonical)) → (faces : List CoordinateTriangle) →
      (previous : Refinement original faces) → RecoverySequence original targets faces previous
  | [], _, previous => .nil previous
  | (first, last) :: targets, faces, previous =>
      let run := iterateRecovery original first last faces previous
      let terminal := run.terminal
      letI := terminal.recoveredDecision
      if recovered : terminal.IsRecovered then
        .cons run terminal rfl recovered (build original targets terminal.faces terminal.refinement)
      else .stopped run terminal rfl recovered

/-- Final ordered faces of the retained successful prefix or inconclusive run. -/
@[expose] def RecoverySequence.faces {original : CoordinateTriangle}
    {targets : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {previous : Refinement original faces} : RecoverySequence original targets faces previous → List CoordinateTriangle
  | .nil _ => faces
  | .stopped _ terminal _ _ => terminal.faces
  | .cons _ _ _ _ tail => tail.faces

/-- The stopped target and its unvisited suffix, or the empty list on completion. -/
@[expose] def RecoverySequence.remaining {original : CoordinateTriangle}
    {targets : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {previous : Refinement original faces} : RecoverySequence original targets faces previous →
      List (Canonical × Canonical)
  | .nil _ => []
  | .stopped _ _ _ _ => targets
  | .cons _ _ _ _ tail => tail.remaining

/-- The original refinement of the exact final ordered faces. -/
def RecoverySequence.refinement {original : CoordinateTriangle}
    {targets : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {previous : Refinement original faces} (work : RecoverySequence original targets faces previous) :
    Refinement original work.faces :=
  match work with
  | .nil previous => previous
  | .stopped _ terminal _ _ => terminal.refinement
  | .cons _ _ _ _ tail => tail.refinement

/-- A coordinate edge survives every attempted noncrossing target in a retained sequence.

Both orientations are preserved through each actual run, including the final
inconclusive attempt. This does not identify the original indexed occurrences.
-/
theorem RecoverySequence.protected_mem {original : CoordinateTriangle}
    {targets : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {previous : Refinement original faces} (work : RecoverySequence original targets faces previous)
    (a b : Canonical) (clear : ∀ target ∈ targets, ¬ StrictEdgeCrossing target.1 target.2 a b) :
    ((a, b) ∈ faceEdges faces → (a, b) ∈ faceEdges work.faces) ∧
    ((b, a) ∈ faceEdges faces → (b, a) ∈ faceEdges work.faces) := by
  induction work with
  | nil previous => exact ⟨fun h => h, fun h => h⟩
  | @stopped first last targets faces previous run terminal same inconclusive =>
      have initial := run.protected_mem a b (clear (first, last) List.mem_cons_self)
      change ((a, b) ∈ faceEdges faces → (a, b) ∈ faceEdges terminal.faces) ∧
        ((b, a) ∈ faceEdges faces → (b, a) ∈ faceEdges terminal.faces)
      rw [same]
      exact initial
  | @cons first last targets faces previous run terminal same recovered tail ih =>
      have initial := run.protected_mem a b (clear (first, last) List.mem_cons_self)
      rw [← same] at initial
      have later := ih (fun target member => clear target (List.mem_cons_of_mem _ member))
      exact ⟨fun h => later.1 (initial.1 h), fun h => later.2 (initial.2 h)⟩

/-- The first recovered target survives all later noncrossing attempts in the retained tail.

The tail starts at the exact terminal of the successful first run. Both
directed coordinate occurrences survive even when a later attempt stops.
-/
theorem RecoverySequence.recovered_head_mem {original : CoordinateTriangle}
    {first last : Canonical} {targets : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {previous : Refinement original faces} (run : RecoveryIteration original first last faces previous)
    (terminal : RecoveryIteration.Terminal original first last) (same : terminal = run.terminal)
    (recovered : terminal.IsRecovered)
    (tail : RecoverySequence original targets terminal.faces terminal.refinement)
    (clear : ∀ target ∈ targets, ¬ StrictEdgeCrossing target.1 target.2 first last) :
    (first, last) ∈ faceEdges (RecoverySequence.cons run terminal same recovered tail).faces ∧
    (last, first) ∈ faceEdges (RecoverySequence.cons run terminal same recovered tail).faces := by
  have initial := terminal.recovered_mem recovered
  have survival := tail.protected_mem first last clear
  exact ⟨survival.1 initial.1, survival.2 initial.2⟩

/-- Every side of a proper box is noncrossing with its ascending diagonal.

The proof uses the original side and corner coordinates. Each strict
intersection would have to be simultaneously at a side's extreme coordinate
and strictly between the diagonal's endpoints.
-/
theorem box_side_diagonal_clear (box : Box) (proper : box.Proper) (side : Fin 4) :
    ¬ StrictEdgeCrossing (Corners.sideStart box side) (Corners.sideFinish box side)
      (Corners.lowerLeft box) (Corners.upperRight box) := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
  · intro ⟨value, strict⟩
    apply DiagonalCrossing.noStrict_of_neg_y_separated ?_ value strict
    exact Or.inr (Or.inr (Or.inr ⟨Arithmetic.neg_lt_neg_direct proper.2, le_refl _, le_refl _⟩))
  · intro ⟨value, strict⟩
    apply DiagonalCrossing.noStrict_of_x_separated ?_ value strict
    exact Or.inr (Or.inr (Or.inl ⟨proper.1, le_refl _, le_refl _⟩))
  · intro ⟨value, strict⟩
    apply DiagonalCrossing.noStrict_of_y_separated ?_ value strict
    exact Or.inr (Or.inr (Or.inl ⟨proper.2, le_refl _, le_refl _⟩))
  · intro ⟨value, strict⟩
    apply DiagonalCrossing.noStrict_of_neg_x_separated ?_ value strict
    exact Or.inr (Or.inr (Or.inr ⟨Arithmetic.neg_lt_neg_direct proper.1, le_refl _, le_refl _⟩))

/-- Every original ordered box line is noncrossing with the ascending diagonal. -/
theorem boxLines_diagonal_clear (box : Box) (proper : box.Proper) :
    ∀ target ∈ boxLines box, ¬ StrictEdgeCrossing target.1 target.2
      (Corners.lowerLeft box) (Corners.upperRight box) := by
  intro target member
  change target ∈ [(Corners.sideStart box 0, Corners.sideFinish box 0),
    (Corners.sideStart box 1, Corners.sideFinish box 1),
    (Corners.sideStart box 2, Corners.sideFinish box 2),
    (Corners.sideStart box 3, Corners.sideFinish box 3)] at member
  cases member with
  | head => exact box_side_diagonal_clear box proper 0
  | tail _ member =>
    cases member with
    | head => exact box_side_diagonal_clear box proper 1
    | tail _ member =>
      cases member with
      | head => exact box_side_diagonal_clear box proper 2
      | tail _ member =>
        cases member with
        | head => exact box_side_diagonal_clear box proper 3
        | tail _ impossible => cases impossible

/-- The original ascending diagonal survives all attempted box-side runs.

The ordered sequence retains its original terminal caches and may stop at an
inconclusive attempt; neither directed membership identifies a face index.
-/
theorem RecoverySequence.box_diagonal_mem (box : Box) (proper : box.Proper)
    {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    {previous : Refinement original faces} (work : RecoverySequence original (boxLines box) faces previous) :
    ((Corners.lowerLeft box, Corners.upperRight box) ∈ faceEdges faces →
      (Corners.lowerLeft box, Corners.upperRight box) ∈ faceEdges work.faces) ∧
    ((Corners.upperRight box, Corners.lowerLeft box) ∈ faceEdges faces →
      (Corners.upperRight box, Corners.lowerLeft box) ∈ faceEdges work.faces) :=
  work.protected_mem (Corners.lowerLeft box) (Corners.upperRight box) (boxLines_diagonal_clear box proper)

/-- Two constant, distinct x-coordinates cannot share a crossing. -/
private theorem noCross_of_constant_x {a b c d : Canonical}
    (first : a.re = c.re) (second : b.re = d.re) (different : a.re ≠ b.re) :
    ¬ StrictEdgeCrossing a c b d := by
  intro ⟨value, _⟩
  have reading := congrArg Point.x (value.first_eq.symm.trans value.second_eq)
  change (1 - value.firstTime) * a.re + value.firstTime * c.re =
    (1 - value.secondTime) * b.re + value.secondTime * d.re at reading
  rw [← first, ← second] at reading
  have left : (1 - value.firstTime) * a.re + value.firstTime * a.re = a.re := by ring1
  have right : (1 - value.secondTime) * b.re + value.secondTime * b.re = b.re := by ring1
  rw [left, right] at reading
  exact different reading

/-- Two constant, distinct y-coordinates cannot share a crossing. -/
private theorem noCross_of_constant_y {a b c d : Canonical}
    (first : a.im = c.im) (second : b.im = d.im) (different : a.im ≠ b.im) :
    ¬ StrictEdgeCrossing a c b d := by
  intro ⟨value, _⟩
  have reading := congrArg Point.y (value.first_eq.symm.trans value.second_eq)
  change (1 - value.firstTime) * a.im + value.firstTime * c.im =
    (1 - value.secondTime) * b.im + value.secondTime * d.im at reading
  rw [← first, ← second] at reading
  have left : (1 - value.firstTime) * a.im + value.firstTime * a.im = a.im := by ring1
  have right : (1 - value.secondTime) * b.im + value.secondTime * b.im = b.im := by ring1
  rw [left, right] at reading
  exact different reading

/-- Later box sides do not strictly cross earlier sides of the same proper box.

Adjacent sides meet only at an endpoint; opposite sides have distinct fixed
coordinates. The side indices retain the original counterclockwise order.
-/
theorem box_later_side_clear (box : Box) (proper : box.Proper) (earlier later : Fin 4) :
    earlier.val < later.val →
    ¬ StrictEdgeCrossing (Corners.sideStart box later) (Corners.sideFinish box later)
      (Corners.sideStart box earlier) (Corners.sideFinish box earlier) := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_
    (fun i => Fin.cases ?_ (fun empty => Fin.elim0 empty) i) i) i) earlier
  all_goals refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_
    (fun i => Fin.cases ?_ (fun empty => Fin.elim0 empty) i) i) i) later
  all_goals intro order
  · omega0
  · intro ⟨value, strict⟩
    apply DiagonalCrossing.noStrict_of_x_separated ?_ value strict
    exact Or.inr (Or.inr (Or.inl ⟨proper.1, le_refl _, le_refl _⟩))
  · exact noCross_of_constant_y rfl rfl (ne_of_gt proper.2)
  · intro ⟨value, strict⟩
    apply DiagonalCrossing.noStrict_of_neg_x_separated ?_ value strict
    exact Or.inr (Or.inr (Or.inr ⟨Arithmetic.neg_lt_neg_direct proper.1, le_refl _, le_refl _⟩))
  · omega0
  · omega0
  · intro ⟨value, strict⟩
    apply DiagonalCrossing.noStrict_of_y_separated ?_ value strict
    exact Or.inr (Or.inr (Or.inl ⟨proper.2, le_refl _, le_refl _⟩))
  · exact noCross_of_constant_x rfl rfl (ne_of_lt proper.1)
  · omega0
  · change (2 : Nat) < 1 at order
    exact False.elim ((by decide : ¬ (2 : Nat) < 1) order)
  · omega0
  · intro ⟨value, strict⟩
    apply DiagonalCrossing.noStrict_of_neg_x_separated ?_ value strict
    exact Or.inr (Or.inr (Or.inl ⟨Arithmetic.neg_lt_neg_direct proper.1, le_refl _, le_refl _⟩))
  · omega0
  · change (3 : Nat) < 1 at order
    exact False.elim ((by decide : ¬ (3 : Nat) < 1) order)
  · change (3 : Nat) < 2 at order
    exact False.elim ((by decide : ¬ (3 : Nat) < 2) order)
  · omega0

/-- Every original box line after a side is noncrossing with that side.

The suffix is taken from the same ordered `boxLines` list used by recovery.
-/
theorem box_later_lines_clear (box : Box) (proper : box.Proper) (earlier : Fin 4) :
    ∀ target ∈ (boxLines box).drop (earlier.val + 1),
      ¬ StrictEdgeCrossing target.1 target.2
        (Corners.sideStart box earlier) (Corners.sideFinish box earlier) := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_
    (fun i => Fin.cases ?_ (fun empty => Fin.elim0 empty) i) i) i) earlier
  · intro target member
    change target ∈ [(Corners.sideStart box 1, Corners.sideFinish box 1),
      (Corners.sideStart box 2, Corners.sideFinish box 2),
      (Corners.sideStart box 3, Corners.sideFinish box 3)] at member
    cases member with
    | head => exact box_later_side_clear box proper 0 1 (by decide)
    | tail _ member =>
      cases member with
      | head => exact box_later_side_clear box proper 0 2 (by decide)
      | tail _ member =>
        cases member with
        | head => exact box_later_side_clear box proper 0 3 (by decide)
        | tail _ impossible => cases impossible
  · intro target member
    change target ∈ [(Corners.sideStart box 2, Corners.sideFinish box 2),
      (Corners.sideStart box 3, Corners.sideFinish box 3)] at member
    cases member with
    | head => exact box_later_side_clear box proper 1 2 (by decide)
    | tail _ member =>
      cases member with
      | head => exact box_later_side_clear box proper 1 3 (by decide)
      | tail _ impossible => cases impossible
  · intro target member
    change target ∈ [(Corners.sideStart box 3, Corners.sideFinish box 3)] at member
    cases member with
    | head => exact box_later_side_clear box proper 2 3 (by decide)
    | tail _ impossible => cases impossible
  · intro target member
    change target ∈ ([] : List (Canonical × Canonical)) at member
    cases member

/-- A recovered side survives all later attempted sides of the same proper box.

The suffix starts from the recovered run's cached terminal refinement. Both
orientations survive even if a later attempt stops inconclusively.
-/
theorem RecoverySequence.recovered_box_side_mem (box : Box) (proper : box.Proper)
    (earlier : Fin 4) {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    {previous : Refinement original faces}
    (run : RecoveryIteration original (Corners.sideStart box earlier) (Corners.sideFinish box earlier) faces previous)
    (terminal : RecoveryIteration.Terminal original (Corners.sideStart box earlier) (Corners.sideFinish box earlier))
    (same : terminal = run.terminal) (recovered : terminal.IsRecovered)
    (tail : RecoverySequence original ((boxLines box).drop (earlier.val + 1))
      terminal.faces terminal.refinement) :
    (Corners.sideStart box earlier, Corners.sideFinish box earlier) ∈
      faceEdges (RecoverySequence.cons run terminal same recovered tail).faces ∧
    (Corners.sideFinish box earlier, Corners.sideStart box earlier) ∈
      faceEdges (RecoverySequence.cons run terminal same recovered tail).faces :=
  recovered_head_mem run terminal same recovered tail (box_later_lines_clear box proper earlier)

end Purelib.Geometry.Triangles.BoxRefinement
