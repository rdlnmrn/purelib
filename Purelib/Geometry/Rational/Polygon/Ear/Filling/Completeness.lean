module

public import Purelib.Geometry.Rational.Polygon.Ear.Filling
public import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
public import Purelib.Polynomial.Dense.Gaussian.Path.Segment
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Geometry.Rational.Polygon.Ear.Existence
import Purelib.Geometry.Rational.Polygon.Ear.Winding.Orientation
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Vector.Basic
import Purelib.Topology.Polygon.Stokes.VertexWord

/-!
# Completeness of the retained original filling result

Embedded positive words have an accepted original corner at every retained
stage. The same stopped trace is therefore impossible, and a supplied
original filling result keeps its already constructed successful cache.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Ear.Filling

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Topology.Polygon.Stokes
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear

variable {vertexCount : Nat}

namespace Trace

/-- Exact positive-boundary hypotheses contradicting a retained stopped word.

The original coordinates, active word, embeddedness and winding reference
remain unchanged. Naming the complete telescope keeps structural trace
elaboration from repeatedly expanding its dependent geometric statements.
-/
private def StoppedContradiction {remaining : Nat} (coordinates : Fin vertexCount → Canonical)
    (vertices : Vec (Fin vertexCount) (remaining + 3)) : Prop :=
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 2))
      (fun index => coordinates (vertices index))) →
    (reference : Canonical) →
    (referenceOff : ∀ (edge : Fin (remaining + 3)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (remaining + 2))
        (fun index => coordinates (vertices index)) edge time ≠ reference) →
    (known : ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4) → False

/-- Original ear existence rules out every terminal rejection in the same retained stopped trace.

The exhausted branch consumes its actual original bank. The halted
branch derives a fresh positive reference for its retained child and
recurses structurally through that same child trace.
-/
private theorem stopped_contradiction {coordinates : Fin vertexCount → Canonical} :
    {remaining : Nat} → {vertices : Vec (Fin vertexCount) (remaining + 3)} →
    (trace : Trace coordinates vertices none) → StoppedContradiction coordinates vertices
  | remaining, _, .exhausted _ _ prepared rejections _ => by
      intro embedded reference referenceOff known
      have atLeastThree : 3 ≤ remaining + 3 :=
        Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le remaining)))
      obtain ⟨selected, _away⟩ := prepared.exists_selected_away_from_edge atLeastThree embedded
        reference referenceOff known ⟨0, Nat.zero_lt_succ (remaining + 2)⟩
      have impossible := selected.2.property.symm.trans (rejections.property selected.1)
      cases impossible
  | remaining + 1, _, .halted _ step child => by
      intro embedded reference referenceOff known
      obtain ⟨query, queryOff, four⟩ := step.reduced_positive embedded reference referenceOff known
      exact stopped_contradiction child (step.reduced_embedded embedded) query queryOff four
termination_by structural remaining _ _ => remaining

/-- An embedded original word with an off-boundary winding-four reference has no stopped filling trace.

An exhausted retained bank contradicts original ear existence at that
same word. A halted step keeps its actual reduced child trace; its
original embedding and a newly derived positive query allow structural
recursion through the same retained deletion history.
-/
theorem not_inconclusive {coordinates : Fin vertexCount → Canonical} :
    {remaining : Nat} → {vertices : Vec (Fin vertexCount) (remaining + 3)} →
    (trace : Trace coordinates vertices none) →
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 2))
      (fun index => coordinates (vertices index))) →
    (reference : Canonical) →
    (referenceOff : ∀ (edge : Fin (remaining + 3)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (remaining + 2))
        (fun index => coordinates (vertices index)) edge time ≠ reference) →
    (known : ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4) → False := by
  intro remaining vertices trace embedded reference referenceOff known
  exact stopped_contradiction trace embedded reference referenceOff known

end Trace

namespace Result

section

variable {coordinates : Fin vertexCount → Canonical} {remaining : Nat}
  {vertices : Vec (Fin vertexCount) (remaining + 3)}
  (result : Result coordinates vertices)
  (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 2))
    (fun index => coordinates (vertices index)))
  (reference : Canonical)
  (referenceOff : ∀ (edge : Fin (remaining + 3)) (time : Fraction.Rational),
    (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (remaining + 2))
      (fun index => coordinates (vertices index)) edge time ≠ reference)
  (known : ((VertexWord.boundary vertices).map fun edge =>
    (Path.Segment.segment (Translated.translatedCoordinate reference)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)

/-- Retain the original successful cache from a supplied filling result on an embedded positive word.

The result is consumed as a value. Its successful branch is returned
unchanged; its stopped branch contradicts completeness of the retained
original trace. No search, deletion or mesh producer is run again.
-/
def success : Success coordinates vertices :=
  match result with
  | .inl succeeded => succeeded
  | .inr stopped => (stopped.not_inconclusive embedded reference referenceOff known).elim

/-- The retained success is exactly the successful branch of the same original supplied result. -/
theorem success_eq : result = .inl (success result embedded reference referenceOff known) := by
  cases result with
  | inl succeeded =>
      unfold success
      rfl
  | inr stopped => exact (stopped.not_inconclusive embedded reference referenceOff known).elim

end

end Result

end Purelib.Geometry.Rational.Polygon.Ear.Filling
