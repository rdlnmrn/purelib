module

public import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonOrder
public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
public import Purelib.Data.List.Sort.Insertion
meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner

/-!
# Sorting original real algebraic owners

Read a coherent channel, its original algebraic sidecar and retained realness
from each payload. The comparison and weak-order laws consume those same owners
and the actual comparison evidence used by a finite sorting operation.
-/

public section
namespace Purelib.Approximation.Gaussian.Provenance.Algebraic.Sidecar.RealOrderSort

open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

universe u
variable {Alpha : Type u} (channel : Alpha → CoherentNamed)
variable (owner : (entry : Alpha) → Sidecar (channel entry))
variable (real : (entry : Alpha) → NamedEquivalent (channel entry).name (channel entry).conj.name)

/-- The complete original real comparison of two payload-owned algebraic channels. -/
abbrev Evidence (first second : Alpha) := OrderResult (owner first) (owner second) (real first) (real second)

/-- Compare the original owners using their retained realness. -/
def compare (first second : Alpha) : Evidence channel owner real first second :=
  compareOrder (owner first) (owner second) (real first) (real second)

/-- Select the original first payload on equality or strict forward order. -/
@[expose] def choose (first second : Alpha) (evidence : Evidence channel owner real first second) : Bool :=
  match evidence.order with
  | .inl _ => true
  | .inr (.inl _) => true
  | .inr (.inr _) => false

/-- Weak real order on the exact payload-owned channels. -/
def Weak (first second : Alpha) : Prop :=
  Nonempty (RealOrder.Strict (channel first) (channel second) ⊕
    NamedEquivalent (channel first).name (channel second).name)

/-- A true decision orders the original channels in operand order. -/
theorem beforeLaw (first second : Alpha) (evidence : Evidence channel owner real first second)
    (selected : choose channel owner real first second evidence = true) : Weak channel first second := by
  cases branch : evidence.order with
  | inl equal => exact ⟨.inr equal⟩
  | inr direction =>
    cases direction with
    | inl ordered => exact ⟨.inl ordered⟩
    | inr _ =>
      unfold choose at selected
      rewrite [branch] at selected
      cases selected

/-- A false decision orders the original channels in reverse operand order. -/
theorem afterLaw (first second : Alpha) (evidence : Evidence channel owner real first second)
    (selected : choose channel owner real first second evidence = false) : Weak channel second first := by
  cases branch : evidence.order with
  | inl _ =>
    unfold choose at selected
    rewrite [branch] at selected
    cases selected
  | inr direction =>
    cases direction with
    | inl _ =>
      unfold choose at selected
      rewrite [branch] at selected
      cases selected
    | inr ordered => exact ⟨.inl ordered⟩

/-- Weak order composes on the original coherent channels. -/
theorem transitive {first second third : Alpha} (before : Weak channel first second)
    (after : Weak channel second third) : Weak channel first third := by
  cases before with
  | intro firstBound =>
    cases after with
    | intro secondBound =>
      cases firstBound with
      | inl firstStrict =>
        cases secondBound with
        | inl secondStrict => exact ⟨.inl (firstStrict.trans secondStrict)⟩
        | inr equal => exact ⟨.inl (firstStrict.replaceSecond equal).2.val⟩
      | inr equal =>
        cases secondBound with
        | inl secondStrict => exact ⟨.inl (secondStrict.replaceFirst equal.symm).2.val⟩
        | inr secondEqual => exact ⟨.inr (equal.trans secondEqual)⟩

/-- A weak order excludes a strict order in the opposite direction. -/
theorem weak_not_reverse {first second : Alpha} (ordered : Weak channel first second)
    (reverse : RealOrder.Strict (channel second) (channel first)) : False := by
  cases ordered with
  | intro bound =>
    cases bound with
    | inl strict => exact strict.not_reverse ⟨reverse⟩
    | inr equal => exact (reverse.replaceSecond equal).2.val.false_of_self

end Purelib.Approximation.Gaussian.Provenance.Algebraic.Sidecar.RealOrderSort

namespace Purelib.Approximation.Gaussian.Provenance.Algebraic.Sidecar.RealOrderSort

open Purelib.Data.List.Sort
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

universe u
variable {Alpha : Type u} (channel : Alpha → CoherentNamed)
variable (owner : (entry : Alpha) → Sidecar (channel entry))
variable (real : (entry : Alpha) → NamedEquivalent (channel entry).name (channel entry).conj.name)
variable (comparator : (first second : Alpha) → Evidence channel owner real first second)
variable (chooser : (first second : Alpha) → Evidence channel owner real first second → Bool)
variable {comparisons : List (Insertion.Compared comparator chooser)}
variable {left right : Alpha}

/-- Transport the same cached evidence to its displayed forward operands. -/
def directEvidence (edge : Insertion.Edge comparator chooser
    comparisons left right) (direction : edge.reverse = false) : Evidence channel owner real left right := by
  have firstSame : edge.comparison.first = left := by
    have same := edge.first_eq
    rewrite [direction] at same
    exact same
  have secondSame : edge.comparison.second = right := by
    have same := edge.second_eq
    rewrite [direction] at same
    exact same
  exact (congrArg (fun first => Evidence channel owner real first right) firstSame).mp
    ((congrArg (fun second => Evidence channel owner real edge.comparison.first second) secondSame).mp
      edge.comparison.evidence)

/-- Transport the same cached evidence to its displayed reversed operands. -/
def reverseEvidence (edge : Insertion.Edge comparator chooser
    comparisons left right) (direction : edge.reverse = true) : Evidence channel owner real right left := by
  have firstSame : edge.comparison.first = right := by
    have same := edge.first_eq
    rewrite [direction] at same
    exact same
  have secondSame : edge.comparison.second = left := by
    have same := edge.second_eq
    rewrite [direction] at same
    exact same
  exact (congrArg (fun first => Evidence channel owner real first left) firstSame).mp
    ((congrArg (fun second => Evidence channel owner real edge.comparison.first second) secondSame).mp
      edge.comparison.evidence)

set_option genInjectivity false in
/-- Equality or strict order from the exact retained edge comparison.

Each branch records the original orientation, the transported original
comparison and the exact branch selected in that comparison. Reverse
equality is read back in the displayed operand order.
-/
inductive EdgeRelation (edge : Insertion.Edge comparator chooser
    comparisons left right) : Type (max u 2) where
  /-- A forward comparison returned equality. -/
  | directEqual (direction : edge.reverse = false) (compared : Evidence channel owner real left right)
      (compared_eq : compared = directEvidence channel owner real comparator chooser edge direction)
      (equal : NamedEquivalent (channel left).name (channel right).name) (branch : compared.order = .inl equal)
  /-- A forward comparison returned strict displayed order. -/
  | directStrict (direction : edge.reverse = false) (compared : Evidence channel owner real left right)
      (compared_eq : compared = directEvidence channel owner real comparator chooser edge direction)
      (strict : RealOrder.Strict (channel left) (channel right)) (branch : compared.order = .inr (.inl strict))
  /-- A reversed comparison returned equality in its original operand order. -/
  | reverseEqual (direction : edge.reverse = true) (compared : Evidence channel owner real right left)
      (compared_eq : compared = reverseEvidence channel owner real comparator chooser edge direction)
      (equal : NamedEquivalent (channel right).name (channel left).name) (branch : compared.order = .inl equal)
  /-- A reversed comparison returned strict displayed order. -/
  | reverseStrict (direction : edge.reverse = true) (compared : Evidence channel owner real right left)
      (compared_eq : compared = reverseEvidence channel owner real comparator chooser edge direction)
      (strict : RealOrder.Strict (channel left) (channel right)) (branch : compared.order = .inr (.inr strict))

constructive_injectivity EdgeRelation

/-- Read the displayed equality or strict order from the exact edge and its weak ordering. -/
def edgeRelation (edge : Insertion.Edge comparator chooser
    comparisons left right) (ordered : Weak channel left right) :
    EdgeRelation channel owner real comparator chooser edge := by
  cases direction : edge.reverse with
  | false =>
    let compared := directEvidence channel owner real comparator chooser edge direction
    cases branch : compared.order with
    | inl equal => exact .directEqual direction compared rfl equal branch
    | inr signs =>
      cases signs with
      | inl strict => exact .directStrict direction compared rfl strict branch
      | inr reverse => exact False.elim (weak_not_reverse channel ordered reverse)
  | true =>
    let compared := reverseEvidence channel owner real comparator chooser edge direction
    cases branch : compared.order with
    | inl equal => exact .reverseEqual direction compared rfl equal branch
    | inr signs =>
      cases signs with
      | inl reverse => exact False.elim (weak_not_reverse channel ordered reverse)
      | inr strict => exact .reverseStrict direction compared rfl strict branch

/-- Read the displayed relation from the retained edge branch. -/
def EdgeRelation.order {edge : Insertion.Edge comparator chooser
    comparisons left right} (relation : EdgeRelation channel owner real comparator chooser edge) :
    NamedEquivalent (channel left).name (channel right).name ⊕ RealOrder.Strict (channel left) (channel right) :=
  match relation with
  | .directEqual _ _ _ equal _ => .inl equal
  | .directStrict _ _ _ strict _ => .inr strict
  | .reverseEqual _ _ _ equal _ => .inl equal.symm
  | .reverseStrict _ _ _ strict _ => .inr strict

set_option genInjectivity false in
/-- Executable relation readbacks for the exact edges of one retained ordered list. -/
inductive EdgeRelations : {values : List Alpha} →
    Insertion.Edges comparator chooser comparisons values → Type (max u 2) where
  /-- An empty list has no edge relations. -/
  | nil : EdgeRelations (.nil)
  /-- A singleton list has no edge relations. -/
  | singleton (value : Alpha) : EdgeRelations (.singleton value)
  /-- The first edge's actual relation and the exact tail's remaining relations. -/
  | cons {first second : Alpha} {tail : List Alpha}
      {head : Insertion.Edge comparator chooser comparisons first second}
      {rest : Insertion.Edges comparator chooser comparisons (second :: tail)}
      (relation : EdgeRelation channel owner real comparator chooser head) (remaining : EdgeRelations rest) :
      EdgeRelations (.cons head rest)

constructive_injectivity EdgeRelations

/-- Read every neighboring relation from the same cached edges and pairwise weak order. -/
def edgeRelations : {values : List Alpha} →
    (edges : Insertion.Edges comparator chooser comparisons values) →
      values.Pairwise (Weak channel) → EdgeRelations channel owner real comparator chooser edges
  | _, .nil, _ => .nil
  | _, .singleton value, _ => .singleton value
  | _, .cons head rest, ordered =>
      let facts := List.pairwise_cons.mp ordered
      let firstSecond := facts.1 _ (List.Mem.head _)
      .cons (edgeRelation channel owner real comparator chooser head firstSecond)
        (edgeRelations rest facts.2)

end Purelib.Approximation.Gaussian.Provenance.Algebraic.Sidecar.RealOrderSort

namespace Purelib.Approximation.Gaussian.Provenance.Algebraic.Sidecar.RealOrderSort

open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

universe u

/-- Different ordered targets distinguish two original polynomial preimages. -/
theorem distinct_of_images {Alpha : Type u} (channel : Alpha → CoherentNamed) (first second : Alpha)
    (polynomial : CoefficientPolynomial) (firstTarget secondTarget : CoherentNamed)
    (firstImage : NamedEquivalent (Horner.polynomialEval polynomial (channel first)).name firstTarget.name)
    (secondImage : NamedEquivalent (Horner.polynomialEval polynomial (channel second)).name secondTarget.name)
    (ordered : RealOrder.Strict firstTarget secondTarget) :
    ¬ Nonempty (NamedEquivalent (channel first).name (channel second).name) := by
  intro equivalent
  cases equivalent with
  | intro same =>
    have evaluated : NamedEquivalent (Horner.polynomialEval polynomial (channel first)).name
        (Horner.polynomialEval polynomial (channel second)).name :=
      Horner.horner_respects (channel first) (channel second) (Coherence.exact 0) (Coherence.exact 0)
        same (NamedEquivalent.refl (Coherence.exact 0).name) polynomial.coeffs
    have targets := firstImage.symm.trans (evaluated.trans secondImage)
    exact (ordered.replaceSecond targets.symm).2.val.false_of_self

end Purelib.Approximation.Gaussian.Provenance.Algebraic.Sidecar.RealOrderSort

end
