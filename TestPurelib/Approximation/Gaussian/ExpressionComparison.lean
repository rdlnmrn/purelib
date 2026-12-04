module
import Purelib.Data.Gaussian.Basic

import Purelib.Approximation.Gaussian.Acquisition.Expression.Comparison
import Purelib.Polynomial.Multivariate.Gaussian.Comparison
import Purelib.Approximation.Gaussian.Acquisition.Annotated.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence

/-!
# Original expression comparison regressions

Commuted expressions use shared retained original bindings. Distinct source
indices remain formally unresolved even when their numerical channels are
identical. Independent channels require an explicit operational comparison.
-/

namespace TestPurelib.Approximation.Gaussian.ExpressionComparison

open Purelib.Approximation.Gaussian.Acquisition (Annotated)
open Purelib.Approximation.Gaussian.Acquisition.Expression.Basic
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Multivariate

/-- The original opaque annotations at two distinct source indices. -/
private def environment (first second : CoherentNamed) : Fin 2 → Annotated :=
  Fin.cases (Annotated.opaque first) (fun _ => Annotated.opaque second)

/-- Observe the route of an already typed comparison result. -/
private def equalRoute {arity : Nat} {bindings : Fin arity → CoherentNamed} {first second : CoherentNamed}
    {left : Gaussian.Normalized bindings first} {right : Gaussian.Normalized bindings second} :
    Gaussian.Normalized.Comparison left right → Bool
  | .equal _ _ => true
  | .unresolved _ => false

/-- The typed comparison's route is determined by its actual retained coefficient equality test. -/
private theorem equalRoute_compareForms {arity : Nat} {bindings : Fin arity → CoherentNamed}
    {first second : CoherentNamed} (left : Gaussian.Normalized bindings first)
    (right : Gaussian.Normalized bindings second) :
    equalRoute (left.compareForms right) = decide (left.form.terms = right.form.terms) := by
  unfold Gaussian.Normalized.compareForms
  split
  · rename_i same
    exact (decide_eq_true same).symm
  · rename_i different
    exact (decide_eq_false different).symm

/-- Read the coefficient form of one retained compilation without unfolding its numerical data. -/
private theorem compiled_form {arity : Nat} {env : Fin arity → Annotated} {expression : Expr arity}
    (compiled : Compiled env expression) :
    compiled.normalize.polynomial.form =
      compiled.construction.coefficients compiled.bindings (Binding.inspect compiled.bindings)
        compiled.annotation compiled.construction.supported_bindings :=
  Construction.normalize_form compiled.bindings (Binding.inspect compiled.bindings)
    compiled.construction compiled.construction.supported_bindings

/-- Retain the comparison of the two original orders of the same two atom occurrences. -/
private def commutedSum (first second : CoherentNamed) : Comparison (environment first second)
    (.add (.atom 0) (.atom 1)) (.add (.atom 1) (.atom 0)) :=
  (Expr.add (.atom 0) (.atom 1)).comparison (environment first second) (.add (.atom 1) (.atom 0))

/-- The first sum uses the first two original positions in the common table. -/
private theorem commuted_left_terms (first second : CoherentNamed) :
    (commutedSum first second).leftNormalized.form.terms =
      (Sparse.add (Sparse.atom (R := Canonical) (0 : Fin 4)) (Sparse.atom 1)).terms := by
  unfold commutedSum Expr.comparison Compiled.comparison
  rewrite [Normalized.comparison_left_form, compiled_form]
  unfold Normalized.comparison Binding.Alignment.ofInclusion
  dsimp only
  rfl

/-- The commuted sum uses the same original positions in the opposite order. -/
private theorem commuted_right_terms (first second : CoherentNamed) :
    (commutedSum first second).rightNormalized.form.terms =
      (Sparse.add (Sparse.atom (R := Canonical) (1 : Fin 4)) (Sparse.atom 0)).terms := by
  unfold commutedSum Expr.comparison Compiled.comparison
  rewrite [Normalized.comparison_right_form, compiled_form]
  unfold Normalized.comparison Binding.Alignment.ofInclusion
  dsimp only
  rfl

/-- The two orders of the same sparse scalar sum have equal ordered terms. -/
private theorem commuted_terms_equal :
    decide ((Sparse.add (Sparse.atom (R := Canonical) (0 : Fin 4)) (Sparse.atom 1)).terms =
      (Sparse.add (Sparse.atom (R := Canonical) (1 : Fin 4)) (Sparse.atom 0)).terms) = true := by decide +kernel

/-- Distinct original atom positions have distinct sparse scalar terms. -/
private theorem distinct_terms_differ :
    decide ((Sparse.atom (R := Canonical) (0 : Fin 2)).terms =
      (Sparse.atom (R := Canonical) (1 : Fin 2)).terms) = false := by decide +kernel

example (first second : CoherentNamed) :
    equalRoute (commutedSum first second).decide = true := by
  unfold Comparison.decide
  rewrite [equalRoute_compareForms, commuted_left_terms, commuted_right_terms]
  exact commuted_terms_equal

example (input : CoherentNamed) :
    equalRoute (((Expr.atom (0 : Fin 2)).comparison (fun _ => Annotated.opaque input) (.atom 1)).decide) = false := by
  unfold Comparison.decide
  rewrite [equalRoute_compareForms]
  unfold Expr.comparison Compiled.comparison
  rewrite [Normalized.comparison_left_form, Normalized.comparison_right_form]
  rewrite [compiled_form, compiled_form]
  unfold Normalized.comparison Binding.Alignment.ofInclusion
  dsimp only
  change decide ((Sparse.atom (R := Canonical) (0 : Fin 2)).terms =
      (Sparse.atom (R := Canonical) (1 : Fin 2)).terms) = false
  exact distinct_terms_differ

example (first second : CoherentNamed) (equivalent : NamedEquivalent first.name second.name) :
    NamedEquivalent first.name second.name :=
  (Gaussian.Normalized.atom (fun _ : Fin 1 => first) 0).compareAcross
    (Gaussian.Normalized.atom (fun _ : Fin 1 => second) 0) (fun _ => equivalent) rfl

end TestPurelib.Approximation.Gaussian.ExpressionComparison
