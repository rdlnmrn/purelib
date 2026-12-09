module

import Purelib.Approximation.Gaussian.Arithmetic.Sampling
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Arithmetic.Add
public import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Init.Prelude
import Purelib.Approximation.Gaussian.Name.Arithmetic
import Purelib.Data.Gaussian.Basic

open Purelib

open Purelib.Approximation.Gaussian

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

open Purelib.Approximation

open Purelib.Approximation.Gaussian.Arithmetic

open Purelib.Approximation.Gaussian.Equivalence

open Purelib.Approximation.Gaussian.Name

open Purelib.Approximation.Gaussian.Name.Coherent

open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

section
@[expose] public section

/-!
# Finite coherent Gaussian list and indexed sums

Literal lists and bounded-index families retain their original recursive
CCL additions. The indexed empty sum uses its synchronized geometric zero;
operational comparisons identify pointwise equivalent inputs, concatenated
lists, and supplied equal-index geometric sample families.
-/

namespace Purelib.Approximation.Gaussian.Coherent.Additive.Sum

/-- Recursive addition of a literal finite list of productive names. -/
def sumList : List
  Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed ->
  Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
  | [] => Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.Coherence.exact 0
  | value :: remaining =>
      Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.add value
        (sumList remaining)

/-- Finite list concatenation is operational addition of the two finite sums. -/
def sumList_append (first second : List
  Coherent.CoherentNamed) :
    Gaussian.Equivalence.NamedEquivalent (sumList (first ++ second)).name
      (CoherentNamed.add
        (sumList first)
          (sumList second)).name := by
  induction first with
  | nil =>
      exact NamedEquivalent.symm
        (Add.coherentAdd_zero_left (sumList second))
  | cons value remaining inductionHypothesis =>
      apply NamedEquivalent.trans
      · exact Congruence.coherentAdd_respects
          value value (sumList (remaining ++ second))
          (CoherentNamed.add
            (sumList remaining)
              (sumList second))
          (NamedEquivalent.refl value.name)
          inductionHypothesis
      · exact NamedEquivalent.symm
          (Add.coherentAdd_assoc
            value (sumList remaining)
              (sumList second))

/-- Finite recursive addition of coherent names.  The empty sum uses the
same synchronized zero approximation as its geometric comparison. -/
def sumNamed : {count : Nat} -> (Fin count -> CoherentNamed) -> CoherentNamed
  | 0, _ => CoherentNamed.ofApproximation
      (Geometric.GeometricApproximation.exact 0).toApproximation
  | count + 1, values =>
      CoherentNamed.add (values 0)
        (sumNamed fun index : Fin count => values index.succ)

/-- Recursive actual CCL addition realizes the equal-index geometric sum
whenever each displayed summand realizes its synchronized approximation. -/
def sumNamed_equivalent_geometricSum {count : Nat}
    (values : Fin count -> CoherentNamed)
    (sources : Fin count -> GeometricApproximation)
    (equivalent : forall entry,
      NamedEquivalent (values entry).name
        (CoherentNamed.ofApproximation (sources entry).toApproximation).name) :
    NamedEquivalent (sumNamed values).name
      (CoherentNamed.ofApproximation
        (Geometric.GeometricApproximation.sum sources).toApproximation).name := by
  induction count with
  | zero =>
      exact Equivalence.NamedEquivalent.refl _
  | succ count inductionHypothesis =>
      let tailValues := fun entry : Fin count => values entry.succ
      let tailSources := fun entry : Fin count => sources entry.succ
      let tailSum := sumNamed tailValues
      let geometricTail := CoherentNamed.ofApproximation
        (Geometric.GeometricApproximation.sum tailSources).toApproximation
      have tailEquivalent : NamedEquivalent tailSum.name geometricTail.name :=
        inductionHypothesis tailValues tailSources
          (fun entry => equivalent entry.succ)
      have replaceOperands : NamedEquivalent
          (CoherentNamed.add
            (values 0) tailSum).name
          (CoherentNamed.add
            (CoherentNamed.ofApproximation (sources 0).toApproximation) geometricTail).name :=
        Congruence.coherentAdd_respects
          (values 0) (CoherentNamed.ofApproximation (sources 0).toApproximation) tailSum geometricTail
          (equivalent 0) tailEquivalent
      apply Equivalence.NamedEquivalent.trans replaceOperands
      dsimp only [geometricTail, tailSources]
      simpa only [CoherentNamed.add,
        CoherentNamed.ofApproximation,
        Geometric.GeometricApproximation.sum] using
        Arithmetic.Sampling.addToNamed_equivalent_pointwise
          (sources 0).toApproximation
          (Geometric.GeometricApproximation.sum
            tailSources).toApproximation
          (Geometric.GeometricApproximation.add
            (sources 0)
            (Geometric.GeometricApproximation.sum
              tailSources)).toApproximation
          (by intro index; rfl)

/-- Finite recursive sums respect operational equality term by term. -/
def sumNamed_respects {count : Nat}
    (left right : Fin count -> CoherentNamed)
    (equivalent : forall entry,
      NamedEquivalent (left entry).name (right entry).name) :
    NamedEquivalent (sumNamed left).name (sumNamed right).name := by
  induction count with
  | zero => exact Equivalence.NamedEquivalent.refl _
  | succ count inductionHypothesis =>
      change NamedEquivalent
        (CoherentNamed.add (left 0)
          (sumNamed fun entry : Fin count => left entry.succ)).name
        (CoherentNamed.add (right 0)
          (sumNamed fun entry : Fin count => right entry.succ)).name
      exact Congruence.coherentAdd_respects
        (left 0) (right 0)
        (sumNamed fun entry : Fin count => left entry.succ)
        (sumNamed fun entry : Fin count => right entry.succ)
        (equivalent 0)
        (inductionHypothesis
          (fun entry : Fin count => left entry.succ)
          (fun entry : Fin count => right entry.succ)
          (fun entry => equivalent entry.succ))

end Purelib.Approximation.Gaussian.Coherent.Additive.Sum

end

public section

namespace Purelib.Approximation.Gaussian.Coherent.Additive.Sum

/-- Sum a retained finite list of signed multiples of the same original period value.

The integer coefficient is the ordered finite sum of the supplied signed
counts. The comparison composes the original operational additions without
replacing the period value or deriving an integer from its exponential.
-/
def sumList_intMultiple (value : CoherentNamed) : (counts : List Int) →
    NamedEquivalent (sumList (counts.map (fun count => Multiple.intMultiple count value))).name
      (Multiple.intMultiple (counts.foldr Int.add 0) value).name
  | [] => NamedEquivalent.refl _
  | count :: remaining =>
      (Congruence.coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _)
        (sumList_intMultiple value remaining)).trans
          (Multiple.intMultiple_add value count (remaining.foldr Int.add 0)).symm

end Purelib.Approximation.Gaussian.Coherent.Additive.Sum
