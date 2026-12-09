module
public import Purelib.Approximation.ElementaryFunction.Exponential.Operational.Inverse
public import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Addition
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Coherent
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Exact
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Name
import Purelib.Approximation.Gaussian.Name.Arithmetic
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
public import Purelib.Approximation.Gaussian.Name.Coherent.Difference
public import Purelib.Approximation.Gaussian.Name.Coherent.Power

import Init.Prelude
import Purelib.Data.Gaussian.Basic

open Purelib.Approximation.Gaussian.Exponential.Progressive.Range

namespace Purelib.Approximation.Gaussian.Exponential.Laws

open Purelib.Approximation.ElementaryFunction.Exponential.Operational
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed

section
public section

/-!
# Finite branch calculus for certified complex logarithms

A branch is represented by a finite chart, its operational anchoring
certificate, and coherence of its progressive correction.  Transitions are
ordinary CCL subtraction trees.  Their laws compare finite observations; no
completed logarithm, global cut, integer branch index, or completed `2πi` is
introduced.
-/

open Purelib.Approximation

/-- If two coherent names have operationally equivalent exponentials, then the exponential of their finite CCL
difference is operationally exact one. -/
@[expose] def exp_difference_unit (left right : CoherentNamed)
    (exponentials : NamedEquivalent
      (Name.named right.name)
      (Name.named left.name)) :
    NamedEquivalent
      (Name.named
        (Difference.difference left right).name)
      (Named.exact 1) := by
  let negativeLeft :=
    CoherentNamed.neg left
  let rightExp := Coherent.exp right.name
  let leftExp := Coherent.exp left.name
  let negativeLeftExp :=
    Coherent.exp negativeLeft.name
  have products : NamedEquivalent
      (Named.mul
        rightExp.name negativeLeftExp.name)
      (Named.mul
        leftExp.name negativeLeftExp.name) :=
    Congruence.coherentMul_respects rightExp leftExp negativeLeftExp negativeLeftExp
      exponentials
      (NamedEquivalent.refl
        negativeLeftExp.name)
  exact NamedEquivalent.trans
    (NamedEquivalent.symm
      (by
        simpa only [Difference.difference, negativeLeft, rightExp, negativeLeftExp,
          CoherentNamed.add,
          CoherentNamed.neg,
          Coherent.exp] using
          Addition.automaticExp_add right negativeLeft))
    (NamedEquivalent.trans products
      (Inverse.automaticExp_mul_neg left))

/-- Adding two corrections with known Gaussian exponential readings multiplies those exact readings. -/
def exp_add_exact (x y : CoherentNamed) {a b : Purelib.Data.Gaussian.Basic.Canonical}
    (hx : NamedEquivalent (Name.named x.name) (Named.exact a))
    (hy : NamedEquivalent (Name.named y.name) (Named.exact b)) :
    NamedEquivalent (Name.named (x.add y).name) (Named.exact (a * b)) := by
  have move := Congruence.coherentMul_respects (Coherent.exp x.name) (Coherence.exact a) (Coherent.exp y.name)
    (Coherence.exact b) hx hy
  exact (Addition.automaticExp_add x y).symm.trans (move.trans (Coherent.Exact.Arithmetic.exact_mul a b))

/-- Negating a correction returns the supplied exact reciprocal of its Gaussian exponential. -/
def exp_neg_exact (x : CoherentNamed) {a b : Purelib.Data.Gaussian.Basic.Canonical}
    (hx : NamedEquivalent (Name.named x.name) (Named.exact a)) (inverse : b * a = 1) :
    NamedEquivalent (Name.named x.neg.name) (Named.exact b) := by
  let p := Coherent.exp x.name
  let n := Coherent.exp x.neg.name
  let left := Coherence.exact b
  let right := Coherence.exact a
  let one := Coherence.exact 1
  have cancel : NamedEquivalent (left.mul p).name one.name := by
    have product := Coherent.Exact.Arithmetic.exact_mul b a
    rw [inverse] at product
    exact (Congruence.coherentMul_respects left left p right (NamedEquivalent.refl _) hx).trans product
  have joined := Congruence.coherentMul_respects (left.mul p) one n n cancel (NamedEquivalent.refl _)
  have remove := Congruence.coherentMul_respects left left (p.mul n) one (NamedEquivalent.refl _)
    (Inverse.automaticExp_mul_neg x)
  exact ((Laws.coherentMul_assoc left p n).symm.trans (joined.trans (Arithmetic.Mul.coherentMul_one_left n))).symm.trans
    (remove.trans (Arithmetic.Mul.coherentMul_one_right left))

/-- Addition preserves the actual operational unit-exponential certificates of two supplied coherent names. -/
def exp_add_unit (left right : CoherentNamed)
    (leftUnit : NamedEquivalent (Name.named left.name) (Named.exact 1))
    (rightUnit : NamedEquivalent (Name.named right.name) (Named.exact 1)) :
    NamedEquivalent (Name.named (CoherentNamed.add left right).name) (Named.exact 1) :=
  exp_add_exact left right leftUnit rightUnit

/-- Negation preserves a supplied operational unit-exponential certificate without selecting a period count. -/
def exp_neg_unit (value : CoherentNamed)
    (unit : NamedEquivalent (Name.named value.name) (Named.exact 1)) :
    NamedEquivalent (Name.named (CoherentNamed.neg value).name) (Named.exact 1) :=
  exp_neg_exact value unit (by decide)

/-- Every finite natural multiple of a supplied unit-exponential name retains that same proved validity. -/
def exp_natMultiple_unit (value : CoherentNamed)
    (unit : NamedEquivalent (Name.named value.name) (Named.exact 1)) : ∀ count,
    NamedEquivalent (Name.named (Multiple.natMultiple count value).name) (Named.exact 1)
  | 0 => Exact.automaticExp_zero
  | count + 1 => exp_add_unit value (Multiple.natMultiple count value) unit (exp_natMultiple_unit value unit count)

/-- Every signed finite multiple preserves unit exponential; its integer is an input, never a classification result. -/
def exp_intMultiple_unit (value : CoherentNamed)
    (unit : NamedEquivalent (Name.named value.name) (Named.exact 1)) (count : Int) :
    NamedEquivalent (Name.named (Multiple.intMultiple count value).name) (Named.exact 1) := by
  cases count with
  | ofNat count => exact exp_natMultiple_unit value unit count
  | negSucc count => exact exp_neg_unit _ (exp_natMultiple_unit value unit (count + 1))

end

public section

/-!
# Finite root families, branch-selected roots, and rational powers

For an exact Gaussian-rational radicand, the polynomial `T^q - y` supplies
the public `q`th-root operation: its finite RFAP decomposition produces
exactly `q` root occurrences, counting displayed multiplicity.  Each
squarefree factor is either an exact rational terminal or a finite family of
independently shrinking CCL tracks.  Any additional displayed rational
candidate can also be checked and promoted immediately to a terminating CCL.
For automatic discovery, the special form `T^q-y` avoids a generic coordinate
Sylvester construction.  A sparse norm equation first enumerates the possible
rational quadrances.  At each one, a finite Lucas recurrence supplies the two
coordinate polynomials.  Their endpoint-divisor candidates are crossed,
deduplicated, and checked by the same exact power test.

The logarithmic formula `exp(log(y) / q)` remains useful, but it selects only
one explicitly anchored branch.  It is therefore named `selectedRoot`, not
the multi-valued `q`th-root operation.  All constructions stay inside finite
CCL arithmetic and never complete an input, logarithm, or root stream.
-/

open Purelib.Approximation

/-- Repeated multiplication of `exp(x)` is operationally the exponential of the corresponding finite repeated sum. -/
@[expose] def automaticExp_natSum (value : CoherentNamed) :
    (count : Nat) →
      NamedEquivalent
        (Power.natPower (Coherent.exp value.name)
          count).name
        (Name.named
          (Power.natSum value count).name)
  | 0 => by
      simpa only [Power.natPower, Power.natSum,
        Coherence.exact] using
        NamedEquivalent.symm
          Exact.automaticExp_zero
  | count + 1 => by
      let exponential :=
        Coherent.exp value.name
      let previousPower := Power.natPower exponential count
      let previousSum := Power.natSum value count
      let previousExponential :=
        Coherent.exp previousSum.name
      have replacePrevious : NamedEquivalent
          (Named.mul
            exponential.name previousPower.name)
          (Named.mul
            exponential.name previousExponential.name) :=
        Congruence.coherentMul_respects exponential exponential
          previousPower previousExponential
          (NamedEquivalent.refl
            exponential.name)
          (Laws.automaticExp_natSum value count)
      exact NamedEquivalent.trans
        (middle := Named.mul
          exponential.name previousExponential.name)
        (by
            simpa only [Power.natPower, exponential, previousPower, CoherentNamed.mul]
              using replacePrevious)
        (by
          simpa only [Power.natSum, previousSum, previousExponential,
            exponential, Coherent.exp,
            CoherentNamed.add] using
            Addition.automaticExp_add value previousSum)

end

end

end Purelib.Approximation.Gaussian.Exponential.Laws
