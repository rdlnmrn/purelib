module
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
public import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Approximation.Gaussian.Name.Arithmetic
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Bridge
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Product
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Approximation.Gaussian.Sequence.Name

namespace Purelib.Approximation.Gaussian.Arithmetic.Mul

open Purelib

open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Provenance
open Purelib.Approximation.Gaussian.Sequence
open Purelib.Approximation.Gaussian.Sequence.Name

section
public section

/-!
# Numerical channels with automatically propagated finite provenance

Arithmetic constructors keep the actual numerical program. Their sidecars
are derived by operational laws, never by treating approximate samples as
exact values. Unsupported combinations lose only the sidecar. This is a
small supported rule set, not general algebraic-number normalization.
-/

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Replace the right factor by its retained exact rational provenance while preserving the operational product. -/
@[expose] def mulRightConstant (left right : CoherentNamed) (rational : Rational.Basic.RationalSidecar right) :
    NamedEquivalent (CoherentNamed.mul left right).name
      (CoherentNamed.mul left
        (Coherence.exact rational.value)).name :=
  Congruence.coherentMul_respects left left right
    (Coherence.exact rational.value)
    (NamedEquivalent.refl _) rational.equivalent

/-- Replace the left factor by its retained exact rational provenance while preserving the operational product. -/
@[expose] def mulLeftConstant (left right : CoherentNamed) (rational : Rational.Basic.RationalSidecar left) :
    NamedEquivalent (CoherentNamed.mul left right).name
      (CoherentNamed.mul
        (Coherence.exact rational.value) right).name :=
  Congruence.coherentMul_respects left
    (Coherence.exact rational.value) right right rational.equivalent
    (NamedEquivalent.refl _)

end

section
public section

/-!
# Operational field laws for coherent CCL names

The declarations in this module compare productive finite processes.  They do
not assign a completed value to a nonterminating CCL.  Exact constants below
are introduced only through the terminating Gaussian-rational constructor.
-/

/-- Multiplication by the terminating exact unit on the right changes no finite operational observation. -/
@[expose] def coherentMul_one_right (input : CoherentNamed) :
    NamedEquivalent
      (Named.mul input.name
        (Named.exact 1))
      input.name := by
  let one := Coherence.exact 1
  let inputApproximation :=
    Sampling.approximation input.name
  have pointwise : NamedEquivalent
      (Arithmetic.Product.sampledProductApproximation input.name one.name).toNamed
      inputApproximation.toNamed :=
    Equivalence.approximationEquivalent_toNamed
      (Equivalence.approximationEquivalentOfSamplesEq
        (Arithmetic.Product.sampledProductApproximation input.name one.name)
        inputApproximation
        (by
          intro index
          rw [Arithmetic.Product.sampledProductApproximation_sample]
          change inputApproximation.sample index * 1 =
            inputApproximation.sample index
          exact Data.Gaussian.Basic.mul_one _))
  exact NamedEquivalent.trans
    (Bridge.coherentMul_toNamed input one)
    (NamedEquivalent.trans pointwise
      (NamedEquivalent.symm
        (Equivalence.named_toSamplingNamed input.name)))

/-- Multiplication by the terminating exact unit on the left changes no finite operational observation. -/
@[expose] def coherentMul_one_left (input : CoherentNamed) :
    NamedEquivalent
      (Named.mul
        (Named.exact 1) input.name)
      input.name :=
  NamedEquivalent.trans
    (Laws.coherentMul_comm (Coherence.exact 1) input)
    (coherentMul_one_right input)

/-- Multiplication by the terminating exact zero on the right is operationally the terminating exact zero. -/
@[expose] def coherentMul_zero_right (input : CoherentNamed) :
    NamedEquivalent
      (Named.mul input.name
        (Named.exact 0))
      (Named.exact 0) := by
  let zero := Coherence.exact 0
  let zeroApproximation :=
    Sampling.approximation
      (Named.exact 0)
  have pointwise : NamedEquivalent
      (Arithmetic.Product.sampledProductApproximation input.name zero.name).toNamed
      zeroApproximation.toNamed :=
    Equivalence.approximationEquivalent_toNamed
      (Equivalence.approximationEquivalentOfSamplesEq
        (Arithmetic.Product.sampledProductApproximation input.name zero.name)
        zeroApproximation
        (by
          intro index
          rw [Arithmetic.Product.sampledProductApproximation_sample]
          change
            (Sampling.approximation input.name).sample
                index * 0 = 0
          exact Data.Gaussian.Basic.mul_zero _))
  exact NamedEquivalent.trans
    (Bridge.coherentMul_toNamed input zero)
    (NamedEquivalent.trans pointwise
      (NamedEquivalent.symm
        (Equivalence.named_toSamplingNamed
          (Named.exact 0))))

/-- Multiplication by exact zero on the left has the symmetric law. -/
@[expose] def coherentMul_zero_left (input : CoherentNamed) :
    NamedEquivalent
      (Named.mul
        (Named.exact 0) input.name)
      (Named.exact 0) :=
  NamedEquivalent.trans
    (Laws.coherentMul_comm (Coherence.exact 0) input)
    (coherentMul_zero_right input)

end

public section

/-!
# Synchronized finite Legendre period jets

The ordinary period layer certifies differentials of the form `x^k dx/y`.
Parameter differentiation of the Legendre family also needs the odd powers
`y^3` and `y^5`.  This module adds only that narrow algebraic-integrand
interface.  A finite observation evaluates an explicit polynomial numerator,
uses the already certified sheet value, and builds the odd reciprocal power
from repeated constructive multiplication of `1/y`.

Value, first-derivative, and second-derivative programs are then locked to the
same displayed lifted cycle and exposed through one finite request table.
-/

/-- Multiply the original coherent name by the exact Gaussian factor on the left. -/
@[expose] def scaleName (factor : Data.Gaussian.Basic.Canonical) (value : CoherentNamed) :
  CoherentNamed :=
  CoherentNamed.mul (Coherence.exact factor) value

end

end
end

public section

/-- Negating the original first factor negates the actual retained product operationally.

Original distributivity and additive cancellation compare the two same
input processes. No reciprocal, completed value or replacement sampler is
selected by this comparison.
-/
def coherentNeg_mul (left right : CoherentNamed) :
    NamedEquivalent (CoherentNamed.mul (CoherentNamed.neg left) right).name
      (CoherentNamed.neg (CoherentNamed.mul left right)).name := by
  let product := CoherentNamed.mul left right
  let negativeProduct := CoherentNamed.mul (CoherentNamed.neg left) right
  have cancel : NamedEquivalent (CoherentNamed.add product negativeProduct).name
      (CoherentNamed.Coherence.exact 0).name :=
    (Distributive.coherentAdd_mul_right left (CoherentNamed.neg left) right).symm.trans
      ((Congruence.coherentMul_respects (CoherentNamed.add left (CoherentNamed.neg left))
        (CoherentNamed.Coherence.exact 0)
        right right (Neg.coherentAdd_neg_right left) (NamedEquivalent.refl right.name)).trans
        (coherentMul_zero_left right))
  exact Gaussian.Coherent.Additive.equivalent_neg_of_add_zero product negativeProduct cancel

/-- Multiplication by the exact scalar two is the actual operational sum of two copies of the same coherent input.

Finite distributivity expands two into the sum of the original exact unit
names. The original input process remains shared in both products and
both summands; no alternate sampler or completed value is selected.
-/
def coherentMul_two_left (value : CoherentNamed) :
    NamedEquivalent (CoherentNamed.mul (CoherentNamed.Coherence.exact 2) value).name
      (CoherentNamed.add value value).name := by
  let one := CoherentNamed.Coherence.exact 1
  let two := CoherentNamed.Coherence.exact 2
  have two_eq : NamedEquivalent (CoherentNamed.add one one).name two.name :=
    Eq.ndrec (motive := fun scalar : Data.Gaussian.Basic.Canonical =>
      NamedEquivalent (CoherentNamed.add one one).name (CoherentNamed.Coherence.exact scalar).name)
      (Exact.Arithmetic.exact_add 1 1) (show (1 : Data.Gaussian.Basic.Canonical) + 1 = 2 by decide)
  exact (Congruence.coherentMul_respects two (CoherentNamed.add one one) value value
    two_eq.symm (NamedEquivalent.refl value.name)).trans
    ((Distributive.coherentAdd_mul_right one one value).trans
      (Sum.Congruence.coherentAdd_respects (CoherentNamed.mul one value) value
        (CoherentNamed.mul one value) value (coherentMul_one_left value) (coherentMul_one_left value)))


/-- Negating an exact scalar factor agrees with stateful negation of the original product channel. -/
def coherentMul_neg_left_constant (coefficient : Data.Gaussian.Basic.Canonical)
    (input : Coherent.CoherentNamed) :
    Gaussian.Equivalence.NamedEquivalent (CoherentNamed.mul (Coherence.exact (-coefficient)) input).name
      (CoherentNamed.neg (CoherentNamed.mul (Coherence.exact coefficient) input)).name := by
  have coefficientCancel : Gaussian.Equivalence.NamedEquivalent
      (CoherentNamed.add (Coherence.exact coefficient) (Coherence.exact (-coefficient))).name
      (Coherence.exact 0).name := by
    have compared := Exact.Arithmetic.exact_add coefficient (-coefficient)
    rewrite [add_neg_cancel] at compared
    exact compared
  exact Additive.equivalent_neg_of_add_zero (CoherentNamed.mul (Coherence.exact coefficient) input)
    (CoherentNamed.mul (Coherence.exact (-coefficient)) input)
    ((Distributive.coherentAdd_mul_right (Coherence.exact coefficient)
      (Coherence.exact (-coefficient)) input).symm.trans
      ((Congruence.coherentMul_respects _ _ input input coefficientCancel
        (NamedEquivalent.refl _)).trans (coherentMul_zero_left input)))

/-- Multiplication by the exact negative unit agrees with the original stateful negation channel. -/
def coherentMul_minus_one_left (input : Coherent.CoherentNamed) :
    Gaussian.Equivalence.NamedEquivalent (CoherentNamed.mul (Coherence.exact (-1)) input).name
      (CoherentNamed.neg input).name :=
  (coherentMul_neg_left_constant 1 input).trans
    (Additive.coherentNeg_respects _ _ (coherentMul_one_left input))

end

end Purelib.Approximation.Gaussian.Arithmetic.Mul
