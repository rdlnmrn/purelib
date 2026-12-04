module

public import Purelib.Approximation.Gaussian.Division.Prepared.Quotient
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Name.Apart.Exact
public import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws

/-!
# Common scaling of retained prepared quotients

The two actual quotient outputs retain their independently paid denominator
preparations. Genuine operational scaling of both original operands permits
cancellation of the same nonzero exact factor; no quotient or preparation
factory is invoked by the comparison.
-/

public section

namespace Purelib.Approximation.Gaussian.Division.Prepared.Quotient

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Arithmetic.Mul (scaleName)
open Purelib.Approximation.Gaussian.Name.Apart.Exact (exactApart)
open Purelib.Data.Gaussian.Basic (Canonical)

/-- Multiply an actual cached quotient by its same retained apart denominator.

The supplied literal output equation is passed to the original cancellation
adopter. The quotient process and denominator preparation are reused.
-/
def mul_denominator {numerator channel : CoherentNamed} (value : Quotient numerator channel) :
    NamedEquivalent (CoherentNamed.mul value.output value.prepared.denominator).name numerator.name :=
  Cancellation.coherentDiv_mul_cancel_ofOutput numerator value.prepared.denominator value.prepared.apart
    value.output value.output_eq

/-- Transport the common scale relation to both original retained denominator preparations. -/
def scaledDenominatorEquivalent {firstNumerator firstChannel secondNumerator secondChannel : CoherentNamed}
    (left : Quotient firstNumerator firstChannel) (right : Quotient secondNumerator secondChannel)
    (factor : Canonical)
    (denominators : NamedEquivalent secondChannel.name (scaleName factor firstChannel).name) :
    NamedEquivalent right.prepared.denominator.name (scaleName factor left.prepared.denominator).name :=
  let scalar := Coherence.exact factor
  right.prepared.equivalent.symm.trans
    (denominators.trans (Congruence.coherentMul_respects scalar scalar firstChannel left.prepared.denominator
      (NamedEquivalent.refl scalar.name) left.prepared.equivalent))

/-- Scaling both original operands by the same nonzero exact scalar preserves their actual prepared quotient outputs.

The two scaling comparisons concern the original numerator and denominator
channels, not the desired quotients. Both supplied preparations contribute
their original apartness and equivalent-denominator caches. Finite product
comparisons first cancel the exact scalar, then the same retained first
denominator, yielding explicit comparison requests for the two outputs.
-/
def common_scale {firstNumerator firstChannel secondNumerator secondChannel : CoherentNamed}
    (left : Quotient firstNumerator firstChannel) (right : Quotient secondNumerator secondChannel)
    (factor : Canonical) (nonzero : factor ≠ 0)
    (numerators : NamedEquivalent secondNumerator.name (scaleName factor firstNumerator).name)
    (denominators : NamedEquivalent secondChannel.name (scaleName factor firstChannel).name) :
    NamedEquivalent left.output.name right.output.name := by
  let scalar := Coherence.exact factor
  let first := left.prepared.denominator
  let second := right.prepared.denominator
  let actualDenominators := left.scaledDenominatorEquivalent right factor denominators
  have rightProduct : NamedEquivalent (CoherentNamed.mul second right.output).name secondNumerator.name :=
    (Laws.coherentMul_comm second right.output).trans right.mul_denominator
  have scaledProduct : NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.mul scalar first) right.output).name
      (CoherentNamed.mul scalar firstNumerator).name :=
    (Congruence.coherentMul_respects second (CoherentNamed.mul scalar first) right.output right.output
      actualDenominators (NamedEquivalent.refl right.output.name)).symm.trans
      (rightProduct.trans numerators)
  have rightUnscaled : NamedEquivalent (CoherentNamed.mul first right.output).name firstNumerator.name :=
    Cancellation.coherentMul_cancel_left scalar (CoherentNamed.mul first right.output) firstNumerator
      (exactApart factor nonzero)
      ((Laws.coherentMul_assoc scalar first right.output).symm.trans scaledProduct)
  have leftProduct : NamedEquivalent (CoherentNamed.mul first left.output).name firstNumerator.name :=
    (Laws.coherentMul_comm first left.output).trans left.mul_denominator
  exact Cancellation.coherentMul_cancel_left first left.output right.output left.prepared.apart
    (leftProduct.trans rightUnscaled.symm)

/-- A genuine numerator product identifies an actual retained quotient with the same normalized reading.

The original channel and its independently prepared apart presentation
remain distinct. Their saved equivalence transports the product, then
finite cancellation uses that exact preparation. No quotient, source
observation or denominator is prepared by this comparison.
-/
def cancel_denominator {numerator channel : CoherentNamed} (value : Quotient numerator channel)
    (reading : CoherentNamed)
    (meaning : NamedEquivalent numerator.name (CoherentNamed.mul channel reading).name) :
    NamedEquivalent value.output.name reading.name := by
  let denominator := value.prepared.denominator
  have product : NamedEquivalent (CoherentNamed.mul denominator reading).name numerator.name :=
    (Congruence.coherentMul_respects denominator channel reading reading
      value.prepared.equivalent.symm (NamedEquivalent.refl _)).trans meaning.symm
  have scaled : NamedEquivalent (CoherentNamed.mul denominator value.output).name
      (CoherentNamed.mul denominator reading).name :=
    (Laws.coherentMul_comm denominator value.output).trans (value.mul_denominator.trans product.symm)
  exact Cancellation.coherentMul_cancel_left denominator value.output reading value.prepared.apart scaled

end Purelib.Approximation.Gaussian.Division.Prepared.Quotient

end
