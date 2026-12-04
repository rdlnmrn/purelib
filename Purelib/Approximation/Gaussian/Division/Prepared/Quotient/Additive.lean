module
import Purelib.Approximation.Gaussian.Arithmetic.Mul

public import Purelib.Approximation.Gaussian.Division.Prepared.Quotient
import Purelib.Approximation.Gaussian.Division.Prepared.Quotient.Scale
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
public import Purelib.Approximation.Gaussian.Coherent.Additive
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Data.Gaussian.Basic

/-!
# Additive residuals of actual retained prepared quotients

Original numerator comparisons transport through the same actual nonzero
period. The three cached quotient outputs and all supplied denominator
preparations remain retained; exact correction factors are inputs to finite
field cancellation, never integers inferred from a numerical reading.
-/

public section

namespace Purelib.Approximation.Gaussian.Division.Prepared.Quotient

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Data.Gaussian.Basic (Canonical)

/-- Multiply an actual quotient output by another retained preparation of its same original denominator. -/
private def mul_prepared {numerator channel : CoherentNamed}
    (value : Quotient numerator channel) (anchor : Prepared channel) :
    NamedEquivalent (CoherentNamed.mul value.output anchor.denominator).name numerator.name :=
  (Congruence.coherentMul_respects value.output value.output anchor.denominator value.prepared.denominator
    (NamedEquivalent.refl value.output.name) (anchor.equivalent.symm.trans value.prepared.equivalent)).trans
    value.mul_denominator

/-- A true original affine numerator comparison derives the corresponding actual normalized residual.

All three quotient outputs and their paid original preparations are supplied.
Finite distributivity multiplies the proposed residual by the actual source
denominator, whose apartness permits cancellation. The supplied reading is
adopted literally; its equality only identifies the original arithmetic
operation, not a desired quotient or source reading.
-/
def affine {source initial terminal channel : CoherentNamed}
    (value : Quotient source channel) (first : Quotient initial channel) (last : Quotient terminal channel)
    (factor : Canonical)
    (numerators : NamedEquivalent source.name
      (CoherentNamed.add (Coherent.Additive.subtractName terminal initial)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact factor) channel)).name)
    (reading : CoherentNamed)
    (reading_original : reading = CoherentNamed.add (Coherent.Additive.subtractName last.output first.output)
      (CoherentNamed.Coherence.exact factor)) :
    NamedEquivalent value.output.name reading.name := by
  let denominator := value.prepared.denominator
  let scalar := CoherentNamed.Coherence.exact factor
  let negative := CoherentNamed.neg first.output
  let difference := Coherent.Additive.subtractName last.output first.output
  let result := CoherentNamed.add difference scalar
  let firstProduct := CoherentNamed.mul first.output denominator
  let negativeProduct := CoherentNamed.mul negative denominator
  let lastProduct := CoherentNamed.mul last.output denominator
  let scalarProduct := CoherentNamed.mul scalar denominator
  have originalFirst := first.mul_prepared value.prepared
  have originalLast := last.mul_prepared value.prepared
  have originalNegative : NamedEquivalent negativeProduct.name (CoherentNamed.neg initial).name :=
    (Mul.coherentNeg_mul first.output denominator).trans
      (Coherent.Additive.coherentNeg_respects firstProduct initial originalFirst)
  have originalDifference : NamedEquivalent (CoherentNamed.mul difference denominator).name
      (Coherent.Additive.subtractName terminal initial).name :=
    (Distributive.coherentAdd_mul_right last.output negative denominator).trans
      (coherentAdd_respects lastProduct terminal negativeProduct (CoherentNamed.neg initial)
        originalLast originalNegative)
  have originalScalar : NamedEquivalent scalarProduct.name (CoherentNamed.mul scalar channel).name :=
    Congruence.coherentMul_respects scalar scalar denominator channel
      (NamedEquivalent.refl scalar.name) value.prepared.equivalent.symm
  have resultProduct : NamedEquivalent (CoherentNamed.mul result denominator).name source.name :=
    (Distributive.coherentAdd_mul_right difference scalar denominator).trans
      ((coherentAdd_respects (CoherentNamed.mul difference denominator)
        (Coherent.Additive.subtractName terminal initial) scalarProduct (CoherentNamed.mul scalar channel)
        originalDifference originalScalar).trans numerators.symm)
  let adoption := Eq.ndrec (motive := fun name =>
      NamedEquivalent (CoherentNamed.mul reading denominator).name name)
    (NamedEquivalent.refl (CoherentNamed.mul reading denominator).name)
    (congrArg (fun actual => (CoherentNamed.mul actual denominator).name) reading_original)
  have actualProduct : NamedEquivalent (CoherentNamed.mul reading denominator).name source.name :=
    adoption.trans resultProduct
  have scaled : NamedEquivalent (CoherentNamed.mul denominator value.output).name
      (CoherentNamed.mul denominator reading).name :=
    (Laws.coherentMul_comm denominator value.output).trans
      (value.mul_denominator.trans (actualProduct.symm.trans (Laws.coherentMul_comm reading denominator)))
  exact Cancellation.coherentMul_cancel_left denominator value.output reading value.prepared.apart scaled

/-- Addition of original numerators transports through three retained quotients of their same actual denominator.

Each quotient keeps its own paid preparation. Finite distributivity and
apartness cancellation compare the supplied quotient whole, whose literal
factory equation retains its original two outputs. No quotient, denominator
preparation, numerical observation or source comparison is reconstructed.
-/
def add {source left right channel : CoherentNamed}
    (value : Quotient source channel) (first : Quotient left channel) (last : Quotient right channel)
    (numerators : NamedEquivalent source.name (CoherentNamed.add left right).name)
    (whole : CoherentNamed) (wholeOriginal : whole = CoherentNamed.add first.output last.output) :
    NamedEquivalent value.output.name whole.name := by
  let denominator := value.prepared.denominator
  let result := CoherentNamed.add first.output last.output
  have firstProduct := first.mul_prepared value.prepared
  have lastProduct := last.mul_prepared value.prepared
  have product : NamedEquivalent (CoherentNamed.mul result denominator).name source.name :=
    (Distributive.coherentAdd_mul_right first.output last.output denominator).trans
      ((coherentAdd_respects (CoherentNamed.mul first.output denominator) left
        (CoherentNamed.mul last.output denominator) right firstProduct lastProduct).trans numerators.symm)
  let adoption := Eq.ndrec (motive := fun name =>
      NamedEquivalent (CoherentNamed.mul whole denominator).name name)
    (NamedEquivalent.refl (CoherentNamed.mul whole denominator).name)
    (congrArg (fun head => (CoherentNamed.mul head denominator).name) wholeOriginal)
  have actualProduct : NamedEquivalent (CoherentNamed.mul whole denominator).name source.name :=
    adoption.trans product
  have scaled : NamedEquivalent (CoherentNamed.mul denominator value.output).name
      (CoherentNamed.mul denominator whole).name :=
    (Laws.coherentMul_comm denominator value.output).trans
      (value.mul_denominator.trans (actualProduct.symm.trans (Laws.coherentMul_comm whole denominator)))
  exact Cancellation.coherentMul_cancel_left denominator value.output whole value.prepared.apart scaled

/-- Normalize a retained original finite source fold by the same original period.

All local quotient outputs and the two actual whole heads are supplied.
The existing finite scaled-fold comparison transports their original
numerators, and the same prepared denominator cancels. No intermediate
quotient, observer or whole fold is constructed.
-/
def sum {Index : Type} {source channel : CoherentNamed} (value : Quotient source channel)
    (numerators : Index → CoherentNamed) (quotients : ∀ index, Quotient (numerators index) channel)
    (word : List Index) (sourceOriginal : source = Coherent.Additive.Sum.sumList (word.map numerators))
    (whole : CoherentNamed)
    (wholeOriginal : whole = Coherent.Additive.Sum.sumList (word.map (fun index => (quotients index).output))) :
    NamedEquivalent value.output.name whole.name := by
  let denominator := value.prepared.denominator
  have localProduct (index : Index) : NamedEquivalent (numerators index).name
      (CoherentNamed.mul denominator (quotients index).output).name :=
    ((quotients index).mul_prepared value.prepared).symm.trans
      (Laws.coherentMul_comm (quotients index).output denominator)
  let product := Coherent.Additive.Sum.scaled_ofObservations (fun index => (quotients index).output)
    numerators denominator localProduct word whole source wholeOriginal sourceOriginal
  have scaled : NamedEquivalent (CoherentNamed.mul denominator value.output).name
      (CoherentNamed.mul denominator whole).name :=
    (Laws.coherentMul_comm denominator value.output).trans (value.mul_denominator.trans product)
  exact Cancellation.coherentMul_cancel_left denominator value.output whole value.prepared.apart scaled

/-- Genuine signed source and period scalings cancel after each original source is normalized by its own period.

The actual original numerator cancellation and matching period factor
are distinct inputs. Both completed quotient preparations remain intact;
finite multiplication and the target's paid apartness derive the zero
of the supplied normalized whole. No equality of the two periods, inverse
parameter map or normalized seam cancellation is assumed.
-/
def opposite_scale {firstNumerator firstChannel lastNumerator lastChannel : CoherentNamed}
    (first : Quotient firstNumerator firstChannel) (last : Quotient lastNumerator lastChannel)
    (coefficient : CoherentNamed)
    (numerators : NamedEquivalent (CoherentNamed.add (CoherentNamed.mul coefficient firstNumerator) lastNumerator).name
      (CoherentNamed.Coherence.exact 0).name)
    (periods : NamedEquivalent lastChannel.name (CoherentNamed.mul coefficient firstChannel).name)
    (whole : CoherentNamed) (wholeOriginal : whole = CoherentNamed.add first.output last.output) :
    NamedEquivalent whole.name (CoherentNamed.Coherence.exact 0).name := by
  let denominator := last.prepared.denominator
  let zero := CoherentNamed.Coherence.exact 0
  have firstProduct : NamedEquivalent (CoherentNamed.mul firstChannel first.output).name firstNumerator.name :=
    (Congruence.coherentMul_respects firstChannel first.prepared.denominator first.output first.output
      first.prepared.equivalent (NamedEquivalent.refl _)).trans
        ((Laws.coherentMul_comm first.prepared.denominator first.output).trans first.mul_denominator)
  have lastProduct : NamedEquivalent (CoherentNamed.mul lastChannel last.output).name lastNumerator.name :=
    (Congruence.coherentMul_respects lastChannel denominator last.output last.output
      last.prepared.equivalent (NamedEquivalent.refl _)).trans
        ((Laws.coherentMul_comm denominator last.output).trans last.mul_denominator)
  have changedFirst : NamedEquivalent (CoherentNamed.mul lastChannel first.output).name
      (CoherentNamed.mul coefficient firstNumerator).name :=
    (Congruence.coherentMul_respects lastChannel (CoherentNamed.mul coefficient firstChannel)
      first.output first.output periods (NamedEquivalent.refl _)).trans
        ((Laws.coherentMul_assoc coefficient firstChannel first.output).trans
          (Congruence.coherentMul_respects coefficient coefficient
            (CoherentNamed.mul firstChannel first.output) firstNumerator (NamedEquivalent.refl _) firstProduct))
  let reading := CoherentNamed.add first.output last.output
  have product : NamedEquivalent (CoherentNamed.mul lastChannel reading).name zero.name :=
    (Distributive.coherentMul_add_left lastChannel first.output last.output).trans
      ((coherentAdd_respects (CoherentNamed.mul lastChannel first.output)
        (CoherentNamed.mul coefficient firstNumerator) (CoherentNamed.mul lastChannel last.output)
        lastNumerator changedFirst lastProduct).trans numerators)
  let adoption := Eq.ndrec (motive := fun name => NamedEquivalent (CoherentNamed.mul lastChannel whole).name name)
    (NamedEquivalent.refl (CoherentNamed.mul lastChannel whole).name)
    (congrArg (fun head => (CoherentNamed.mul lastChannel head).name) wholeOriginal)
  have actualProduct : NamedEquivalent (CoherentNamed.mul denominator whole).name zero.name :=
    (Congruence.coherentMul_respects denominator lastChannel whole whole
      last.prepared.equivalent.symm (NamedEquivalent.refl _)).trans (adoption.trans product)
  exact Cancellation.coherentMul_cancel_left denominator whole zero last.prepared.apart
    (actualProduct.trans (Mul.coherentMul_zero_right denominator).symm)

/-- Normalize an original finite source sum minus its actual retained half-period.

The supplied original fold, completed corner quotients and genuine
twice-half controller derive the same finite excess in period units.
Only their supplied arithmetic wholes are compared; no half quotient,
intermediate whole quotient or source observation is constructed.
-/
def sum_subtract_half {Index : Type} {source channel : CoherentNamed} (value : Quotient source channel)
    (numerators : Index → CoherentNamed) (quotients : ∀ index, Quotient (numerators index) channel)
    (word : List Index) (numeratorWhole : CoherentNamed)
    (numeratorOriginal : numeratorWhole = Coherent.Additive.Sum.sumList (word.map numerators))
    (half : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add half half).name channel.name)
    (sourceOriginal : source = CoherentNamed.add numeratorWhole (CoherentNamed.neg half))
    (cornerWhole : CoherentNamed)
    (cornerOriginal : cornerWhole = Coherent.Additive.Sum.sumList
      (word.map (fun index => (quotients index).output)))
    (reading : CoherentNamed)
    (readingOriginal : reading = CoherentNamed.add cornerWhole
      (CoherentNamed.neg (CoherentNamed.Coherence.exact (1 / 2)))) :
    NamedEquivalent value.output.name reading.name := by
  let denominator := value.prepared.denominator
  let scalar := CoherentNamed.Coherence.exact (1 / 2 : Canonical)
  have localProduct (index : Index) : NamedEquivalent (numerators index).name
      (CoherentNamed.mul denominator (quotients index).output).name :=
    ((quotients index).mul_prepared value.prepared).symm.trans
      (Laws.coherentMul_comm (quotients index).output denominator)
  let sumProduct := Coherent.Additive.Sum.scaled_ofObservations (fun index => (quotients index).output)
    numerators denominator localProduct word cornerWhole numeratorWhole cornerOriginal numeratorOriginal
  have halfProduct : NamedEquivalent half.name (CoherentNamed.mul scalar denominator).name :=
    (Coherent.Additive.Multiple.half_of_twice half channel twiceHalf).trans
      ((Congruence.coherentMul_respects channel denominator scalar scalar
        value.prepared.equivalent (NamedEquivalent.refl _)).trans
          (Laws.coherentMul_comm denominator scalar))
  have positiveProduct : NamedEquivalent (CoherentNamed.mul cornerWhole denominator).name numeratorWhole.name :=
    (Laws.coherentMul_comm cornerWhole denominator).trans sumProduct.symm
  have negativeProduct : NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.neg scalar) denominator).name (CoherentNamed.neg half).name :=
    (Mul.coherentNeg_mul scalar denominator).trans
      (Coherent.Additive.coherentNeg_respects (CoherentNamed.mul scalar denominator) half halfProduct.symm)
  have product : NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.add cornerWhole (CoherentNamed.neg scalar)) denominator).name
      (CoherentNamed.add numeratorWhole (CoherentNamed.neg half)).name :=
    (Distributive.coherentAdd_mul_right cornerWhole (CoherentNamed.neg scalar) denominator).trans
      (coherentAdd_respects (CoherentNamed.mul cornerWhole denominator) numeratorWhole
        (CoherentNamed.mul (CoherentNamed.neg scalar) denominator) (CoherentNamed.neg half)
        positiveProduct negativeProduct)
  have actual : NamedEquivalent (CoherentNamed.mul reading denominator).name source.name := by
    rewrite [readingOriginal, sourceOriginal]
    exact product
  have scaled : NamedEquivalent (CoherentNamed.mul denominator value.output).name
      (CoherentNamed.mul denominator reading).name :=
    (Laws.coherentMul_comm denominator value.output).trans
      (value.mul_denominator.trans (actual.symm.trans (Laws.coherentMul_comm reading denominator)))
  exact Cancellation.coherentMul_cancel_left denominator value.output reading value.prepared.apart scaled

end Purelib.Approximation.Gaussian.Division.Prepared.Quotient
