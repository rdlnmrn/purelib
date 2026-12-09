module

public import Purelib.Approximation.Gaussian.Name.Coherent.Power
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws

/-!
# Operational powers of products of coherent Gaussian names

Finite multiplication laws distribute each original product power over its
two retained input names. Both power conventions use the same operational
associativity and commutativity certificates.
-/

public section

namespace Purelib.Approximation.Gaussian.Name.Coherent.Power

open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Arithmetic.Product

/-- A finite named power of a named power agrees with the original input's product exponent. -/
@[expose] def namedPower_compose (value : CoherentNamed) (first : Nat) :
    (second : Nat) → NamedEquivalent (namedPower (namedPower value first) second).name
      (namedPower value (first * second)).name
  | 0 => NamedEquivalent.refl _
  | second + 1 =>
      (Congruence.coherentMul_respects (namedPower (namedPower value first) second)
        (namedPower value (first * second)) (namedPower value first) (namedPower value first)
        (namedPower_compose value first second) (NamedEquivalent.refl _)).trans
          (namedPower_add value (first * second) first).symm

/-- Distribute a finite power of the supplied original product over its original factors.

The same retained base product is used at every recursive stage and in
the inner commutation comparison. Original prefix-power construction,
intermediate products and comparison association are otherwise unchanged.
-/
@[expose] def namedPower_mul_of_value (first second : CoherentNamed)
    (retained : {value : CoherentNamed // value = CoherentNamed.mul first second}) :
    (exponent : Nat) → NamedEquivalent
      (namedPower retained.val exponent).name
      (CoherentNamed.mul (namedPower first exponent) (namedPower second exponent)).name
  | 0 => (Purelib.Approximation.Gaussian.Arithmetic.Mul.coherentMul_one_left
      (CoherentNamed.Coherence.exact 1)).symm
  | exponent + 1 => by
      let left := namedPower first exponent
      let right := namedPower second exponent
      let product := retained.val
      have expand := Congruence.coherentMul_respects
        (namedPower product exponent) (CoherentNamed.mul left right) product product
        (namedPower_mul_of_value first second retained exponent) (NamedEquivalent.refl _)
      have regroup := Laws.coherentMul_assoc left right product
      have interchange := Congruence.coherentMul_respects left left
        (CoherentNamed.mul right product)
        (CoherentNamed.mul first (CoherentNamed.mul right second)) (NamedEquivalent.refl _)
        (Laws.coherentMul_left_comm_of_value right first second retained)
      exact expand.trans (regroup.trans (interchange.trans
        (Laws.coherentMul_assoc left first (CoherentNamed.mul right second)).symm))

/-- A finite named power of a product agrees with the product of the original names' finite powers. -/
@[expose] def namedPower_mul (first second : CoherentNamed) :
    (exponent : Nat) → NamedEquivalent
      (namedPower (CoherentNamed.mul first second) exponent).name
      (CoherentNamed.mul (namedPower first exponent) (namedPower second exponent)).name
  | 0 => (Purelib.Approximation.Gaussian.Arithmetic.Mul.coherentMul_one_left
      (CoherentNamed.Coherence.exact 1)).symm
  | exponent + 1 =>
      let product := CoherentNamed.mul first second
      namedPower_mul_of_value first second ⟨product, rfl⟩ (exponent + 1)

/-- A positive product power agrees with the product of the same retained inputs' positive powers. -/
@[expose] def positivePower_mul (first second : CoherentNamed) (count : Nat) :
    NamedEquivalent (positivePower (CoherentNamed.mul first second) count).name
      (CoherentNamed.mul (positivePower first count) (positivePower second count)).name :=
  (positivePower_equivalent_namedPower (CoherentNamed.mul first second) count).trans
    ((namedPower_mul first second (count + 1)).trans
      (Congruence.coherentMul_respects (namedPower first (count + 1)) (positivePower first count)
        (namedPower second (count + 1)) (positivePower second count)
        (positivePower_equivalent_namedPower first count).symm
        (positivePower_equivalent_namedPower second count).symm))

end Purelib.Approximation.Gaussian.Name.Coherent.Power
