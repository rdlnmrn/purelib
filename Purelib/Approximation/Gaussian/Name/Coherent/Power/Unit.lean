module

public import Purelib.Approximation.Gaussian.Name.Coherent.Power.Product
public import Purelib.Data.Nat.Division
public import Purelib.Data.Nat.Coprime.Basic
public import Purelib.Approximation.Gaussian.Name.Apart
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Approximation.Gaussian.Division.Cancellation

/-!
# Operational finite powers with unit periods and coprime exponents

The same input name and unit-power comparison identify every displayed
multiple power with one. Executable quotient and remainder reconstruction
then reduce arbitrary finite powers to their original remainder exponent.
Retained signed Bézout coefficients also recover the original names from
two equal coprime powers, cancelling with the original apartness witness.
-/

public section

namespace Purelib.Approximation.Gaussian.Name.Coherent.Power

open Purelib
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Arithmetic.Product
open Purelib.Data.Fin.Cyclic.Successor

/-- Every finite multiple of an operational unit period retains the original exact unit value. -/
@[expose] def namedPower_unit_multiple (value : CoherentNamed) (period : Nat)
    (unit : NamedEquivalent (namedPower value period).name (CoherentNamed.Coherence.exact 1).name) :
    (count : Nat) → NamedEquivalent (namedPower value (period * count)).name (CoherentNamed.Coherence.exact 1).name
  | 0 => NamedEquivalent.refl _
  | count + 1 =>
      (namedPower_add value (period * count) period).trans
        ((Congruence.coherentMul_respects (namedPower value (period * count)) (CoherentNamed.Coherence.exact 1)
          (namedPower value period) (CoherentNamed.Coherence.exact 1)
          (namedPower_unit_multiple value period unit count) unit).trans
            (Purelib.Approximation.Gaussian.Arithmetic.Mul.coherentMul_one_left (CoherentNamed.Coherence.exact 1)))

/-- An operational unit period reduces the original finite named power to its executable remainder exponent.

The original quotient and remainder reconstruct the same exponent. The
multiple-period factor is operationally the exact unit, so multiplication
removes it without replacing the original remainder power program.
-/
@[expose] def namedPower_mod (value : CoherentNamed) (period : Nat)
    (unit : NamedEquivalent (namedPower value period).name (CoherentNamed.Coherence.exact 1).name)
    (count : Nat) : NamedEquivalent (namedPower value count).name (namedPower value (count % period)).name := by
  have reconstruct := Data.Nat.Division.mod_add_div count period
  have separate := namedPower_add value (count % period) (period * (count / period))
  rw [reconstruct] at separate
  have remove := Congruence.coherentMul_respects (namedPower value (count % period)) (namedPower value (count % period))
    (namedPower value (period * (count / period))) (CoherentNamed.Coherence.exact 1) (NamedEquivalent.refl _)
    (namedPower_unit_multiple value period unit (count / period))
  exact separate.trans (remove.trans
    (Purelib.Approximation.Gaussian.Arithmetic.Mul.coherentMul_one_right (namedPower value (count % period))))

/-- Finite cyclic succession multiplies the same named power by its original unit-period value.

The executable remainder exponent retains the original power program.
Its supplied unit period pays the final wrap as well as every ordinary
successor step.
-/
def namedPower_cyclicSuccessor (value : CoherentNamed) {period : Nat} (positive : 0 < period)
    (unit : NamedEquivalent (namedPower value period).name (CoherentNamed.Coherence.exact 1).name)
    (index : Fin period) :
    NamedEquivalent (namedPower value (cyclicSuccessor positive index).val).name
      (CoherentNamed.mul (namedPower value index.val) value).name := by
  rw [cyclicSuccessor_val]
  exact (namedPower_mod value period unit (index.val + 1)).symm

/-- Equal powers at two retained coprime exponents identify the original coherent names when the second is apart.

The original signed Bézout coefficients supply positive and negative
weighted exponent sums differing by one. Finite power comparisons retain
both source names throughout; the same apartness certificate cancels the
negative power one occurrence at a time.
-/
def namedPower_eq_of_coprime (first second : CoherentNamed)
    (apart : Name.Basic.Named.Apart second.name) {left right : Nat}
    (coprime : Data.Nat.Coprime.Basic.CoprimeCertificate left right)
    (leftPowers : NamedEquivalent (namedPower first left).name (namedPower second left).name)
    (rightPowers : NamedEquivalent (namedPower first right).name (namedPower second right).name) :
    NamedEquivalent first.name second.name := by
  have weighted : ∀ firstCount secondCount : Nat,
      NamedEquivalent (namedPower first (left * firstCount + right * secondCount)).name
        (namedPower second (left * firstCount + right * secondCount)).name := by
    intro firstCount secondCount
    have firstPart := (namedPower_compose first left firstCount).symm.trans
      ((namedPower_respects (namedPower first left) (namedPower second left) leftPowers firstCount).trans
        (namedPower_compose second left firstCount))
    have secondPart := (namedPower_compose first right secondCount).symm.trans
      ((namedPower_respects (namedPower first right) (namedPower second right) rightPowers secondCount).trans
        (namedPower_compose second right secondCount))
    exact (namedPower_add first _ _).trans
      ((Congruence.coherentMul_respects _ _ _ _ firstPart secondPart).trans (namedPower_add second _ _).symm)
  let negative := left * (-coprime.left).toNat + right * (-coprime.right).toNat
  have lower := weighted (-coprime.left).toNat (-coprime.right).toNat
  have higher := weighted coprime.left.toNat coprime.right.toNat
  rw [coprime.balance] at higher
  change NamedEquivalent (CoherentNamed.mul (namedPower first negative) first).name
    (CoherentNamed.mul (namedPower second negative) second).name at higher
  have common := (Congruence.coherentMul_respects (namedPower first negative) (namedPower second negative)
    first first lower (NamedEquivalent.refl _)).symm.trans higher
  exact Division.Cancellation.coherentMul_cancel_namedPower_right second first second apart negative
    ((Laws.coherentMul_comm first (namedPower second negative)).trans
      (common.trans (Laws.coherentMul_comm (namedPower second negative) second)))

end Purelib.Approximation.Gaussian.Name.Coherent.Power
