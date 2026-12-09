module

public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
public import Purelib.Approximation.Gaussian.Name.Coherent.Division.Equivalence
public import Purelib.Approximation.Gaussian.Name.Coherent.Power
public import Purelib.Approximation.Gaussian.Name.Coherent.Power.Product
public import Purelib.Approximation.Gaussian.Name.Coherent.Power.Exact
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Unit
public import Purelib.Approximation.Gaussian.Division.Cancellation
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
public import Purelib.Data.Fin
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Nat.Multiplication
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Gaussian.Field
public import Purelib.Data.Gaussian.Power

open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic

open Purelib.Approximation.Gaussian.Name.Coherent

/-!
# Repeated division by one original coherent name

Each quotient retains a separate state of the same denominator process and
uses its original uniform apartness certificate. One division has exactly
the ordinary quotient process; higher powers retain the successive readings.
-/

public section

namespace Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed

open Purelib
open Purelib.Data
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

/-- Divide a coherent numerator repeatedly by the same original denominator.

The original apartness certificate is reused at every division. The zero
power returns the original numerator, and one power is ordinary division. -/
@[expose] def divPower (numerator denominator : CoherentNamed)
    (apart : Named.Apart denominator.name) : Nat → CoherentNamed
  | 0 => numerator
  | count + 1 => div (divPower numerator denominator apart count) denominator apart

namespace divPower

/-- Multiplication by the original denominator's finite power cancels all retained repeated divisions.

Each step uses the same original whole-ball apartness certificate. Finite
product laws move that step's denominator next to its actual quotient;
ordinary division cancellation then exposes the preceding retained quotient.
-/
@[expose] def mul_cancel (numerator denominator : CoherentNamed) (apart : Named.Apart denominator.name) :
    (count : Nat) → NamedEquivalent
      (CoherentNamed.mul (divPower numerator denominator apart count) (Power.namedPower denominator count)).name
      numerator.name
  | 0 => Arithmetic.Mul.coherentMul_one_right numerator
  | count + 1 =>
      let quotient := divPower numerator denominator apart (count + 1)
      let power := Power.namedPower denominator count
      (Arithmetic.Product.Laws.coherentMul_left_comm quotient power denominator).trans
        ((Product.Congruence.coherentMul_respects power power
          (CoherentNamed.mul quotient denominator) (divPower numerator denominator apart count)
          (NamedEquivalent.refl _)
          (Division.Cancellation.coherentDiv_mul_cancel (divPower numerator denominator apart count)
            denominator apart)).trans
          ((Arithmetic.Product.Laws.coherentMul_comm power
            (divPower numerator denominator apart count)).trans (mul_cancel numerator denominator apart count)))

/-- No denominator occurrence leaves the original coherent name unchanged. -/
theorem zero (numerator denominator : CoherentNamed) (apart : Named.Apart denominator.name) :
    divPower numerator denominator apart 0 = numerator := rfl

/-- One denominator occurrence is exactly the original ordinary quotient. -/
theorem one (numerator denominator : CoherentNamed) (apart : Named.Apart denominator.name) :
    divPower numerator denominator apart 1 = div numerator denominator apart := rfl

/-- Consecutive repeated divisions by the same original denominator retain its sum count exactly. -/
theorem add (numerator denominator : CoherentNamed) (apart : Named.Apart denominator.name) (first second : Nat) :
    divPower (divPower numerator denominator apart first) denominator apart second =
      divPower numerator denominator apart (first + second) := by
  induction second with
  | zero => rfl
  | succ second ih => exact congrArg (fun value => CoherentNamed.div value denominator apart) ih

/-- Operationally equivalent operands give equivalent repeated quotients.

Each denominator keeps its own apartness certificate, and every comparison
is built from the original finite quotient comparisons. -/
@[expose] def respects (firstNumerator secondNumerator firstDenominator secondDenominator : CoherentNamed)
    (firstApart : Named.Apart firstDenominator.name)
    (secondApart : Named.Apart secondDenominator.name)
    (numerators : NamedEquivalent firstNumerator.name secondNumerator.name)
    (denominators : NamedEquivalent firstDenominator.name secondDenominator.name) :
    (count : Nat) → NamedEquivalent
      (divPower firstNumerator firstDenominator firstApart count).name
      (divPower secondNumerator secondDenominator secondApart count).name
  | 0 => numerators
  | count + 1 => Division.Equivalence.coherentDiv_respects
      (divPower firstNumerator firstDenominator firstApart count)
      (divPower secondNumerator secondDenominator secondApart count)
      firstDenominator secondDenominator firstApart secondApart
      (respects firstNumerator secondNumerator firstDenominator secondDenominator
        firstApart secondApart numerators denominators count) denominators

/-- Equal repeated quotients over the same original apart denominator have operationally equal original numerators. -/
@[expose] def numerators_of_equivalent (first second denominator : CoherentNamed)
    (apart : Named.Apart denominator.name) (count : Nat)
    (equivalent : NamedEquivalent (divPower first denominator apart count).name
      (divPower second denominator apart count).name) : NamedEquivalent first.name second.name :=
  (mul_cancel first denominator apart count).symm.trans
    ((Product.Congruence.coherentMul_respects
      (divPower first denominator apart count) (divPower second denominator apart count)
      (Power.namedPower denominator count) (Power.namedPower denominator count) equivalent
      (NamedEquivalent.refl _)).trans (mul_cancel second denominator apart count))

/-- Equivalent repeated quotients with equivalent apart numerators identify the original denominator powers.

Each denominator retains its own original apartness certificate. Both
quotients are multiplied by the same product of the original denominator
powers; their retained clearing laws identify the resulting numerator
products. The first numerator's original certificate cancels that scalar.
-/
def denominators_of_equivalent (firstNumerator secondNumerator firstDenominator secondDenominator : CoherentNamed)
    (numeratorApart : Named.Apart firstNumerator.name)
    (firstApart : Named.Apart firstDenominator.name) (secondApart : Named.Apart secondDenominator.name)
    (count : Nat) (numerators : NamedEquivalent firstNumerator.name secondNumerator.name)
    (quotients : NamedEquivalent (divPower firstNumerator firstDenominator firstApart count).name
      (divPower secondNumerator secondDenominator secondApart count).name) :
    NamedEquivalent (Power.namedPower firstDenominator count).name (Power.namedPower secondDenominator count).name := by
  let first := divPower firstNumerator firstDenominator firstApart count
  let second := divPower secondNumerator secondDenominator secondApart count
  let firstPower := Power.namedPower firstDenominator count
  let secondPower := Power.namedPower secondDenominator count
  let common := CoherentNamed.mul firstPower secondPower
  have firstClear := (Laws.coherentMul_assoc first firstPower secondPower).symm.trans
    (Congruence.coherentMul_respects (CoherentNamed.mul first firstPower) firstNumerator secondPower secondPower
      (mul_cancel firstNumerator firstDenominator firstApart count) (NamedEquivalent.refl _))
  have secondClear := (Laws.coherentMul_left_comm second firstPower secondPower).trans
    ((Congruence.coherentMul_respects firstPower firstPower (CoherentNamed.mul second secondPower) secondNumerator
      (NamedEquivalent.refl _) (mul_cancel secondNumerator secondDenominator secondApart count)).trans
        (Laws.coherentMul_comm firstPower secondNumerator))
  have scaled := firstClear.symm.trans
    ((Congruence.coherentMul_respects first second common common quotients (NamedEquivalent.refl _)).trans
      (secondClear.trans (Congruence.coherentMul_respects secondNumerator firstNumerator firstPower firstPower
        numerators.symm (NamedEquivalent.refl _))))
  exact (Division.Cancellation.coherentMul_cancel_left firstNumerator secondPower firstPower numeratorApart scaled).symm

/-- A fixed nonzero numerator under repeated division forces the original denominator power to be operationally one.

The actual quotients cancel against the same denominator power. Their
proposed fixed-value comparison leaves that power acting on the original
apart numerator; scalar cancellation then recovers the exact unit power.
-/
@[expose] def fixed_implies_unit_power (numerator denominator : CoherentNamed)
    (numeratorApart : Named.Apart numerator.name) (denominatorApart : Named.Apart denominator.name) (count : Nat)
    (fixed : NamedEquivalent (divPower numerator denominator denominatorApart count).name numerator.name) :
    NamedEquivalent (Power.namedPower denominator count).name (Coherence.exact 1).name :=
  Division.Cancellation.coherentMul_cancel_left numerator (Power.namedPower denominator count) (Coherence.exact 1)
    numeratorApart
    ((Product.Congruence.coherentMul_respects
      (divPower numerator denominator denominatorApart count) numerator
      (Power.namedPower denominator count) (Power.namedPower denominator count) fixed
      (NamedEquivalent.refl _)).symm.trans
        ((mul_cancel numerator denominator denominatorApart count).trans
          (Arithmetic.Mul.coherentMul_one_right numerator).symm))

/-- Repeated division by a retained product agrees with division by its two original factors.

The product denominator keeps its own process and apartness certificate.
Its operational product comparison transports the finite power, and
cancellation uses each original factor's apartness at every occurrence.
-/
@[expose] def by_product (numerator product first second : CoherentNamed)
    (productApart : Named.Apart product.name) (firstApart : Named.Apart first.name)
    (secondApart : Named.Apart second.name)
    (productEquivalent : NamedEquivalent product.name (CoherentNamed.mul first second).name) (count : Nat) :
    NamedEquivalent (divPower numerator product productApart count).name
      (divPower (divPower numerator second secondApart count) first firstApart count).name := by
  let original := divPower numerator product productApart count
  let inner := divPower numerator second secondApart count
  let separated := divPower inner first firstApart count
  let firstPower := Power.namedPower first count
  let secondPower := Power.namedPower second count
  let productPower := Power.namedPower product count
  have powers := (Power.namedPower_respects product (CoherentNamed.mul first second)
    productEquivalent count).trans (Power.namedPower_mul first second count)
  have expand := Product.Congruence.coherentMul_respects
    separated separated productPower (CoherentNamed.mul firstPower secondPower) (NamedEquivalent.refl _) powers
  have associate := (Arithmetic.Product.Laws.coherentMul_assoc
    separated firstPower secondPower).symm
  have cancelFirst := Product.Congruence.coherentMul_respects
    (CoherentNamed.mul separated firstPower) inner secondPower secondPower
    (mul_cancel inner first firstApart count) (NamedEquivalent.refl _)
  have cancelSeparated := expand.trans (associate.trans
    (cancelFirst.trans (mul_cancel numerator second secondApart count)))
  exact Division.Cancellation.coherentMul_cancel_namedPower_right product original separated productApart count
    ((mul_cancel numerator product productApart count).trans cancelSeparated.symm)

/-- Division by an operationally unit finite denominator power preserves the original numerator.

The actual repeated quotients cancel against the original denominator
power. The supplied unit-power comparison removes that same power from
the numerator product, using the original apartness certificate throughout.
-/
@[expose] def by_unit_power (numerator denominator : CoherentNamed) (apart : Named.Apart denominator.name)
    (count : Nat)
    (unit : NamedEquivalent (Power.namedPower denominator count).name (Coherence.exact 1).name) :
    NamedEquivalent (divPower numerator denominator apart count).name numerator.name :=
  Division.Cancellation.coherentMul_cancel_namedPower_right denominator
    (divPower numerator denominator apart count) numerator apart count
    ((mul_cancel numerator denominator apart count).trans
      ((Product.Congruence.coherentMul_respects numerator numerator
        (Power.namedPower denominator count) (Coherence.exact 1) (NamedEquivalent.refl _) unit).trans
          (Arithmetic.Mul.coherentMul_one_right numerator)).symm)

/-- Cyclic successor advances a repeated quotient by its retained step count, including the final wrap.

The original denominator has the displayed operational unit period. Every
quotient uses its same apartness certificate. At the terminal finite index,
the complete period times the step count cancels the original denominator;
all other indices use the exact addition law for repeated division.
-/
def cyclicSuccessor (numerator denominator : CoherentNamed) (apart : Named.Apart denominator.name)
    {period : Nat} (positive : 0 < period)
    (unit : NamedEquivalent (Power.namedPower denominator period).name (Coherence.exact 1).name)
    (step : Nat) (index : Fin period) :
    NamedEquivalent
      (divPower numerator denominator apart
        ((Data.Fin.Cyclic.Successor.cyclicSuccessor positive index).val * step)).name
      (divPower (divPower numerator denominator apart (index.val * step)) denominator apart step).name := by
  by_cases below : index.val + 1 < period
  · rw [Data.Fin.Cyclic.Successor.cyclicSuccessor, dite_eq_left below]
    rw [add, Data.Nat.Multiplication.right_distrib, Nat.one_mul]
    exact NamedEquivalent.refl _
  · have terminal : index.val + 1 = period := by
      have bound := index.isLt
      omega0
    rw [Data.Fin.Cyclic.Successor.cyclicSuccessor, dite_eq_right below]
    change NamedEquivalent (divPower numerator denominator apart (0 * step)).name _
    rw [Nat.zero_mul, zero]
    rw [add]
    have count : index.val * step + step = period * step := by
      calc
        index.val * step + step = (index.val + 1) * step := by
          rw [Data.Nat.Multiplication.right_distrib, Nat.one_mul]
        _ = period * step := congrArg (fun count => count * step) terminal
    rw [count]
    exact (by_unit_power numerator denominator apart (period * step)
      (Power.namedPower_unit_multiple denominator period unit step)).symm

/-- A nontrivial quotient step with a cubic unit denominator has three pairwise distinct successive values.

The original denominator and apartness certificate are retained in every
quotient. Three steps cancel by the cubic unit power; a proposed equality
among the first three readings would either cancel one common quotient or
transport the equality to that third step, contradicting the first step's
retained nontriviality.
-/
theorem cubic_iterates_distinct (numerator denominator : CoherentNamed) (apart : Named.Apart denominator.name)
    (step : Nat)
    (cube : NamedEquivalent (Power.namedPower denominator 3).name (Coherence.exact 1).name)
    (nontrivial : NamedEquivalent (divPower numerator denominator apart step).name numerator.name → False) :
    (NamedEquivalent (divPower numerator denominator apart (2 * step)).name numerator.name → False) ∧
      (NamedEquivalent (divPower numerator denominator apart (2 * step)).name
        (divPower numerator denominator apart step).name → False) := by
  have third := by_unit_power numerator denominator apart (3 * step)
    (Power.namedPower_unit_multiple denominator 3 cube step)
  have thirdIndex : 2 * step + step = 3 * step := (Nat.succ_mul 2 step).symm
  have secondIndex : step + step = 2 * step := (Nat.two_mul step).symm
  constructor
  · intro equivalent
    have carried := respects (divPower numerator denominator apart (2 * step)) numerator denominator denominator
      apart apart equivalent (NamedEquivalent.refl _) step
    have merged := (add numerator denominator apart (2 * step) step).trans
      (congrArg (divPower numerator denominator apart) thirdIndex)
    rw [merged] at carried
    exact nontrivial (carried.symm.trans third)
  · intro equivalent
    have merged := (add numerator denominator apart step step).trans
      (congrArg (divPower numerator denominator apart) secondIndex)
    rw [← merged] at equivalent
    exact nontrivial (numerators_of_equivalent (divPower numerator denominator apart step) numerator denominator
      apart step equivalent)

/-- Repeated division by an exact nonzero Gaussian agrees with scaling by its exact reciprocal power.

The original numerator is retained. Its actual quotient program cancels
against the same denominator power; the exact finite power comparison and
Gaussian inverse identity give the same cancellation for the scaled name.
-/
@[expose] def by_exact (numerator : CoherentNamed) (point : Gaussian.Basic.Canonical) (nonzero : point ≠ 0)
    (apart : Named.Apart (Coherence.exact point).name) (count : Nat) :
    NamedEquivalent (divPower numerator (Coherence.exact point) apart count).name
      (CoherentNamed.mul (Coherence.exact (point ^ count)⁻¹) numerator).name := by
  let denominator := Coherence.exact point
  let quotient := divPower numerator denominator apart count
  let scalar := Coherence.exact (point ^ count)⁻¹
  let scalarPower := Coherence.exact (point ^ count)
  let scaled := CoherentNamed.mul scalar numerator
  have exactPower := Power.namedPower_exact_equivalent point count
  have inverse := Exact.Arithmetic.exact_mul (point ^ count)⁻¹ (point ^ count)
  rw [Gaussian.Basic.Canonical.inv_mul_cancel _ (Gaussian.Power.pow_ne_zero_direct point nonzero count)] at inverse
  have replacePower := Product.Congruence.coherentMul_respects
    scaled scaled (Power.namedPower denominator count) scalarPower (NamedEquivalent.refl _) exactPower
  have associate := Arithmetic.Product.Laws.coherentMul_assoc scalar numerator scalarPower
  have exchange := Arithmetic.Product.Laws.coherentMul_left_comm scalar numerator scalarPower
  have remove := Product.Congruence.coherentMul_respects numerator numerator
    (CoherentNamed.mul scalar scalarPower) (Coherence.exact 1) (NamedEquivalent.refl _) inverse
  have scaledCancellation := replacePower.trans
    (associate.trans (exchange.trans (remove.trans (Arithmetic.Mul.coherentMul_one_right numerator))))
  exact Division.Cancellation.coherentMul_cancel_namedPower_right denominator quotient scaled apart count
    ((mul_cancel numerator denominator apart count).trans scaledCancellation.symm)

/-- Repeated division agrees with multiplication by the same original reciprocal's finite named power.

The retained reciprocal cancels against the original denominator. Finite
product-power laws raise that cancellation without constructing another
denominator process, and every quotient uses the same apartness certificate.
-/
@[expose] def by_reciprocal_power (numerator denominator : CoherentNamed) (apart : Named.Apart denominator.name)
    (count : Nat) :
    NamedEquivalent (divPower numerator denominator apart count).name
      (CoherentNamed.mul (Power.namedPower (CoherentNamed.div (Coherence.exact 1) denominator apart) count)
        numerator).name := by
  let reciprocal := CoherentNamed.div (Coherence.exact 1) denominator apart
  let inversePower := Power.namedPower reciprocal count
  let denominatorPower := Power.namedPower denominator count
  let quotient := divPower numerator denominator apart count
  let scaled := CoherentNamed.mul inversePower numerator
  have inverse := Division.Cancellation.reciprocal_mul_cancel denominator apart
  have unitPower := Power.namedPower_exact_equivalent (1 : Gaussian.Basic.Canonical) count
  rw [one_pow] at unitPower
  have cancelPowers := (Power.namedPower_mul reciprocal denominator count).symm.trans
    ((Power.namedPower_respects (CoherentNamed.mul reciprocal denominator) (Coherence.exact 1) inverse count).trans
      unitPower)
  have associate := Arithmetic.Product.Laws.coherentMul_assoc inversePower numerator denominatorPower
  have exchange := Arithmetic.Product.Laws.coherentMul_left_comm inversePower numerator denominatorPower
  have remove := Product.Congruence.coherentMul_respects numerator numerator
    (CoherentNamed.mul inversePower denominatorPower) (Coherence.exact 1) (NamedEquivalent.refl _) cancelPowers
  have scaledCancellation := associate.trans
    (exchange.trans (remove.trans (Arithmetic.Mul.coherentMul_one_right numerator)))
  exact Division.Cancellation.coherentMul_cancel_namedPower_right denominator quotient scaled apart count
    ((mul_cancel numerator denominator apart count).trans scaledCancellation.symm)

/-- Repeated division retains the numerator as the scalar factor of the same unit-numerator quotient.

Both quotients use the original denominator and apartness certificate.
Their reciprocal-power comparisons retain the same inverse-power program,
so multiplying by the original numerator introduces no new denominator.
-/
@[expose] def scale_unitQuotient (numerator denominator : CoherentNamed) (apart : Named.Apart denominator.name)
    (count : Nat) :
    NamedEquivalent (divPower numerator denominator apart count).name
      (CoherentNamed.mul numerator (divPower (Coherence.exact 1) denominator apart count)).name := by
  let inversePower := Power.namedPower (CoherentNamed.div (Coherence.exact 1) denominator apart) count
  have unit := (by_reciprocal_power (Coherence.exact 1) denominator apart count).trans
    (Arithmetic.Mul.coherentMul_one_right inversePower)
  exact (by_reciprocal_power numerator denominator apart count).trans
    ((Arithmetic.Product.Laws.coherentMul_comm inversePower numerator).trans
      (Product.Congruence.coherentMul_respects numerator numerator inversePower
        (divPower (Coherence.exact 1) denominator apart count) (NamedEquivalent.refl _) unit.symm))

/-- A finite power of the original repeated quotient agrees with the powered numerator and multiplied division count.

The original quotient cancels against its denominator power. Finite
product-power and power-composition laws raise that same cancellation,
then the same apart denominator cancels the two actual powered programs.
-/
@[expose] def power_equivalent (numerator denominator : CoherentNamed) (apart : Named.Apart denominator.name)
    (count exponent : Nat) :
    NamedEquivalent (Power.namedPower (divPower numerator denominator apart count) exponent).name
      (divPower (Power.namedPower numerator exponent) denominator apart (count * exponent)).name := by
  let quotient := divPower numerator denominator apart count
  let raised := Power.namedPower quotient exponent
  let numeratorPower := Power.namedPower numerator exponent
  let denominatorPower := Power.namedPower denominator count
  let totalPower := Power.namedPower denominator (count * exponent)
  let target := divPower numeratorPower denominator apart (count * exponent)
  have composition := Power.namedPower_compose denominator count exponent
  have separate := Product.Congruence.coherentMul_respects raised raised totalPower
    (Power.namedPower denominatorPower exponent) (NamedEquivalent.refl _) composition.symm
  have regroup := (Power.namedPower_mul quotient denominatorPower exponent).symm
  have cancelRaised := Power.namedPower_respects (CoherentNamed.mul quotient denominatorPower) numerator
    (mul_cancel numerator denominator apart count) exponent
  have products := separate.trans (regroup.trans cancelRaised)
  exact Division.Cancellation.coherentMul_cancel_namedPower_right denominator raised target apart (count * exponent)
    (products.trans (mul_cancel numeratorPower denominator apart (count * exponent)).symm)

/-- A supplied quotient's finite power agrees with the numerator's power when its denominator has unit power.

The quotient is the retained runtime value with its exact original maker
readback. Power distribution and the same denominator unit equation lift
its value-aware product cancellation, without preparing another quotient
or a reciprocal program.
-/
def power_by_unit (numerator denominator : CoherentNamed) (apart : Named.Apart denominator.name)
    (quotient : {value : CoherentNamed // value = CoherentNamed.div numerator denominator apart})
    (exponent : Nat)
    (unit : NamedEquivalent (Power.namedPower denominator exponent).name (Coherence.exact 1).name) :
    NamedEquivalent (Power.namedPower quotient.val exponent).name (Power.namedPower numerator exponent).name := by
  let quotientPower := Power.namedPower quotient.val exponent
  let denominatorPower := Power.namedPower denominator exponent
  let actualProduct := CoherentNamed.mul quotient.val denominator
  let one := Coherence.exact 1
  have cancellation : NamedEquivalent actualProduct.name numerator.name :=
    Division.Cancellation.coherentDiv_mul_cancel_ofOutput numerator denominator apart quotient.val quotient.property
  have raised : NamedEquivalent (Power.namedPower actualProduct exponent).name
      (Power.namedPower numerator exponent).name :=
    Power.namedPower_respects actualProduct numerator cancellation exponent
  have split : NamedEquivalent (Power.namedPower actualProduct exponent).name
      (CoherentNamed.mul quotientPower denominatorPower).name :=
    Power.namedPower_mul quotient.val denominator exponent
  have removed : NamedEquivalent (CoherentNamed.mul quotientPower denominatorPower).name quotientPower.name :=
    (Congruence.coherentMul_respects quotientPower quotientPower denominatorPower one
      (NamedEquivalent.refl quotientPower.name) unit).trans
        (Arithmetic.Mul.coherentMul_one_right quotientPower)
  exact removed.symm.trans (split.symm.trans raised)

/-- Equal retained quotients and equal base powers identify the same powers of their original numerators.

Both original denominators keep their own apartness and quotient programs.
Their displayed base powers are raised to the division count; clearing and
finite product powers then compare the original numerator channels without
preparing another reciprocal or replacing either input owner.
-/
def numerator_powers_of_equivalent
    (firstNumerator secondNumerator firstDenominator secondDenominator : CoherentNamed)
    (firstApart : Named.Apart firstDenominator.name) (secondApart : Named.Apart secondDenominator.name)
    (basePower rootPower : Nat)
    (bases : NamedEquivalent (Power.namedPower firstDenominator basePower).name
      (Power.namedPower secondDenominator basePower).name)
    (quotients : NamedEquivalent (divPower firstNumerator firstDenominator firstApart rootPower).name
      (divPower secondNumerator secondDenominator secondApart rootPower).name) :
    NamedEquivalent (Power.namedPower firstNumerator basePower).name
      (Power.namedPower secondNumerator basePower).name := by
  let first := divPower firstNumerator firstDenominator firstApart rootPower
  let second := divPower secondNumerator secondDenominator secondApart rootPower
  let firstPower := Power.namedPower firstDenominator rootPower
  let secondPower := Power.namedPower secondDenominator rootPower
  have firstCompose := (Power.namedPower_compose firstDenominator rootPower basePower).transport rfl
    (congrArg (fun count : Nat => (Power.namedPower firstDenominator count).name)
      (Nat.mul_comm rootPower basePower))
  have secondCompose := (Power.namedPower_compose secondDenominator rootPower basePower).transport rfl
    (congrArg (fun count : Nat => (Power.namedPower secondDenominator count).name)
      (Nat.mul_comm rootPower basePower))
  have denominators : NamedEquivalent (Power.namedPower firstPower basePower).name
      (Power.namedPower secondPower basePower).name :=
    firstCompose.trans ((Power.namedPower_compose firstDenominator basePower rootPower).symm.trans
      ((Power.namedPower_respects (Power.namedPower firstDenominator basePower)
        (Power.namedPower secondDenominator basePower) bases rootPower).trans
          ((Power.namedPower_compose secondDenominator basePower rootPower).trans secondCompose.symm)))
  have firstClear := (Power.namedPower_respects (CoherentNamed.mul first firstPower) firstNumerator
    (mul_cancel firstNumerator firstDenominator firstApart rootPower) basePower).symm.trans
      (Power.namedPower_mul first firstPower basePower)
  have secondClear := (Power.namedPower_respects (CoherentNamed.mul second secondPower) secondNumerator
    (mul_cancel secondNumerator secondDenominator secondApart rootPower) basePower).symm.trans
      (Power.namedPower_mul second secondPower basePower)
  have products := Congruence.coherentMul_respects
    (Power.namedPower first basePower) (Power.namedPower second basePower)
    (Power.namedPower firstPower basePower) (Power.namedPower secondPower basePower)
    (Power.namedPower_respects first second quotients basePower) denominators
  exact firstClear.trans (products.trans secondClear.symm)

/-- Division through an operationally realized denominator power agrees with repeated division by its original base.

The realized power keeps its own process and apartness. Power congruence and
composition identify its actual clearing power with the original base's
multiplied count; the original apart base then cancels both quotient programs.
-/
@[expose] def by_namedPower (numerator powered denominator : CoherentNamed)
    (poweredApart : Named.Apart powered.name) (apart : Named.Apart denominator.name) (power count : Nat)
    (equivalent : NamedEquivalent powered.name (Power.namedPower denominator power).name) :
    NamedEquivalent (divPower numerator powered poweredApart count).name
      (divPower numerator denominator apart (power * count)).name := by
  let first := divPower numerator powered poweredApart count
  let second := divPower numerator denominator apart (power * count)
  let clearing := Power.namedPower denominator (power * count)
  have powers := (Power.namedPower_respects powered (Power.namedPower denominator power) equivalent count).trans
    (Power.namedPower_compose denominator power count)
  have replace := Product.Congruence.coherentMul_respects first first clearing
    (Power.namedPower powered count) (NamedEquivalent.refl _) powers.symm
  have cancel := replace.trans (mul_cancel numerator powered poweredApart count)
  exact Division.Cancellation.coherentMul_cancel_namedPower_right denominator first second apart (power * count)
    (cancel.trans (mul_cancel numerator denominator apart (power * count)).symm)

/-- The normalized powers of two retained quotient channels recover the original numerator power.

The supplied base and value keep their actual programs and quotient
comparisons. Raising both channels gives the same multiplied denominator
count. The same apart base cancels that power, without assuming either
numerator apartness or equality of two independently prepared images.
-/
def normalized_power_equivalent (unit parameter base value : CoherentNamed)
    (parameterApart : Named.Apart parameter.name) (baseApart : Named.Apart base.name)
    (baseCount rootCount : Nat)
    (bases : NamedEquivalent base.name (divPower (Coherence.exact 1) parameter parameterApart baseCount).name)
    (values : NamedEquivalent value.name (divPower unit parameter parameterApart rootCount).name) :
    NamedEquivalent (divPower (Power.namedPower value baseCount) base baseApart rootCount).name
      (Power.namedPower unit baseCount).name := by
  let unitPower := Power.namedPower unit baseCount
  let valuePower := Power.namedPower value baseCount
  let basePower := Power.namedPower base rootCount
  let normalized := divPower valuePower base baseApart rootCount
  let commonUnit := divPower (Coherence.exact 1) parameter parameterApart (baseCount * rootCount)
  let commonValue := divPower unitPower parameter parameterApart (baseCount * rootCount)
  have onePower : NamedEquivalent (Power.namedPower (Coherence.exact 1) rootCount).name
      (Coherence.exact 1).name :=
    (Power.namedPower_exact_equivalent (1 : Gaussian.Basic.Canonical) rootCount).transport rfl
      (congrArg (fun point : Gaussian.Basic.Canonical => (Coherence.exact point).name) (one_pow rootCount))
  have raisedBase : NamedEquivalent basePower.name commonUnit.name :=
    (Power.namedPower_respects base (divPower (Coherence.exact 1) parameter parameterApart baseCount)
      bases rootCount).trans
        ((power_equivalent (Coherence.exact 1) parameter parameterApart baseCount rootCount).trans
          (respects (Power.namedPower (Coherence.exact 1) rootCount) (Coherence.exact 1) parameter parameter
            parameterApart parameterApart onePower (NamedEquivalent.refl _) (baseCount * rootCount)))
  have raisedValue : NamedEquivalent valuePower.name commonValue.name :=
    (Power.namedPower_respects value (divPower unit parameter parameterApart rootCount) values baseCount).trans
      ((power_equivalent unit parameter parameterApart rootCount baseCount).transport rfl
        (congrArg (fun count : Nat => (divPower unitPower parameter parameterApart count).name)
          (Nat.mul_comm rootCount baseCount)))
  have cleared : NamedEquivalent (CoherentNamed.mul unitPower basePower).name valuePower.name :=
    (Congruence.coherentMul_respects unitPower unitPower basePower commonUnit
      (NamedEquivalent.refl _) raisedBase).trans
        ((scale_unitQuotient unitPower parameter parameterApart (baseCount * rootCount)).symm.trans raisedValue.symm)
  exact Division.Cancellation.coherentMul_cancel_namedPower_right base normalized unitPower baseApart rootCount
    ((mul_cancel valuePower base baseApart rootCount).trans cleared.symm)

/-- The retained center bound divides by the original lower quadrance at each occurrence. -/
theorem centerBound (numerator denominator : CoherentNamed) (apart : Named.Apart denominator.name) :
    ∀ count : Nat, (divPower numerator denominator apart count).name.process.centerBound =
      numerator.name.process.centerBound / apart.certificate.lowerSq ^ count
  | 0 => by
      change numerator.name.process.centerBound = numerator.name.process.centerBound * (1 : Rat.Fraction.Rational)⁻¹
      have inverseOne : (1 : Rat.Fraction.Rational)⁻¹ = 1 := by decide
      rw [inverseOne, Rat.Fraction.Field.mul_one_direct]
  | count + 1 => by
      change (divPower numerator denominator apart count).name.process.centerBound /
          apart.certificate.lowerSq = _
      rw [centerBound numerator denominator apart count, pow_succ]
      change (numerator.name.process.centerBound * (apart.certificate.lowerSq ^ count)⁻¹) *
          apart.certificate.lowerSq⁻¹ =
        numerator.name.process.centerBound * (apart.certificate.lowerSq ^ count * apart.certificate.lowerSq)⁻¹
      rw [Rat.Fraction.Field.inv_mul_direct]
      exact Rat.Fraction.Field.mul_assoc _ _ _

/-- Recover the original numerator state retained by a repeated quotient. -/
@[expose] def numeratorState (numerator denominator : CoherentNamed) (apart : Named.Apart denominator.name) :
    (count : Nat) → (divPower numerator denominator apart count).name.process.State → numerator.name.process.State
  | 0, state => state
  | count + 1, state => numeratorState numerator denominator apart count state.1

/-- Recover the state of one original denominator occurrence in division order. -/
@[expose] def denominatorState (numerator denominator : CoherentNamed) (apart : Named.Apart denominator.name) :
    (count : Nat) → (divPower numerator denominator apart count).name.process.State →
      Fin count → denominator.name.process.State
  | 0, _, index => Fin.elim0 index
  | count + 1, state, index => Data.Fin.lastCases state.2
      (denominatorState numerator denominator apart count state.1) index

/-- Divide one Gaussian reading by its finite ordered denominator readings. -/
@[expose] def reading : (count : Nat) → Gaussian.Basic.Canonical →
    (Fin count → Gaussian.Basic.Canonical) → Gaussian.Basic.Canonical
  | 0, numerator, _ => numerator
  | count + 1, numerator, denominators =>
      reading count numerator (fun index => denominators index.castSucc) / denominators (Fin.last count)

/-- Pointwise equal denominator readings give the same successive Gaussian quotient. -/
theorem reading_congr : ∀ (count : Nat) (numerator : Gaussian.Basic.Canonical)
    (first second : Fin count → Gaussian.Basic.Canonical),
    (∀ index, first index = second index) → reading count numerator first = reading count numerator second
  | 0, _, _, _, _ => rfl
  | count + 1, numerator, first, second, same => by
      change reading count numerator (fun index => first index.castSucc) / first (Fin.last count) =
        reading count numerator (fun index => second index.castSucc) / second (Fin.last count)
      rw [reading_congr count numerator _ _ (fun index => same index.castSucc), same (Fin.last count)]

/-- Every possible repeated quotient retains possible readings of the original operands.

Denominator readings may come from different states of the same process.
The output is the successive quotient of these actual retained readings. -/
theorem possible_components (numerator denominator : CoherentNamed) (apart : Named.Apart denominator.name) :
    ∀ (count : Nat) (state : (divPower numerator denominator apart count).name.process.State)
      (candidate : Gaussian.Basic.Canonical),
      (divPower numerator denominator apart count).name.process.Possible state candidate →
      ∃ (numeratorReading : Gaussian.Basic.Canonical) (denominatorReadings : Fin count → Gaussian.Basic.Canonical),
        numerator.name.process.Possible (numeratorState numerator denominator apart count state) numeratorReading ∧
        (∀ index, denominator.name.process.Possible
          (denominatorState numerator denominator apart count state index) (denominatorReadings index)) ∧
        candidate = reading count numeratorReading denominatorReadings
  | 0, state, candidate, possible =>
      ⟨candidate, (fun index => Fin.elim0 index), possible, (fun index => Fin.elim0 index), rfl⟩
  | count + 1, state, candidate, possible => by
      rcases possible with ⟨previous, last, previousPossible, lastPossible, equal⟩
      rcases possible_components numerator denominator apart count state.1 previous previousPossible with
        ⟨source, earlier, sourcePossible, earlierPossible, previousEqual⟩
      let readings : Fin (count + 1) → Gaussian.Basic.Canonical := Data.Fin.lastCases last earlier
      refine ⟨source, readings, sourcePossible, ?_, ?_⟩
      · intro index
        refine Data.Fin.lastCases_induction
          (motive := fun index => denominator.name.process.Possible
            (denominatorState numerator denominator apart (count + 1) state index) (readings index))
          ?_ ?_ index
        · change denominator.name.process.Possible
            (Data.Fin.lastCases state.2 _ (Fin.last count))
            (Data.Fin.lastCases last earlier (Fin.last count))
          rw [Data.Fin.lastCases_last, Data.Fin.lastCases_last]
          exact lastPossible
        · intro previousIndex
          change denominator.name.process.Possible
            (Data.Fin.lastCases state.2 _ previousIndex.castSucc)
            (Data.Fin.lastCases last earlier previousIndex.castSucc)
          rw [Data.Fin.lastCases_castSucc, Data.Fin.lastCases_castSucc]
          exact earlierPossible previousIndex
      · change candidate = reading count source (fun index => readings index.castSucc) / readings (Fin.last count)
        rw [equal, previousEqual]
        have earlierReadings : reading count source (fun index => readings index.castSucc) =
            reading count source earlier :=
          reading_congr count source _ _ (fun index => Data.Fin.lastCases_castSucc last earlier index)
        rw [earlierReadings]
        exact congrArg (fun value => reading count source earlier / value)
          (Data.Fin.lastCases_last last earlier).symm

end divPower

end Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
