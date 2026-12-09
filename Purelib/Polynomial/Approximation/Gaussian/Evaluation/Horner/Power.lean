module

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.GetD
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Polynomial.Dense.Gaussian.Basic

public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
public import Purelib.Polynomial.Power.Gaussian
public import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Data.Nat.Subtraction

open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (
  sumNamed
  sumNamed_respects
)

/-!
# Operational evaluation of power-polynomial coefficient tables

The original high-to-low Horner process retains its initial step, zero block
and parameter constant. Finite congruence compares that same numerical channel
with the original input's retained natural power minus the exact parameter.
-/

public section

namespace Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner

open Purelib
open Purelib.Polynomial
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)

/-- A retained finite input power followed by zero Horner coefficients is its original power at the sum of exponents. -/
private def horner_power_zeros (input : CoherentNamed) (exponent : Nat) : (count : Nat) →
    NamedEquivalent (horner input (Name.Coherent.Power.namedPower input exponent) (List.replicate count 0)).name
      (Name.Coherent.Power.namedPower input (exponent + count)).name
  | 0 => by
      rewrite [Nat.add_zero]
      exact NamedEquivalent.refl _
  | count + 1 => by
      let product := CoherentNamed.mul (Name.Coherent.Power.namedPower input exponent) input
      have step := horner_respects input input
        (CoherentNamed.add product (CoherentNamed.Coherence.exact 0)) product
        (NamedEquivalent.refl _) (Arithmetic.Add.coherentAdd_zero_right product) (List.replicate count 0)
      have remaining := horner_power_zeros input (exponent + 1) count
      have sum : (exponent + 1) + count = exponent + (count + 1) :=
        (Nat.add_assoc exponent 1 count).trans (congrArg (fun total => exponent + total) (Nat.add_comm 1 count))
      rewrite [sum] at remaining
      exact step.trans remaining

/-- The original power-polynomial Horner channel agrees with the original input power minus its exact parameter.

The displayed positive degree is arbitrary. Initial zero/one arithmetic and
the exact retained zero-coefficient block supply the comparison without
changing the input channel or claiming any finite sample is an exact root.
-/
def polynomialEval_rootPolynomial (parameter : Canonical) (degree : RootDegree) (input : CoherentNamed) :
    NamedEquivalent (polynomialEval (Polynomial.Power.Gaussian.rootPolynomial parameter degree) input).name
      (CoherentNamed.add (Name.Coherent.Power.namedPower input degree.value)
        (CoherentNamed.Coherence.exact (-parameter))).name := by
  let initial := CoherentNamed.add (CoherentNamed.mul (CoherentNamed.Coherence.exact 0) input)
    (CoherentNamed.Coherence.exact 1)
  have initialEquivalent : NamedEquivalent initial.name (CoherentNamed.Coherence.exact 1).name :=
    (Sum.Congruence.coherentAdd_respects
      (CoherentNamed.mul (CoherentNamed.Coherence.exact 0) input) (CoherentNamed.Coherence.exact 0)
      (CoherentNamed.Coherence.exact 1) (CoherentNamed.Coherence.exact 1)
      (Arithmetic.Mul.coherentMul_zero_left input) (NamedEquivalent.refl _)).trans
        (Arithmetic.Add.coherentAdd_zero_left (CoherentNamed.Coherence.exact 1))
  have zeros := horner_respects input input initial (CoherentNamed.Coherence.exact 1)
    (NamedEquivalent.refl _) initialEquivalent (List.replicate (degree.value - 1) 0)
  have powers := horner_power_zeros input 0 (degree.value - 1)
  rewrite [Nat.zero_add] at powers
  have middle := zeros.trans powers
  have predecessor : degree.value - 1 + 1 = degree.value :=
    (Nat.add_comm _ _).trans (Purelib.Data.Nat.Subtraction.add_sub_of_le degree.positive)
  change NamedEquivalent (horner input initial (List.replicate (degree.value - 1) 0 ++ [-parameter])).name _
  rewrite [horner_append]
  have products := Product.Congruence.coherentMul_respects
    (horner input initial (List.replicate (degree.value - 1) 0))
    (Name.Coherent.Power.namedPower input (degree.value - 1)) input input middle (NamedEquivalent.refl _)
  have result := Sum.Congruence.coherentAdd_respects
    (CoherentNamed.mul (horner input initial (List.replicate (degree.value - 1) 0)) input)
    (Name.Coherent.Power.namedPower input (degree.value - 1 + 1))
    (CoherentNamed.Coherence.exact (-parameter)) (CoherentNamed.Coherence.exact (-parameter)) products
    (NamedEquivalent.refl _)
  rewrite [predecessor] at result
  exact result

open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Geometric.Coherent
open Purelib.Data.List
open Purelib.Riemann.Periods
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- Adding an initial accumulator adds its original scaled contribution to the same Horner scan.

The retained coefficient list supplies the scaling power. Stateful
associativity and distributivity compare the original two accumulators
without identifying their independent finite readings.
-/
private def horner_add_left (input first second : CoherentNamed) :
    (coefficients : List Canonical) → NamedEquivalent
      (horner input (CoherentNamed.add first second) coefficients).name
      (CoherentNamed.add
        (CoherentNamed.mul first (Name.Coherent.Power.namedPower input coefficients.length))
        (horner input second coefficients)).name
  | [] => Sum.Congruence.coherentAdd_respects first
      (CoherentNamed.mul first (Name.Coherent.Power.namedPower input 0)) second second
      (Arithmetic.Mul.coherentMul_one_right first).symm (NamedEquivalent.refl _)
  | coefficient :: coefficients => by
      let firstStep := CoherentNamed.mul first input
      let secondProduct := CoherentNamed.mul second input
      let exactCoefficient := Coherence.exact coefficient
      let secondStep := CoherentNamed.add secondProduct exactCoefficient
      let actualProduct := CoherentNamed.mul (CoherentNamed.add first second) input
      let actualStep := CoherentNamed.add actualProduct exactCoefficient
      have distribute := Sum.Congruence.coherentAdd_respects actualProduct
        (CoherentNamed.add firstStep secondProduct) exactCoefficient exactCoefficient
        (Arithmetic.Distributive.coherentAdd_mul_right first second input) (NamedEquivalent.refl _)
      have reassociate := Arithmetic.Add.coherentAdd_assoc firstStep secondProduct exactCoefficient
      have step := horner_respects input input actualStep (CoherentNamed.add firstStep secondStep)
        (NamedEquivalent.refl _) (distribute.trans reassociate) coefficients
      have tail := horner_add_left input firstStep secondStep coefficients
      let power := Name.Coherent.Power.namedPower input coefficients.length
      have collect := (Product.Laws.coherentMul_assoc first input power).trans
        (Product.Congruence.coherentMul_respects first first
          (CoherentNamed.mul input power) (CoherentNamed.mul power input)
          (NamedEquivalent.refl _) (Product.Laws.coherentMul_comm input power))
      have retained := Sum.Congruence.coherentAdd_respects
        (CoherentNamed.mul firstStep power)
        (CoherentNamed.mul first (Name.Coherent.Power.namedPower input (coefficients.length + 1)))
        (horner input secondStep coefficients) (horner input secondStep coefficients)
        collect (NamedEquivalent.refl _)
      exact step.trans (tail.trans retained)

/-- The first original Horner coefficient contributes its exact channel times the remaining input power.

The original zero accumulator is removed operationally. The same supplied
tail remains the second Horner channel, with no coefficient normalization.
-/
private def cons_power (input : CoherentNamed) (coefficient : Canonical) (coefficients : List Canonical) :
    NamedEquivalent (horner input (Coherence.exact 0) (coefficient :: coefficients)).name
      (CoherentNamed.add
        (CoherentNamed.mul (Coherence.exact coefficient) (Name.Coherent.Power.namedPower input coefficients.length))
        (horner input (Coherence.exact 0) coefficients)).name := by
  let exactCoefficient := Coherence.exact coefficient
  let zeroProduct := CoherentNamed.mul (Coherence.exact 0) input
  let actualStep := CoherentNamed.add zeroProduct exactCoefficient
  have removeZero := (Sum.Congruence.coherentAdd_respects zeroProduct (Coherence.exact 0)
    exactCoefficient exactCoefficient (Arithmetic.Mul.coherentMul_zero_left input)
    (NamedEquivalent.refl _)).trans (Arithmetic.Add.coherentAdd_zero_left exactCoefficient)
  have first := horner_respects input input actualStep exactCoefficient
    (NamedEquivalent.refl _) removeZero coefficients
  have insertZero := horner_respects input input exactCoefficient
    (CoherentNamed.add exactCoefficient (Coherence.exact 0)) (NamedEquivalent.refl _)
    (Arithmetic.Add.coherentAdd_zero_right exactCoefficient).symm coefficients
  exact first.trans (insertZero.trans (horner_add_left input exactCoefficient (Coherence.exact 0) coefficients))

/-- The original retained coefficient-list Horner scan agrees with its ordered complementary-power sum.

Structural recursion keeps the actual coefficient spine and bounded
natural coordinates. Every raw coefficient occurrence remains in order,
including zero coefficients and the empty coefficient list.
-/
private def horner_power_sum (input : CoherentNamed) : (coefficients : List Canonical) →
    NamedEquivalent (horner input (Coherence.exact 0) coefficients).name
      (sumNamed fun index : Fin coefficients.length =>
        CoherentNamed.mul (Coherence.exact (getD coefficients index.val 0))
          (Name.Coherent.Power.namedPower input (coefficients.length - 1 - index.val))).name
  | [] => Comparison.geometricZero_equivalent_exact.symm
  | coefficient :: coefficients => by
      let first := CoherentNamed.mul (Coherence.exact coefficient)
        (Name.Coherent.Power.namedPower input coefficients.length)
      let firstTerm := CoherentNamed.mul (Coherence.exact coefficient)
        (Name.Coherent.Power.namedPower input
          ((coefficient :: coefficients).length - 1 - (0 : Fin (coefficients.length + 1)).val))
      let following := fun index : Fin coefficients.length =>
        CoherentNamed.mul (Coherence.exact (getD coefficients index.val 0))
          (Name.Coherent.Power.namedPower input ((coefficient :: coefficients).length - 1 - index.succ.val))
      have headExponent : coefficients.length =
          (coefficient :: coefficients).length - 1 - (0 : Fin (coefficients.length + 1)).val := by
        change coefficients.length = coefficients.length + 1 - 1 - 0
        omega0
      have firstEq : NamedEquivalent first.name firstTerm.name :=
        (NamedEquivalent.refl first.name).transport rfl
          (congrArg (fun exponent =>
            (CoherentNamed.mul (Coherence.exact coefficient)
              (Name.Coherent.Power.namedPower input exponent)).name) headExponent)
      have followingEq := sumNamed_respects
        (fun index : Fin coefficients.length =>
          CoherentNamed.mul (Coherence.exact (getD coefficients index.val 0))
            (Name.Coherent.Power.namedPower input (coefficients.length - 1 - index.val))) following (by
          intro index
          have exponent : coefficients.length - 1 - index.val =
              (coefficient :: coefficients).length - 1 - index.succ.val := by
            change coefficients.length - 1 - index.val = coefficients.length + 1 - 1 - (index.val + 1)
            omega0
          exact (NamedEquivalent.refl _).transport rfl
            (congrArg (fun power =>
              (CoherentNamed.mul (Coherence.exact (getD coefficients index.val 0))
                (Name.Coherent.Power.namedPower input power)).name) exponent))
      have retained := Sum.Congruence.coherentAdd_respects first firstTerm
        (horner input (Coherence.exact 0) coefficients) (sumNamed following)
        firstEq ((horner_power_sum input coefficients).trans followingEq)
      exact (cons_power input coefficient coefficients).trans retained

/-- Original named polynomial evaluation agrees with its same ordered coefficient power sum.

The comparison consumes the supplied polynomial's actual coefficient list.
Its bounded indices retain every raw slot, including leading zeros, and the
empty polynomial bridges exact and synchronized geometric zero.
-/
def polynomialEval_power_sum (polynomial : CoefficientPolynomial)
    (input : CoherentNamed) : NamedEquivalent (polynomialEval polynomial input).name
      (sumNamed fun index : Fin polynomial.coeffs.length =>
        CoherentNamed.mul (Coherence.exact (getD polynomial.coeffs index.val 0))
          (Name.Coherent.Power.namedPower input (polynomial.coeffs.length - 1 - index.val))).name :=
  horner_power_sum input polynomial.coeffs

/-- A supplied original polynomial with an exact finite coefficient table has its same indexed named power sum.

The polynomial remains the actual input value. Its retained list equality
and scalar length equality transport the original bounded coefficient
readings; no new polynomial or equality of coefficient functions is used.
-/
def polynomialEval_ofFn {count : Nat}
    (polynomial : CoefficientPolynomial)
    (input : CoherentNamed) (coefficients : Fin count → Canonical)
    (coeffs_eq : polynomial.coeffs = List.ofFn coefficients) :
    NamedEquivalent (polynomialEval polynomial input).name
      (sumNamed fun index : Fin count =>
        CoherentNamed.mul (Coherence.exact (coefficients index))
          (Name.Coherent.Power.namedPower input (count - 1 - index.val))).name := by
  have count_eq : polynomial.coeffs.length = count :=
    (congrArg List.length coeffs_eq).trans OfFn.Basic.length_ofFn
  cases count_eq
  have entries := sumNamed_respects
    (fun index : Fin polynomial.coeffs.length =>
      CoherentNamed.mul (Coherence.exact (getD polynomial.coeffs index.val 0))
        (Name.Coherent.Power.namedPower input (polynomial.coeffs.length - 1 - index.val)))
    (fun index : Fin polynomial.coeffs.length =>
      CoherentNamed.mul (Coherence.exact (coefficients index))
        (Name.Coherent.Power.namedPower input (polynomial.coeffs.length - 1 - index.val))) (by
      intro index
      have same : getD polynomial.coeffs index.val 0 = coefficients index :=
        (congrArg (fun values => getD values index.val 0) coeffs_eq).trans
          (OfFn.Basic.getD_ofFn coefficients index 0)
      exact (NamedEquivalent.refl _).transport rfl
        (congrArg (fun coefficient =>
          (CoherentNamed.mul (Coherence.exact coefficient)
            (Name.Coherent.Power.namedPower input (polynomial.coeffs.length - 1 - index.val))).name) same))
  exact (polynomialEval_power_sum polynomial input).trans entries

end Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner

end
