module

public import Purelib.Curves.Superelliptic.Differentials.Charts.Infinity.NamedPullback
import Purelib.Curves.Superelliptic.Differentials.Polynomial.Infinity.Reading
public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Infinity
import Purelib.Approximation.Gaussian.Geometric.Reciprocal
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Geometric.Power
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # The synchronized weighted infinity coefficient at the retained moving inputs -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.InfinityRows

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Gaussian
open Geometric (GeometricApproximation)
open Name.Basic (Named)
open Name.Coherent
open Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Coherent.Additive.Sum (sumNamed_equivalent_geometricSum)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Algebra.FiniteSum.Fin

variable {sheets : Nat} {curve : Curve sheets} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients}

/-- A synchronized geometric product agrees with the named product of its two compared readings. -/
private def productRead (left right : GeometricApproximation) (leftName rightName : CoherentNamed)
    (leftRead : NamedEquivalent left.toApproximation.toNamed leftName.name)
    (rightRead : NamedEquivalent right.toApproximation.toNamed rightName.name) :
    NamedEquivalent (left.mul right).toApproximation.toNamed (leftName.mul rightName).name :=
  (Geometric.Coherent.Comparison.mul_agreesWith leftName rightName left right (left.mul right)
    leftRead.symm rightRead.symm (left.mul_sample right)).symm

/-- The synchronized legal-index monomial agrees with the original weighted named coefficient. -/
private def termRead (q inverse : GeometricApproximation) (parameter unit : CoherentNamed)
    (unitApart : Named.Apart unit.name)
    (parameterRead : NamedEquivalent q.toApproximation.toNamed parameter.name)
    (inverseRead : NamedEquivalent inverse.toApproximation.toNamed
      (div (Coherence.exact 1) unit unitApart).name)
    (weight : Canonical) (differential : Differential curve) :
    NamedEquivalent
      ((GeometricApproximation.exact weight).mul ((inverse.power differential.denominatorPower).mul
        ((GeometricApproximation.exact (-(curve.infinityBasePower : Canonical))).mul
          (q.power differential.infinityOrder)))).toApproximation.toNamed
      (mul (Coherence.exact weight) (differential.infinityCoefficientAlong parameter unit unitApart)).name := by
  let qName := CoherentNamed.ofApproximation q.toApproximation
  let inverseName := CoherentNamed.ofApproximation inverse.toApproximation
  let scale := -(curve.infinityBasePower : Canonical)
  let numerator := mul (Coherence.exact scale) (Power.namedPower parameter differential.infinityOrder)
  let reciprocal := div (Coherence.exact 1) unit unitApart
  let inversePower := Power.namedPower reciprocal differential.denominatorPower
  let qTerm := (GeometricApproximation.exact scale).mul (q.power differential.infinityOrder)
  have qPower := (q.power_equivalent_namedPower differential.infinityOrder).trans
    (Power.namedPower_respects qName parameter parameterRead differential.infinityOrder)
  have uPower := (inverse.power_equivalent_namedPower differential.denominatorPower).trans
    (Power.namedPower_respects inverseName reciprocal inverseRead differential.denominatorPower)
  have scaleRead := (Geometric.Coherent.Comparison.exact_agreesWith scale
    (GeometricApproximation.exact scale) (fun _ => rfl)).symm
  have weightRead := (Geometric.Coherent.Comparison.exact_agreesWith weight
    (GeometricApproximation.exact weight) (fun _ => rfl)).symm
  have numeratorRead := productRead (GeometricApproximation.exact scale)
    (q.power differential.infinityOrder) (Coherence.exact scale)
    (Power.namedPower parameter differential.infinityOrder) scaleRead qPower
  have quotient := (productRead (inverse.power differential.denominatorPower) qTerm
    inversePower numerator uPower numeratorRead).trans
      (divPower.by_reciprocal_power numerator unit unitApart differential.denominatorPower).symm
  exact productRead (GeometricApproximation.exact weight)
    ((inverse.power differential.denominatorPower).mul qTerm)
    (Coherence.exact weight) (differential.infinityCoefficientAlong parameter unit unitApart) weightRead quotient

/-- Prepare the actual weighted moving coefficient with the same parameter and unit geometric clocks.

The original unit reciprocal is computed once before the ordered monomial
table. The output reads the saved weighted rows at the synchronized
samples of those two original streams. Its comparison identifies the
existing complete named Laurent coefficient, using the supplied names
of the same parameter and division-safe unit.
-/
public def prepareMovingReading (weighted : rows.InfinityRows)
    (q inputUnit : GeometricApproximation) (parameter unit : CoherentNamed)
    (possible : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation inputUnit.toApproximation).name.process)
    (apart : Named.Apart unit.name)
    (parameterRead : NamedEquivalent q.toApproximation.toNamed parameter.name)
    (unitRead : NamedEquivalent inputUnit.toApproximation.toNamed unit.name) :
    (output : {value : GeometricApproximation // ∀ stage,
      value.sample stage = sumFin fun row =>
        (weighted.val row).eval (q.sample stage) * ((inputUnit.sample stage)⁻¹) ^ (row.val + 1)}) ×
    NamedEquivalent output.val.toApproximation.toNamed
      (curve.infinityCoefficientCombinationAlong (fun index => Coherence.exact (coefficients index))
        parameter unit apart).name := by
  let inverse := inputUnit.reciprocal possible
  let inverseRead := inputUnit.reciprocal_equivalent_of_value possible unit apart unitRead inverse
    (inputUnit.reciprocal_sample possible)
  let term (index : Fin curve.differentialDimension) :=
    let differential := Differential.ofIndex curve index
    let numerator := (GeometricApproximation.exact (-(curve.infinityBasePower : Canonical))).mul
      (q.power differential.infinityOrder)
    (GeometricApproximation.exact (coefficients index)).mul
      ((inverse.power differential.denominatorPower).mul numerator)
  let terms := vectorOfFn term
  let output := GeometricApproximation.sum terms
  have termSample (index : Fin curve.differentialDimension) (stage : Nat) :
      (terms index).sample stage =
        let differential := Differential.ofIndex curve index
        (coefficients index * (-(curve.infinityBasePower : Canonical) * q.sample stage ^ differential.infinityOrder)) *
          ((inputUnit.sample stage)⁻¹) ^ differential.denominatorPower := by
    let differential := Differential.ofIndex curve index
    have value := congrArg (fun source : GeometricApproximation => source.sample stage) (vectorOfFn_apply term index)
    rw [value]
    dsimp only [term]
    rw [GeometricApproximation.mul_sample, GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
      GeometricApproximation.power_sample, GeometricApproximation.power_sample,
      inputUnit.reciprocal_sample_inv possible]
    change coefficients index * (_ * (-(curve.infinityBasePower : Canonical) * _)) = _
    ring1
  have samples (stage : Nat) : output.sample stage =
      sumFin (fun row => (weighted.val row).eval (q.sample stage) * ((inputUnit.sample stage)⁻¹) ^ (row.val + 1)) :=
    (GeometricApproximation.sum_sample terms stage).trans ((sumFin_congr fun index => termSample index stage).trans
      (weighted.reciprocalReading_eq_index_sum (q.sample stage) ((inputUnit.sample stage)⁻¹)).symm)
  let namedTerm (index : Fin curve.differentialDimension) :=
    mul (Coherence.exact (coefficients index))
      ((Differential.ofIndex curve index).infinityCoefficientAlong parameter unit apart)
  have termNamed (index : Fin curve.differentialDimension) :
      NamedEquivalent (namedTerm index).name (CoherentNamed.ofApproximation (terms index).toApproximation).name :=
    (termRead q inverse parameter unit apart parameterRead inverseRead
      (coefficients index) (Differential.ofIndex curve index)).symm.transport rfl
        (congrArg (fun stream : GeometricApproximation => stream.toApproximation.toNamed)
          (vectorOfFn_apply term index).symm)
  have reading := curve.infinityCoefficientCombinationAlong_eq_sum
    (fun index => Coherence.exact (coefficients index)) parameter unit apart
  exact ⟨⟨output, samples⟩, (sumNamed_equivalent_geometricSum namedTerm terms termNamed).symm.transport rfl
    (congrArg CoherentNamed.name reading.symm)⟩

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.InfinityRows
