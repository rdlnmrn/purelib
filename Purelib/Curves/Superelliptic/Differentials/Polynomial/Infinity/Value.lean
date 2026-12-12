module

import Purelib.Approximation.Gaussian.Geometric.Reciprocal
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Equivalence.Sampling

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum

public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Infinity
public import Purelib.Curves.Superelliptic.Differentials.Combination
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Approximation.Gaussian.Coherent.FiniteSum
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Data.Vector.Basic

open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (
  sumNamed
  sumNamed_equivalent_geometricSum
  sumNamed_respects
)

/-!
# Saved weighted-row values at one actual infinity unit

One actual unit name and its original apartness supply every denominator.
The weighted row evaluations are stored before the named coefficient sum.
Ordered family regrouping retains every original legal differential index,
including all empty rows, and changes no denominator occurrence.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib
open Purelib.Data
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Fin
open Purelib.Polynomial
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Coherent.FiniteSum
open Purelib.Curves.Hyperelliptic.Periods
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Algebra.FiniteSum.Fin

variable {sheets : Nat} {curve : Curve sheets} {coefficients : GaussianVector curve.differentialDimension}

/-- The original full legal-index combination of actual regular infinity coefficients at one saved unit. -/
def Curve.infinityCoefficientCombination (curve : Curve sheets)
    (coefficients : GaussianVector curve.differentialDimension) (point : Canonical)
    (unit : CoherentNamed) (apart : Named.Apart unit.name) : CoherentNamed :=
  sumNamed fun index => CoherentNamed.mul (Coherence.exact (coefficients index))
    ((Differential.ofIndex curve index).infinityCoefficientAt point unit apart)

/-- Read the original consecutive differential indices in the infinity coefficient combination. -/
theorem Curve.infinityCoefficientCombination_eq_sum (curve : Curve sheets)
    (coefficients : GaussianVector curve.differentialDimension) (point : Canonical)
    (unit : CoherentNamed) (apart : Named.Apart unit.name) :
    curve.infinityCoefficientCombination coefficients point unit apart =
      sumNamed (fun index => CoherentNamed.mul (Coherence.exact (coefficients index))
        ((Differential.ofIndex curve index).infinityCoefficientAt point unit apart)) := (rfl)

namespace Curve.RowPolynomials.InfinityRows

variable {rows : curve.RowPolynomials coefficients}

/-- The actual row evaluations and named reciprocal sum at one saved unit, retained without another row construction. -/
@[expose] def Value (weighted : rows.InfinityRows) (point : Canonical) (unit : CoherentNamed)
    (apart : Named.Apart unit.name) : Type 1 :=
  (values : {saved : Data.Vector Canonical (sheets - 1) //
    ∀ row, saved row = (weighted.val row).eval point}) ×
    {name : CoherentNamed // name = sumNamed fun row : Fin (sheets - 1) =>
      CoherentNamed.divPower (Coherence.exact (values.val row)) unit apart (row.val + 1)}

/-- Materialize each weighted evaluation once, then build the one original ordered repeated-division sum. -/
def prepareValue (weighted : rows.InfinityRows) (point : Canonical) (unit : CoherentNamed)
    (apart : Named.Apart unit.name) :
    weighted.Value point unit apart :=
  let values := Data.Vector.map (fun polynomial => polynomial.eval point) weighted.val
  let name := sumNamed fun row : Fin (sheets - 1) =>
    CoherentNamed.divPower (Coherence.exact (values row)) unit apart (row.val + 1)
  ⟨⟨values, fun row => Data.Vector.Basic.map_apply _ _ row⟩, ⟨name, rfl⟩⟩

namespace Value

variable {weighted : rows.InfinityRows} {point : Canonical} {unit : CoherentNamed} {apart : Named.Apart unit.name}

/-- Read the SAME saved weighted row evaluations. -/
@[expose] def rowValues (value : weighted.Value point unit apart) : Data.Vector Canonical (sheets - 1) := value.1.val

/-- Read the SAME named coefficient computed after those row evaluations. -/
@[expose] def name (value : weighted.Value point unit apart) : CoherentNamed := value.2.val

/-- The saved name is the original complete legal-index infinity combination at the same actual unit.

Each coefficient retains its original consecutive index and family position.
The same denominator power factors out of each row's finite sum; exact
scalar arithmetic identifies the saved weighted row evaluation.
-/
def equivalent_combination (value : weighted.Value point unit apart) :
    NamedEquivalent value.name.name (curve.infinityCoefficientCombination coefficients point unit apart).name := by
  let terms := fun index : Fin curve.differentialDimension =>
    CoherentNamed.mul (Coherence.exact (coefficients index))
      ((Differential.ofIndex curve index).infinityCoefficientAt point unit apart)
  have grouped := sumNamed_family (sheets - 1) (fun family => curve.differentialCount (family + 1)) terms
  have collapsed := sumNamed_respects
    (fun denominator : Fin (sheets - 1) =>
      sumNamed fun index : Fin (curve.differentialCount (denominator.val + 1)) =>
        terms (Family.encode (sheets - 1) (fun family => curve.differentialCount (family + 1))
          ⟨denominator, index⟩))
    (fun denominator : Fin (sheets - 1) =>
      CoherentNamed.divPower (Coherence.exact (value.rowValues denominator)) unit apart (denominator.val + 1)) (by
      intro denominator
      let factor := CoherentNamed.divPower (Coherence.exact 1) unit apart (denominator.val + 1)
      let scalars := fun index : Fin (curve.differentialCount (denominator.val + 1)) =>
        coefficients (Differential.ofFamily curve denominator index).index *
          (-(curve.infinityBasePower : Canonical) *
            point ^ (Differential.ofFamily curve denominator index).infinityOrder)
      let exactTerms := fun index : Fin (curve.differentialCount (denominator.val + 1)) =>
        Coherence.exact (scalars index)
      have occurrences := sumNamed_respects
        (fun index : Fin (curve.differentialCount (denominator.val + 1)) =>
          terms (Family.encode (sheets - 1) (fun family => curve.differentialCount (family + 1))
            ⟨denominator, index⟩))
        (fun index => CoherentNamed.mul (exactTerms index) factor) (by
          intro index
          let differential := Differential.ofFamily curve denominator index
          let coefficient := Coherence.exact (coefficients differential.index)
          let numerator := Coherence.exact (-(curve.infinityBasePower : Canonical) *
            point ^ differential.infinityOrder)
          have same : Differential.ofIndex curve
              (Family.encode (sheets - 1) (fun family => curve.differentialCount (family + 1))
                ⟨denominator, index⟩) = differential := Differential.ofIndex_eq differential
          have power := Differential.ofFamily_denominatorPower curve denominator index
          have factorized := CoherentNamed.divPower.scale_unitQuotient numerator unit apart
            differential.denominatorPower
          have factorSame :
              CoherentNamed.divPower (Coherence.exact 1) unit apart differential.denominatorPower = factor :=
            congrArg (fun count => CoherentNamed.divPower (Coherence.exact 1) unit apart count) power
          have quotientSame :
              (Differential.ofIndex curve
                (Family.encode (sheets - 1) (fun family => curve.differentialCount (family + 1))
                  ⟨denominator, index⟩)).infinityCoefficientAt point unit apart =
              differential.infinityCoefficientAt point unit apart :=
            congrArg (fun original => original.infinityCoefficientAt point unit apart) same
          let quotient := differential.infinityCoefficientAt point unit apart
          have retain := (NamedEquivalent.refl (terms
            (Family.encode (sheets - 1) (fun family => curve.differentialCount (family + 1))
              ⟨denominator, index⟩)).name).transport rfl
                (congrArg (fun original : CoherentNamed => (CoherentNamed.mul coefficient original).name) quotientSame)
          have expand := Congruence.coherentMul_respects coefficient coefficient quotient
            (CoherentNamed.mul numerator factor) (NamedEquivalent.refl _)
              (factorized.transport rfl
                (congrArg (fun original => (CoherentNamed.mul numerator original).name) factorSame))
          have scalar := Congruence.coherentMul_respects (CoherentNamed.mul coefficient numerator)
            (exactTerms index) factor factor
              (Name.Coherent.Exact.Arithmetic.exact_mul _ _) (NamedEquivalent.refl _)
          exact retain.trans (expand.trans ((Laws.coherentMul_assoc coefficient numerator factor).symm.trans scalar)))
      have rowValue : value.rowValues denominator = sumFin scalars :=
        (value.1.property denominator).trans (weighted.eval denominator point)
      have collect := (sumNamed_mul_right exactTerms factor).symm
      have exactRow := Congruence.coherentMul_respects (sumNamed exactTerms)
        (Coherence.exact (value.rowValues denominator)) factor factor
          ((sumNamed_exact scalars).transport rfl
            (congrArg (fun scalar => (Coherence.exact scalar).name) rowValue.symm))
          (NamedEquivalent.refl _)
      have divide := (CoherentNamed.divPower.scale_unitQuotient
        (Coherence.exact (value.rowValues denominator)) unit apart (denominator.val + 1)).symm
      exact occurrences.trans (collect.trans (exactRow.trans divide)))
  have stored := (NamedEquivalent.refl value.name.name).transport rfl
    (congrArg CoherentNamed.name value.2.property)
  exact stored.trans (grouped.trans collapsed).symm

/-- The actual synchronized reciprocal sum and its operational comparison to the same saved coefficient name.

The displayed sample identity uses the supplied original unit stream and
original cached row values in their complete order. No independent named
quotient samples are identified with one another.
-/
@[expose] def ReciprocalProgram (value : weighted.Value point unit apart)
    (input : GeometricApproximation) : Type :=
  (output : {source : GeometricApproximation // ∀ index, source.sample index =
    sumFin (fun row => value.rowValues row * ((input.sample index)⁻¹) ^ (row.val + 1))}) ×
      NamedEquivalent value.name.name output.val.toApproximation.toNamed

/-- Prepare one reciprocal, the original ordered positive powers and products, and their synchronized full sum.

The supplied unit comparison identifies the same original geometric input
with the actual division-safe value already retained by the coefficient.
All operational comparisons consume the materialized streams as values.
-/
def prepareReciprocalProgram (unit : CoherentNamed) (apart : Named.Apart unit.name)
    (value : weighted.Value point unit apart)
    (input : GeometricApproximation)
    (inputApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (inputEquivalent : NamedEquivalent input.toApproximation.toNamed unit.name) :
    ReciprocalProgram value input := by
  let inverse := input.reciprocal inputApart
  let powerAt := fun row : Fin (sheets - 1) => inverse.power (row.val + 1)
  let powers := vectorOfFn powerAt
  let combine := fun power : GeometricApproximation => fun numerator : Canonical =>
    power.mul (GeometricApproximation.exact numerator)
  let terms := Data.Vector.zipWith combine powers value.rowValues
  let output := GeometricApproximation.sum terms
  have powerRead (row : Fin (sheets - 1)) (index : Nat) :
      (powers row).sample index = inverse.sample index ^ (row.val + 1) :=
    (congrArg (fun stream : GeometricApproximation => stream.sample index)
      (vectorOfFn_apply powerAt row)).trans (inverse.power_sample (row.val + 1) index)
  have termRead (row : Fin (sheets - 1)) (index : Nat) :
      (terms row).sample index = (powers row).sample index * value.rowValues row :=
    (congrArg (fun stream : GeometricApproximation => stream.sample index)
      (Data.Vector.Basic.zipWith_apply combine powers value.rowValues row)).trans
        (GeometricApproximation.mul_sample (powers row)
          (GeometricApproximation.exact (value.rowValues row)) index)
  have outputRead (index : Nat) : output.sample index =
      sumFin (fun row => value.rowValues row * ((input.sample index)⁻¹) ^ (row.val + 1)) := by
    exact (GeometricApproximation.sum_sample terms index).trans (sumFin_congr fun row =>
      ((termRead row index).trans
        (congrArg (fun actual : Canonical => actual * value.rowValues row)
          ((powerRead row index).trans (congrArg
            (fun actual : Canonical => actual ^ (row.val + 1))
              (input.reciprocal_sample_inv inputApart index))))).trans
                (Gaussian.Basic.mul_comm _ _))
  let inverseName := CoherentNamed.ofApproximation inverse.toApproximation
  let divided := CoherentNamed.div (Coherence.exact 1) unit apart
  let inverseEquivalent := input.reciprocal_equivalent_of_value inputApart unit apart inputEquivalent
    inverse (input.reciprocal_sample inputApart)
  have termEquivalent (row : Fin (sheets - 1)) :
      NamedEquivalent
        (CoherentNamed.divPower (Coherence.exact (value.rowValues row)) unit apart (row.val + 1)).name
        (CoherentNamed.ofApproximation (terms row).toApproximation).name := by
    let numerator := Coherence.exact (value.rowValues row)
    have powerEquivalent := inverse.power_equivalent_namedPower_of_samples (row.val + 1)
      (powers row) (powerRead row)
    have changeInverse := Power.namedPower_respects inverseName divided
      inverseEquivalent (row.val + 1)
    have exactEquivalent := Geometric.Coherent.Comparison.exact_agreesWith (value.rowValues row)
      (GeometricApproximation.exact (value.rowValues row)) (fun _ => rfl)
    have product := Geometric.Coherent.Comparison.mul_agreesWith
      (Power.namedPower divided (row.val + 1)) numerator
      (powers row) (GeometricApproximation.exact (value.rowValues row)) (terms row)
      (powerEquivalent.trans changeInverse).symm exactEquivalent (termRead row)
    exact (CoherentNamed.divPower.by_reciprocal_power numerator unit apart (row.val + 1)).trans product
  let sumEquivalent := sumNamed_equivalent_geometricSum
    (fun row : Fin (sheets - 1) => CoherentNamed.divPower
      (Coherence.exact (value.rowValues row)) unit apart (row.val + 1)) terms termEquivalent
  have original := (NamedEquivalent.refl value.name.name).transport rfl
    (congrArg CoherentNamed.name value.2.property)
  exact ⟨⟨output, outputRead⟩, original.trans sumEquivalent⟩

namespace ReciprocalProgram

variable {value : weighted.Value point unit apart} {input : GeometricApproximation}

/-- Read the same synchronized geometric output retained by the preparation. -/
@[expose] def stream (program : ReciprocalProgram value input) : GeometricApproximation := program.1.val

/-- Read the same operational comparison from the original saved coefficient name. -/
@[expose] def equivalent (program : ReciprocalProgram value input) :
    NamedEquivalent value.name.name program.stream.toApproximation.toNamed := program.2

/-- Every synchronized sample uses the same actual unit reading for all original positive-power occurrences. -/
theorem sample (program : ReciprocalProgram value input) (index : Nat) :
    program.stream.sample index =
      sumFin (fun row => value.rowValues row * ((input.sample index)⁻¹) ^ (row.val + 1)) :=
  program.1.property index

/-- Transport the retained named comparison back to the two original sample procedures.

The right procedure is the actual canonical sampler of the saved coefficient;
its indices need not equal the synchronized source indices.
-/
def samplesEquivalent (program : ReciprocalProgram value input) :
    Equivalent program.stream.toApproximation (Name.Sampling.approximation value.name.name) :=
  Equivalent.trans (Equivalent.symm (Equivalent.toNamed_sampling program.stream.toApproximation))
    program.equivalent.symm

/-- Pay independent starting indices for the same retained synchronized output and original coefficient sampler. -/
def compare (program : ReciprocalProgram value input) (programStart coefficientStart : Nat)
    (target : Data.Rat.Fraction.Rational) (positive : 0 < target) :
    Comparison program.stream.toApproximation (Name.Sampling.approximation value.name.name)
      programStart coefficientStart target :=
  program.samplesEquivalent.compare programStart coefficientStart target positive

end ReciprocalProgram

end Value

end Curve.RowPolynomials.InfinityRows

end Purelib.Curves.Superelliptic
