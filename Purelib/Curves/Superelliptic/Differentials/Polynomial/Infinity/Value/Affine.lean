module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Infinity.Value
import Purelib.Curves.Superelliptic.Differentials.Charts
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Coherent.FiniteSum

/-! # The full saved infinity coefficient in its original affine chart -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.InfinityRows.Value

open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (sumNamed sumNamed_respects)
open Purelib.Approximation.Gaussian.Coherent.FiniteSum (sumNamed_mul_right)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {weighted : rows.InfinityRows}
  {point : Canonical} {unit : CoherentNamed} {apart : Named.Apart unit.name}

/-- The saved mixed coefficient reads the original affine combination times the base derivative.

The reciprocal parameter is nonzero and both channels use the same saved
unit and its apartness. The common derivative is factored from the exact
ordered legal-index combination with every original coefficient retained.
-/
public def equivalent_affine (value : weighted.Value point unit apart) (nonzero : point ≠ 0) :
    let scalar := (point ^ curve.infinityRootPower)⁻¹
    let nonzeroScalar := Charts.Infinity.rootScalar_nonzero curve point nonzero
    let sheet := unit.scalePrepared apart scalar nonzeroScalar
    let sheetApart := unit.scalePreparedApart apart scalar nonzeroScalar
    let derivative := Coherence.exact (-(curve.infinityBasePower : Canonical) *
      (point ^ (curve.infinityBasePower + 1))⁻¹)
    NamedEquivalent value.name.name (CoherentNamed.mul
      (curve.coefficientCombination (fun index => Coherence.exact (coefficients index))
        (Charts.Infinity.base curve point) sheet sheetApart) derivative).name := by
  intros scalar nonzeroScalar sheet sheetApart derivative
  let weights (index : Fin curve.differentialDimension) := Coherence.exact (coefficients index)
  let affinePoint := Charts.Infinity.base curve point
  let infinityTerm (index : Fin curve.differentialDimension) :=
    CoherentNamed.mul (weights index) ((Differential.ofIndex curve index).infinityCoefficientAt point unit apart)
  let affineTerm (index : Fin curve.differentialDimension) :=
    CoherentNamed.mul (weights index) ((Differential.ofIndex curve index).coefficient affinePoint sheet sheetApart)
  have perIndex (index : Fin curve.differentialDimension) :
      NamedEquivalent (infinityTerm index).name (CoherentNamed.mul (affineTerm index) derivative).name := by
    let differential := Differential.ofIndex curve index
    let affine := differential.coefficient affinePoint sheet sheetApart
    have transported := differential.infinityCoefficientAt_affine point unit apart nonzero
    have multiplied := Congruence.coherentMul_respects (weights index) (weights index)
      (differential.infinityCoefficientAt point unit apart) (CoherentNamed.mul affine derivative)
      (NamedEquivalent.refl _) transported
    exact multiplied.trans (Laws.coherentMul_assoc (weights index) affine derivative).symm
  have collect := (sumNamed_mul_right affineTerm derivative).symm
  have ordered := curve.coefficientCombination_eq_sum weights affinePoint sheet sheetApart
  have pulled := (sumNamed_respects infinityTerm (fun index => CoherentNamed.mul (affineTerm index) derivative)
      perIndex).trans collect
  have infinityRead := curve.infinityCoefficientCombination_eq_sum coefficients point unit apart
  exact value.equivalent_combination.trans (pulled.transport
    (congrArg (fun coefficient : CoherentNamed => coefficient.name) infinityRead.symm)
    (congrArg (fun coefficient : CoherentNamed => (CoherentNamed.mul coefficient derivative).name) ordered.symm))

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.InfinityRows.Value
