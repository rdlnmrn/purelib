module

import Purelib.Curves.Superelliptic.Differentials.Charts
public import Purelib.Curves.Superelliptic.Charts.Branch.Jet
import Purelib.Curves.Superelliptic.Differentials.Polynomial.Named
public import Purelib.Curves.Superelliptic.Differentials.Combination
import Purelib.Approximation.Gaussian.Coherent.FiniteSum
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Exact

/-!
# Mixed differential coefficients in the original finite branch chart

The same saved row polynomials and original branch coordinate determine the
regular coefficient, including at the center. The original prepared curve
derivative supplies the single reciprocal after the row sum.
-/

namespace Purelib.Curves.Superelliptic

open Purelib.Approximation.Gaussian
open Name.Coherent
open Name.Coherent.CoherentNamed
open Name.Coherent.Arithmetic.Product
open Equivalence
open Coherent.Additive.Sum
open Coherent.FiniteSum
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {neighborhoods : Branches.Neighborhoods curve} {index : Fin curve.polynomial.natDegree}
  {point : Canonical} {inside : (neighborhoods.box index).Contains point}

/-- The complete original weighted monomial combination in one actual branch coordinate. -/
public def Curve.branchCoefficientCombination (curve : Curve sheets DegreeShape)
    (coefficients : GaussianVector curve.differentialDimension) {neighborhoods : Branches.Neighborhoods curve}
    {index : Fin curve.polynomial.natDegree} {point : Canonical} {inside : (neighborhoods.box index).Contains point}
    (coordinate : Branches.Neighborhoods.Coordinate neighborhoods index point inside) : CoherentNamed :=
  sumNamed fun entry => CoherentNamed.mul (Coherence.exact (coefficients entry))
    ((Differential.ofIndex curve entry).branchCoefficient coordinate)

/-- Adding the common sheet count to a cleared monomial gives its exact regular numerator and reciprocal factor. -/
private def branchMonomial_factor (baseName inverse : CoherentNamed)
    (point : Canonical) (sheets exponent order : Nat) :
    NamedEquivalent
      (CoherentNamed.mul
        (CoherentNamed.mul (Power.namedPower baseName exponent)
          (Power.namedPower (Coherence.exact point) order))
        (CoherentNamed.mul (Coherence.exact (sheets : Canonical)) inverse)).name
      (CoherentNamed.mul
        (CoherentNamed.mul (Power.namedPower baseName exponent)
          (Coherence.exact ((sheets : Canonical) * point ^ order))) inverse).name := by
  let base := Power.namedPower baseName exponent
  let power := Power.namedPower (Coherence.exact point) order
  let sheetCount := Coherence.exact (sheets : Canonical)
  let exactPower := Coherence.exact (point ^ order)
  let scalar := Coherence.exact ((sheets : Canonical) * point ^ order)
  let cleared := CoherentNamed.mul base power
  let factor := CoherentNamed.mul sheetCount inverse
  let scalarProduct := CoherentNamed.mul power sheetCount
  let exactProduct := CoherentNamed.mul sheetCount exactPower
  let reordered := CoherentNamed.mul sheetCount power
  let collapsed := CoherentNamed.mul base scalar
  let numerator := CoherentNamed.mul cleared sheetCount
  have commuted : NamedEquivalent scalarProduct.name reordered.name := Laws.coherentMul_comm power sheetCount
  have replaced : NamedEquivalent reordered.name exactProduct.name :=
    Congruence.coherentMul_respects sheetCount sheetCount power exactPower (NamedEquivalent.refl sheetCount.name)
      (Power.namedPower_exact_equivalent point order)
  have exactName : NamedEquivalent exactProduct.name scalar.name :=
    Name.Coherent.Exact.Arithmetic.exact_mul (sheets : Canonical) (point ^ order)
  have replacePower : NamedEquivalent scalarProduct.name scalar.name :=
    commuted.trans (replaced.trans exactName)
  have numeratorEq : NamedEquivalent numerator.name collapsed.name :=
    (Laws.coherentMul_assoc base power sheetCount).trans
      (Congruence.coherentMul_respects base base scalarProduct scalar (NamedEquivalent.refl base.name) replacePower)
  have factored : NamedEquivalent (CoherentNamed.mul cleared factor).name
      (CoherentNamed.mul numerator inverse).name := (Laws.coherentMul_assoc cleared sheetCount inverse).symm
  have replace : NamedEquivalent (CoherentNamed.mul numerator inverse).name
      (CoherentNamed.mul collapsed inverse).name :=
    Congruence.coherentMul_respects numerator collapsed inverse inverse numeratorEq (NamedEquivalent.refl inverse.name)
  exact factored.trans replace

/-- Compare a factored weighted sum to the same original weights applied to pointwise products. -/
private def weightedSum_mul_right {count : Nat} (weights values products : Fin count → CoherentNamed)
    (factor : CoherentNamed)
    (entries : ∀ entry, NamedEquivalent (CoherentNamed.mul (values entry) factor).name (products entry).name) :
    NamedEquivalent
      (CoherentNamed.mul (sumNamed fun entry => CoherentNamed.mul (weights entry) (values entry)) factor).name
      (sumNamed fun entry => CoherentNamed.mul (weights entry) (products entry)).name := by
  let terms := fun entry => CoherentNamed.mul (weights entry) (values entry)
  let result := fun entry => CoherentNamed.mul (weights entry) (products entry)
  have distribute := sumNamed_mul_right terms factor
  have compare := sumNamed_respects (fun entry => CoherentNamed.mul (terms entry) factor) result (by
    intro entry
    let value := values entry
    let weight := weights entry
    let product := CoherentNamed.mul value factor
    have associate := Laws.coherentMul_assoc weight value factor
    have replace := Congruence.coherentMul_respects weight weight product (products entry)
      (NamedEquivalent.refl weight.name) (entries entry)
    exact associate.trans replace)
  exact distribute.trans compare

namespace Curve.RowPolynomials

/-- Evaluate the entire mixed coefficient in the supplied regular branch coordinate.

Every original saved row contributes at the retained base name and exact
branch parameter. The sheet count and one reciprocal of the actual curve
derivative multiply the completed numerator. The same formula applies at
zero using the original derivative's whole-ball apartness.
-/
public def branchCoefficient (rows : curve.RowPolynomials coefficients)
    (coordinate : Branches.Neighborhoods.Coordinate neighborhoods index point inside) : CoherentNamed :=
  CoherentNamed.mul (rows.clearedCoefficient coordinate.value (Coherence.exact point))
    (CoherentNamed.mul (Coherence.exact (sheets : Canonical)) coordinate.inverseDerivative)

/-- The regular coefficient is the exact cleared mixed combination with the common branch factor. -/
public def branchCoefficient_equivalent_cleared (rows : curve.RowPolynomials coefficients)
    (coordinate : Branches.Neighborhoods.Coordinate neighborhoods index point inside) :
    NamedEquivalent (rows.branchCoefficient coordinate).name
      (CoherentNamed.mul
        (curve.clearedCoefficientCombination (fun entry => Coherence.exact (coefficients entry))
          coordinate.value (Coherence.exact point))
        (CoherentNamed.mul (Coherence.exact (sheets : Canonical)) coordinate.inverseDerivative)).name :=
  Congruence.coherentMul_respects _ _ _ _
    (rows.clearedCoefficient_equivalent_combination coordinate.value (Coherence.exact point))
    (NamedEquivalent.refl _)

/-- The saved branch coefficient agrees with the original complete monomial combination, including at zero. -/
public def branchCoefficient_equivalent_combination (rows : curve.RowPolynomials coefficients)
    (coordinate : Branches.Neighborhoods.Coordinate neighborhoods index point inside) :
    NamedEquivalent (rows.branchCoefficient coordinate).name
      (curve.branchCoefficientCombination coefficients coordinate).name := by
  let base := coordinate.value
  let sheet := Coherence.exact point
  let inverse := coordinate.inverseDerivative
  let weights := fun entry : Fin curve.differentialDimension => Coherence.exact (coefficients entry)
  let factor := CoherentNamed.mul (Coherence.exact (sheets : Canonical)) inverse
  let cleared := fun entry =>
    let differential := Differential.ofIndex curve entry
    CoherentNamed.mul (Power.namedPower base differential.exponent)
      (Power.namedPower sheet differential.branchOrder)
  let regular := fun entry => (Differential.ofIndex curve entry).branchCoefficient coordinate
  have term (entry) : NamedEquivalent (CoherentNamed.mul (cleared entry) factor).name (regular entry).name :=
    let differential := Differential.ofIndex curve entry
    branchMonomial_factor base inverse point sheets differential.exponent differential.branchOrder
  have collected := weightedSum_mul_right weights cleared regular factor term
  have readback := congrArg (fun name => (CoherentNamed.mul name factor).name)
    (curve.clearedCoefficientCombination_eq_sum weights base sheet)
  have fromCleared : NamedEquivalent
      (CoherentNamed.mul (curve.clearedCoefficientCombination weights base sheet) factor).name
      (curve.branchCoefficientCombination coefficients coordinate).name :=
    collected.transport readback.symm rfl
  exact (rows.branchCoefficient_equivalent_cleared coordinate).trans fromCleared

/-- The regular branch coefficient agrees with the affine mixed coefficient pulled back by the actual slope.

The affine quotients share the given apartness of the same exact nonzero
branch parameter. All terms multiply the same retained branch slope;
distributivity compares their sum with the affine coefficient times that
slope. The regular coefficient itself also exists at zero.
-/
public def branchCoefficient_affine (rows : curve.RowPolynomials coefficients)
    (coordinate : Branches.Neighborhoods.Coordinate neighborhoods index point inside)
    (apart : Name.Basic.Named.Apart (Coherence.exact point).name) :
    NamedEquivalent (rows.branchCoefficient coordinate).name
      (CoherentNamed.mul
        (curve.coefficientCombination (fun entry => Coherence.exact (coefficients entry))
          coordinate.value (Coherence.exact point) apart) coordinate.slope).name := by
  let base := coordinate.value
  let sheet := Coherence.exact point
  let slope := coordinate.slope
  let weights := fun entry : Fin curve.differentialDimension => Coherence.exact (coefficients entry)
  let affine := fun entry => (Differential.ofIndex curve entry).coefficient base sheet apart
  let regular := fun entry => (Differential.ofIndex curve entry).branchCoefficient coordinate
  have pulledBack (entry) : NamedEquivalent (CoherentNamed.mul (affine entry) slope).name (regular entry).name :=
    ((Differential.ofIndex curve entry).branchCoefficient_affine coordinate apart).symm
  have collected := weightedSum_mul_right weights affine regular slope pulledBack
  have readback := congrArg (fun name => (CoherentNamed.mul name slope).name)
    (curve.coefficientCombination_eq_sum weights base sheet apart)
  have comparison : NamedEquivalent (curve.branchCoefficientCombination coefficients coordinate).name
      (CoherentNamed.mul (curve.coefficientCombination weights base sheet apart) slope).name :=
    collected.symm.transport rfl readback.symm
  exact (rows.branchCoefficient_equivalent_combination coordinate).trans comparison

end Curve.RowPolynomials

end Purelib.Curves.Superelliptic
