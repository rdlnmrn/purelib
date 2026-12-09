module

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Error
public import Purelib.Integration.Polynomial.Gaussian.Pullback.Signed
public import Purelib.Curves.Superelliptic.Charts.Branch.Jet
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison

/-!
# Signed pullback increments from paid finite branch observations

The source polynomial uses the original branch-center density. Its tangent
samples realize the same retained branch derivative. The opposite affine
increment is read from the supplied actual mixed primitive.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.Coordinate

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {index : Fin curve.polynomial.natDegree} {point : Canonical}
  {inside : (neighborhoods.box index).Contains point}

/-- Sample the actual branch slope by multiplying its paid reciprocal derivative by the original power derivative. -/
public def paidSlope (coordinate : Coordinate neighborhoods index point inside) : GeometricApproximation :=
  (GeometricApproximation.exact ((sheets : Canonical) * point ^ (sheets - 1))).mul coordinate.paidInverseDerivative

/-- The same stored derivative sample at the chosen stage supplies the power-rule slope. -/
public theorem paidSlope_sample (coordinate : Coordinate neighborhoods index point inside) (stage : Nat) :
    coordinate.paidSlope.sample stage =
      ((sheets : Canonical) * point ^ (sheets - 1)) *
        ((Purelib.Polynomial.Dense.Gaussian.GCD.derivative curve.polynomial).eval
          (coordinate.paidReading stage))⁻¹ := by
  change ((GeometricApproximation.exact _).mul coordinate.paidInverseDerivative).sample stage = _
  rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
    coordinate.paidInverseDerivative_sample stage]

/-- The sampled slope realizes the same original derivative name of the branch chart. -/
public def paidSlope_equivalent (coordinate : Coordinate neighborhoods index point inside) :
    NamedEquivalent coordinate.paidSlope.toApproximation.toNamed coordinate.slope.name := by
  let scalar := (sheets : Canonical) * point ^ (sheets - 1)
  let input := GeometricApproximation.exact scalar
  let inverse := coordinate.paidInverseDerivative
  have original := Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison.mul_agreesWith
    (Coherence.exact scalar) coordinate.inverseDerivative input inverse coordinate.paidSlope
    (Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison.exact_agreesWith scalar input
      (GeometricApproximation.exact_sample scalar)) coordinate.paidInverseDerivative_equivalent.symm
    (GeometricApproximation.mul_sample input inverse)
  exact original.symm

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.Coordinate

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
open Branches.Neighborhoods

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {neighborhoods : Branches.Neighborhoods curve}
  {index : Fin curve.polynomial.natDegree}
  {center : Coordinate neighborhoods index 0 (neighborhoods.zero_inside index)} {stage : Nat}

/-- The mixed branch increment and opposite affine increment obey the finite signed pullback bound.

The original chart point gives both the mixed reading and its actual
sampled slope. The uniform branch density error is retained from the model;
the two remaining defects use the supplied primitive's actual readings.
-/
public theorem signed_pullback_error (model : rows.BranchPolynomial center stage) {region : Box}
    (primitive : DensePrimitive model.polynomial region)
    {ordinaryCoefficient : CoefficientPolynomial} {ordinaryBox : Box}
    (ordinary : DensePrimitive ordinaryCoefficient ordinaryBox)
    {first last ordinaryStart ordinaryStop : Canonical} {inside : (neighborhoods.box index).Contains first}
    (coordinate : Coordinate neighborhoods index first inside)
    (firstInside : region.Contains first) (lastInside : region.Contains last)
    (ordinaryStartInside : ordinaryBox.Contains ordinaryStart) (ordinaryStopInside : ordinaryBox.Contains ordinaryStop)
    (pointStage : Nat) (later : stage ≤ pointStage) :
    normSq ((primitive.value.eval last - primitive.value.eval first) +
      (ordinary.value.eval ordinaryStop - ordinary.value.eval ordinaryStart)) ≤
      signedPullbackError primitive ordinary first last ordinaryStart ordinaryStop
        (coordinate.paidSlope.sample pointStage) (model.readingAt coordinate pointStage) (model.errorBound region) :=
  signed_pullback_pair_error_le primitive ordinary firstInside lastInside ordinaryStartInside ordinaryStopInside
    (coordinate.paidSlope.sample pointStage) (model.readingAt coordinate pointStage) (model.errorBound region)
    (model.errorAt region coordinate firstInside pointStage later)

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial
