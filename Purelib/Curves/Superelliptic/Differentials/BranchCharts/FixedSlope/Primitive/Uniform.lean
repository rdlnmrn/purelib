module

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.CornerValues
import Purelib.Curves.Superelliptic.Differentials.Polynomial.BranchDensity.Envelope
import Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients.Envelope.Antiderivative

/-! # A uniform primitive slope bound on the original fixed branch support -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport

open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients (Envelope)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {original : Neighborhoods curve} {index : Fin curve.polynomial.natDegree}
  {source : Cap original index} {higher : 1 < curve.polynomial.natDegree}
  {coefficients : GaussianVector curve.differentialDimension}

/-- One integral-polynomial Lipschitz ceiling on the actual fixed model and stated envelope.

The bound is fixed before choosing a normalized coefficient vector.
The anchor, finite model depth and antiderivative remain the original
ones used to fill the cap table.
-/
public def uniformPrimitiveLipschitzBound (support : FixedSlopeSupport source higher)
    (depth : Nat) (envelope : Box) : Rational :=
  (Curve.fixedSlopeDensityEnvelope support.anchor source.neighborhoods.sheetsPositive
    (2 * depth) depth).antiderivative.lipschitzBound envelope

/-- The common bound has the original positive unit floor. -/
public theorem uniformPrimitiveLipschitzBound_positive (support : FixedSlopeSupport source higher)
    (depth : Nat) (envelope : Box) : 0 < support.uniformPrimitiveLipschitzBound depth envelope :=
  Envelope.lipschitzBound_positive _ _

/-- Pay the exact retained model's own primitive slope on the same stated box. -/
public theorem prepareCornerPrimitive_lipschitzBound_le (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) (bounded : ∀ coordinate, normSq (coefficients coordinate) ≤ 2)
    (depth : Nat) (envelope : Box) :
    denseLipschitzBound (support.prepareCornerPrimitive rows depth).1.value envelope ≤
      support.uniformPrimitiveLipschitzBound depth envelope := by
  rw [support.prepareCornerPrimitive_primitive rows depth]
  exact (rows.fixedSlopeDensityEnvelope_fits bounded support.anchor source.neighborhoods.sheetsPositive
    (2 * depth) depth).antiderivative.lipschitzBound_le envelope

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport
