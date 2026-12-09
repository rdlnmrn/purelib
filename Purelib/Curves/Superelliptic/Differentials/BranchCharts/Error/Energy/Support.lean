module

import Purelib.Curves.Superelliptic.Charts.Branch.Cap.PowerBound

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Error.Energy
import Purelib.Integration.Energy.AffineTriangle.PrimitiveBox
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Tactic.Ring

/-! # Spatial payment for the original branch primitive's signed triangle loss -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial.DensityPreparation

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian
open Basic.CanonicalCoefficients (CoefficientPolynomial)
open Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Energy
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Branches.Neighborhoods (Cap)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {original : Branches.Neighborhoods curve} {index : Fin curve.polynomial.natDegree}
  {rows : curve.RowPolynomials coefficients} {sourceCap : Cap original index} {floor : Nat}
  {allowance : Rational}

/-- The squared diagonal of the retained centered square is four times its squared radius bound. -/
private theorem diagonal_eq (cap : Cap original index) : cap.box.diagonalSq = 4 * cap.box.normSqBound := by
  rw [Box.diagonalSq_eq_original, cap.normSqBound_eq]
  change (cap.radius - -cap.radius) ^ 2 + (cap.radius - -cap.radius) ^ 2 = 4 * (2 * cap.radius ^ 2)
  ring1

/-- Select a smaller support paying any positive signed loss for one primitive face.

The primitive and its paid center model are already retained. The
existing cap refinement uses their fixed polynomial Lipschitz ceiling,
preserves the full original center and produces no new density model.
-/
public def prepareEnergySupport (paid : DensityPreparation rows sourceCap floor allowance)
    (primitive : DensePrimitive paid.model.polynomial paid.cap.box) (loss : Rational) (positive : 0 < loss) :
    (radius : Rational) ×
      {refined : paid.cap.Refinement radius //
        Bounds.Box.denseLipschitzBound primitive.value paid.cap.box * refined.val.box.diagonalSq ≤ loss} := by
  let slope := Bounds.Box.denseLipschitzBound primitive.value paid.cap.box
  let divisor := 4 * slope
  have slopePositive : 0 < slope := Bounds.Box.denseLipschitzBound_pos primitive.value paid.cap.box
  have positiveDivisor : 0 < divisor := Arithmetic.mul_pos_direct (by decide) slopePositive
  let quotient := loss / divisor
  have positiveQuotient : 0 < quotient := Field.div_pos_direct positive positiveDivisor
  let spatial := paid.cap.refineForSpatialBound quotient positiveQuotient
  let refined := spatial.2.val
  have budget : slope * refined.val.box.diagonalSq ≤ loss := by
    rw [diagonal_eq]
    calc
      _ = refined.val.box.normSqBound * divisor := by
        unfold divisor
        ring1
      _ ≤ quotient * divisor := Arithmetic.mul_le_mul_of_nonneg_right_direct spatial.2.property.1 positiveDivisor.le
      _ = loss := Data.Rat.Fraction.Field.div_mul_cancel_of_ne loss divisor positiveDivisor.ne'
  exact ⟨spatial.1, refined, budget⟩

/-- Read the same original ordered primitive values with the paid spatial signed loss.

The three actual parameters lie in the selected support. The original
density preparation supplies the larger box and the identical stored
primitive; no orientation of the sampled triangle is required.
-/
public theorem primitive_energy_lower_on_support (paid : DensityPreparation rows sourceCap floor allowance)
    (primitive : DensePrimitive paid.model.polynomial paid.cap.box) {loss radius : Rational}
    (support : paid.cap.Refinement radius)
    (budget : Bounds.Box.denseLipschitzBound primitive.value paid.cap.box * support.val.box.diagonalSq ≤ loss)
    {first second third : Canonical} (firstInside : support.val.box.Contains first)
    (secondInside : support.val.box.Contains second) (thirdInside : support.val.box.Contains third)
    {firstValue secondValue thirdValue : Canonical} (firstRead : firstValue = primitive.value.eval first)
    (secondRead : secondValue = primitive.value.eval second) (thirdRead : thirdValue = primitive.value.eval third) :
    -loss ≤ AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint firstValue)
      (Polygon.energyPrimitivePoint secondValue) (Polygon.energyPrimitivePoint thirdValue) := by
  let refines := Box.Refinement.StrictInterior.refines support.property.2.2.2
  have lower := AffineTriangle.polynomial_energy_lower_of_span primitive.value paid.cap.box
    (refines.contains firstInside) (refines.contains secondInside) (refines.contains thirdInside)
    (support.val.box.normSq_sub_le_diagonalSq secondInside firstInside)
    (support.val.box.normSq_sub_le_diagonalSq thirdInside firstInside)
  rw [firstRead, secondRead, thirdRead]
  exact (Arithmetic.neg_le_neg_direct budget).trans lower

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial.DensityPreparation
