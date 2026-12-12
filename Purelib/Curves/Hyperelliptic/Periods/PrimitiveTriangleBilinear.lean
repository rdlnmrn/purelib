module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Geometry.EvaluationLower

public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.Determinant
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

@[expose] public section

/-! Two-differential wedge bounds for the actual shared primitive basis.
Both affine parts use the same coordinate increments and operational root;
their determinant cancels exactly. Every remaining term contains an actual
primitive approximation error. -/

namespace Purelib.Curves.Hyperelliptic.Periods.PrimitiveTriangleBilinear

open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.Determinant

open Purelib.Data in
/-- The canonical Gaussian rational scalar type. -/
private abbrev Gaussian := Gaussian.Basic.Canonical
open _root_.Purelib.Curves.Hyperelliptic.Integration (PrimitiveBasis)
open _root_.Purelib.Curves.Hyperelliptic.Integration.PrimitiveBasis (Coefficients)
open Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.Approximation.InverseRootPolynomial (Coordinate Gaussian Polynomial Box half correction
  residualStep correction_residual residualStep_contracts Model)

open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationCoercivity (coefficientNormSq)
open Purelib.Topology.Polygon.Stokes (triangleWedgeArea)
open Purelib.Data.Gaussian.Basic (Canonical)

namespace PrimitiveTriangleBudget

variable {polynomial : Polynomial} {siteCount index count : Nat}
  {patch : ContinuedNeighborhood polynomial siteCount} {basis : PrimitiveBasis patch index count}
  {first second third : Canonical}

open Purelib.Curves.Hyperelliptic in
/-- Compute the wedge-error scale from the four retained affine and error scales. -/
def bilinearSquare (budget : Readings.PrimitiveTriangleEnergy.PrimitiveTriangleBudget basis first second third) :
  Coordinate :=
  16 * (budget.firstAffine * budget.secondError + budget.secondAffine * budget.firstError +
    budget.firstError * budget.secondError)

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
open Purelib.Polynomial in
/-- Bound the wedge of two actual primitive combinations on one triangle.

Both combinations use the same coordinate increments and operational root. Their coefficient squared norms factor out,
and the remaining bound uses only cached affine and increment-error scales. -/
theorem bilinear_bound (budget : Readings.PrimitiveTriangleEnergy.PrimitiveTriangleBudget basis first second third)
    (left right : Coefficients count)
    (firstInside : patch.box.Contains first) (secondInside : patch.box.Contains second) (thirdInside :
      patch.box.Contains third)
    (sample : ContinuedNeighborhood.Point patch first) {root : Canonical}
    (possible : sample.certificate.value.name.process.Possible (sample.readingState index) root) :
    normSq (triangleWedgeArea
      ⟨basis.value left first, basis.value right first⟩
      ⟨basis.value left second, basis.value right second⟩
      ⟨basis.value left third, basis.value right third⟩) ≤
      coefficientNormSq left * coefficientNormSq right *
        bilinearSquare budget := by
  have affine (coefficients : Coefficients count) (point : Canonical) :
      normSq (((Geometry.EvaluationLower.coefficientPolynomial coefficients).eval first / root) * (point - first)) ≤
        coefficientNormSq coefficients * (basis.coefficientScale * normSq (point - first)) := by
    rw [normSq_mul]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (basis.operational_coefficient_bound coefficients firstInside sample (sample.readingState index) possible)
      (normSq_nonneg _)).trans_eq (by ring1)
  unfold triangleWedgeArea bilinearSquare
  apply bilinearDeterminant_bound
    ((Geometry.EvaluationLower.coefficientPolynomial left).eval first / root)
    ((Geometry.EvaluationLower.coefficientPolynomial right).eval first / root) (second - first) (third - first)
  · rw [budget.firstAffine_eq]; exact affine left second
  · rw [budget.secondAffine_eq]; exact affine left third
  · rw [budget.firstAffine_eq]; exact affine right second
  · rw [budget.secondAffine_eq]; exact affine right third
  · rw [budget.firstError_eq]
    exact basis.operational_increment_bound left firstInside secondInside sample possible
  · rw [budget.secondError_eq]
    exact basis.operational_increment_bound left firstInside thirdInside sample possible
  · rw [budget.firstError_eq]
    exact basis.operational_increment_bound right firstInside secondInside sample possible
  · rw [budget.secondError_eq]
    exact basis.operational_increment_bound right firstInside thirdInside sample possible

end PrimitiveTriangleBudget
end Purelib.Curves.Hyperelliptic.Periods.PrimitiveTriangleBilinear
