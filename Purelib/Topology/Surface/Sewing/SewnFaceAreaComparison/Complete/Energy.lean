module

public import Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison.Complete
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Tactic.Ring

/-! # Signed energy of the complete retained sewn boundary -/

namespace Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_mul_right)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Coordinates (im_sub_sq_le_basic_normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Gaussian
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (Coordinate)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)

/-- A squared error below the fourfold allowance squared pays the signed quarter reading.

The reference coordinate may have either sign. Positivity of the
allowance converts the squared comparison to a strict one-sided bound.
-/
public theorem quarter_lower_of_sub_sq {reference actual allowance : Coordinate}
    (positive : 0 < allowance) (close : (reference - actual) ^ 2 < (4 * allowance) ^ 2) :
    reference / 4 - allowance < actual / 4 := by
  have fourPositive : (0 : Coordinate) < 4 := by decide
  have scalePositive := Arithmetic.mul_pos_direct fourPositive positive
  have delta := Bounds.Square.lt_of_sq_lt_sq_of_nonneg scalePositive.le close
  have shifted := Arithmetic.add_lt_add_right_direct delta (actual - 4 * allowance)
  have referenceRead : reference - 4 * allowance =
      (reference - actual) + (actual - 4 * allowance) := by ring1
  have bound : reference - 4 * allowance < actual := referenceRead.trans_lt (shifted.trans_eq (by ring1))
  apply (Field.lt_div_iff_pos fourPositive).mpr
  have rescale : (reference / 4 - allowance) * 4 = reference - 4 * allowance := by
    calc
      _ = reference / 4 * 4 - allowance * 4 := by ring1
      _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ fourPositive.ne']; ring1
  exact rescale.trans_lt bound

namespace FaceAreaRequest

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {values : Fin faceCount → PrimitiveValues 3} {patch : SewnPatch faces}
  {magnitude allowance : Coordinate}

/-- A paid complete-face request loses less than its allocated signed energy on the sewn boundary.

The reference is the ordered signed energy of the original corner table.
The comparison uses the same stored boundary area and its original complete
contact bank, with both the norm and the quarter-area scale accounted for.
-/
public theorem boundary_quarterIm_lower_of_contactTotal
    (request : FaceAreaRequest patch.assembly magnitude ((4 * allowance) ^ 2))
    (sample : CachedSample patch values)
    (coverage : List.Perm patch.faceIndices (List.ofFn fun index : Fin faceCount => index))
    (bank : ContactBank patch.assembly)
    (bounded : ∀ source index, normSq (values source index - values source 0) ≤ magnitude)
    (paid : bank.totalMismatch values ≤ request.sewing.tolerance) (positive : 0 < allowance) :
    sumFin (fun source => (localTriangleArea (values source)).im / 4) - allowance <
      sample.boundaryArea.im / 4 := by
  let localValue (source : Fin faceCount) := localTriangleArea (values source)
  let reference := sumFin localValue
  let actual := sample.boundaryArea
  have close : normSq (actual - reference) < (4 * allowance) ^ 2 :=
    request.boundary_accurate_of_contactTotal sample coverage bank bounded paid
  have square : (reference.im - actual.im) ^ 2 < (4 * allowance) ^ 2 :=
    (show (reference.im - actual.im) ^ 2 = (actual.im - reference.im) ^ 2 by ring1).trans_lt
      ((im_sub_sq_le_basic_normSq actual reference).trans_lt close)
  have sumRead : sumFin (fun source => (localValue source).im / 4) = reference.im / 4 := by
    change sumFin (fun source => (localValue source).im / 4) = (sumFin localValue).im / 4
    rw [Energy.sumFin_im]
    exact sumFin_mul_right _ _
  change sumFin (fun source => (localValue source).im / 4) - allowance < actual.im / 4
  rw [sumRead]
  exact quarter_lower_of_sub_sq positive square

end FaceAreaRequest
end Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison
