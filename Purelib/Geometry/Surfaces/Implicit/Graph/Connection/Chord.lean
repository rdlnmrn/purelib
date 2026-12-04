module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Slope
public import Purelib.RationalFunctions.Multivariate.Bounds.Affine
public import Purelib.Geometry.Plane.Point.Determinant
-- The first-axis slope form has a literal zero second coefficient.
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Vector.Basic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Tactic.Ring

/-! # Symmetric endpoint readings of the first-axis slope form -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.RationalForm.Green (curlAt)
open Purelib.Geometry.Rational (Box)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The same two endpoint tags and signed displacement read a directed first-axis chord. -/
@[expose] public def chordSlice (time : Rational) (first last : Point Rational) : Rational :=
  let coefficient := (slice time).get 0
  (last.x - first.x) * ((coefficient.eval first.environment + coefficient.eval last.environment) / 2)

/-- Read the directed width and symmetric endpoint mean of the original coefficient. -/
public theorem chordSlice_read (time : Rational) (first last : Point Rational) :
    chordSlice time first last =
      (last.x - first.x) * ((((slice time).get 0).eval first.environment +
        ((slice time).get 0).eval last.environment) / 2) := (rfl)

/-- Reversing an exact slope chord preserves its tags and negates the reading. -/
public theorem chordSlice_reverse (time : Rational) (first last : Point Rational) :
    chordSlice time last first = -chordSlice time first last := by
  unfold chordSlice
  simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The original three oriented slope chords, including degenerate signed triangles. -/
@[expose] public def triangleBoundarySlice (time : Rational) (anchor first last : Point Rational) : Rational :=
  chordSlice time anchor first + chordSlice time first last + chordSlice time last anchor

/-- The signed chord area reads the two original ordered displacements from one shared anchor. -/
@[expose] public def signedTriangleArea (anchor first last : Point Rational) : Rational :=
  positionDeterminant (Point.Vector.displacement anchor first) (Point.Vector.displacement anchor last) / 2

/-- Only the original horizontal chord displacements weight first-axis coefficient errors. -/
public def horizontalPerimeter (anchor first last : Point Rational) : Rational :=
  Fraction.abs (first.x - anchor.x) + Fraction.abs (last.x - first.x) + Fraction.abs (anchor.x - last.x)

/-- The scoped affine residual bound of the original slope coefficient uses its uniform denominator floor. -/
public def triangleAffineAllowance (time : Rational) (inner outer : Box)
    (anchor first last : Point Rational) : Rational :=
  horizontalPerimeter anchor first last *
    (((slice time).get 0).affineResidualScale outer (1 / 4) * inner.diagonalSq)

/-- The same three sampled coefficient residuals give the local spatial fee.

The bound uses their greatest magnitude multiplied by the exact
horizontal perimeter. It needs no prior slope-box search.
-/
public def triangleSpatialAllowance (time : Rational) (anchor first last : Point Rational) : Rational :=
  let residual := ((slice time).get 0).affineResidual anchor
  horizontalPerimeter anchor first last *
    max (Fraction.abs (residual anchor)) (max (Fraction.abs (residual first)) (Fraction.abs (residual last)))

/-- The first-axis slope curl is the negative vertical partial of its one nonzero coefficient. -/
private theorem sliceCurl_firstPartial (time : Rational) (point : Point Rational) :
    sliceCurl point time = -(((slice time).get 0).derivative 1).eval point.environment := by
  have zero : (slice time).get 1 = RationalFunction.constant 0 := by
    unfold slice
    rw [vectorOfFn_apply, ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0)]
  rw [← sliceCurl_eq point time]
  change (((slice time).get 1).derivative 0).eval point.environment - _ = _
  rw [zero, RationalFunction.derivative_eval_constant]
  ring1

/-- An exact affine coefficient's endpoint reading is its signed constant curl times the triangle area. -/
private theorem triangle_residual (time : Rational) (anchor first last : Point Rational) :
    let residual := ((slice time).get 0).affineResidual anchor
    triangleBoundarySlice time anchor first last - sliceCurl anchor time * signedTriangleArea anchor first last =
      (first.x - anchor.x) * ((residual anchor + residual first) / 2) +
      (last.x - first.x) * ((residual first + residual last) / 2) +
      (anchor.x - last.x) * ((residual last + residual anchor) / 2) := by
  dsimp only [triangleBoundarySlice, chordSlice, signedTriangleArea, Point.Vector.displacement, positionDeterminant,
    RationalFunction.affineResidual]
  rw [sliceCurl_firstPartial]
  simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct]
  -- The constant and horizontal affine terms telescope, and the remaining vertical term is the signed area.
  ring1

/-- A signed edge envelope multiplies its exact horizontal width by the common affine residual bound. -/
private theorem edge_residual_le {first last bound width : Rational}
    (firstPaid : Fraction.abs first ≤ bound) (lastPaid : Fraction.abs last ≤ bound) :
    Fraction.abs (width * ((first + last) / 2)) ≤ Fraction.abs width * bound := by
  have halfPositive : (0 : Rational) < 2 := by decide +kernel
  have halfNonnegative := (Field.inv_pos_direct halfPositive).le
  rw [Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_mul_direct, abs_of_nonnegative halfNonnegative]
  apply Arithmetic.mul_le_mul_of_nonneg_left_direct _ (Arithmetic.abs_nonneg_direct width)
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct
    ((abs_add_le_direct first last).trans (Arithmetic.add_le_add_direct firstPaid lastPaid)) halfNonnegative).trans_eq
      (by
        calc
          _ = bound * ((2 : Rational) * (2 : Rational)⁻¹) := by ring1
          _ = _ := by rw [Fraction.Field.mul_inv_cancel _ halfPositive.ne', Fraction.Field.mul_one_direct])

/-- The original slope curl times signed area and the exact three chord tags have a bounded difference.

The affine coefficient is integrated exactly by symmetric endpoint
sampling. The numerical remainder uses the same three actual tags.
The identity treats signed or collapsed triangles uniformly.
-/
public theorem triangleBoundarySlice_sub_exterior_le (time : Rational) (anchor first last : Point Rational) :
    Fraction.abs (triangleBoundarySlice time anchor first last -
      sliceCurl anchor time * signedTriangleArea anchor first last) ≤
        triangleSpatialAllowance time anchor first last := by
  let residual := ((slice time).get 0).affineResidual anchor
  let bound := max (Fraction.abs (residual anchor)) (max (Fraction.abs (residual first)) (Fraction.abs (residual last)))
  have anchorPaid : Fraction.abs (residual anchor) ≤ bound := Basic.le_max_left _ _
  have firstPaid : Fraction.abs (residual first) ≤ bound := (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
  have lastPaid : Fraction.abs (residual last) ≤ bound := (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)
  rw [triangle_residual]
  have a := edge_residual_le (width := first.x - anchor.x) anchorPaid firstPaid
  have b := edge_residual_le (width := last.x - first.x) firstPaid lastPaid
  have c := edge_residual_le (width := anchor.x - last.x) lastPaid anchorPaid
  exact ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct a b)) c)).trans_eq
      (by unfold triangleSpatialAllowance horizontalPerimeter bound; ring1)

/-- The measured fee also has the a priori affine-remainder bound on the same three tags.

The outer box controls the rational coefficient scale. The inner box
controls both the squared tag displacement and the horizontal widths.
The fee therefore shrinks cubically when transverse slope gaps contract.
-/
public theorem triangleSpatialAllowance_le_affine (time : Rational) {inner outer : Box}
    (refines : inner.Refines outer) (anchor first last : Point Rational)
    (anchorInside : inner.Contains ⟨anchor.x, anchor.y⟩) (firstInside : inner.Contains ⟨first.x, first.y⟩)
    (lastInside : inner.Contains ⟨last.x, last.y⟩) :
    triangleSpatialAllowance time anchor first last ≤ triangleAffineAllowance time inner outer anchor first last := by
  let coefficient := (slice time).get 0
  let bound := coefficient.affineResidualScale outer (1 / 4) * inner.diagonalSq
  let residual := coefficient.affineResidual anchor
  have lower (point : Point Rational) (_ : outer.Contains ⟨point.x, point.y⟩) :
      (1 / 4 : Rational) ≤ coefficient.denominator.eval point.environment ^ 2 := by
    have floor := slice_denominator_floor time point 0
    exact (by decide +kernel : (1 / 4 : Rational) = (1 / 2 : Rational) ^ 2).trans_le
      (Arithmetic.pow_le_pow_direct (by decide +kernel) floor 2)
  have pays (point : Point Rational) (inside : inner.Contains ⟨point.x, point.y⟩) :
      Fraction.abs (residual point) ≤ bound :=
    coefficient.affineResidual_abs_le_of_refines refines anchor point anchorInside inside (1 / 4)
      (by decide +kernel) lower
  have nonnegative : 0 ≤ horizontalPerimeter anchor first last :=
    (show (0 : Rational) = (0 + 0) + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (Arithmetic.abs_nonneg_direct _)
        (Arithmetic.abs_nonneg_direct _)) (Arithmetic.abs_nonneg_direct _))
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Basic.max_le (pays anchor anchorInside) (Basic.max_le (pays first firstInside) (pays last lastInside))) nonnegative

end Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection
