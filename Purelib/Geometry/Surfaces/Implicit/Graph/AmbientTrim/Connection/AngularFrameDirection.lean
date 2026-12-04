module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrame
public import Purelib.LinearAlgebra.Coordinates2.Matrix.Interpolation
import Purelib.Geometry.Plane.Metric.Turning.Period.Corner
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Ports
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # The calibrated level direction and its identity interpolation -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_sq_direct)
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (PeriodFrame)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The physical graph's calibrated first-axis frame at the actual parameter tag. -/
@[expose] public def graphCalibratedFrame (height : Sparse Rational 2) (grid : Quadrature)
    (tag : Canonical) : Matrix Rational :=
  let form := (polynomialMetric height).formAt ⟨tag.re, tag.im⟩
  ⟨form.matrix.a, form.matrix.b, 0, grid.density form.determinant / grid.read 1⟩

/-- Move the actual level direction through the positive triangular frame interpolation. -/
@[expose] public def contactFrameInterpolation (level height : Sparse Rational 2) (grid : Quadrature)
    (tag : Canonical) (time : Rational) : Point Rational :=
  Point.Vector.transform ((graphCalibratedFrame height grid tag).identityInterpolation time)
    (levelVelocity level ⟨tag.re, tag.im⟩)

/-- The initial frame direction is the literal raw tangent from the original clip. -/
public theorem contactFrameInterpolation_zero (level height : Sparse Rational 2) (grid : Quadrature) (tag : Canonical) :
    contactFrameInterpolation level height grid tag 0 =
      ⟨(clipTangent level tag).re, (clipTangent level tag).im⟩ := by
  unfold contactFrameInterpolation
  rw [Matrix.identityInterpolation_zero, Point.Vector.transform_identity, levelVelocity_eq_clipTangent]

/-- The calibrated endpoint is the position used by the moving-frame angular rate. -/
public theorem contactFrameInterpolation_one (level height : Sparse Rational 2) (grid : Quadrature) (tag : Canonical) :
    let image := contactFrameInterpolation level height grid tag 1
    (contactFrameJet level height grid tag).1 = (⟨image.x, image.y⟩ : Pair Rational 1) := by
  unfold contactFrameInterpolation
  dsimp only
  rw [contactFrameJet_direction, Matrix.identityInterpolation_one, Gram.calibratedDirection_axis]
  apply Pair.ext
  · rfl
  · dsimp only [graphCalibratedFrame, Point.Vector.transform]
    ring1

/-- Equal original port keys give the same frame direction and product-rule variation. -/
public theorem contactFrameJet_port_eq {level : Sparse Rational 2} {firstBox lastBox : Box}
    (first : ContactPort level firstBox) (last : ContactPort level lastBox) (same : first.key = last.key)
    (height : Sparse Rational 2) (grid : Quadrature) :
    contactFrameJet level height grid first.tag = contactFrameJet level height grid last.tag :=
  congrArg (contactFrameJet level height grid) (first.tag_eq_of_key_eq last same)

/-- The same tag determines the interpolated ray on both sides of each exact port. -/
public theorem contactFrameInterpolation_port_eq {level : Sparse Rational 2} {firstBox lastBox : Box}
    (first : ContactPort level firstBox) (last : ContactPort level lastBox) (same : first.key = last.key)
    (height : Sparse Rational 2) (grid : Quadrature) (time : Rational) :
    contactFrameInterpolation level height grid first.tag time =
      contactFrameInterpolation level height grid last.tag time :=
  congrArg (fun tag => contactFrameInterpolation level height grid tag time) (first.tag_eq_of_key_eq last same)

/-- The magnitude of an original height derivative's sparse enclosure on its box. -/
private def slopeMagnitude (height : Sparse Rational 2) (box : Box) (axis : Fin 2) : Rational :=
  ((height.derivative axis).enclose (clipCoordinates box)).magnitude

/-- Every original tag's height derivative stays inside its physical initial enclosure. -/
private theorem slopeMagnitude_le (height : Sparse Rational 2) (box : Box) (axis : Fin 2)
    (tag : Canonical) (inside : box.Contains tag) :
    Fraction.abs (clipValue (height.derivative axis) tag) ≤ slopeMagnitude height box axis :=
  Bounds.abs_le_magnitude
    ((height.derivative axis).eval_mem_enclose _ _ (clipCoordinates_mem inside))

/-- A common rational image floor for the original box, calibrated frame, and native squared floor.

The two original height slopes bound the determinant and mixed entry.
The same positive lower diagonal works at every period depth and
throughout the parameter of the frame interpolation.
-/
public def graphCalibratedFrameFloor (height : Sparse Rational 2) (box : Box) (nativeFloor : Rational)
    (positive : 0 < nativeFloor) :
    {floor : Rational // 0 < floor ∧
      ∀ grid : Quadrature, ∀ tag : Canonical, box.Contains tag → ∀ direction : Point Rational,
        nativeFloor ≤ direction.x ^ 2 + direction.y ^ 2 → ∀ time : Rational, 0 ≤ time → time ≤ 1 →
        let image := Point.Vector.transform
          ((graphCalibratedFrame height grid tag).identityInterpolation time) direction
        floor ≤ image.x ^ 2 + image.y ^ 2} := by
  let sx := slopeMagnitude height box 0
  let sy := slopeMagnitude height box 1
  let upper := 1 + sx ^ 2 + sy ^ 2
  have upperBound : 1 ≤ upper :=
    (show (1 : Rational) = 1 + 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct sx))
        (Arithmetic.sq_nonneg_direct sy))
  let domain : Bounds := ⟨1, upper, upperBound⟩
  let scaleFloor := PeriodFrame.calibratedScaleFloor domain
  let mixed := sx ^ 2 * sy ^ 2
  let divisor := 2 * scaleFloor ^ 2 + 2 * mixed + 1
  let floor := scaleFloor ^ 2 * nativeFloor / divisor
  have one : domain.Contains 1 := ⟨le_rfl, upperBound⟩
  have onePositive : (0 : Rational) < 1 := by decide +kernel
  have floorPositive : 0 < scaleFloor :=
    (PeriodFrame.calibratedScale_bounds (Quadrature.build 0) domain onePositive one one).1
  have mixedNonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.sq_nonneg_direct sx) (Arithmetic.sq_nonneg_direct sy)
  have divisorPositive : 0 < divisor := by
    apply Arithmetic.add_pos_of_nonneg_of_pos_direct _ (show (0 : Rational) < 1 by decide +kernel)
    exact (show (0 : Rational) = 0 + 0 by ring1).trans_le (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct scaleFloor))
      (Arithmetic.mul_nonneg_direct (by decide +kernel) mixedNonnegative))
  refine ⟨floor, Field.div_pos_direct (Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct floorPositive 2)
    positive) divisorPositive, ?_⟩
  intro grid tag inside direction native time lower hi
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let form := (polynomialMetric height).formAt point
  let slope := polynomialSlope height point
  let matrix := graphCalibratedFrame height grid tag
  have x : slope.x ^ 2 ≤ sx ^ 2 := by
    have actual := slopeMagnitude_le height box 0 tag inside
    change Fraction.abs slope.x ≤ sx at actual
    rw [← abs_sq_direct]
    exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) actual 2
  have y : slope.y ^ 2 ≤ sy ^ 2 := by
    have actual := slopeMagnitude_le height box 1 tag inside
    change Fraction.abs slope.y ≤ sy at actual
    rw [← abs_sq_direct]
    exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) actual 2
  have formRead : form = gram slope := polynomialMetric_formAt height point
  have determinant : domain.Contains form.determinant := by
    rw [formRead]
    refine ⟨gram_determinant_floor slope, ?_⟩
    rw [gram_determinant]
    exact Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct le_rfl x) y
  have a : 1 ≤ matrix.a := by
    change 1 ≤ form.matrix.a
    rw [formRead, gram, Gram.ofCoefficients_matrix]
    dsimp only [tangentX, Vector3.dot]
    apply (show (1 : Rational) = 1 + 0 by ring1).trans_le
    have square := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) (Arithmetic.sq_nonneg_direct slope.x)
    exact square.trans_eq (by ring1)
  have b : matrix.b ^ 2 ≤ mixed := by
    change form.matrix.b ^ 2 ≤ mixed
    rw [formRead, gram, Gram.ofCoefficients_matrix]
    dsimp only [tangentX, tangentY, Vector3.dot]
    have cross : (1 * 0 + 0 * 1 + slope.x * slope.y) ^ 2 = slope.x ^ 2 * slope.y ^ 2 := by ring1
    rw [cross]
    exact Arithmetic.mul_le_mul_direct x y (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _)
  have d : scaleFloor ≤ matrix.d :=
    (PeriodFrame.calibratedScale_bounds grid domain onePositive one determinant).2.1
  have identityD := (PeriodFrame.calibratedScale_bounds grid domain onePositive one one).2.1
  change scaleFloor ≤ grid.density 1 / grid.read 1 at identityD
  unfold Quadrature.density at identityD
  have qPositive := (show (0 : Rational) < 1 by decide +kernel).trans_le grid.one_le_read_one
  rw [Fraction.Field.one_mul, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.mul_inv_cancel _ qPositive.ne']
    at identityD
  have paid := Matrix.identityInterpolation_triangular_normSq_lower matrix direction time 1 scaleFloor mixed
    nativeFloor ⟨lower, hi⟩ onePositive floorPositive le_rfl identityD a d
    (by unfold matrix graphCalibratedFrame; rfl) b native
  dsimp only at paid
  rw [show (1 : Rational) ^ 2 = 1 by decide +kernel, Fraction.Field.one_mul] at paid
  exact paid

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {depth : Nat}

/-- Squaring the active signed tangent component pays a lower bound for the original direction's squared length. -/
public theorem contactTangentComponent_sq_le (piece : ContactPiece cell depth) (direction : Canonical) :
    contactTangentComponent piece direction ^ 2 ≤ direction.re ^ 2 + direction.im ^ 2 := by
  have real : direction.re ^ 2 ≤ direction.re ^ 2 + direction.im ^ 2 :=
    (show direction.re ^ 2 = direction.re ^ 2 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct _))
  have imaginary : direction.im ^ 2 ≤ direction.re ^ 2 + direction.im ^ 2 :=
    (show direction.im ^ 2 = 0 + direction.im ^ 2 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) le_rfl)
  unfold contactTangentComponent
  dsimp only
  generalize (piece.port false).axis = axis
  generalize (piece.port false).rising = rising
  cases axis <;> cases rising
  · exact (show (-direction.im) ^ 2 = direction.im ^ 2 by ring1).trans_le imaginary
  · exact imaginary
  · exact real
  · exact (show (-direction.re) ^ 2 = direction.re ^ 2 by ring1).trans_le real

/-- One original directed leaf supplies a positive interpolation floor for every actual contact sample.

The retained signed derivative bounds the native tangent. The same
physical box and selected metric bound all frames, independently of the
rational period and interpolation depths.
-/
public def contactFrameInterpolationFloor (piece : ContactPiece cell depth) (height : Sparse Rational 2) :
    {floor : Rational // 0 < floor ∧
      ∀ grid : Quadrature, ∀ tag : Canonical, cell.sample.box.Contains tag → ∀ time : Rational,
        0 ≤ time → time ≤ 1 →
        let image := contactFrameInterpolation level height grid tag time
        floor ≤ image.x ^ 2 + image.y ^ 2} := by
  let minimum := (piece.portDerivativeRange false).lower
  have positive : 0 < minimum := piece.port_regular false
  let floor := graphCalibratedFrameFloor height cell.sample.box (minimum ^ 2) (Arithmetic.pow_pos_direct positive 2)
  refine ⟨floor.val, floor.property.1, ?_⟩
  intro grid tag inside time low hi
  let direction := levelVelocity level ⟨tag.re, tag.im⟩
  have original : minimum ≤ contactTangentComponent piece (clipTangent level tag) :=
    (piece.port_derivative_inside false inside).1.trans_eq (contactTangentComponent_eq_clockSpeed piece tag).symm
  have squared := Arithmetic.pow_le_pow_direct positive.le original 2
  have native : minimum ^ 2 ≤ direction.x ^ 2 + direction.y ^ 2 := by
    unfold direction
    rw [levelVelocity_eq_clipTangent]
    exact squared.trans (contactTangentComponent_sq_le piece _)
  exact floor.property.2 grid tag inside direction native time low hi

/-- Every actual original tangent sample stays nonzero throughout its calibrated frame interpolation. -/
public theorem contactFrameInterpolation_ne_zero (piece : ContactPiece cell depth) (height : Sparse Rational 2)
    (grid : Quadrature) (tag : Canonical) (inside : cell.sample.box.Contains tag)
    (time : Rational) (low : 0 ≤ time) (hi : time ≤ 1) :
    contactFrameInterpolation level height grid tag time ≠ (⟨0, 0⟩ : Point Rational) := by
  let floor := contactFrameInterpolationFloor piece height
  have paid := floor.property.2 grid tag inside time low hi
  dsimp only at paid
  intro zero
  rw [zero, show (0 : Rational) ^ 2 + 0 ^ 2 = 0 by decide +kernel] at paid
  exact (floor.property.1.trans_le paid).false

end Purelib.Geometry.Surfaces.Implicit.Graph
