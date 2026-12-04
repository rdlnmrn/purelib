module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Incidence
public import Purelib.RationalFunctions.Curve.Canonical.Line.Projective
public import Purelib.Geometry.Triangles.BarycentricSquare.Segment
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.Ring.Normalization
import Purelib.Tactic.Ring

/-! # The rational curve of an original generated polygon square side -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (displacement scale)
open Purelib.Geometry.Triangles.Crossing
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Geometry.Triangles
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical.Line

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}

namespace SquareSide

/-- The original square side's rational curve reads the chart at the same directed native clock.

The endpoint weights are the actual chart normalizers at those
two native corners.
-/
@[expose] def curve (surface : triangles.Surface) (side : SquareSide triangles) : RationalCurve :=
  let first := surface.squarePoint side.1 side.nativeStart
  let last := surface.squarePoint side.1 side.nativeFinish
  projectiveSegment ⟨first.x, first.y⟩ ⟨last.x, last.y⟩
    (BarycentricSquare.normalizer side.nativeStart) (BarycentricSquare.normalizer side.nativeFinish)

set_option genInjectivity false in
/-- The original side curve and its two formal derivatives are retained together. -/
structure Jets (surface : triangles.Surface) (side : SquareSide triangles) where
  /-- The cached original weighted rational curve. -/
  curve : RationalCurve
  /-- This is the curve of the exact original chart occurrence. -/
  curve_eq : curve = side.curve surface
  /-- The derivative of the retained original curve. -/
  first : curve.Differential
  /-- The derivative of its retained tangent curve. -/
  second : first.tangentCurve.Differential

/-- Build and differentiate the original directed curve and its original tangent once. -/
def jets (surface : triangles.Surface) (side : SquareSide triangles) : side.Jets surface :=
  let curve := side.curve surface
  let first := RationalCurve.Differential.ofCurve curve
  ⟨curve, rfl, first, RationalCurve.Differential.ofCurve first.tangentCurve⟩

/-- The actual side normalizer stays positive on the original native clock. -/
theorem normalizer_positive (side : SquareSide triangles) (time : Rational)
    (low : 0 ≤ time) (high : time ≤ 1) :
    0 < (1 - time) * BarycentricSquare.normalizer side.nativeStart +
      time * BarycentricSquare.normalizer side.nativeFinish := by
  rw [← BarycentricSquare.normalizer_affine]
  exact (show (0 : Rational) < 1 by decide +kernel).trans_le
    (BarycentricSquare.map_denominator_bounds _ (side.nativePoint_mem time low high)).1

/-- The original projective curve is defined on the entire original native clock. -/
theorem curve_defined (surface : triangles.Surface) (side : SquareSide triangles) (time : Rational)
    (low : 0 ≤ time) (high : time ≤ 1) :
    (side.curve surface).denominatorAt time ≠ 0 :=
  projectiveSegment_defined _ _ _ _ time (side.normalizer_positive time low high).ne'

/-- The original quotient curve reads precisely the actual square-chart position. -/
theorem curve_point (surface : triangles.Surface) (side : SquareSide triangles) (time : Rational)
    (low : 0 ≤ time) (high : time ≤ 1) :
    (⟨((side.curve surface).point time).re, ((side.curve surface).point time).im⟩ : Point Rational) =
      side.point surface time := by
  unfold curve
  rw [projectiveSegment_point _ _ _ _ time (side.normalizer_positive time low high).ne']
  rw [surface.squarePoint_eq side.1 side.nativeStart side.nativeStart_mem,
    surface.squarePoint_eq side.1 side.nativeFinish side.nativeFinish_mem]
  exact (side.read surface (.ofMap (surface.squareMap side.1)) time low high).1.symm

/-- The retained derivative reads precisely the actual square-chart tangent. -/
theorem curve_tangent (surface : triangles.Surface) (side : SquareSide triangles)
    (differential : (side.curve surface).Differential)
    (expressions : RationalMap.Expressions (surface.squareMap side.1)) (time : Rational)
    (low : 0 ≤ time) (high : time ≤ 1) :
    (⟨(differential.tangent time).re, (differential.tangent time).im⟩ : Point Rational) =
      side.velocity expressions time := by
  have original := projectiveSegment_tangent _ _ _ _ time differential
    (side.normalizer_positive time low high).ne'
  apply (congrArg (fun value : Basic.Canonical => (⟨value.re, value.im⟩ : Point Rational)) original).trans
  rw [surface.squarePoint_eq side.1 side.nativeStart side.nativeStart_mem,
    surface.squarePoint_eq side.1 side.nativeFinish side.nativeFinish_mem]
  exact (side.read surface expressions time low high).2.symm

/-- The original physical acceleration stays parallel to the original tangent on this directed half-side. -/
theorem curve_acceleration_parallel (surface : triangles.Surface) (side : SquareSide triangles)
    (first : (side.curve surface).Differential) (second : first.tangentCurve.Differential)
    (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    let a := BarycentricSquare.normalizer side.nativeStart
    let b := BarycentricSquare.normalizer side.nativeFinish
    let normal := (1 - time) * a + time * b
    (⟨(second.tangent time).re, (second.tangent time).im⟩ : Point Rational) =
      scale (-(2 * (b - a)) / normal) ⟨(first.tangent time).re, (first.tangent time).im⟩ := by
  have original := projectiveSegment_acceleration_parallel _ _ _ _ time first second
    (side.normalizer_positive time low high).ne'
  apply (congrArg (fun value : Basic.Canonical => (⟨value.re, value.im⟩ : Point Rational)) original).trans
  apply Point.ext
  · rw [Basic.mul_re, Cast.ofCoordinate_re, Cast.ofCoordinate_im, zero_mul_direct]
    exact Purelib.Algebra.Ring.Normalization.sub_zero _
  · rw [Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im, zero_mul_direct]
    exact _root_.add_zero _

/-- The affine direction of the two original physical endpoints of this projective side. -/
@[expose] def direction (surface : triangles.Surface) (side : SquareSide triangles) : Point Rational :=
  displacement (surface.squarePoint side.1 side.nativeStart) (surface.squarePoint side.1 side.nativeFinish)

/-- The strictly forward relative speed of the original rational projective side clock. -/
@[expose] def clockFactor (side : SquareSide triangles) (time : Rational) : Rational :=
  let a := BarycentricSquare.normalizer side.nativeStart
  let b := BarycentricSquare.normalizer side.nativeFinish
  let normal := (1 - time) * a + time * b
  a * b / (normal * normal)

/-- A side's directed clock scales its fixed affine direction by a strictly positive rational. -/
theorem clockFactor_positive (side : SquareSide triangles) (time : Rational)
    (low : 0 ≤ time) (high : time ≤ 1) : 0 < side.clockFactor time := by
  let a := BarycentricSquare.normalizer side.nativeStart
  let b := BarycentricSquare.normalizer side.nativeFinish
  let normal := (1 - time) * a + time * b
  have one : (0 : Rational) < 1 := by decide +kernel
  have top : 0 < a * b := Arithmetic.mul_pos_direct
    (one.trans_le (BarycentricSquare.map_denominator_bounds _ side.nativeStart_mem).1)
    (one.trans_le (BarycentricSquare.map_denominator_bounds _ side.nativeFinish_mem).1)
  have q := side.normalizer_positive time low high
  exact Field.div_pos_direct top (Arithmetic.mul_pos_direct q q)

/-- The exact directed formal velocity is the positive clock factor times the original affine direction. -/
theorem velocity_direction (surface : triangles.Surface) (side : SquareSide triangles)
    (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    side.physicalVelocity surface time = scale (side.clockFactor time) (side.direction surface) := by
  let chart := RationalMap.Expressions.ofMap (surface.squareMap side.1)
  have source := (side.physicalVelocity_eq surface chart time low high).trans (side.read surface chart time low high).2
  unfold direction
  rw [surface.squarePoint_eq side.1 side.nativeStart side.nativeStart_mem,
    surface.squarePoint_eq side.1 side.nativeFinish side.nativeFinish_mem]
  exact source

/-- The original directed affine ray of a projective side does not vanish. -/
theorem direction_nonzero (surface : triangles.Surface) (side : SquareSide triangles) :
    side.direction surface ≠ ⟨0, 0⟩ := by
  intro zero
  let chart := RationalMap.Expressions.ofMap (surface.squareMap side.1)
  have t0 : (0 : Rational) ≤ 0 := by decide +kernel
  have t1 : (0 : Rational) ≤ 1 := by decide +kernel
  apply side.velocity_nonzero surface chart 0 t0 t1
  rw [← side.physicalVelocity_eq surface chart 0 t0 t1, side.velocity_direction surface 0 t0 t1, zero]
  exact Point.ext (mul_zero_direct _) (mul_zero_direct _)

namespace Jets

variable {surface : triangles.Surface} {side : SquareSide triangles}

/-- The retained curve's original unit clock has the actual chart's physical position. -/
theorem point (jets : side.Jets surface) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    Chain.point (jets.curve.point time) = side.physicalPoint surface time :=
  (congrArg (fun curve : RationalCurve => Chain.point (curve.point time)) jets.curve_eq).trans
    ((side.curve_point surface time low high).trans (side.physicalPoint_eq surface time low high).symm)

/-- The original curve starts at the same actual square-side point. -/
theorem point_start (jets : side.Jets surface) :
    Chain.point (jets.curve.point 0) = side.start surface := by
  have low : (0 : Rational) ≤ 0 := by decide +kernel
  have high : (0 : Rational) ≤ 1 := by decide +kernel
  have endpoint : side.nativePoint 0 = side.nativeStart := by
    apply Point.ext <;> dsimp only [nativePoint, Point.Affine.affineCombination] <;> ring1
  exact (jets.point 0 low high).trans
    ((side.physicalPoint_eq surface 0 low high).trans (congrArg (surface.squareMap side.1).eval endpoint))

/-- The original curve ends at the same actual square-side point. -/
theorem point_finish (jets : side.Jets surface) :
    Chain.point (jets.curve.point 1) = side.finish surface := by
  have low : (0 : Rational) ≤ 1 := by decide +kernel
  have high : (1 : Rational) ≤ 1 := by decide +kernel
  have endpoint : side.nativePoint 1 = side.nativeFinish := by
    apply Point.ext <;> dsimp only [nativePoint, Point.Affine.affineCombination] <;> ring1
  exact (jets.point 1 low high).trans
    ((side.physicalPoint_eq surface 1 low high).trans (congrArg (surface.squareMap side.1).eval endpoint))

/-- The derivative retained for this original curve reads the exact original chart tangent. -/
theorem tangent (jets : side.Jets surface) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    Chain.point (jets.first.tangent time) = side.physicalVelocity surface time := by
  obtain ⟨curve, same, first, second⟩ := jets
  cases same
  let expressions := RationalMap.Expressions.ofMap (surface.squareMap side.1)
  exact (side.curve_tangent surface first expressions time low high).trans
    (side.physicalVelocity_eq surface expressions time low high).symm

/-- The retained original tangent uses the original affine direction and its strictly positive speed. -/
theorem tangent_direction (jets : side.Jets surface) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    Chain.point (jets.first.tangent time) = scale (side.clockFactor time) (side.direction surface) :=
  (jets.tangent time low high).trans (side.velocity_direction surface time low high)

/-- The formal acceleration reads the exact original radial derivative of the fixed affine direction. -/
theorem acceleration_direction (jets : side.Jets surface) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    let a := BarycentricSquare.normalizer side.nativeStart
    let b := BarycentricSquare.normalizer side.nativeFinish
    let normal := (1 - time) * a + time * b
    Chain.point (jets.second.tangent time) =
      scale ((-(2 * (b - a)) / normal) * side.clockFactor time) (side.direction surface) := by
  obtain ⟨curve, same, first, second⟩ := jets
  cases same
  have acceleration := side.curve_acceleration_parallel surface first second time low high
  let original : side.Jets surface := ⟨side.curve surface, rfl, first, second⟩
  have tangent := original.tangent_direction time low high
  change Chain.point (first.tangent time) = _ at tangent
  dsimp only at acceleration ⊢
  change Chain.point (second.tangent time) = scale _ (Chain.point (first.tangent time)) at acceleration
  rw [acceleration, tangent, Point.Vector.scale_scale]

end Jets

end SquareSide

/-- Both actual projective half-sides match the original affine edge ray at the outer endpoints.

The two derivatives also coincide at the common physical midpoint, with
exactly one quarter of the same original affine ray. Thus the generated
midpoint does not introduce a new change of direction.
-/
theorem halfSide_velocities (surface : triangles.Surface) (corner : Corner triangles.mesh.triangulation) :
    let first := SquareSide.firstHalf corner
    let last := SquareSide.lastHalf corner
    let direction := displacement (Chain.point (triangles.mesh.coordinate corner.vertex))
      (Chain.point (triangles.mesh.coordinate corner.next.vertex))
    first.physicalVelocity surface 0 = direction ∧ last.physicalVelocity surface 1 = direction ∧
    first.physicalVelocity surface 1 = scale (1 / 4 : Rational) direction ∧
    last.physicalVelocity surface 0 = scale (1 / 4 : Rational) direction := by
  let first := SquareSide.firstHalf corner
  let last := SquareSide.lastHalf corner
  let start := Chain.point (triangles.mesh.coordinate corner.vertex)
  let finish := Chain.point (triangles.mesh.coordinate corner.next.vertex)
  let mid := Point.Affine.midpoint start finish
  have firstStart : first.start surface = start := surface.firstHalf_start corner
  have lastFinish : last.finish surface = finish := surface.lastHalf_finish corner
  have firstFinish : first.finish surface = mid := by
    change (SquareSide.ofCorner corner 0).finish surface = _
    rw [squareFinish_eq]
    exact (surface.squareStarts corner).2.1
  have lastStart : last.start surface = mid :=
    (surface.halfSides_join corner).trans firstFinish
  have coefficient (side : SquareSide triangles) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
      let a := BarycentricSquare.normalizer side.nativeStart
      let b := BarycentricSquare.normalizer side.nativeFinish
      let normal := (1 - time) * a + time * b
      side.physicalVelocity surface time =
        scale (a * b / (normal * normal)) (displacement (side.start surface) (side.finish surface)) :=
    let chart := RationalMap.Expressions.ofMap (surface.squareMap side.1)
    (side.physicalVelocity_eq surface chart time low high).trans (side.read surface chart time low high).2
  have a : BarycentricSquare.normalizer first.nativeStart = 1 := by
    change (1 : Rational) + 0 + 0 = 1
    decide +kernel
  have b : BarycentricSquare.normalizer first.nativeFinish = 2 := by
    change (1 : Rational) + 1 + 0 = 2
    decide +kernel
  have c : BarycentricSquare.normalizer last.nativeStart = 2 := by
    change (1 : Rational) + 0 + 1 = 2
    decide +kernel
  have d : BarycentricSquare.normalizer last.nativeFinish = 1 := by
    change (1 : Rational) + 0 + 0 = 1
    decide +kernel
  change first.physicalVelocity surface 0 = displacement start finish ∧
    last.physicalVelocity surface 1 = displacement start finish ∧
    first.physicalVelocity surface 1 = scale (1 / 4 : Rational) (displacement start finish) ∧
    last.physicalVelocity surface 0 = scale (1 / 4 : Rational) (displacement start finish)
  have first0 := coefficient first 0 (by decide) (by decide)
  have first1 := coefficient first 1 (by decide) (by decide)
  have last0 := coefficient last 0 (by decide) (by decide)
  have last1 := coefficient last 1 (by decide) (by decide)
  dsimp only at first0 first1 last0 last1
  rw [a, b, firstStart, firstFinish] at first0 first1
  rw [c, d, lastStart, lastFinish] at last0 last1
  have twice : scale 2 (displacement start mid) = displacement start finish ∧
      scale 2 (displacement mid finish) = displacement start finish := by
    have coordinate (left right : Rational) :
        2 * ((left + right) / 2 - left) = right - left ∧
          2 * (right - (left + right) / 2) = right - left := by
      have divides := div_mul_cancel_of_ne (left + right) 2 (by decide +kernel)
      refine ⟨?_, ?_⟩
      · calc
          _ = (left + right) / 2 * 2 - 2 * left := by ring1
          _ = _ := by rw [divides]; ring1
      · calc
          _ = 2 * right - (left + right) / 2 * 2 := by ring1
          _ = _ := by rw [divides]; ring1
    exact ⟨Point.ext (coordinate start.x finish.x).1 (coordinate start.y finish.y).1,
      Point.ext (coordinate start.x finish.x).2 (coordinate start.y finish.y).2⟩
  have quarter (vector : Point Rational) :
      scale (1 / 2 : Rational) vector = scale (1 / 4 : Rational) (scale 2 vector) := by
    have factor : (1 / 2 : Rational) = (1 / 4 : Rational) * 2 := by decide +kernel
    change scale (1 / 2 : Rational) vector = _
    rw [factor]
    apply Point.ext <;> dsimp only [scale] <;> ring1
  exact ⟨first0.trans twice.1, last1.trans twice.2,
    first1.trans ((quarter _).trans (congrArg (scale (1 / 4 : Rational)) twice.1)),
    last0.trans ((quarter _).trans (congrArg (scale (1 / 4 : Rational)) twice.2))⟩

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

end
