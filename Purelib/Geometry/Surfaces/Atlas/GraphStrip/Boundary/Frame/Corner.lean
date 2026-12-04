module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame
public import Purelib.Geometry.Plane.Metric.Turning
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Jet
import Purelib.Geometry.Rational.Plane.Turn.Differential.VariableParameter
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Data.Rat.Bounds.Abs
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Stationary metric turning at an original graph-strip corner -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Rational.Plane
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {strip : GraphStrip} {geometry : Boundary.Bank strip} {side : Index}

/-- The fixed metric triangular coordinates with their original determinant parameter. -/
private def cornerCoordinates (form : Gram Rational) (vector : Point Rational) : Pair Rational form.determinant :=
  ⟨form.matrix.a * vector.x + form.matrix.b * vector.y, vector.y⟩

/-- The weight multiplies the fixed-determinant turning coefficient of the original corner direction.

The original adjacent tangent interpolation supplies both direction and tangent.
The Gram form and its scalar weight are sampled once at the shared vertex.
-/
public def weightedCornerCoefficient (metric : Field) (corner : Prepared (cornerCurve geometry side) 0 1)
    (weight : Rational → Rational) (time : Rational) : Rational :=
  let vertex := (Boundary.image strip side).eval ⟨1, 0⟩
  let form := metric.formAt vertex
  weight form.determinant *
    Turn.Differential.eta (cornerCoordinates form (corner.chartPoint time))
      (cornerCoordinates form (corner.chartTangent time))

/-- The retained corner coordinate formula is the original metric turn from the horizontal unit ray. -/
private theorem cornerCoordinates_eq_turn (form : Gram Rational) (vector : Point Rational) :
    cornerCoordinates form vector = form.turn ⟨1, 0⟩ vector := by
  apply Pair.ext <;>
    dsimp only [cornerCoordinates, Gram.turn, Gram.pairing, Point.Determinant.positionDeterminant] <;>
    ring1

/-- The original weighted graph-strip corner is the fixed Gram turning form on its retained direction clock.

The same endpoint supplies the form and the weight. The denominator and
signed numerator come from the exact original direction and its tangent.
-/
public theorem weightedCornerCoefficient_eq_turningForm (metric : Field)
    (corner : Prepared (cornerCurve geometry side) 0 1) (weight : Rational → Rational)
    (positive : (metric.formAt ((Boundary.image strip side).eval ⟨1, 0⟩)).Positive) (time : Rational) :
    let form := metric.formAt ((Boundary.image strip side).eval ⟨1, 0⟩)
    weightedCornerCoefficient metric corner weight time =
      weight form.determinant * form.turningForm (corner.chartPoint time) (corner.chartTangent time) := by
  let form := metric.formAt ((Boundary.image strip side).eval ⟨1, 0⟩)
  change weight form.determinant * Turn.Differential.eta (cornerCoordinates form (corner.chartPoint time))
    (cornerCoordinates form (corner.chartTangent time)) = _
  rw [cornerCoordinates_eq_turn, cornerCoordinates_eq_turn,
    ← form.turningForm_eq_eta positive ⟨1, 0⟩ _ _ (by decide +kernel)]

/-- A weight's value at the fixed original vertex determines its entire corner coefficient. -/
public theorem weightedCornerCoefficient_congr (metric : Field)
    (corner : Prepared (cornerCurve geometry side) 0 1) {first last : Rational → Rational}
    (same : first (metric.formAt ((Boundary.image strip side).eval ⟨1, 0⟩)).determinant =
      last (metric.formAt ((Boundary.image strip side).eval ⟨1, 0⟩)).determinant) (time : Rational) :
    weightedCornerCoefficient metric corner first time = weightedCornerCoefficient metric corner last time := by
  dsimp only [weightedCornerCoefficient]
  rw [same]

/-- Dividing the vertex weight divides its actual signed corner coefficient by the same scalar. -/
public theorem weightedCornerCoefficient_div (metric : Field)
    (corner : Prepared (cornerCurve geometry side) 0 1)
    (weight : Rational → Rational) (divisor time : Rational) :
    weightedCornerCoefficient metric corner (fun value => weight value / divisor) time =
      weightedCornerCoefficient metric corner weight time / divisor := by
  dsimp only [weightedCornerCoefficient]
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Read an endpoint ray in the fixed triangular frame at its original corner vertex. -/
private def framedRay (form : Gram Rational) (scale : Rational) (ray : Canonical) : Point Rational :=
  let coordinates := cornerCoordinates form ⟨ray.re, ray.im⟩
  ⟨coordinates.re, scale * coordinates.im⟩

/-- The original corner rays give one rational norm floor at a supplied fixed vertical scale. -/
public def cornerNormFloorAtScale (metric : Field) (scale : Rational) (geometry : Boundary.Bank strip)
    (side : Index) : Rational :=
  let vertex := (Boundary.image strip side).eval ⟨1, 0⟩
  let form := metric.formAt vertex
  let first := framedRay form scale ((geometry.get side).differential.tangent 1)
  let last := framedRay form scale ((geometry.get (next side)).differential.tangent 0)
  Point.Vector.affineNormSqFloor first last

/-- The actual admitted coframe maps the positive original corner determinant to a positive one. -/
public theorem cornerNormFloorAtScale_positive (metric : Field) (scale : Rational)
    (geometry : Boundary.Bank strip) (regular : strip.Regular)
    (proper : strip.horizontal.lower < strip.horizontal.upper) (expressions : RationalMap.Expressions strip.forward)
    (side : Index) (admitted : metric.Admitted ((Boundary.image strip side).eval ⟨1, 0⟩))
    (scalePositive : 0 < scale) : 0 < cornerNormFloorAtScale metric scale geometry side := by
  let vertex := (Boundary.image strip side).eval ⟨1, 0⟩
  let form := metric.formAt vertex
  let first := (geometry.get side).differential.tangent 1
  let last := (geometry.get (next side)).differential.tangent 0
  unfold cornerNormFloorAtScale
  apply Point.Vector.affineNormSqFloor_pos
  have native := corner_det_pos geometry regular proper expressions side
  have positive := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct admitted.2.1 scalePositive) native
  refine (positive.trans_eq ?_).ne'
  change form.matrix.a * scale * (first.re * last.im - last.re * first.im) =
    (framedRay form scale first).x * (framedRay form scale last).y -
      (framedRay form scale first).y * (framedRay form scale last).x
  dsimp only [framedRay, cornerCoordinates]
  ring1

/-- The actual coframe density at the original vertex determines its whole-corner norm floor. -/
public def cornerNormFloor (metric : Field) (density : RationalFunction 2) (geometry : Boundary.Bank strip)
    (side : Index) : Rational :=
  cornerNormFloorAtScale metric (density.eval (environment ((Boundary.image strip side).eval ⟨1, 0⟩))) geometry side

/-- Positive original corner area and frame coefficients make the retained floor positive. -/
public theorem cornerNormFloor_positive (metric : Field) (density : RationalFunction 2)
    (geometry : Boundary.Bank strip) (regular : strip.Regular)
    (proper : strip.horizontal.lower < strip.horizontal.upper) (expressions : RationalMap.Expressions strip.forward)
    (side : Index) (admitted : metric.Admitted ((Boundary.image strip side).eval ⟨1, 0⟩))
    (scalePositive : 0 < density.eval (environment ((Boundary.image strip side).eval ⟨1, 0⟩))) :
    0 < cornerNormFloor metric density geometry side :=
  cornerNormFloorAtScale_positive metric _ geometry regular proper expressions side admitted scalePositive

/-- The original affine corner's projected segment has its endpoint-derived floor at that same scale. -/
private theorem cornerAffineFloor_le (metric : Field) (corner : Prepared (cornerCurve geometry side) 0 1)
    (scale time : Rational) :
    let vertex := (Boundary.image strip side).eval ⟨1, 0⟩
    let coordinates := cornerCoordinates (metric.formAt vertex) (corner.chartPoint time)
    cornerNormFloorAtScale metric scale geometry side ≤
      (⟨coordinates.re, scale * coordinates.im⟩ : Pair Rational 1).norm := by
  let vertex := (Boundary.image strip side).eval ⟨1, 0⟩
  let form := metric.formAt vertex
  let first := (geometry.get side).differential.tangent 1
  let last := (geometry.get (next side)).differential.tangent 0
  let firstRay := framedRay form scale first
  let lastRay := framedRay form scale last
  have source : corner.chartPoint time =
      ⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩ := by
    unfold Prepared.chartPoint
    rewrite [corner_point geometry side time]
    rfl
  dsimp only
  rw [source]
  exact (Point.Vector.affine_normSq_lower firstRay lastRay time).trans_eq (by
    dsimp only [firstRay, lastRay, framedRay, cornerCoordinates, Pair.norm]
    ring1)

/-- A nonnegative lower bound on the vertical scale also lowers the squared image norm. -/
private theorem scaled_norm_mono (x y first last : Rational) (firstNonnegative : 0 ≤ first) (ordered : first ≤ last) :
    (⟨x, first * y⟩ : Pair Rational 1).norm ≤ (⟨x, last * y⟩ : Pair Rational 1).norm := by
  have square := Arithmetic.pow_le_pow_direct firstNonnegative ordered 2
  have weighted := Arithmetic.mul_le_mul_of_nonneg_right_direct square
    (Arithmetic.sq_nonneg_direct y)
  have total := Arithmetic.add_le_add_direct (le_refl (x * x)) weighted
  exact (show (⟨x, first * y⟩ : Pair Rational 1).norm = x * x + first ^ 2 * y ^ 2 by
    dsimp only [Pair.norm]
    ring1).trans_le (total.trans_eq (by dsimp only [Pair.norm]; ring1))

/-- The actual triangular coframe scales the vertical fixed-metric coordinate. -/
private theorem coframe_action (metric : Field) (density : RationalFunction 2) (vertex vector : Point Rational) :
    let original := cornerCoordinates (metric.formAt vertex) vector
    let scale := density.eval (environment vertex)
    transform (Matrix.RationalFunctions.eval (environment vertex)
      (DeterminantFactor.frameExpressions metric density)) vector =
      ⟨original.re, scale * original.im⟩ := by
  apply Point.ext
  · rfl
  · change (RationalFunction.constant 0).eval (environment vertex) * vector.x +
      density.eval (environment vertex) * vector.y = density.eval (environment vertex) * vector.y
    rw [RationalFunction.eval_constant]
    ring1

/-- Contracting both matrix partials against the zero position velocity gives zero. -/
private theorem stationary_variation (first second : Matrix Rational) (vector : Point Rational) :
    transform (Matrix.add (Matrix.scalarScale 0 first) (Matrix.scalarScale 0 second)) vector = ⟨0, 0⟩ := by
  apply Point.ext <;> dsimp only [transform, Matrix.add, Matrix.scalarScale] <;> ring1

/-- A nonzero original corner direction remains nonzero in its fixed triangular coordinates. -/
private theorem cornerCoordinates_nonzero (form : Gram Rational) (firstPositive : 0 < form.matrix.a)
    (source : Canonical) (sourceNonzero : source ≠ 0) :
    cornerCoordinates form ⟨source.re, source.im⟩ ≠ 0 := by
  intro vanished
  have vertical : source.im = 0 := congrArg Pair.im vanished
  have horizontal : form.matrix.a * source.re + form.matrix.b * source.im = 0 :=
    congrArg Pair.re vanished
  rw [vertical, show form.matrix.b * 0 = 0 by ring1, show form.matrix.a * source.re + 0 =
    form.matrix.a * source.re by ring1] at horizontal
  apply sourceNonzero
  apply Purelib.Data.Gaussian.Basic.ext
  · apply Fraction.mul_left_cancel_of_nonzero firstPositive.ne'
    exact horizontal.trans (Fraction.Field.mul_zero_direct _).symm
  · exact vertical

/-- The magnitude of the weighted alternating numerator of the original affine corner. -/
public def cornerNumeratorMagnitude (metric : Field) (geometry : Boundary.Bank strip) (side : Index)
    (weight : Rational → Rational) : Rational :=
  let vertex := (Boundary.image strip side).eval ⟨1, 0⟩
  let form := metric.formAt vertex
  let first := (geometry.get side).differential.tangent 1
  let last := (geometry.get (next side)).differential.tangent 0
  Fraction.abs (weight form.determinant * (form.matrix.a * (first.re * last.im - first.im * last.re)))

/-- The magnitude of the original weighted numerator is nonnegative for every vertex weight. -/
public theorem cornerNumeratorMagnitude_nonnegative (metric : Field) (geometry : Boundary.Bank strip) (side : Index)
    (weight : Rational → Rational) : 0 ≤ cornerNumeratorMagnitude metric geometry side weight :=
  Arithmetic.abs_nonneg_direct _

/-- A nonnegative bound on the vertex weight also bounds the weighted numerator magnitude. -/
public theorem cornerNumeratorMagnitude_le (metric : Field) (geometry : Boundary.Bank strip) (side : Index)
    (weight : Rational → Rational) (ceiling : Rational)
    (weightNonnegative : 0 ≤ weight (metric.formAt ((Boundary.image strip side).eval ⟨1, 0⟩)).determinant)
    (bounded : weight (metric.formAt ((Boundary.image strip side).eval ⟨1, 0⟩)).determinant ≤ ceiling) :
    cornerNumeratorMagnitude metric geometry side weight ≤
      cornerNumeratorMagnitude metric geometry side (fun _ => ceiling) := by
  let form := metric.formAt ((Boundary.image strip side).eval ⟨1, 0⟩)
  let first := (geometry.get side).differential.tangent 1
  let last := (geometry.get (next side)).differential.tangent 0
  let numerator := form.matrix.a * (first.re * last.im - first.im * last.re)
  change Fraction.abs (weight form.determinant * numerator) ≤ Fraction.abs (ceiling * numerator)
  rw [Bounds.Abs.abs_mul_direct (weight form.determinant) numerator, Bounds.Abs.abs_mul_direct ceiling numerator,
    Bounds.Abs.abs_of_nonnegative weightNonnegative, Bounds.Abs.abs_of_nonnegative (weightNonnegative.trans bounded)]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct bounded
    (Arithmetic.abs_nonneg_direct _)

/-- The actual weighted corner coefficient times its vertical squared contribution has a uniform ceiling.

The original endpoint determinant gives the alternating numerator, and the
original positive quadratic norm dominates the displayed vertical term.
-/
public theorem weightedCornerCoefficient_vertical_le (metric : Field)
    (corner : Prepared (cornerCurve geometry side) 0 1) (weight : Rational → Rational)
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward) (time : Rational)
    (admitted : metric.Admitted ((Boundary.image strip side).eval ⟨1, 0⟩)) :
    let vertex := (Boundary.image strip side).eval ⟨1, 0⟩
    let determinant := (metric.formAt vertex).determinant
    let coefficient := weightedCornerCoefficient metric corner weight time
    let vertical := (corner.chartPoint time).y
    Fraction.abs (coefficient * (vertical * vertical)) * determinant ≤
      cornerNumeratorMagnitude metric geometry side weight := by
  let vertex := (Boundary.image strip side).eval ⟨1, 0⟩
  let form := metric.formAt vertex
  let point := cornerCoordinates form (corner.chartPoint time)
  let tangent := cornerCoordinates form (corner.chartTangent time)
  let first := (geometry.get side).differential.tangent 1
  let last := (geometry.get (next side)).differential.tangent 0
  let numerator := form.matrix.a * (first.re * last.im - first.im * last.re)
  have valid := corner_valid geometry regular proper expressions side time
  have pointNonzero : point ≠ 0 := cornerCoordinates_nonzero form admitted.2.1 _ valid.2
  have normPositive := Pair.norm_pos admitted.2.2 point pointNonzero
  have positionRead : corner.chartPoint time =
      ⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩ := by
    unfold Prepared.chartPoint
    rewrite [corner_point geometry side time]
    rfl
  have tangentRead : corner.chartTangent time = ⟨last.re - first.re, last.im - first.im⟩ := by
    unfold Prepared.chartTangent
    rewrite [corner_tangent geometry side corner.differential time]
    dsimp only
    rewrite [Canonical.sub_re, Canonical.sub_im]
    rfl
  have numeratorRead : point.re * tangent.im - point.im * tangent.re = numerator := by
    dsimp only [point, tangent, numerator]
    rw [positionRead, tangentRead]
    dsimp only [cornerCoordinates]
    ring1
  let verticalSq := point.im * point.im
  have verticalNonnegative : 0 ≤ verticalSq := (Arithmetic.sq_nonneg_direct point.im).trans_eq (by
    dsimp only [verticalSq]
    ring1)
  have verticalLe : form.determinant * verticalSq ≤ point.norm := by
    dsimp only [verticalSq, Pair.norm]
    have square : 0 ≤ point.re * point.re := (Arithmetic.sq_nonneg_direct point.re).trans_eq (by ring1)
    exact (show form.determinant * (point.im * point.im) =
        0 + form.determinant * point.im * point.im by ring1).trans_le
      (Arithmetic.add_le_add_direct square (le_refl _))
  have ratioLe : form.determinant * verticalSq / point.norm ≤ 1 := by
    exact (Fraction.Order.Field.div_le_iff_pos normPositive).mpr
      (verticalLe.trans_eq (by ring1))
  let weightedNumerator := weight form.determinant * numerator
  have split : weight form.determinant * Turn.Differential.eta point tangent * verticalSq =
      weightedNumerator * (point.norm⁻¹ * verticalSq) := by
    unfold Turn.Differential.eta
    rw [numeratorRead, Fraction.Field.div_eq_mul_inv_direct]
    dsimp only [weightedNumerator]
    ring1
  change Fraction.abs (weight form.determinant * Turn.Differential.eta point tangent * verticalSq) *
    form.determinant ≤ Fraction.abs weightedNumerator
  rw [split, Bounds.Abs.abs_mul_direct,
    Bounds.Abs.abs_of_nonnegative (Arithmetic.mul_nonneg_direct
      (Fraction.Order.Field.inv_pos_direct normPositive).le verticalNonnegative)]
  have factor := Arithmetic.mul_le_mul_of_nonneg_left_direct ratioLe
    (Arithmetic.abs_nonneg_direct weightedNumerator)
  rw [Fraction.Field.div_eq_mul_inv_direct] at factor
  exact (show Fraction.abs weightedNumerator * (point.norm⁻¹ * verticalSq) * form.determinant =
      Fraction.abs weightedNumerator * (form.determinant * verticalSq * point.norm⁻¹) by ring1).trans_le
    (factor.trans_eq (by ring1))

namespace Bank

variable {metric : Field} {density : RationalFunction 2}
  {sides : ∀ side : Index, Prepared (geometry.get side).differential.tangentCurve 0 1}
  {corners : ∀ side : Index, Prepared (cornerCurve geometry side) 0 1}

/-- The stored frame sends the original corner direction and tangent through the same fixed triangular matrix. -/
private theorem corner_jet (saved : Bank metric density geometry sides corners)
    (side : Index) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) (regular : strip.Regular)
    (curveDefined : (cornerCurve geometry side).denominatorAt time ≠ 0)
    (admitted : metric.Admitted ((Boundary.image strip side).eval ⟨1, 0⟩))
    (densityDefined : density.Defined (environment ((Boundary.image strip side).eval ⟨1, 0⟩))) :
    let vertex := (Boundary.image strip side).eval ⟨1, 0⟩
    let form := metric.formAt vertex
    let scale := density.eval (environment vertex)
    let point := cornerCoordinates form ((corners side).chartPoint time)
    let tangent := cornerCoordinates form ((corners side).chartTangent time)
    let image := (saved.get (.inr side)).direction
    image.position 1 time = ⟨point.re, scale * point.im⟩ ∧
      image.tangent 1 time = ⟨tangent.re, scale * tangent.im⟩ := by
  let image := saved.get (.inr side)
  have vertex := position_corner strip side time
  have positionDefined := position_defined regular (.inr side) time lower upper
  have physicalAdmitted : metric.Admitted ((position strip (.inr side)).eval ⟨time, 0⟩) :=
    vertex.symm ▸ admitted
  have physicalDefined : density.Defined (environment ((position strip (.inr side)).eval ⟨time, 0⟩)) :=
    vertex.symm ▸ densityDefined
  have point := (image.point_of_domains time curveDefined positionDefined physicalAdmitted physicalDefined).2
  have tangent := image.tangent_of_domains time curveDefined positionDefined physicalAdmitted physicalDefined
  have velocities := position_corner_velocity strip side time
  dsimp only at point tangent velocities
  rw [vertex, coframe_action] at point
  rw [velocities.1, velocities.2, stationary_variation, vertex, coframe_action] at tangent
  constructor
  · exact Pair.ext (congrArg Canonical.re point) (congrArg Canonical.im point)
  · apply Pair.ext
    · exact (congrArg Point.x tangent).trans (Fraction.Field.zero_add _)
    · exact (congrArg Point.y tangent).trans (Fraction.Field.zero_add _)

/-- An endpoint floor at a nonnegative lower scale bounds the same actual stored corner direction. -/
public theorem cornerNormFloorAtScale_le (saved : Bank metric density geometry sides corners)
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (side : Index) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (admitted : metric.Admitted ((Boundary.image strip side).eval ⟨1, 0⟩))
    (densityDefined : density.Defined (environment ((Boundary.image strip side).eval ⟨1, 0⟩)))
    (scaleFloor : Rational) (floorNonnegative : 0 ≤ scaleFloor)
    (scaleBound : scaleFloor ≤ density.eval (environment ((Boundary.image strip side).eval ⟨1, 0⟩))) :
    cornerNormFloorAtScale metric scaleFloor geometry side ≤
      ((saved.get (.inr side)).direction.position 1 time).norm := by
  let vertex := (Boundary.image strip side).eval ⟨1, 0⟩
  let form := metric.formAt vertex
  let scale := density.eval (environment vertex)
  have actual := (saved.corner_jet side time lower upper regular
    (corner_valid geometry regular proper expressions side time).1 admitted densityDefined).1
  rw [actual]
  let coordinates := cornerCoordinates form ((corners side).chartPoint time)
  exact (cornerAffineFloor_le metric (corners side) scaleFloor time).trans
    (scaled_norm_mono coordinates.re coordinates.im scaleFloor scale floorNonnegative scaleBound)

/-- The common endpoint-derived floor bounds the squared norm of the actual stored corner direction. -/
public theorem cornerNormFloor_le (saved : Bank metric density geometry sides corners)
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (side : Index) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (admitted : metric.Admitted ((Boundary.image strip side).eval ⟨1, 0⟩))
    (densityDefined : density.Defined (environment ((Boundary.image strip side).eval ⟨1, 0⟩))) :
    cornerNormFloor metric density geometry side ≤ ((saved.get (.inr side)).direction.position 1 time).norm := by
  have actual := (saved.corner_jet side time lower upper regular
    (corner_valid geometry regular proper expressions side time).1 admitted densityDefined).1
  rw [actual]
  exact cornerAffineFloor_le metric (corners side) _ time

/-- The original weighted corner and its stored framed corner differ by a paid square-scale defect.

The metric and density are evaluated at the same fixed vertex. The parameter
and density derivatives vanish on this corner clock, so the error uses only
the supplied density-square bound and the actual image norm floor.
-/
public theorem corner_turningCoefficient_error_le (saved : Bank metric density geometry sides corners)
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (side : Index) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (admitted : metric.Admitted ((Boundary.image strip side).eval ⟨1, 0⟩))
    (densityDefined : density.Defined (environment ((Boundary.image strip side).eval ⟨1, 0⟩)))
    (scalePositive : 0 < density.eval (environment ((Boundary.image strip side).eval ⟨1, 0⟩)))
    (normLower squareError : Rational) (lowerPositive : 0 < normLower)
    (floor : normLower ≤ ((saved.get (.inr side)).direction.position 1 time).norm)
    (squarePaid : Fraction.abs ((density.eval (environment ((Boundary.image strip side).eval ⟨1, 0⟩))) ^ 2 -
      (metric.formAt ((Boundary.image strip side).eval ⟨1, 0⟩)).determinant) ≤ squareError) :
    let vertex := (Boundary.image strip side).eval ⟨1, 0⟩
    let scale := density.eval (environment vertex)
    let original := weightedCornerCoefficient metric (corners side) (fun _ => scale) time
    let vertical := ((corners side).chartPoint time).y
    Fraction.abs (((saved.get (.inr side)).direction.turningCoefficient 1 time).re - original) ≤
      Fraction.abs (original * (vertical * vertical)) * squareError / normLower := by
  let vertex := (Boundary.image strip side).eval ⟨1, 0⟩
  let form := metric.formAt vertex
  let scale := density.eval (environment vertex)
  let point := cornerCoordinates form ((corners side).chartPoint time)
  let tangent := cornerCoordinates form ((corners side).chartTangent time)
  let image := (saved.get (.inr side)).direction
  have valid := corner_valid geometry regular proper expressions side time
  have pointNonzero : point ≠ 0 := cornerCoordinates_nonzero form admitted.2.1 _ valid.2
  obtain ⟨positionRead, tangentRead⟩ := saved.corner_jet side time lower upper regular valid.1 admitted densityDefined
  change image.position 1 time = ⟨point.re, scale * point.im⟩ at positionRead
  change image.tangent 1 time = ⟨tangent.re, scale * tangent.im⟩ at tangentRead
  change normLower ≤ (image.position 1 time).norm at floor
  rw [positionRead] at floor
  have derivativePaid : Fraction.abs (0 - scale * (0 / (2 * form.determinant))) ≤ (0 : Rational) := by
    rw [Fraction.Field.zero_div_direct, show (0 : Rational) - scale * 0 = 0 by ring1]
    decide +kernel
  have squarePaid' : Fraction.abs (scale * scale - form.determinant) ≤ squareError := by
    rw [show scale * scale = scale ^ 2 by ring1]
    exact squarePaid
  have paid := Turn.Differential.VariableParameter.verticalScale_error_le admitted.2.2 point tangent pointNonzero
    0 scale 0 scalePositive.ne' normLower 0 squareError lowerPositive floor derivativePaid squarePaid'
  dsimp only at paid
  have tangentRead' : (⟨tangent.re, scale * tangent.im + 0 * point.im⟩ : Pair Rational 1) = image.tangent 1 time := by
    rw [tangentRead]
    apply Pair.ext
    · rfl
    · change scale * tangent.im + 0 * point.im = scale * tangent.im
      ring1
  rw [← positionRead, tangentRead', Turn.Differential.VariableParameter.eta_fixed,
    Fraction.Field.mul_zero_direct, Fraction.Field.zero_add] at paid
  change Fraction.abs ((image.turningCoefficient 1 time).re -
    scale * Turn.Differential.eta point tangent) ≤ _
  rw [image.turningCoefficient_unit]
  exact paid

end Bank

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame
