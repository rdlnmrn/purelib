module
public import Purelib.Polynomial.Dense.Rational.Pair.Path.LinearImage
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Sign.Jump

/-!
# Original scan readings of reflected metric-frame transport

Three supplied polynomial comparisons retain their paths, domains, samples,
axes and cut conventions. Genuine pointwise metric isometries, original
frame-coordinate readbacks and mapped vector incidence determine their
signed product. The independently scanned phase retains its full residual;
no rational-curve preparation or replacement scanner is needed.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path (value)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The same retained axis quadrance normalizes the original isometry column into its full frame multiplier. -/
private theorem frame_multiplier_product {parameter : Rational} {sourceForm targetForm : Gram Rational}
    {sourceChange : Pair.ParameterMap Rational sourceForm.determinant parameter}
    {targetChange : Pair.ParameterMap Rational targetForm.determinant parameter}
    {sourceAxis targetAxis : Point Rational} {map : Matrix2.Invertible Rational}
    (source : Gram.Frame sourceForm sourceChange sourceAxis)
    (target : Gram.Frame targetForm targetChange targetAxis)
    (isometry : Gram.Isometry sourceForm targetForm map)
    (factorOriginal : sourceChange.factor = targetChange.factor * isometry.factor)
    (vector : Point Rational) :
    Pair.scale source.quadrance⁻¹
      (⟨(Point.Vector.transform target.map.matrix (Point.Vector.transform map.matrix sourceAxis)).x,
        (Point.Vector.transform target.map.matrix (Point.Vector.transform map.matrix sourceAxis)).y⟩ :
          Pair Rational parameter) *
      ⟨(Point.Vector.transform source.map.matrix vector).x,
        (Point.Vector.transform source.map.matrix vector).y⟩ =
      ⟨(Point.Vector.transform target.map.matrix (Point.Vector.transform map.matrix vector)).x,
        (Point.Vector.transform target.map.matrix (Point.Vector.transform map.matrix vector)).y⟩ := by
  have original := Gram.Frame.mappedReexpression_value source target map isometry factorOriginal vector
  rewrite [Gram.Frame.mappedReexpression_original] at original
  exact original.symm

/-- Genuine reflected frame geometry determines three original scans, including the full transition residual.

Every pointwise frame uses the supplied common quadratic parameter and its
actual isometry factor. The phase reads the signed frame multiplier with
its own positive clearing; source and image retain their true frame-vector
clearings. The mapped-vector incidence may carry its genuine traversal
sign or speed. The product is derived from these geometric readbacks, and
both endpoint carries and raw corrections stay explicit. No phase count,
physical turn or desired product relation is a hypothesis.
-/
theorem reflected_frame_readings {parameter : Rational}
    {phaseEdge sourceEdge imageEdge : PolynomialEdge}
    (phase : Comparison phaseEdge parameter) (source : Comparison sourceEdge parameter)
    (image : Comparison imageEdge parameter) (interval : phase.interval = image.interval)
    (proper : image.interval.lower < image.interval.upper) (origin : Rational)
    (initial : origin - image.interval.lower = source.interval.upper)
    (terminal : origin - image.interval.upper = source.interval.lower)
    (sourceForms targetForms : ∀ time, image.interval.Contains time → Gram Rational)
    (sourceChanges : ∀ time inside, Pair.ParameterMap Rational (sourceForms time inside).determinant parameter)
    (targetChanges : ∀ time inside, Pair.ParameterMap Rational (targetForms time inside).determinant parameter)
    (sourceAxes targetAxes : Rational → Point Rational)
    (sourceFrames : ∀ time inside,
      Gram.Frame (sourceForms time inside) (sourceChanges time inside) (sourceAxes time))
    (targetFrames : ∀ time inside,
      Gram.Frame (targetForms time inside) (targetChanges time inside) (targetAxes time))
    (maps : ∀ time, image.interval.Contains time → Matrix2.Invertible Rational)
    (isometries : ∀ time inside,
      Gram.Isometry (sourceForms time inside) (targetForms time inside) (maps time inside))
    (factorsOriginal : ∀ time inside, (sourceChanges time inside).factor =
      (targetChanges time inside).factor * (isometries time inside).factor)
    (sourceVectors imageVectors : Rational → Point Rational) (incidenceFactor : Rational → Rational)
    (mapped : ∀ time inside, imageVectors time = Point.Vector.scale (incidenceFactor time)
      (Point.Vector.transform (maps time inside).matrix (sourceVectors (origin - time))))
    (phaseClearings sourceClearings imageClearings : Rational → Rational)
    (phasePositive : ∀ time, image.interval.Contains time → 0 < phaseClearings time)
    (sourcePositive : ∀ time, image.interval.Contains time → 0 < sourceClearings time)
    (imagePositive : ∀ time, image.interval.Contains time → 0 < imageClearings time)
    (phaseReading : ∀ time inside, value phaseEdge parameter time =
      Pair.scale (phaseClearings time) (Pair.scale (incidenceFactor time)
        (Pair.scale (sourceFrames time inside).quadrance⁻¹
          ⟨(Point.Vector.transform (targetFrames time inside).map.matrix
            (Point.Vector.transform (maps time inside).matrix (sourceAxes time))).x,
            (Point.Vector.transform (targetFrames time inside).map.matrix
              (Point.Vector.transform (maps time inside).matrix (sourceAxes time))).y⟩)))
    (sourceReading : ∀ time inside, value sourceEdge parameter (origin - time) =
      Pair.scale (sourceClearings time)
        ⟨(Point.Vector.transform (sourceFrames time inside).map.matrix (sourceVectors (origin - time))).x,
          (Point.Vector.transform (sourceFrames time inside).map.matrix (sourceVectors (origin - time))).y⟩)
    (imageReading : ∀ time inside, value imageEdge parameter time = Pair.scale (imageClearings time)
      ⟨(Point.Vector.transform (targetFrames time inside).map.matrix (imageVectors time)).x,
        (Point.Vector.transform (targetFrames time inside).map.matrix (imageVectors time)).y⟩) :
    image.traversal.turn = Turn.Lifted.compose phase.traversal.turn source.traversal.turn.inverse ∧
      image.traversal.crossings = phase.traversal.crossings - source.traversal.crossings +
        Turn.Direction.carry image.traversal.positive
          phase.traversal.terminal.direction source.traversal.initial.direction -
        Turn.Direction.carry image.traversal.positive
          phase.traversal.initial.direction source.traversal.terminal.direction ∧
      imageEdge.doubledWinding = phaseEdge.doubledWinding - sourceEdge.doubledWinding -
        (Sign.Jump.signJump 1 (imageEdge.imagPart.eval image.interval.lower *
          (phaseEdge.imagPart.eval image.interval.lower * sourceEdge.imagPart.eval source.interval.upper)) : Int) +
        Sign.Jump.signJump 1 (imageEdge.imagPart.eval image.interval.upper *
          (phaseEdge.imagPart.eval image.interval.upper * sourceEdge.imagPart.eval source.interval.lower)) := by
  let ratio := fun time => imageClearings time / (phaseClearings time * sourceClearings time)
  have productPositive (time : Rational) (inside : image.interval.Contains time) :
      0 < phaseClearings time * sourceClearings time :=
    Arithmetic.mul_pos_direct (phasePositive time inside) (sourcePositive time inside)
  have positive (time : Rational) (inside : image.interval.Contains time) : 0 < ratio time :=
    Field.div_pos_direct (imagePositive time inside) (productPositive time inside)
  have product (time : Rational) (inside : image.interval.Contains time) :
      value phaseEdge parameter time * value sourceEdge parameter (origin - time) =
        Pair.scale (phaseClearings time * sourceClearings time)
          ⟨(Point.Vector.transform (targetFrames time inside).map.matrix (imageVectors time)).x,
            (Point.Vector.transform (targetFrames time inside).map.matrix (imageVectors time)).y⟩ := by
    have original := frame_multiplier_product (sourceFrames time inside) (targetFrames time inside)
      (isometries time inside) (factorsOriginal time inside) (sourceVectors (origin - time))
    have physical : (⟨(Point.Vector.transform (targetFrames time inside).map.matrix (imageVectors time)).x,
        (Point.Vector.transform (targetFrames time inside).map.matrix (imageVectors time)).y⟩ :
          Pair Rational parameter) =
        Pair.scale (incidenceFactor time)
          ⟨(Point.Vector.transform (targetFrames time inside).map.matrix
            (Point.Vector.transform (maps time inside).matrix (sourceVectors (origin - time)))).x,
            (Point.Vector.transform (targetFrames time inside).map.matrix
              (Point.Vector.transform (maps time inside).matrix (sourceVectors (origin - time)))).y⟩ := by
      rewrite [mapped time inside, Point.Vector.transform_scale]
      rfl
    rewrite [phaseReading time inside, sourceReading time inside, Pair.scale_mul_scale,
      Pair.scale_mul, original, ← physical]
    rfl
  have actual (time : Rational) (inside : image.interval.Contains time) : value imageEdge parameter time =
      Pair.scale (ratio time) (value phaseEdge parameter time * value sourceEdge parameter (origin - time)) := by
    dsimp only [ratio]
    rewrite [product time inside, Pair.scale_scale,
      Fraction.Field.div_mul_cancel_of_ne _ _ (productPositive time inside).ne']
    exact imageReading time inside
  exact phase.reflected_product_readings source image interval proper origin initial terminal ratio positive actual

open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)

variable {edge : PolynomialEdge} {parameter : Rational}

/-- The exact retained matrix coefficients have a positive executable square-sum budget. -/
private theorem image_budget_positive (matrix : Matrix2 Rational) :
    0 < 1 + (matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2) := by
  have nonnegative := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct
      (Arithmetic.sq_nonneg_direct matrix.a) (Arithmetic.sq_nonneg_direct matrix.b))
      (Arithmetic.sq_nonneg_direct matrix.c)) (Arithmetic.sq_nonneg_direct matrix.d)
  change 0 + 0 + 0 + 0 ≤ _ at nonnegative
  have zero : (0 : Rational) + 0 + 0 + 0 = 0 := by decide
  rewrite [zero] at nonnegative
  exact Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) nonnegative

/-- Derive actual transformed-table clearance from the original retained scanner floor and a nonzero matrix determinant.

The original comparison supplies its whole-interval clearance. The exact
adjugate norm estimate derives the new positive floor from that same bound
and the supplied matrix entries, without an inverse-bound or image-floor
premise. Neither original resolution nor original endpoint samples change.
-/
def linearImage_clearance (original : Comparison edge parameter) (matrix : Matrix2 Rational)
    (invertible : matrix.determinant ≠ 0) :
    Certificate (edge.linearImage matrix).realPart (edge.linearImage matrix).imagPart original.interval :=
  let old := original.retained_clearance
  let upper := 1 + (matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2)
  ⟨matrix.determinant ^ 2 * old.bound / upper,
    Field.div_pos_direct (Arithmetic.mul_pos_direct (Arithmetic.exact_rational_sq_pos invertible) old.positive)
      (image_budget_positive matrix), by
    intro time inside
    have budget : matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2 ≤ upper := by
      apply Arithmetic.le_of_sub_nonneg_direct
      exact (show (0 : Rational) ≤ 1 by decide).trans_eq (by dsimp only [upper]; ring1)
    have actual := Point.Vector.transform_normSq_lower matrix
      ⟨edge.realPart.eval time, edge.imagPart.eval time⟩ old.bound (matrix.determinant ^ 2) upper
      old.positive.le (old.lower time inside) (Basic.le_refl _) (image_budget_positive matrix) budget
    exact actual.trans_eq (by
      rewrite [edge.linearImage_real matrix time, edge.linearImage_imaginary matrix time]
      rfl)⟩

/-- Internal complete equation of the retained-floor image constructor. -/
private theorem linearImage_clearance_bound_eq (original : Comparison edge parameter) (matrix : Matrix2 Rational)
    (invertible : matrix.determinant ≠ 0) :
    (original.linearImage_clearance matrix invertible).bound =
      matrix.determinant ^ 2 * original.retained_clearance.bound /
        (1 + (matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2)) := rfl

/-- The new image floor uses the exact original stored clearance and supplied matrix coefficients. -/
theorem linearImage_clearance_bound (original : Comparison edge parameter) (matrix : Matrix2 Rational)
    (invertible : matrix.determinant ≠ 0) :
    (original.linearImage_clearance matrix invertible).bound =
      matrix.determinant ^ 2 * original.retained_clearance.bound /
        (1 + (matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2)) :=
  linearImage_clearance_bound_eq original matrix invertible

/-- Construct only the missing image scan on the actual matrix-transformed polynomial tables.

The supplied original comparison retains its resolution, cover, endpoints
and raw normalization. The new scanner consumes the derived image clearance
on the same original interval; it is an independent comparison, with no
claim that its cover or complete record equals the source scan.
-/
def compareLinearImage (original : Comparison edge parameter) (matrix : Matrix2 Rational)
    (invertible : matrix.determinant ≠ 0) (proper : original.interval.lower < original.interval.upper) :
    Comparison (edge.linearImage matrix) parameter :=
  ofResolution original.traversal.positive
    (original.start_eq.trans (edge.linearImage_endpoints matrix).1.symm)
    (original.stop_eq.trans (edge.linearImage_endpoints matrix).2.symm)
    (Resolution.scan (original.linearImage_clearance matrix invertible) proper)

/-- Complete internal factory equation of the independent transformed comparison. -/
private theorem compareLinearImage_eq (original : Comparison edge parameter) (matrix : Matrix2 Rational)
    (invertible : matrix.determinant ≠ 0) (proper : original.interval.lower < original.interval.upper) :
    original.compareLinearImage matrix invertible proper =
      ofResolution original.traversal.positive
        (original.start_eq.trans (edge.linearImage_endpoints matrix).1.symm)
        (original.stop_eq.trans (edge.linearImage_endpoints matrix).2.symm)
        (Resolution.scan (original.linearImage_clearance matrix invertible) proper) := rfl

/-- The image scan retains its exact actual source, matrix, derived clearance and scanner factory. -/
theorem compareLinearImage_original (original : Comparison edge parameter) (matrix : Matrix2 Rational)
    (invertible : matrix.determinant ≠ 0) (proper : original.interval.lower < original.interval.upper) :
    original.compareLinearImage matrix invertible proper =
      ofResolution original.traversal.positive
        (original.start_eq.trans (edge.linearImage_endpoints matrix).1.symm)
        (original.stop_eq.trans (edge.linearImage_endpoints matrix).2.symm)
        (Resolution.scan (original.linearImage_clearance matrix invertible) proper) :=
  compareLinearImage_eq original matrix invertible proper

/-- The independently computed image scan has the exact same original parameter interval. -/
theorem compareLinearImage_interval (original : Comparison edge parameter) (matrix : Matrix2 Rational)
    (invertible : matrix.determinant ≠ 0) (proper : original.interval.lower < original.interval.upper) :
    (original.compareLinearImage matrix invertible proper).interval = original.interval := by
  rewrite [compareLinearImage_original]
  rfl

/-- Both transformed coefficient tables realize the supplied constant quadratic multiplier at every parameter. -/
theorem linearImage_multiply (phase : Pair Rational parameter) (time : Rational) :
    value (edge.linearImage ⟨phase.re, -parameter * phase.im, phase.im, phase.re⟩) parameter time =
      phase * value edge parameter time := by
  apply Pair.ext
  · change (edge.linearImage _).realPart.eval time = _
    rewrite [edge.linearImage_real]
    change phase.re * edge.realPart.eval time + (-parameter * phase.im) * edge.imagPart.eval time = _
    change phase.re * edge.realPart.eval time + (-parameter * phase.im) * edge.imagPart.eval time =
      phase.re * edge.realPart.eval time - parameter * phase.im * edge.imagPart.eval time
    ring1
  · change (edge.linearImage _).imagPart.eval time = _
    rewrite [edge.linearImage_imaginary]
    change phase.im * edge.realPart.eval time + phase.re * edge.imagPart.eval time =
      phase.re * edge.imagPart.eval time + phase.im * edge.realPart.eval time
    ring1

/-- A nonzero multiplier in the original positive parameter has a strictly positive actual matrix determinant. -/
theorem multiplier_determinant_pos (positive : 0 < parameter) (phase : Pair Rational parameter)
    (nonzero : phase ≠ 0) :
    0 < (⟨phase.re, -parameter * phase.im, phase.im, phase.re⟩ : Matrix2 Rational).determinant :=
  (Pair.norm_pos positive phase nonzero).trans_eq (by dsimp only [Pair.norm, Matrix2.determinant]; ring1)

/-- Adopt supplied actual image tables through their whole coefficient-value equations and retain the derived floor.

The supplied image can have its own original dense presentation, including
leading zero coefficients. Its two full-interval row identities transport
the constructed image clearance; no table identity or scan identity is
inferred from equal evaluations.
-/
def linearImage_clearance_ofValues (original : Comparison edge parameter) (matrix : Matrix2 Rational)
    (invertible : matrix.determinant ≠ 0) (image : PolynomialEdge)
    (real : ∀ time, original.interval.Contains time → image.realPart.eval time =
      matrix.a * edge.realPart.eval time + matrix.b * edge.imagPart.eval time)
    (imaginary : ∀ time, original.interval.Contains time → image.imagPart.eval time =
      matrix.c * edge.realPart.eval time + matrix.d * edge.imagPart.eval time) :
    Certificate image.realPart image.imagPart original.interval :=
  let retained := original.linearImage_clearance matrix invertible
  ⟨retained.bound, retained.positive, by
    intro time inside
    exact (retained.lower time inside).trans_eq (by
      rewrite [edge.linearImage_real, edge.linearImage_imaginary, real time inside, imaginary time inside]
      rfl)⟩

/-- Construct the missing comparison on supplied actual image tables using the same original interval and floor.

Only the supplied image receives a new scan. The original comparison and
its whole clearance remain parents, while actual endpoint and row-action
laws retain the distinct image's original table and parameter owners.
-/
def compareLinearImageOfValues (original : Comparison edge parameter) (matrix : Matrix2 Rational)
    (invertible : matrix.determinant ≠ 0) (image : PolynomialEdge)
    (start : original.interval.lower = image.start) (stop : original.interval.upper = image.stop)
    (real : ∀ time, original.interval.Contains time → image.realPart.eval time =
      matrix.a * edge.realPart.eval time + matrix.b * edge.imagPart.eval time)
    (imaginary : ∀ time, original.interval.Contains time → image.imagPart.eval time =
      matrix.c * edge.realPart.eval time + matrix.d * edge.imagPart.eval time)
    (proper : original.interval.lower < original.interval.upper) : Comparison image parameter :=
  ofResolution original.traversal.positive start stop
    (Resolution.scan (original.linearImage_clearance_ofValues matrix invertible image real imaginary) proper)

/-- Complete internal equation for supplied-table scan construction. -/
private theorem compareLinearImageOfValues_eq (original : Comparison edge parameter) (matrix : Matrix2 Rational)
    (invertible : matrix.determinant ≠ 0) (image : PolynomialEdge)
    (start : original.interval.lower = image.start) (stop : original.interval.upper = image.stop)
    (real : ∀ time, original.interval.Contains time → image.realPart.eval time =
      matrix.a * edge.realPart.eval time + matrix.b * edge.imagPart.eval time)
    (imaginary : ∀ time, original.interval.Contains time → image.imagPart.eval time =
      matrix.c * edge.realPart.eval time + matrix.d * edge.imagPart.eval time)
    (proper : original.interval.lower < original.interval.upper) :
    original.compareLinearImageOfValues matrix invertible image start stop real imaginary proper =
      ofResolution original.traversal.positive start stop
        (Resolution.scan
          (original.linearImage_clearance_ofValues matrix invertible image real imaginary) proper) := rfl

/-- The supplied-table constructor retains the original comparison, matrix, table equations and scanner operands. -/
theorem compareLinearImageOfValues_original (original : Comparison edge parameter) (matrix : Matrix2 Rational)
    (invertible : matrix.determinant ≠ 0) (image : PolynomialEdge)
    (start : original.interval.lower = image.start) (stop : original.interval.upper = image.stop)
    (real : ∀ time, original.interval.Contains time → image.realPart.eval time =
      matrix.a * edge.realPart.eval time + matrix.b * edge.imagPart.eval time)
    (imaginary : ∀ time, original.interval.Contains time → image.imagPart.eval time =
      matrix.c * edge.realPart.eval time + matrix.d * edge.imagPart.eval time)
    (proper : original.interval.lower < original.interval.upper) :
    original.compareLinearImageOfValues matrix invertible image start stop real imaginary proper =
      ofResolution original.traversal.positive start stop
        (Resolution.scan (original.linearImage_clearance_ofValues matrix invertible image real imaginary) proper) :=
  compareLinearImageOfValues_eq original matrix invertible image start stop real imaginary proper

/-- Supplied-table image construction retains the same original covered interval. -/
theorem compareLinearImageOfValues_interval (original : Comparison edge parameter) (matrix : Matrix2 Rational)
    (invertible : matrix.determinant ≠ 0) (image : PolynomialEdge)
    (start : original.interval.lower = image.start) (stop : original.interval.upper = image.stop)
    (real : ∀ time, original.interval.Contains time → image.realPart.eval time =
      matrix.a * edge.realPart.eval time + matrix.b * edge.imagPart.eval time)
    (imaginary : ∀ time, original.interval.Contains time → image.imagPart.eval time =
      matrix.c * edge.realPart.eval time + matrix.d * edge.imagPart.eval time)
    (proper : original.interval.lower < original.interval.upper) :
    (original.compareLinearImageOfValues matrix invertible image start stop real imaginary proper).interval =
      original.interval := by
  rewrite [compareLinearImageOfValues_original]
  rfl

/-- Exact constant multiplication identifies the two actual retained endpoint sample directions. -/
private theorem multiplied_sample {source image : PolynomialEdge} {firstTime lastTime : Rational}
    (first : Sample source parameter firstTime) (last : Sample image parameter lastTime)
    (positive : 0 < parameter) (phase : Pair Rational parameter) (nonzero : phase ≠ 0)
    (actual : value image parameter lastTime = phase * value source parameter firstTime) :
    last.direction = Direction.multiply positive (Direction.ofPair phase nonzero) first.direction := by
  have productNonzero := Pair.mul_ne_zero_of_pos_parameter positive phase (value source parameter firstTime)
    nonzero first.nonzero
  have normalized : Direction.ofPair (value image parameter lastTime) last.nonzero =
      Direction.ofPair (phase * value source parameter firstTime) productNonzero :=
    Direction.ext (congrArg Direction.normalizedPair actual)
  exact last.direction_eq.symm.trans (normalized.trans
    ((Direction.ofPair_mul positive phase (value source parameter firstTime) nonzero first.nonzero).symm.trans
      (congrArg (Direction.multiply positive (Direction.ofPair phase nonzero)) first.direction_eq)))

/-- Constant multiplication preserves original full turns with both endpoint carries and raw corrections.

The whole-path product and original clearances feed the finite Cauchy
product law. Both endpoint samples are the supplied originals, and the
crossing difference retains its initial and terminal multiplication carries.
No image cover or complete scan is identified with the source record.
-/
theorem multiply_readings {source image : PolynomialEdge}
    (first : Comparison source parameter) (last : Comparison image parameter)
    (interval : last.interval = first.interval) (proper : first.interval.lower < first.interval.upper)
    (phase : Pair Rational parameter) (nonzero : phase ≠ 0)
    (actual : ∀ time, first.interval.Contains time → value image parameter time = phase * value source parameter time) :
    last.traversal.initial.direction = Direction.multiply first.traversal.positive
        (Direction.ofPair phase nonzero) first.traversal.initial.direction ∧
      last.traversal.terminal.direction = Direction.multiply first.traversal.positive
        (Direction.ofPair phase nonzero) first.traversal.terminal.direction ∧
      last.traversal.turn = first.traversal.turn ∧
      last.traversal.crossings = first.traversal.crossings +
        Direction.carry first.traversal.positive (Direction.ofPair phase nonzero) first.traversal.terminal.direction -
        Direction.carry first.traversal.positive (Direction.ofPair phase nonzero) first.traversal.initial.direction ∧
      image.doubledWinding = source.doubledWinding -
        (Sign.Jump.signJump 1 (image.imagPart.eval first.interval.lower *
          (phase.im * source.imagPart.eval first.interval.lower)) : Int) +
        Sign.Jump.signJump 1 (image.imagPart.eval first.interval.upper *
          (phase.im * source.imagPart.eval first.interval.upper)) := by
  have initial := congrArg Interval.Bounds.lower interval
  have terminal := congrArg Interval.Bounds.upper interval
  have firstDirection := multiplied_sample first.traversal.initial last.traversal.initial
    first.traversal.positive phase nonzero (by
      rewrite [initial]
      exact actual _ ⟨Basic.le_refl _, first.interval.valid⟩)
  have lastDirection := multiplied_sample first.traversal.terminal last.traversal.terminal
    first.traversal.positive phase nonzero (by
      rewrite [terminal]
      exact actual _ ⟨first.interval.valid, Basic.le_refl _⟩)
  have readings := first.similarity_readings last interval proper phase nonzero (fun _ => 1)
    (fun _ _ => by decide) (fun time inside => (actual time inside).trans (Pair.scale_one _).symm)
  have sourceFinal := first.traversal.final_winding
  have imageFinal := last.traversal.final_winding
  rewrite [readings.1] at imageFinal
  change 0 + first.traversal.turn.winding + Direction.carry first.traversal.positive
    first.traversal.initial.direction first.traversal.turn.direction = first.traversal.crossings at sourceFinal
  change 0 + first.traversal.turn.winding + Direction.carry first.traversal.positive
    last.traversal.initial.direction first.traversal.turn.direction = last.traversal.crossings at imageFinal
  have product := congrArg Lifted.direction first.traversal.initial_compose_turn
  change Direction.multiply first.traversal.positive first.traversal.initial.direction
    first.traversal.turn.direction = Direction.multiply first.traversal.positive first.traversal.terminal.direction
      Direction.one at product
  rewrite [Direction.multiply_one] at product
  have carries := Direction.carry_cocycle first.traversal.positive (Direction.ofPair phase nonzero)
    first.traversal.initial.direction first.traversal.turn.direction
  rewrite [← firstDirection, product] at carries
  refine ⟨firstDirection, lastDirection, readings.1, ?_, readings.2.2⟩
  omega0

/-- Reflect actual supplied image tables and derive their clearance from the same original whole scan.

The actual reflected parameter maps the supplied image interval into the
original interval. The retained source floor and invertible matrix entries
derive the image floor; no reflected comparison or intermediate image table
is constructed, and the two polynomial owners remain distinct.
-/
def reflectedImage_clearance_ofValues (original : Comparison edge parameter)
    (matrix : Matrix2 Rational) (invertible : matrix.determinant ≠ 0)
    (image : PolynomialEdge) (interval : Interval.Bounds) (origin : Rational)
    (mapped : ∀ time, interval.Contains time → original.interval.Contains (origin - time))
    (real : ∀ time, interval.Contains time → image.realPart.eval time =
      matrix.a * edge.realPart.eval (origin - time) + matrix.b * edge.imagPart.eval (origin - time))
    (imaginary : ∀ time, interval.Contains time → image.imagPart.eval time =
      matrix.c * edge.realPart.eval (origin - time) + matrix.d * edge.imagPart.eval (origin - time)) :
    Certificate image.realPart image.imagPart interval :=
  let old := original.retained_clearance
  let upper := 1 + (matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2)
  ⟨matrix.determinant ^ 2 * old.bound / upper,
    Field.div_pos_direct (Arithmetic.mul_pos_direct (Arithmetic.exact_rational_sq_pos invertible) old.positive)
      (image_budget_positive matrix), by
    intro time inside
    have budget : matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2 ≤ upper := by
      apply Arithmetic.le_of_sub_nonneg_direct
      exact (show (0 : Rational) ≤ 1 by decide).trans_eq (by dsimp only [upper]; ring1)
    have actual := Point.Vector.transform_normSq_lower matrix
      ⟨edge.realPart.eval (origin - time), edge.imagPart.eval (origin - time)⟩
      old.bound (matrix.determinant ^ 2) upper old.positive.le
      (old.lower (origin - time) (mapped time inside)) (Basic.le_refl _) (image_budget_positive matrix) budget
    exact actual.trans_eq (by rewrite [real time inside, imaginary time inside]; rfl)⟩

/-- The reflected image floor retains the original scanner's actual cached clearance bound. -/
private theorem reflectedImage_clearance_ofValues_bound_proof (original : Comparison edge parameter)
    (matrix : Matrix2 Rational) (invertible : matrix.determinant ≠ 0)
    (image : PolynomialEdge) (interval : Interval.Bounds) (origin : Rational)
    (mapped : ∀ time, interval.Contains time → original.interval.Contains (origin - time))
    (real : ∀ time, interval.Contains time → image.realPart.eval time =
      matrix.a * edge.realPart.eval (origin - time) + matrix.b * edge.imagPart.eval (origin - time))
    (imaginary : ∀ time, interval.Contains time → image.imagPart.eval time =
      matrix.c * edge.realPart.eval (origin - time) + matrix.d * edge.imagPart.eval (origin - time)) :
    (original.reflectedImage_clearance_ofValues matrix invertible image interval origin mapped real imaginary).bound =
      matrix.determinant ^ 2 * original.retained_clearance.bound /
        (1 + (matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2)) := rfl

/-- The public factory law preserves the exact original operands without exposing its implementation. -/
theorem reflectedImage_clearance_ofValues_bound (original : Comparison edge parameter)
    (matrix : Matrix2 Rational) (invertible : matrix.determinant ≠ 0)
    (image : PolynomialEdge) (interval : Interval.Bounds) (origin : Rational)
    (mapped : ∀ time, interval.Contains time → original.interval.Contains (origin - time))
    (real : ∀ time, interval.Contains time → image.realPart.eval time =
      matrix.a * edge.realPart.eval (origin - time) + matrix.b * edge.imagPart.eval (origin - time))
    (imaginary : ∀ time, interval.Contains time → image.imagPart.eval time =
      matrix.c * edge.realPart.eval (origin - time) + matrix.d * edge.imagPart.eval (origin - time)) :
    (original.reflectedImage_clearance_ofValues matrix invertible image interval origin mapped real imaginary).bound =
      matrix.determinant ^ 2 * original.retained_clearance.bound /
        (1 + (matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2)) :=
  reflectedImage_clearance_ofValues_bound_proof original matrix invertible image interval origin mapped real imaginary

/-- Scan only the missing reflected image on supplied retained tables and actual reflected domain.

The original comparison and its clearance are read unchanged. This single
new increasing-parameter scan consumes the exact supplied image tables;
there is no intermediate reverse scan or rebuilt coefficient table.
-/
def compareReflectedImageOfValues (original : Comparison edge parameter)
    (matrix : Matrix2 Rational) (invertible : matrix.determinant ≠ 0)
    (image : PolynomialEdge) (interval : Interval.Bounds) (origin : Rational)
    (start : interval.lower = image.start) (stop : interval.upper = image.stop)
    (mapped : ∀ time, interval.Contains time → original.interval.Contains (origin - time))
    (real : ∀ time, interval.Contains time → image.realPart.eval time =
      matrix.a * edge.realPart.eval (origin - time) + matrix.b * edge.imagPart.eval (origin - time))
    (imaginary : ∀ time, interval.Contains time → image.imagPart.eval time =
      matrix.c * edge.realPart.eval (origin - time) + matrix.d * edge.imagPart.eval (origin - time))
    (proper : interval.lower < interval.upper) : Comparison image parameter :=
  ofResolution original.traversal.positive start stop (Resolution.scan
    (original.reflectedImage_clearance_ofValues matrix invertible image interval origin mapped real imaginary) proper)

/-- The complete reflected-image constructor retains its original comparison, supplied tables and one scanner. -/
private theorem compareReflectedImageOfValues_original_proof (original : Comparison edge parameter)
    (matrix : Matrix2 Rational) (invertible : matrix.determinant ≠ 0)
    (image : PolynomialEdge) (interval : Interval.Bounds) (origin : Rational)
    (start : interval.lower = image.start) (stop : interval.upper = image.stop)
    (mapped : ∀ time, interval.Contains time → original.interval.Contains (origin - time))
    (real : ∀ time, interval.Contains time → image.realPart.eval time =
      matrix.a * edge.realPart.eval (origin - time) + matrix.b * edge.imagPart.eval (origin - time))
    (imaginary : ∀ time, interval.Contains time → image.imagPart.eval time =
      matrix.c * edge.realPart.eval (origin - time) + matrix.d * edge.imagPart.eval (origin - time))
    (proper : interval.lower < interval.upper) :
    original.compareReflectedImageOfValues matrix invertible image interval origin start stop mapped real imaginary
      proper =
      ofResolution original.traversal.positive start stop (Resolution.scan
        (original.reflectedImage_clearance_ofValues matrix invertible image interval origin
      mapped real imaginary) proper) :=
  rfl

/-- The public factory law preserves the exact original operands without exposing its implementation. -/
theorem compareReflectedImageOfValues_original (original : Comparison edge parameter)
    (matrix : Matrix2 Rational) (invertible : matrix.determinant ≠ 0)
    (image : PolynomialEdge) (interval : Interval.Bounds) (origin : Rational)
    (start : interval.lower = image.start) (stop : interval.upper = image.stop)
    (mapped : ∀ time, interval.Contains time → original.interval.Contains (origin - time))
    (real : ∀ time, interval.Contains time → image.realPart.eval time =
      matrix.a * edge.realPart.eval (origin - time) + matrix.b * edge.imagPart.eval (origin - time))
    (imaginary : ∀ time, interval.Contains time → image.imagPart.eval time =
      matrix.c * edge.realPart.eval (origin - time) + matrix.d * edge.imagPart.eval (origin - time))
    (proper : interval.lower < interval.upper) :
    original.compareReflectedImageOfValues matrix invertible image interval origin start stop mapped real imaginary
      proper =
      ofResolution original.traversal.positive start stop (Resolution.scan
        (original.reflectedImage_clearance_ofValues matrix invertible image interval origin
      mapped real imaginary) proper) :=
  compareReflectedImageOfValues_original_proof original matrix invertible image interval origin start stop mapped real
    imaginary proper

/-- The actual reflected image comparison uses precisely the supplied original image interval. -/
private theorem compareReflectedImageOfValues_interval_proof (original : Comparison edge parameter)
    (matrix : Matrix2 Rational) (invertible : matrix.determinant ≠ 0)
    (image : PolynomialEdge) (interval : Interval.Bounds) (origin : Rational)
    (start : interval.lower = image.start) (stop : interval.upper = image.stop)
    (mapped : ∀ time, interval.Contains time → original.interval.Contains (origin - time))
    (real : ∀ time, interval.Contains time → image.realPart.eval time =
      matrix.a * edge.realPart.eval (origin - time) + matrix.b * edge.imagPart.eval (origin - time))
    (imaginary : ∀ time, interval.Contains time → image.imagPart.eval time =
      matrix.c * edge.realPart.eval (origin - time) + matrix.d * edge.imagPart.eval (origin - time))
    (proper : interval.lower < interval.upper) :
    (original.compareReflectedImageOfValues matrix invertible image interval origin
      start stop mapped real imaginary proper).interval = interval := rfl

/-- The public factory law preserves the exact original operands without exposing its implementation. -/
theorem compareReflectedImageOfValues_interval (original : Comparison edge parameter)
    (matrix : Matrix2 Rational) (invertible : matrix.determinant ≠ 0)
    (image : PolynomialEdge) (interval : Interval.Bounds) (origin : Rational)
    (start : interval.lower = image.start) (stop : interval.upper = image.stop)
    (mapped : ∀ time, interval.Contains time → original.interval.Contains (origin - time))
    (real : ∀ time, interval.Contains time → image.realPart.eval time =
      matrix.a * edge.realPart.eval (origin - time) + matrix.b * edge.imagPart.eval (origin - time))
    (imaginary : ∀ time, interval.Contains time → image.imagPart.eval time =
      matrix.c * edge.realPart.eval (origin - time) + matrix.d * edge.imagPart.eval (origin - time))
    (proper : interval.lower < interval.upper) :
    (original.compareReflectedImageOfValues matrix invertible image interval origin
      start stop mapped real imaginary proper).interval = interval :=
  compareReflectedImageOfValues_interval_proof original matrix invertible image interval origin start stop mapped real
    imaginary proper

/-- Whole reflected multiplication derives both actual endpoint directions and the original inverse scan readings.

The two independently retained comparisons keep their complete scans and
positive quadratic parameter. Genuine reflected endpoint times identify
the original terminal and initial samples, while the whole product law
retains both crossing carries and the signed raw endpoint correction.
-/
theorem reflected_multiply_readings {edge image : PolynomialEdge}
    (source : Comparison edge parameter) (target : Comparison image parameter)
    (proper : target.interval.lower < target.interval.upper) (origin : Rational)
    (initial : origin - target.interval.lower = source.interval.upper)
    (terminal : origin - target.interval.upper = source.interval.lower)
    (phase : Pair Rational parameter) (nonzero : phase ≠ 0)
    (actual : ∀ time, target.interval.Contains time → value image parameter time =
      phase * value edge parameter (origin - time)) :
    target.traversal.initial.direction = Direction.multiply source.traversal.positive
        (Direction.ofPair phase nonzero) source.traversal.terminal.direction ∧
      target.traversal.terminal.direction = Direction.multiply source.traversal.positive
        (Direction.ofPair phase nonzero) source.traversal.initial.direction ∧
      target.traversal.turn = source.traversal.turn.inverse ∧
      target.traversal.crossings + source.traversal.crossings =
        Direction.branchCarry target.traversal.initial.direction target.traversal.terminal.direction +
          Direction.branchCarry source.traversal.initial.direction source.traversal.terminal.direction -
            Direction.branchCarry source.traversal.turn.direction Direction.one ∧
      image.doubledWinding = -edge.doubledWinding -
        (Sign.Jump.signJump 1 (image.imagPart.eval target.interval.lower *
          (phase.im * edge.imagPart.eval source.interval.upper)) : Int) +
        Sign.Jump.signJump 1 (image.imagPart.eval target.interval.upper *
          (phase.im * edge.imagPart.eval source.interval.lower)) := by
  have firstValue := actual target.interval.lower ⟨Basic.le_refl _, target.interval.valid⟩
  rewrite [initial] at firstValue
  have lastValue := actual target.interval.upper ⟨target.interval.valid, Basic.le_refl _⟩
  rewrite [terminal] at lastValue
  have first := multiplied_sample source.traversal.terminal target.traversal.initial
    source.traversal.positive phase nonzero firstValue
  have last := multiplied_sample source.traversal.initial target.traversal.terminal
    source.traversal.positive phase nonzero lastValue
  have reading := source.reflected_similarity_readings target proper origin initial terminal phase nonzero
    (fun _ => 1) (fun _ _ => by decide)
    (fun time inside => (actual time inside).trans (Pair.scale_one _).symm)
  exact ⟨first, last, reading⟩

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
