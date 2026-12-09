module

import Purelib.Data.List.Flatten

import Purelib.Approximation.Gaussian.Observation.Transcript
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Plane.Metric.Bounds
import Purelib.RationalFunctions.Curve.Canonical.Line.Metric
import Purelib.RationalFunctions.Curve.Canonical.Line.Metric.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Metric.Period
import Purelib.RationalFunctions.Curve.Canonical.Line.Metric.Winding
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Program
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Partition
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Observation
import Purelib.Integration.Program.Gaussian.Cached.Basic
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.Integration.Program.Gaussian.Admission.Restriction
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.Geometry.Plane.Metric.Isometry
import Purelib.Geometry.Plane.Metric.Lifted
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Append
import Purelib.Data.List.Bijection
import Purelib.Data.List.Permutation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Uniform metric bounds on four original affine diamond curves

The same original finite vertex, curve and derivative banks supply every
physical point and genuine tangent. Three retained positive Gram forms have
different original determinant parameters. Their whole-path quadrance and
turning-rate bounds are derived before any numerical integral is requested.
-/

namespace TestPurelib.Geometry.Rational.MetricTurningBounds

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Projective.Homography
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → PartitionCell
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- Retain the five actual axis vertices, including the original repeated closing endpoint. -/
private def vertices : VectorData Canonical 5 :=
  .cons ⟨1, 0⟩ (.cons ⟨0, 1⟩ (.cons ⟨-1, 0⟩ (.cons ⟨0, -1⟩ (.cons ⟨1, 0⟩ .nil))))

/-- Materialize all four original affine segments once from adjacent retained vertex occurrences. -/
private def curves := vectorOfFn fun index : Fin 4 =>
  Line.segment (vertices index.castSucc) (vertices index.succ)

/-- Each original curve retains the same original adjacent vertex owners. -/
private theorem curves_eq (index : Fin 4) : curves index =
    Line.segment (vertices index.castSucc) (vertices index.succ) := vectorOfFn_apply _ index

/-- Materialize each genuine original quotient derivative cache once before any pointwise reading. -/
private def differentials := DependentVector.ofFn fun index : Fin 4 =>
  RationalCurve.Differential.ofCurve (curves index)

/-- Read both physical coordinates from one evaluation of the same original curve. -/
private def position (index : Fin 4) (time : Rational) : Point Rational :=
  let reading := (curves index).point time
  ⟨reading.re, reading.im⟩

/-- Read the actual quotient tangent from the original stored derivative bank once. -/
private def tangent (index : Fin 4) (time : Rational) : Point Rational :=
  let reading := (differentials.get index).tangent time
  ⟨reading.re, reading.im⟩

/-- Actual physical point readings follow the original affine endpoint interpolation. -/
private theorem position_eq (index : Fin 4) (time : Rational) : position index time =
    ⟨(vertices index.castSucc).re + time * ((vertices index.succ).re - (vertices index.castSucc).re),
      (vertices index.castSucc).im + time * ((vertices index.succ).im - (vertices index.castSucc).im)⟩ := by
  dsimp only [position]
  rewrite [curves_eq, Line.segment_point]
  rfl

/-- Genuine original tangent readings recover the adjacent original endpoint displacement. -/
private theorem tangent_eq (index : Fin 4) (time : Rational) : tangent index time =
    ⟨((vertices index.succ) - vertices index.castSucc).re,
      ((vertices index.succ) - vertices index.castSucc).im⟩ := by
  have reading := Line.segment_tangent (vertices index.castSucc) (vertices index.succ)
    ((differentials.get index).cast (curves_eq index)) time
  rewrite [RationalCurve.Differential.cast_tangent] at reading
  dsimp only [tangent]
  rewrite [reading]
  rfl

/-- The actual original physical points have their four directed diamond coordinate formulas. -/
private theorem axis_positions (time : Rational) :
    position 0 time = ⟨1 - time, time⟩ ∧ position 1 time = ⟨-time, 1 - time⟩ ∧
      position 2 time = ⟨-(1 - time), -time⟩ ∧ position 3 time = ⟨time, -(1 - time)⟩ := by
  constructor
  · rewrite [position_eq]
    apply Point.ext
    · change 1 + time * (0 - 1) = 1 - time
      ring1
    · change 0 + time * (1 - 0) = time
      ring1
  · constructor
    · rewrite [position_eq]
      apply Point.ext
      · change 0 + time * (-1 - 0) = -time
        ring1
      · change 1 + time * (0 - 1) = 1 - time
        ring1
    · constructor
      · rewrite [position_eq]
        apply Point.ext
        · change -1 + time * (0 - -1) = -(1 - time)
          ring1
        · change 0 + time * (-1 - 0) = -time
          ring1
      · rewrite [position_eq]
        apply Point.ext
        · change 0 + time * (1 - 0) = time
          ring1
        · change -1 + time * (0 - -1) = -(1 - time)
          ring1

/-- The original stored quotient derivatives have the actual four axis displacements. -/
private theorem axis_tangents (time : Rational) :
    tangent 0 time = ⟨-1, 1⟩ ∧ tangent 1 time = ⟨-1, -1⟩ ∧
      tangent 2 time = ⟨1, -1⟩ ∧ tangent 3 time = ⟨1, 1⟩ := by
  constructor
  · rewrite [tangent_eq]
    decide
  · constructor
    · rewrite [tangent_eq]
      decide
    · constructor <;> rewrite [tangent_eq] <;> decide

/-- Every actual point on each complete original segment belongs to the same coordinate L1 diamond. -/
theorem whole_path_normalized (index : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Fraction.abs (position index time).x + Fraction.abs (position index time).y = 1 := by
  have positions : ∀ entry : Fin 4, entry = 0 ∨ entry = 1 ∨ entry = 2 ∨ entry = 3 := by decide
  have oppositeNonnegative := Arithmetic.sub_nonneg_direct upper
  rcases positions index with rfl | rfl | rfl | rfl
  · rewrite [(axis_positions time).1]
    change Fraction.abs (1 - time) + Fraction.abs time = 1
    rewrite [Bounds.Abs.abs_of_nonnegative oppositeNonnegative, Bounds.Abs.abs_of_nonnegative lower]
    ring1
  · rewrite [(axis_positions time).2.1]
    change Fraction.abs (-time) + Fraction.abs (1 - time) = 1
    rewrite [Bounds.Abs.abs_neg_direct, Bounds.Abs.abs_of_nonnegative lower,
      Bounds.Abs.abs_of_nonnegative oppositeNonnegative]
    ring1
  · rewrite [(axis_positions time).2.2.1]
    change Fraction.abs (-(1 - time)) + Fraction.abs (-time) = 1
    rewrite [Bounds.Abs.abs_neg_direct, Bounds.Abs.abs_neg_direct,
      Bounds.Abs.abs_of_nonnegative oppositeNonnegative, Bounds.Abs.abs_of_nonnegative lower]
    ring1
  · rewrite [(axis_positions time).2.2.2]
    change Fraction.abs time + Fraction.abs (-(1 - time)) = 1
    rewrite [Bounds.Abs.abs_neg_direct, Bounds.Abs.abs_of_nonnegative lower,
      Bounds.Abs.abs_of_nonnegative oppositeNonnegative]
    ring1

/-- Every genuine original affine tangent has determinant numerator one against its same physical position. -/
theorem whole_path_numerator (index : Fin 4) (time : Rational) :
    positionDeterminant (position index time) (tangent index time) = 1 := by
  have positions : ∀ entry : Fin 4, entry = 0 ∨ entry = 1 ∨ entry = 2 ∨ entry = 3 := by decide
  rcases positions index with rfl | rfl | rfl | rfl
  · rewrite [(axis_positions time).1, (axis_tangents time).1]
    dsimp only [positionDeterminant]
    ring1
  · rewrite [(axis_positions time).2.1, (axis_tangents time).2.1]
    dsimp only [positionDeterminant]
    ring1
  · rewrite [(axis_positions time).2.2.1, (axis_tangents time).2.2.1]
    dsimp only [positionDeterminant]
    ring1
  · rewrite [(axis_positions time).2.2.2, (axis_tangents time).2.2.2]
    dsimp only [positionDeterminant]
    ring1

/-- Retain three original positive forms with determinant parameters five, three and eleven. -/
private def forms : VectorData (Gram Rational) 3 :=
  .cons (Gram.ofCoefficients 2 1 3) (.cons (Gram.ofCoefficients 1 0 3)
    (.cons (Gram.ofCoefficients 3 (-2) 5) .nil))

/-- The same actual three matrix and determinant caches have positive original principal minors. -/
private theorem forms_positive : ∀ index : Fin 3, (forms index).Positive := by
  change ∀ index : Fin 3, 0 < (forms index).matrix.a ∧ 0 < (forms index).determinant
  decide

/-- The original finite form bank retains three different exact lower and upper quadrance bounds. -/
theorem original_bounds :
    (forms 0).quadranceLowerBound = 1 / 2 ∧ (forms 0).quadranceUpperBound = 7 ∧
      (forms 1).quadranceLowerBound = 3 / 8 ∧ (forms 1).quadranceUpperBound = 4 ∧
        (forms 2).quadranceLowerBound = 11 / 16 ∧ (forms 2).quadranceUpperBound = 12 := by decide

/-- Every complete original segment has the same retained form's genuine uniform quadrance clearance and upper bound. -/
theorem whole_path_bounds (form : Fin 3) (edge : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (forms form).quadranceLowerBound ≤ (forms form).quadrance (position edge time) ∧
      (forms form).quadrance (position edge time) ≤ (forms form).quadranceUpperBound :=
  ⟨(forms form).quadrance_lower_of_l1 (forms_positive form) _ (whole_path_normalized edge time lower upper),
    (forms form).quadrance_upper_of_l1 (forms_positive form) _ (whole_path_normalized edge time lower upper)⟩

/-- Original position and genuine tangent read the metric turning form as the reciprocal of their same quadrance. -/
theorem original_rate (form : Fin 3) (edge : Fin 4) (time : Rational) :
    (forms form).turningForm (position edge time) (tangent edge time) =
      1 / (forms form).quadrance (position edge time) := by
  change positionDeterminant (position edge time) (tangent edge time) / _ = _
  rewrite [whole_path_numerator]
  rfl

/-- The genuine determinant-parameter turning rate has proved rational bounds on each whole original path. -/
theorem whole_path_turning_bounds (form : Fin 3) (edge : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    1 / (forms form).quadranceUpperBound ≤
        Differential.eta ((forms form).turn ⟨1, 0⟩ (position edge time))
          ((forms form).turn ⟨1, 0⟩ (tangent edge time)) ∧
      Differential.eta ((forms form).turn ⟨1, 0⟩ (position edge time))
          ((forms form).turn ⟨1, 0⟩ (tangent edge time)) ≤ 1 / (forms form).quadranceLowerBound := by
  rewrite [← (forms form).turningForm_eq_eta (forms_positive form) ⟨1, 0⟩ _ _ (by decide)]
  have nonnegative : 0 ≤ positionDeterminant (position edge time) (tangent edge time) := by
    rewrite [whole_path_numerator]
    decide
  have bounds := (forms form).turningForm_bounds_of_l1 (forms_positive form) _ _
    (whole_path_normalized edge time lower upper) nonnegative
  rewrite [whole_path_numerator] at bounds
  exact bounds

/-- Each actual original metric-turn path has the same positive whole-path norm clearance from its retained base. -/
theorem whole_path_turn_norm (form : Fin 3) (edge : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 < (forms form).quadrance (⟨1, 0⟩ : Point Rational) * (forms form).quadranceLowerBound ∧
      (forms form).quadrance (⟨1, 0⟩ : Point Rational) * (forms form).quadranceLowerBound ≤
        ((forms form).turn ⟨1, 0⟩ (position edge time)).norm :=
  ⟨Arithmetic.mul_pos_direct ((forms form).quadrance_pos (forms_positive form) ⟨1, 0⟩ (by decide))
      ((forms form).quadranceLowerBound_pos (forms_positive form)),
    (forms form).turn_norm_lower_of_l1 (forms_positive form) ⟨1, 0⟩ _ (whole_path_normalized edge time lower upper)⟩

/-- Every original adjacent diamond vertex pair has its actual positive coordinate determinant. -/
private theorem vertices_oriented : ∀ edge : Fin 4,
    0 < positionDeterminant
      (⟨(vertices edge.castSucc).re, (vertices edge.castSucc).im⟩ : Point Rational)
      ⟨(vertices edge.succ).re, (vertices edge.succ).im⟩ := by decide

/-- Each original retained diamond endpoint is a genuine nonzero physical vector. -/
private theorem vertices_nonzero : ∀ index : Fin 5,
    (⟨(vertices index).re, (vertices index).im⟩ : Point Rational) ≠ ⟨0, 0⟩ := by decide

/-- Materialize each original form's five actual metric-turn endpoint occurrences once. -/
private def imageVertices := vectorOfFn fun form : Fin 3 => vectorOfFn fun index : Fin 5 =>
  Line.metricPoint (forms form) ⟨1, 0⟩ (vertices index)

/-- Actual target segments consume the same stored adjacent transformed endpoint occurrences. -/
private def imageCurves := vectorOfFn fun form : Fin 3 => vectorOfFn fun edge : Fin 4 =>
  Line.segment (imageVertices form edge.castSucc) (imageVertices form edge.succ)

/-- The same target segment retains the original form, base and physical endpoint parents. -/
private theorem imageCurves_eq (form : Fin 3) (edge : Fin 4) : imageCurves form edge =
    Line.metricSegment (forms form) ⟨1, 0⟩ (vertices edge.castSucc) (vertices edge.succ) := by
  dsimp only [imageCurves, imageVertices]
  rewrite [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply,
    vectorOfFn_apply]
  rfl

/-- Each actual target curve keeps its own genuine quotient derivative bank, computed once. -/
private def imageDifferentials := DependentVector.ofFn fun form : Fin 3 =>
  DependentVector.ofFn fun edge : Fin 4 => RationalCurve.Differential.ofCurve (imageCurves form edge)

/-- Actual target preparations adopt those exact stored derivatives before any scanner is constructed. -/
private def imagePreparations := DependentVector.ofFn fun form : Fin 3 =>
  DependentVector.ofFn fun edge : Fin 4 =>
    Prepared.ofDifferential ((imageDifferentials.get form).get edge) 0 1

/-- A certified endpoint view retains the same original target preparation through its actual parent equation. -/
private def imagePrepared (form : Fin 3) (edge : Fin 4) : Prepared
    (Line.metricSegment (forms form) ⟨1, 0⟩ (vertices edge.castSucc) (vertices edge.succ)) 0 1 :=
  imageCurves_eq form edge ▸ (imagePreparations.get form).get edge

/-- Each same target preparation independently constructs its original-determinant scanner from derived clearance. -/
private def imageComparisons := DependentVector.ofFn fun form : Fin 3 =>
  DependentVector.ofFn fun edge : Fin 4 =>
    Line.metricComparison (forms form) (forms_positive form) ⟨1, 0⟩ (by decide)
      (vertices edge.castSucc) (vertices edge.succ) (imagePrepared form edge) (vertices_oriented edge)

/-- The actual transformed point is the metric turn of the same retained physical curve point. -/
example (form : Fin 3) (edge : Fin 4) (time : Rational) :
    (imageCurves form edge).point time = Line.metricPoint (forms form) ⟨1, 0⟩ ((curves edge).point time) := by
  rewrite [imageCurves_eq, curves_eq]
  exact Line.metricSegment_point (forms form) ⟨1, 0⟩ _ _ time

/-- Each actual original target scan realizes the positive metric turn between its same physical endpoint vectors. -/
private theorem image_turn (form : Fin 3) (edge : Fin 4) :
    (((imageComparisons.get form).get edge).traversal.turn) = Lifted.positiveTurn (forms_positive form).2
      ((forms form).direction (forms_positive form)
        ⟨(vertices edge.castSucc).re, (vertices edge.castSucc).im⟩
        ⟨(vertices edge.succ).re, (vertices edge.succ).im⟩
        (vertices_nonzero edge.castSucc) (vertices_nonzero edge.succ)) :=
  Line.metric_turn (forms form) (forms_positive form) ⟨1, 0⟩ (by decide)
    (vertices edge.castSucc) (vertices edge.succ) (imagePrepared form edge)
    ((imageComparisons.get form).get edge) (vertices_nonzero edge.castSucc) (vertices_nonzero edge.succ)
    (vertices_oriented edge)

/-- The actual four original scans complete one full positive turn in each same original determinant parameter. -/
example (form : Fin 3) :
    Lifted.compose
      (Lifted.compose (((imageComparisons.get form).get 0).traversal.turn)
        (((imageComparisons.get form).get 1).traversal.turn))
      (Lifted.compose (((imageComparisons.get form).get 2).traversal.turn)
        (((imageComparisons.get form).get 3).traversal.turn)) = Lifted.fullTurn (forms_positive form).2 := by
  rewrite [image_turn form 0, image_turn form 1, image_turn form 2, image_turn form 3]
  exact (forms form).positiveTurn_antipodal (forms_positive form) ⟨1, 0⟩ ⟨0, 1⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The same actual image and original derivative caches read the genuine metric action on each tangent. -/
example (form : Fin 3) (edge : Fin 4) (time : Rational) :
    ((imageDifferentials.get form).get edge).tangent time =
      Line.metricPoint (forms form) ⟨1, 0⟩ ((differentials.get edge).tangent time) := by
  have actual := Line.metricSegment_tangent (forms form) ⟨1, 0⟩ (vertices edge.castSucc) (vertices edge.succ)
    ((differentials.get edge).cast (curves_eq edge))
    (((imageDifferentials.get form).get edge).cast (imageCurves_eq form edge)) time
  rewrite [RationalCurve.Differential.cast_tangent, RationalCurve.Differential.cast_tangent] at actual
  exact actual

/-- The same actual image preparation and original derivative read the physical Gram turning rate. -/
example (form : Fin 3) (edge : Fin 4) (time : Rational) :
    Differential.eta ((imagePrepared form edge).position (forms form).determinant time)
      ((imagePrepared form edge).tangent (forms form).determinant time) =
        (forms form).turningForm (position edge time) (tangent edge time) := by
  have actual := Line.metric_eta (forms form) (forms_positive form) ⟨1, 0⟩ (by decide)
    (vertices edge.castSucc) (vertices edge.succ) (imagePrepared form edge)
    ((differentials.get edge).cast (curves_eq edge)) time
  rewrite [RationalCurve.Differential.cast_tangent] at actual
  have source := congrArg (fun curve : RationalCurve => curve.point time) (curves_eq edge)
  rewrite [← source] at actual
  exact actual

/-- Every actual image path has the same original Gram diamond's uniform positive metric norm floor. -/
example (form : Fin 3) (edge : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (forms form).quadrance (⟨1, 0⟩ : Point Rational) * (forms form).quadranceLowerBound ≤
      (Path.value (imagePrepared form edge).edge (forms form).determinant time).norm := by
  have original := whole_path_normalized edge time lower upper
  change Fraction.abs ((curves edge).point time).re + Fraction.abs ((curves edge).point time).im = 1 at original
  rewrite [curves_eq] at original
  exact Line.metric_norm_lower (forms form) (forms_positive form) ⟨1, 0⟩
    (vertices edge.castSucc) (vertices edge.succ) (imagePrepared form edge) time original

/-- Retain an actual orientation-preserving shear chart before comparing its two original Gram forms. -/
private def chartMatrix : Purelib.LinearAlgebra.Coordinates2.Matrix Rational := ⟨1, 1, 0, 1⟩

/-- The original target Gram form has the actual scaled pullback required by this same shear chart. -/
private def targetForm : Gram Rational := Gram.ofCoefficients 4 (-2) 6

/-- The actual oriented chart and nonzero scale give covariance on every original physical diamond curve and tangent. -/
example (edge : Fin 4) (time : Rational) :
    0 < chartMatrix.determinant ∧ (2 : Rational) ≠ 0 ∧
      targetForm.turningForm (Point.Vector.transform chartMatrix (position edge time))
          (Point.Vector.transform chartMatrix (tangent edge time)) =
        (chartMatrix.determinant / 2) * (forms 0).turningForm (position edge time) (tangent edge time) :=
  ⟨by decide, by decide, Gram.turningForm_similarity (forms 0) targetForm chartMatrix 2 (by decide) _ _⟩

/-- Cache the original axis partition of the first Gram form's actual second transformed segment. -/
private def radialPartition := Line.Radial.partition (imageVertices 0 1) (imageVertices 0 2)

/-- Retain its actual first bounded interval from the same computed partition cache. -/
private def radialCell : PartitionCell := radialPartition.intervals[0]'(by decide)

/-- The bounded cell is an original occurrence of the retained partition, rather than a replacement interval. -/
private theorem radialCell_mem : radialCell ∈ radialPartition.intervals := List.getElem_mem (by decide)

/-- Read the actual original transformed segment through its same retained adjacent endpoint occurrences. -/
private theorem radial_source : imageCurves 0 1 = Line.segment (imageVertices 0 1) (imageVertices 0 2) := by
  dsimp only [imageCurves]
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- Cache the original varying-radius parameter matrix from that actual metric-image segment. -/
private def radialMatrix := Line.Radial.parameterMatrix
  (Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) radialCell) (imageVertices 0 1) (imageVertices 0 2)

/-- Compute the same original cell's actual normalized matrix once. -/
private def radialNormalized := Parameter.normalize radialMatrix radialCell.lower radialCell.upper

/-- Retain the actual original endpoint floor used by all denominator and true derivative bounds. -/
private def radialMinimum := Line.Radial.floor
  (Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) radialCell)
  (imageVertices 0 1) (imageVertices 0 2) radialCell

/-- Restrict the same original metric-image preparation, preserving its actual derivative and coordinate caches. -/
private def radialPrepared := ((imagePreparations.get 0).get 1).restrict radialCell.lower radialCell.upper

/-- Construct the projected quotient from that same actual original image curve and retained parameter matrix. -/
private def radialProjected := Line.Radial.project (imageCurves 0 1) radialMatrix

/-- Retain the genuine projected derivative bank once, independent of every original physical cache. -/
private def radialDifferential := RationalCurve.Differential.ofCurve radialProjected

/-- Adopt the same projected derivative on the same actual original cut interval. -/
private def radialProjectedPrepared :=
  Prepared.ofDifferential radialDifferential radialCell.lower radialCell.upper

/-- Adopt the first original physical diamond curve's retained derivative on the actual mapped endpoint interval. -/
private def radialCanonicalPrepared := Prepared.ofDifferential (differentials.get 0)
  (Parameter.value radialMatrix radialCell.lower) (Parameter.value radialMatrix radialCell.upper)

/-- The canonical curve is the same original physical diamond side selected by the actual cut quadrant. -/
private theorem radial_canonical : curves 0 = Line.Radial.diamondSide
    (Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) radialCell) := by
  have actualQuadrant : Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) radialCell = 0 := by decide
  rewrite [actualQuadrant, curves_eq, Line.Radial.diamondSide]
  apply congrArg₂ Line.segment
  · apply Basic.ext <;> decide
  · apply Basic.ext <;> decide

/-- The actual metric-image cell has two positive widths and a genuinely nonconstant normalized denominator. -/
example : 0 < radialCell.upper - radialCell.lower ∧
    0 < Parameter.value radialMatrix radialCell.upper - Parameter.value radialMatrix radialCell.lower ∧
      radialNormalized.c ≠ 0 := by
  have widths := Line.Radial.normalized_widths_positive (imageVertices 0 1) (imageVertices 0 2)
    radialPartition (by decide) radialCell_mem radialMatrix rfl
  exact ⟨widths.1, widths.2, by decide⟩

/-- The same original metric curve and derivative caches satisfy the normalized coefficient chain in parameter five. -/
example (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    radialPrepared.turningCoefficient (forms 0).determinant time =
      radialCanonicalPrepared.turningCoefficient (forms 0).determinant (Parameter.value radialNormalized time) *
        (⟨Parameter.derivative radialNormalized time, 0⟩ : Canonical) := by
  have positive := Line.Radial.normalized_positive (imageVertices 0 1) (imageVertices 0 2)
    radialPartition (by decide) radialCell_mem radialMatrix radialNormalized rfl rfl time ⟨lower, upper⟩
  rewrite [radialNormalized, Parameter.normalize_denominator] at positive
  exact Line.Radial.normalized_coefficient (imageCurves 0 1) (curves 0) radialMatrix radialNormalized _
    (imageVertices 0 1) (imageVertices 0 2) radial_source rfl radial_canonical radialPrepared
    radialProjectedPrepared radialCanonicalPrepared rfl rfl rfl (forms 0).determinant time
    (forms_positive 0).2 (by decide) (by decide) (by decide) positive.ne'

/-- Genuine admissions for the actual metric cell and original canonical side derive their paid sample comparison. -/
example (canonicalProgram sourceProgram : RefinementProgram)
    (canonicalAdmitted : canonicalProgram.Admits
      (radialCanonicalPrepared.turningCoefficient (forms 0).determinant))
    (sourceAdmitted : sourceProgram.Admits (radialPrepared.turningCoefficient (forms 0).determinant)) (stage : Nat) :
    Norm.Basic.normSq
      ((canonicalProgram.model stage).integralSample - (sourceProgram.model stage).integralSample) ≤
        quarterRadius
          (4 * ((radialNormalized.determinant ^ 2 / radialMinimum ^ 4) * canonicalProgram.errorScale +
            sourceProgram.errorScale)) stage :=
  Line.Radial.normalized_sample_le (imageVertices 0 1) (imageVertices 0 2) radialPartition (by decide)
    radialCell_mem (imageCurves 0 1) (curves 0) radialMatrix radialNormalized radialMinimum radial_source
    rfl rfl rfl radial_canonical radialPrepared radialProjectedPrepared radialCanonicalPrepared rfl rfl
    (forms 0).determinant (forms_positive 0).2 canonicalProgram sourceProgram canonicalAdmitted sourceAdmitted stage

/-- Both original programs compare through the proved geometric chain and whole-cell admissions. -/
example (canonicalProgram sourceProgram : RefinementProgram)
    (canonicalAdmitted : canonicalProgram.Admits
      (radialCanonicalPrepared.turningCoefficient (forms 0).determinant))
    (sourceAdmitted : sourceProgram.Admits (radialPrepared.turningCoefficient (forms 0).determinant)) :
    Purelib.Approximation.Gaussian.Equivalence.NamedEquivalent canonicalProgram.output.name sourceProgram.output.name :=
  Line.Radial.normalized_output_equivalent (imageVertices 0 1) (imageVertices 0 2) radialPartition (by decide)
    radialCell_mem (imageCurves 0 1) (curves 0) radialMatrix radialNormalized radialMinimum radial_source
    rfl rfl rfl radial_canonical radialPrepared radialProjectedPrepared radialCanonicalPrepared rfl rfl
    (forms 0).determinant (forms_positive 0).2 canonicalProgram sourceProgram canonicalAdmitted sourceAdmitted

namespace RadialBank

/-- Read each actual cell from the same original retained partition and bounded occurrence. -/
private abbrev cell (index : Fin radialPartition.count) := Line.Radial.cellAt radialPartition index

/-- Retain the original canonical curve selected by each actual cut quadrant. -/
private def canonicalCurves := vectorOfFn fun index : Fin radialPartition.count =>
  curves (Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) (cell index))

/-- Cache every actual original side matrix once in the original cut order. -/
private def matrices := vectorOfFn fun index : Fin radialPartition.count => Line.Radial.parameterMatrix
  (Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) (cell index)) (imageVertices 0 1) (imageVertices 0 2)

/-- Cache each normalized parameter from that same stored matrix and its actual source endpoints. -/
private def normalizations := vectorOfFn fun index : Fin radialPartition.count =>
  Parameter.normalize (matrices index) (cell index).lower (cell index).upper

/-- Cache the original closed-cell endpoint floors without changing the cell bank or its order. -/
private def minimums := vectorOfFn fun index : Fin radialPartition.count => Line.Radial.floor
  (Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) (cell index))
  (imageVertices 0 1) (imageVertices 0 2) (cell index)

/-- Every original physical diamond curve is the actual side of its same original bounded quadrant. -/
private theorem curves_side (index : Fin 4) : curves index = Line.Radial.diamondSide index := by
  have cases : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases cases index with rfl | rfl | rfl | rfl <;> rewrite [curves_eq, Line.Radial.diamondSide] <;>
    apply congrArg₂ Line.segment <;> apply Basic.ext <;> decide

/-- Adopt the same original image preparation on all actual original partition cells. -/
private def originals := DependentVector.ofFn fun index : Fin radialPartition.count =>
  ((imagePreparations.get 0).get 1).restrict (cell index).lower (cell index).upper

/-- Materialize all projected curves once from the same original image curve and stored side matrices. -/
private def projectedCurves := vectorOfFn fun index : Fin radialPartition.count =>
  Line.Radial.project (imageCurves 0 1) (matrices index)

/-- Each projected curve retains its genuine original formal derivative cache. -/
private def projectedDifferentials := DependentVector.ofFn fun index : Fin radialPartition.count =>
  RationalCurve.Differential.ofCurve (projectedCurves index)

/-- Adopt the retained projected derivatives on their same actual original cell bounds. -/
private def projectedPreparations := DependentVector.ofFn fun index : Fin radialPartition.count =>
  Prepared.ofDifferential (projectedDifferentials.get index)
    (cell index).lower (cell index).upper

/-- A certified curve-index view preserves the same original projected preparation and its derivative cache. -/
private def target (index : Fin radialPartition.count) : Prepared
    (Line.Radial.project (imageCurves 0 1) (matrices index)) (cell index).lower (cell index).upper := by
  have same : projectedCurves index = Line.Radial.project (imageCurves 0 1) (matrices index) :=
    vectorOfFn_apply (fun index : Fin radialPartition.count =>
      Line.Radial.project (imageCurves 0 1) (matrices index)) index
  exact same ▸ projectedPreparations.get index

/-- Materialize the certified target views without reconstructing any projected derivative or preparation. -/
private def targets := DependentVector.ofFn target

/-- Adopt the original physical derivative of each actual canonical side on its true mapped endpoint interval. -/
private def canonicals := DependentVector.ofFn fun index : Fin radialPartition.count =>
  let quadrant := Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) (cell index)
  have same : canonicalCurves index = curves quadrant := vectorOfFn_apply
    (fun index : Fin radialPartition.count =>
      curves (Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) (cell index))) index
  let differential : RationalCurve.Differential (canonicalCurves index) :=
    (differentials.get quadrant).cast same.symm
  Prepared.ofDifferential differential
    (Parameter.value (matrices index) (cell index).lower) (Parameter.value (matrices index) (cell index).upper)

/-- The bounded cell enumeration reads both actual original cells, with their shared cut and original order. -/
example : (List.ofFn (fun index : Fin radialPartition.count => index)).map (Line.Radial.cellAt radialPartition) =
    radialPartition.intervals := Line.Radial.cellAt_word radialPartition

/-- Genuine admitted source/canonical banks compare over every actual original cut occurrence in order.

The two actual program vectors are retained inputs. The construction derives
each head comparison from the same metric-image geometry, then shares both
actual ordered tail folds. It assumes no whole-bank or period balance.
-/
private def comparison (canonicalPrograms sourcePrograms : VectorData RefinementProgram radialPartition.count)
    (canonicalAdmitted : ∀ index, (canonicalPrograms index).Admits
      ((canonicals.get index).turningCoefficient (forms 0).determinant))
    (sourceAdmitted : ∀ index, (sourcePrograms index).Admits
      ((originals.get index).turningCoefficient (forms 0).determinant)) :
    RefinementProgram.OutputSumComparison
      ((List.ofFn (fun index : Fin radialPartition.count => index)).map (fun index => canonicalPrograms index))
      ((List.ofFn (fun index : Fin radialPartition.count => index)).map (fun index => sourcePrograms index)) :=
  Line.Radial.normalized_bank_compare (imageVertices 0 1) (imageVertices 0 2) radialPartition (by decide)
    (imageCurves 0 1) radial_source canonicalCurves matrices normalizations minimums
    (fun index => vectorOfFn_apply _ index) (fun index => vectorOfFn_apply _ index)
    (fun index => vectorOfFn_apply _ index)
    (fun index => (vectorOfFn_apply _ index).trans (curves_side _))
    originals targets canonicals (forms 0).determinant (forms_positive 0).2 canonicalPrograms sourcePrograms
    canonicalAdmitted sourceAdmitted

/-- Reading the retained fold comparison reuses both original ordered program banks. -/
example (canonicalPrograms sourcePrograms : VectorData RefinementProgram radialPartition.count)
    (canonicalAdmitted : ∀ index, (canonicalPrograms index).Admits
      ((canonicals.get index).turningCoefficient (forms 0).determinant))
    (sourceAdmitted : ∀ index, (sourcePrograms index).Admits
      ((originals.get index).turningCoefficient (forms 0).determinant)) :
    Purelib.Approximation.Gaussian.Equivalence.NamedEquivalent
      (RefinementProgram.outputSum
        ((List.ofFn (fun index : Fin radialPartition.count => index)).map (fun index => canonicalPrograms index))).name
      (RefinementProgram.outputSum
        ((List.ofFn (fun index : Fin radialPartition.count => index)).map (fun index => sourcePrograms index))).name :=
  (comparison canonicalPrograms sourcePrograms canonicalAdmitted sourceAdmitted).comparison

/-- The same actual cell's affine unit coordinate remains within the original whole image-segment interval. -/
private theorem source_inside (index : Fin radialPartition.count) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ (cell index).lower + ((cell index).upper - (cell index).lower) * time ∧
      (cell index).lower + ((cell index).upper - (cell index).lower) * time ≤ 1 := by
  have endpoints := radialPartition.interval_bounds (Line.Radial.cellAt_mem radialPartition index)
  have result := Purelib.Geometry.Rational.Box.coordinate_between
    ⟨endpoints.1, (cell index).ordered.le.trans endpoints.2⟩
    ⟨endpoints.1.trans (cell index).ordered.le, endpoints.2⟩ ⟨lower, upper⟩
  change 0 ≤ (cell index).lower + time * ((cell index).upper - (cell index).lower) ∧
    (cell index).lower + time * ((cell index).upper - (cell index).lower) ≤ 1 at result
  rewrite [show (cell index).lower + time * ((cell index).upper - (cell index).lower) =
    (cell index).lower + ((cell index).upper - (cell index).lower) * time by ring1] at result
  exact result

/-- The same actual image curve reads the original Gram turn independently of its retained interval bounds. -/
private theorem source_position (index : Fin radialPartition.count) (time : Rational) :
    (originals.get index).position (forms 0).determinant time = (forms 0).turn ⟨1, 0⟩ (position 1 time) := by
  dsimp only [Prepared.position, position]
  rewrite [imageCurves_eq, Line.metricSegment_point, ← curves_eq 1]
  rfl

/-- Cache the same original metric diamond's genuine lower and upper transformed norm bounds. -/
private def sourceLower : Rational := (forms 0).quadrance ⟨1, 0⟩ * (forms 0).quadranceLowerBound

/-- Cache the original form's transformed upper norm bound separately from every source entry. -/
private def sourceUpper : Rational := (forms 0).quadrance ⟨1, 0⟩ * (forms 0).quadranceUpperBound

/-- Both actual cells retain the same genuine original metric norm bounds throughout their normalized intervals. -/
private theorem source_uniform (index : Fin radialPartition.count) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    sourceLower ≤ ((originals.get index).position (forms 0).determinant
      ((cell index).lower + ((cell index).upper - (cell index).lower) * time)).norm ∧
    ((originals.get index).position (forms 0).determinant
      ((cell index).lower + ((cell index).upper - (cell index).lower) * time)).norm ≤ sourceUpper := by
  have inside := source_inside index time lower upper
  rewrite [source_position, Gram.turn_norm]
  exact ⟨Arithmetic.mul_le_mul_of_nonneg_left_direct
      (whole_path_bounds 0 1 _ inside.1 inside.2).1 (Gram.quadrance_nonneg _ (forms_positive 0) _),
    Arithmetic.mul_le_mul_of_nonneg_left_direct
      (whole_path_bounds 0 1 _ inside.1 inside.2).2 (Gram.quadrance_nonneg _ (forms_positive 0) _)⟩

/-- Cache each actual original image-cell coefficient expression once, in its original cut order. -/
private def sourceExpressions := vectorOfFn fun index : Fin radialPartition.count =>
  let original := cell index
  Line.turningExpression (imageVertices 0 1) (imageVertices 0 2) (forms 0).determinant
    original.lower original.upper

/-- Adopt actual numerator readings from those same original expression caches to compute their squared bounds once. -/
private def sourceNumeratorBounds := vectorOfFn fun index : Fin radialPartition.count =>
  (Purelib.Polynomial.Ascending.Rational.Evaluation.scalarEval 0 (sourceExpressions index).numerator) ^ 2

/-- The actual retained bound is the original expression's constant geometric numerator square. -/
private theorem source_numerator (index : Fin radialPartition.count) : sourceNumeratorBounds index =
    (((cell index).upper - (cell index).lower) *
      ((imageVertices 0 1).re * (imageVertices 0 2).im -
        (imageVertices 0 1).im * (imageVertices 0 2).re)) ^ 2 := by
  dsimp only [sourceNumeratorBounds]
  rewrite [vectorOfFn_apply]
  have original : sourceExpressions index = Line.turningExpression (imageVertices 0 1) (imageVertices 0 2)
      (forms 0).determinant (cell index).lower (cell index).upper := vectorOfFn_apply
    (fun index : Fin radialPartition.count => Line.turningExpression (imageVertices 0 1) (imageVertices 0 2)
      (forms 0).determinant (cell index).lower (cell index).upper) index
  rewrite [original, Line.turningExpression_numerator,
    Purelib.Polynomial.Ascending.Rational.Evaluation.scalarEval_constant]
  rfl

/-- Every actual original source expression has genuine complete-cell denominator and numerator bounds. -/
private theorem source_bounds (index : Fin radialPartition.count) :
    RefinementProgram.RationalBounds (sourceExpressions index) sourceLower sourceUpper
      (sourceNumeratorBounds index) := by
  rewrite [source_numerator]
  exact Line.turningExpression_bounds (imageCurves 0 1) (imageVertices 0 1) (imageVertices 0 2) radial_source
    (originals.get index) (forms 0).determinant (sourceExpressions index) (vectorOfFn_apply _ index)
    sourceLower sourceUpper (by decide) (source_uniform index)

/-- Construct the actual original rational source program bank from those same stored expressions and proved bounds. -/
private def sourcePrograms := vectorOfFn fun index : Fin radialPartition.count =>
  RefinementProgram.ofRational (sourceExpressions index) sourceLower sourceUpper
    (sourceNumeratorBounds index) (source_bounds index)

/-- Every original source program genuinely admits its same retained curve preparation's turning coefficient. -/
private theorem source_admitted (index : Fin radialPartition.count) :
    (sourcePrograms index).Admits ((originals.get index).turningCoefficient (forms 0).determinant) := by
  have admitted := (RefinementProgram.ofRational_admits (sourceExpressions index) sourceLower sourceUpper
    (sourceNumeratorBounds index) (source_bounds index)).congr
      (fun time lower upper => Line.turningExpression_coefficient
        (imageCurves 0 1) (imageVertices 0 1) (imageVertices 0 2) radial_source (originals.get index)
        (forms 0).determinant (sourceExpressions index) (vectorOfFn_apply _ index) time
        ((by decide : (0 : Rational) < sourceLower).trans_le (source_uniform index time lower upper).1).ne')
  dsimp only [sourcePrograms]
  rewrite [vectorOfFn_apply]
  exact admitted

/-- The actual original mapped canonical endpoints both belong to the original unit diamond-side interval. -/
private theorem canonical_endpoints (index : Fin radialPartition.count) :
    (0 ≤ Parameter.value (matrices index) (cell index).lower ∧
      Parameter.value (matrices index) (cell index).lower ≤ 1) ∧
    (0 ≤ Parameter.value (matrices index) (cell index).upper ∧
      Parameter.value (matrices index) (cell index).upper ≤ 1) := by
  have first := Line.Radial.parameter_between (imageVertices 0 1) (imageVertices 0 2) radialPartition (by decide)
    (Line.Radial.cellAt_mem radialPartition index) (cell index).lower
    ⟨Basic.le_refl _, (cell index).ordered.le⟩
  have last := Line.Radial.parameter_between (imageVertices 0 1) (imageVertices 0 2) radialPartition (by decide)
    (Line.Radial.cellAt_mem radialPartition index) (cell index).upper
    ⟨(cell index).ordered.le, Basic.le_refl _⟩
  have matrix : matrices index = Line.Radial.parameterMatrix
      (Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) (cell index))
      (imageVertices 0 1) (imageVertices 0 2) := vectorOfFn_apply _ index
  rewrite [← matrix] at first last
  exact ⟨first, last⟩

/-- Interpolating between those same original mapped endpoints stays on the actual unit canonical side. -/
private theorem canonical_inside (index : Fin radialPartition.count) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ Parameter.value (matrices index) (cell index).lower +
        (Parameter.value (matrices index) (cell index).upper -
          Parameter.value (matrices index) (cell index).lower) * time ∧
    Parameter.value (matrices index) (cell index).lower +
        (Parameter.value (matrices index) (cell index).upper -
          Parameter.value (matrices index) (cell index).lower) * time ≤ 1 := by
  have result := Purelib.Geometry.Rational.Box.coordinate_between
    (canonical_endpoints index).1 (canonical_endpoints index).2 ⟨lower, upper⟩
  rewrite [Fraction.Field.mul_comm time] at result
  exact result

/-- Retain the original positive diagonal Gram representation of the same determinant-five pair norm. -/
private def parameterForm := Gram.ofCoefficients 1 0 (forms 0).determinant

/-- The same retained determinant parameter gives the original diagonal form positive principal minors. -/
private theorem parameter_positive : parameterForm.Positive := by
  change (0 : Rational) < 1 ∧ 0 < 5
  decide

/-- Cache the canonical whole-diamond norm floor once in its original determinant parameter. -/
private def canonicalLower := parameterForm.quadranceLowerBound

/-- Cache the same canonical whole-diamond norm ceiling independently of program entries. -/
private def canonicalUpper := parameterForm.quadranceUpperBound

/-- The canonical original curve owner is exactly its original physical segment at the actual bounded quadrant. -/
private theorem canonical_source (index : Fin radialPartition.count) : canonicalCurves index =
    Line.segment
      (vertices (Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) (cell index)).castSucc)
      (vertices (Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) (cell index)).succ) :=
  (vectorOfFn_apply _ index).trans (curves_eq _)

/-- The original canonical preparation reads the same diagonal norm on its actual physical curve coordinates. -/
private theorem canonical_norm (index : Fin radialPartition.count) (time : Rational) :
    ((canonicals.get index).position (forms 0).determinant time).norm =
      parameterForm.quadrance (position
        (Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) (cell index)) time) := by
  have curve : canonicalCurves index = curves
      (Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) (cell index)) := vectorOfFn_apply _ index
  dsimp only [Prepared.position]
  rewrite [curve]
  dsimp only [position, parameterForm]
  exact (Gram.diagonal_quadrance (forms 0).determinant
    (⟨((curves (Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) (cell index))).point time).re,
      ((curves (Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) (cell index))).point time).im⟩ :
        Point Rational)).symm

/-- Both actual canonical cells have genuine same-parameter norm bounds throughout their normalized intervals. -/
private theorem canonical_uniform (index : Fin radialPartition.count) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    canonicalLower ≤ ((canonicals.get index).position (forms 0).determinant
      (Parameter.value (matrices index) (cell index).lower +
        (Parameter.value (matrices index) (cell index).upper -
          Parameter.value (matrices index) (cell index).lower) * time)).norm ∧
    ((canonicals.get index).position (forms 0).determinant
      (Parameter.value (matrices index) (cell index).lower +
        (Parameter.value (matrices index) (cell index).upper -
          Parameter.value (matrices index) (cell index).lower) * time)).norm ≤ canonicalUpper := by
  let quadrant := Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) (cell index)
  let original := Parameter.value (matrices index) (cell index).lower +
    (Parameter.value (matrices index) (cell index).upper -
      Parameter.value (matrices index) (cell index).lower) * time
  have inside := canonical_inside index time lower upper
  have normalized := whole_path_normalized quadrant original inside.1 inside.2
  have norm := canonical_norm index original
  exact ⟨(parameterForm.quadrance_lower_of_l1 parameter_positive _ normalized).trans_eq norm.symm,
    norm.trans_le (parameterForm.quadrance_upper_of_l1 parameter_positive _ normalized)⟩

/-- Cache actual canonical coefficient expressions using the same original preparation's retained endpoint fields. -/
private def canonicalExpressions := vectorOfFn fun index : Fin radialPartition.count =>
  let original := canonicals.get index
  let edge := original.edge
  let quadrant := Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) (cell index)
  Line.turningExpression (vertices quadrant.castSucc) (vertices quadrant.succ) (forms 0).determinant
    edge.start edge.stop

/-- Original endpoint readbacks bind each actual expression to the unchanged original canonical preparation. -/
private theorem canonical_expression (index : Fin radialPartition.count) : canonicalExpressions index =
    Line.turningExpression
      (vertices (Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) (cell index)).castSucc)
      (vertices (Line.Radial.quadrant (imageVertices 0 1) (imageVertices 0 2) (cell index)).succ)
      (forms 0).determinant (Parameter.value (matrices index) (cell index).lower)
      (Parameter.value (matrices index) (cell index).upper) := by
  dsimp only [canonicalExpressions]
  rewrite [vectorOfFn_apply, Prepared.edge_start, Prepared.edge_stop]
  rfl

/-- Read and retain the actual canonical expressions' constant numerator squares from their same original tables. -/
private def canonicalNumeratorBounds := vectorOfFn fun index : Fin radialPartition.count =>
  (Purelib.Polynomial.Ascending.Rational.Evaluation.scalarEval 0 (canonicalExpressions index).numerator) ^ 2

/-- Actual closed-cell metric norm estimates and original numerator tables certify every canonical rational source. -/
private theorem canonical_bounds (index : Fin radialPartition.count) :
    RefinementProgram.RationalBounds (canonicalExpressions index) canonicalLower canonicalUpper
      (canonicalNumeratorBounds index) := by
  dsimp only [canonicalNumeratorBounds]
  rewrite [vectorOfFn_apply, canonical_expression, Line.turningExpression_numerator,
    Purelib.Polynomial.Ascending.Rational.Evaluation.scalarEval_constant]
  exact Line.turningExpression_bounds (canonicalCurves index) _ _ (canonical_source index)
    (canonicals.get index) (forms 0).determinant _ rfl canonicalLower canonicalUpper
    (parameterForm.quadranceLowerBound_pos parameter_positive) (canonical_uniform index)

/-- Construct every canonical original rational program from the same stored expression and genuine bounds. -/
private def canonicalPrograms := vectorOfFn fun index : Fin radialPartition.count =>
  RefinementProgram.ofRational (canonicalExpressions index) canonicalLower canonicalUpper
    (canonicalNumeratorBounds index) (canonical_bounds index)

/-- Actual original canonical programs genuinely admit the unchanged preparations' original turning coefficients. -/
private theorem canonical_admitted (index : Fin radialPartition.count) :
    (canonicalPrograms index).Admits ((canonicals.get index).turningCoefficient (forms 0).determinant) := by
  have admitted := (RefinementProgram.ofRational_admits (canonicalExpressions index) canonicalLower canonicalUpper
    (canonicalNumeratorBounds index) (canonical_bounds index)).congr
      (fun time lower upper => Line.turningExpression_coefficient
        (canonicalCurves index) _ _ (canonical_source index) (canonicals.get index)
        (forms 0).determinant (canonicalExpressions index) (canonical_expression index) time
        ((parameterForm.quadranceLowerBound_pos parameter_positive).trans_le
          (canonical_uniform index time lower upper).1).ne')
  dsimp only [canonicalPrograms]
  rewrite [vectorOfFn_apply]
  exact admitted

/-- Both actual rational-program banks derive the original ordered comparison from their proved admissions. -/
private def admittedComparison := comparison canonicalPrograms sourcePrograms canonical_admitted source_admitted

/-- All original cut occurrences now compare operationally without a supplied program admission or period balance. -/
example : Purelib.Approximation.Gaussian.Equivalence.NamedEquivalent
    (RefinementProgram.outputSum
      ((List.ofFn (fun index : Fin radialPartition.count => index)).map (fun index => canonicalPrograms index))).name
    (RefinementProgram.outputSum
      ((List.ofFn (fun index : Fin radialPartition.count => index)).map (fun index => sourcePrograms index))).name :=
  admittedComparison.comparison

end RadialBank

/-- Every retained metric-image curve has its genuine affine left-cut coefficient through the same derivative cache. -/
example (edge : Fin 4) (cut time : Rational) :
    (((imagePreparations.get 0).get edge).restrict 0 cut).turningCoefficient (forms 0).determinant time =
      ((imagePreparations.get 0).get edge).turningCoefficient (forms 0).determinant (cut * time) *
        (⟨cut, 0⟩ : Canonical) := by
  have actual := Prepared.turningCoefficient_restrict ((imagePreparations.get 0).get edge)
    0 cut (forms 0).determinant time
  rewrite [show (0 : Rational) + (1 - 0) * 0 = 0 by decide,
    show (0 : Rational) + (1 - 0) * cut = cut by ring1,
    show (0 : Rational) + (cut - 0) * time = cut * time by ring1,
    show cut - (0 : Rational) = cut by ring1] at actual
  exact actual

/-- The actual complementary metric-image cut keeps the original terminal endpoint and genuine tangent factor. -/
example (edge : Fin 4) (cut time : Rational) :
    (((imagePreparations.get 0).get edge).restrict cut 1).turningCoefficient (forms 0).determinant time =
      ((imagePreparations.get 0).get edge).turningCoefficient (forms 0).determinant
        (cut + (1 - cut) * time) * (⟨1 - cut, 0⟩ : Canonical) := by
  have actual := Prepared.turningCoefficient_restrict ((imagePreparations.get 0).get edge)
    cut 1 (forms 0).determinant time
  rewrite [show (0 : Rational) + (1 - 0) * cut = cut by ring1,
    show (0 : Rational) + (1 - 0) * 1 = 1 by decide] at actual
  exact actual

namespace LoopBank

open Purelib.Polynomial.Ascending.Rational.Evaluation (scalarEval scalarEval_constant)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Materialize each original image edge's actual axis partition once, retaining the prior second-edge cache. -/
private def partitions := DependentVector.ofFn fun edge : Fin 4 =>
  if same : edge = 1 then same ▸ radialPartition
  else Line.Radial.partition (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ)

/-- Read one actual original partition without rerunning its cut producer. -/
private abbrev partition (edge : Fin 4) := partitions.get edge

variable {edge : Fin 4}

/-- The retained partition bank has the actual ordered one/two/one/two cell counts. -/
example : (partition 0).count = 1 ∧ (partition 1).count = 2 ∧
    (partition 2).count = 1 ∧ (partition 3).count = 2 := by decide

/-- The original source curve keeps its same adjacent actual transformed endpoint occurrences. -/
private theorem source_eq : imageCurves 0 edge =
    Line.segment (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) := by
  dsimp only [imageCurves]
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- All four actual image edges are positively oriented in the original determinant-five coordinate chart. -/
private theorem oriented : ∀ edge : Fin 4,
    0 < (imageVertices 0 edge.castSucc).re * (imageVertices 0 edge.succ).im -
      (imageVertices 0 edge.castSucc).im * (imageVertices 0 edge.succ).re := by decide

/-- Read each actual cell from the same original retained partition and bounded occurrence. -/
private abbrev cell (index : Fin (partition edge).count) := Line.Radial.cellAt (partition edge) index

/-- Retain the original canonical curve selected by each actual cut quadrant. -/
private def allCanonicalCurves := DependentVector.ofFn fun edge : Fin 4 =>
  if same : edge = 1 then by cases same; exact RadialBank.canonicalCurves
  else
    vectorOfFn fun index : Fin (partition edge).count =>
      curves (Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index))

/-- Read the same stored original edge row without reconstructing any entry cache. -/
private abbrev canonicalCurves := allCanonicalCurves.get edge

/-- The same materialized original row reads its exact original entry without rebuilding that cache. -/
private theorem canonicalCurves_at (index : Fin (partition edge).count) :
    canonicalCurves index =
      curves (Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index)) := by
  by_cases same : edge = 1
  · cases same
    dsimp only [canonicalCurves, allCanonicalCurves]
    rewrite [DependentVector.ofFn_get, dite_eq_left rfl]
    let original : Fin radialPartition.count := ⟨index.val, index.isLt⟩
    change RadialBank.canonicalCurves original = _
    dsimp only [RadialBank.canonicalCurves]
    rewrite [vectorOfFn_apply]
    rfl
  · dsimp only [canonicalCurves, allCanonicalCurves]
    rewrite [DependentVector.ofFn_get, dite_eq_right same, vectorOfFn_apply]
    rfl

/-- Cache every actual original side matrix once in the original cut order. -/
private def allMatrices := DependentVector.ofFn fun edge : Fin 4 =>
  if same : edge = 1 then by cases same; exact RadialBank.matrices
  else
    vectorOfFn fun index : Fin (partition edge).count => Line.Radial.parameterMatrix
      (Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index)) (imageVertices 0
        edge.castSucc) (imageVertices 0 edge.succ)

/-- Read the same stored original edge row without reconstructing any entry cache. -/
private abbrev matrices := allMatrices.get edge

/-- Read the actual original row entry through both retained finite materializations. -/
private theorem matrices_at (index : Fin (partition edge).count) :
    matrices index = Line.Radial.parameterMatrix
      (Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index))
      (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) := by
  by_cases same : edge = 1
  · cases same
    dsimp only [matrices, allMatrices]
    rewrite [DependentVector.ofFn_get, dite_eq_left rfl]
    let original : Fin radialPartition.count := ⟨index.val, index.isLt⟩
    change RadialBank.matrices original = _
    dsimp only [RadialBank.matrices]
    rewrite [vectorOfFn_apply]
    rfl
  · dsimp only [matrices, allMatrices]
    rewrite [DependentVector.ofFn_get, dite_eq_right same, vectorOfFn_apply]
    rfl

/-- Cache each normalized parameter from that same stored matrix and its actual source endpoints. -/
private def allNormalizations := DependentVector.ofFn fun edge : Fin 4 =>
  if same : edge = 1 then by cases same; exact RadialBank.normalizations
  else
    vectorOfFn fun index : Fin (partition edge).count =>
      Parameter.normalize (matrices index) (cell index).lower (cell index).upper

/-- Read the same stored original edge row without reconstructing any entry cache. -/
private abbrev normalizations := allNormalizations.get edge

/-- The same materialized original row reads its exact original entry without rebuilding that cache. -/
private theorem normalizations_at (index : Fin (partition edge).count) :
    normalizations index =
      Parameter.normalize (matrices index) (cell index).lower (cell index).upper := by
  by_cases same : edge = 1
  · cases same
    dsimp only [normalizations, allNormalizations]
    rewrite [DependentVector.ofFn_get, dite_eq_left rfl]
    let original : Fin radialPartition.count := ⟨index.val, index.isLt⟩
    change RadialBank.normalizations original = _
    dsimp only [RadialBank.normalizations]
    rewrite [vectorOfFn_apply]
    rfl
  · dsimp only [normalizations, allNormalizations]
    rewrite [DependentVector.ofFn_get, dite_eq_right same, vectorOfFn_apply]
    rfl

/-- Cache the original closed-cell endpoint floors without changing the cell bank or its order. -/
private def allMinimums := DependentVector.ofFn fun edge : Fin 4 =>
  if same : edge = 1 then by cases same; exact RadialBank.minimums
  else
    vectorOfFn fun index : Fin (partition edge).count => Line.Radial.floor
      (Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index))
      (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index)

/-- Read the same stored original edge row without reconstructing any entry cache. -/
private abbrev minimums := allMinimums.get edge

/-- Read the actual original row entry through both retained finite materializations. -/
private theorem minimums_at (index : Fin (partition edge).count) :
    minimums index = Line.Radial.floor
      (Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index))
      (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index) := by
  by_cases same : edge = 1
  · cases same
    dsimp only [minimums, allMinimums]
    rewrite [DependentVector.ofFn_get, dite_eq_left rfl]
    let original : Fin radialPartition.count := ⟨index.val, index.isLt⟩
    change RadialBank.minimums original = _
    dsimp only [RadialBank.minimums]
    rewrite [vectorOfFn_apply]
    rfl
  · dsimp only [minimums, allMinimums]
    rewrite [DependentVector.ofFn_get, dite_eq_right same, vectorOfFn_apply]
    rfl

/-- Adopt the same original image preparation on all actual original partition cells. -/
private def allOriginals := DependentVector.ofFn fun edge : Fin 4 =>
  if same : edge = 1 then by cases same; exact RadialBank.originals
  else
    DependentVector.ofFn fun index : Fin (partition edge).count =>
      ((imagePreparations.get 0).get edge).restrict (cell index).lower (cell index).upper

/-- Read the same stored original edge row without reconstructing any entry cache. -/
private abbrev originals := allOriginals.get edge

/-- Materialize all projected curves once from the same original image curve and stored side matrices. -/
private def allProjectedCurves := DependentVector.ofFn fun edge : Fin 4 =>
  if same : edge = 1 then by cases same; exact RadialBank.projectedCurves
  else
    vectorOfFn fun index : Fin (partition edge).count =>
      Line.Radial.project (imageCurves 0 edge) (matrices index)

/-- Read the same stored original edge row without reconstructing any entry cache. -/
private abbrev projectedCurves := allProjectedCurves.get edge

/-- The same materialized original row reads its exact original entry without rebuilding that cache. -/
private theorem projectedCurves_at (index : Fin (partition edge).count) :
    projectedCurves index =
      Line.Radial.project (imageCurves 0 edge) (matrices index) := by
  by_cases same : edge = 1
  · cases same
    dsimp only [projectedCurves, allProjectedCurves]
    rewrite [DependentVector.ofFn_get, dite_eq_left rfl]
    let original : Fin radialPartition.count := ⟨index.val, index.isLt⟩
    change RadialBank.projectedCurves original = _
    dsimp only [RadialBank.projectedCurves]
    rewrite [vectorOfFn_apply]
    rfl
  · dsimp only [projectedCurves, allProjectedCurves]
    rewrite [DependentVector.ofFn_get, dite_eq_right same, vectorOfFn_apply]
    rfl

/-- Each projected curve retains its genuine original formal derivative cache. -/
private def allProjectedDifferentials := DependentVector.ofFn fun edge : Fin 4 =>
  if same : edge = 1 then by cases same; exact RadialBank.projectedDifferentials
  else
    DependentVector.ofFn fun index : Fin (partition edge).count =>
      RationalCurve.Differential.ofCurve (projectedCurves index)

/-- Read the same stored original edge row without reconstructing any entry cache. -/
private abbrev projectedDifferentials := allProjectedDifferentials.get edge

/-- Adopt the retained projected derivatives on their same actual original cell bounds. -/
private def allProjectedPreparations := DependentVector.ofFn fun edge : Fin 4 =>
  if same : edge = 1 then by cases same; exact RadialBank.projectedPreparations
  else
    DependentVector.ofFn fun index : Fin (partition edge).count =>
      Prepared.ofDifferential (projectedDifferentials.get index)
        (cell index).lower (cell index).upper

/-- Read the same stored original edge row without reconstructing any entry cache. -/
private abbrev projectedPreparations := allProjectedPreparations.get edge

/-- A certified curve-index view preserves the same original projected preparation and its derivative cache. -/
private def target (index : Fin (partition edge).count) : Prepared
    (Line.Radial.project (imageCurves 0 edge) (matrices index)) (cell index).lower (cell index).upper := by
  have same : projectedCurves index = Line.Radial.project (imageCurves 0 edge) (matrices index) :=
    projectedCurves_at index
  exact same ▸ projectedPreparations.get index

/-- Materialize the certified target views without reconstructing any projected derivative or preparation. -/
private def allTargets := DependentVector.ofFn fun edge : Fin 4 =>
  if same : edge = 1 then by cases same; exact RadialBank.targets
  else
    DependentVector.ofFn (target (edge := edge))

/-- Read the same stored original edge row without reconstructing any entry cache. -/
private abbrev targets := allTargets.get edge

/-- Adopt the original physical derivative of each actual canonical side on its true mapped endpoint interval. -/
private def allCanonicals := DependentVector.ofFn fun edge : Fin 4 =>
  if same : edge = 1 then by cases same; exact RadialBank.canonicals
  else
    DependentVector.ofFn fun index : Fin (partition edge).count =>
      let quadrant := Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index)
      have same : canonicalCurves index = curves quadrant := canonicalCurves_at index
      let differential : RationalCurve.Differential (canonicalCurves index) :=
        (differentials.get quadrant).cast same.symm
      Prepared.ofDifferential differential
        (Parameter.value (matrices index) (cell index).lower) (Parameter.value (matrices index) (cell index).upper)

/-- Read the same stored original edge row without reconstructing any entry cache. -/
private abbrev canonicals := allCanonicals.get edge

/-- The bounded cell enumeration reads both actual original cells, with their shared cut and original order. -/
example : (List.ofFn (fun index : Fin (partition edge).count => index)).map (Line.Radial.cellAt (partition edge)) =
    (partition edge).intervals := Line.Radial.cellAt_word (partition edge)

/-- Genuine admitted source/canonical banks compare over every actual original cut occurrence in order.

The two actual program vectors are retained inputs. The construction derives
each head comparison from the same metric-image geometry, then shares both
actual ordered tail folds. It assumes no whole-bank or period balance.
-/
private def comparison (canonicalPrograms sourcePrograms : VectorData RefinementProgram (partition edge).count)
    (canonicalAdmitted : ∀ index, (canonicalPrograms index).Admits
      ((canonicals.get index).turningCoefficient (forms 0).determinant))
    (sourceAdmitted : ∀ index, (sourcePrograms index).Admits
      ((originals.get index).turningCoefficient (forms 0).determinant)) :
    RefinementProgram.OutputSumComparison
      ((List.ofFn (fun index : Fin (partition edge).count => index)).map (fun index => canonicalPrograms index))
      ((List.ofFn (fun index : Fin (partition edge).count => index)).map (fun index => sourcePrograms index)) :=
  Line.Radial.normalized_bank_compare (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (partition edge)
    (oriented edge)
    (imageCurves 0 edge) source_eq canonicalCurves matrices normalizations minimums
    matrices_at normalizations_at minimums_at
    (fun index => (canonicalCurves_at index).trans (RadialBank.curves_side _))
    originals targets canonicals (forms 0).determinant (forms_positive 0).2 canonicalPrograms sourcePrograms
    canonicalAdmitted sourceAdmitted

/-- Reading the retained fold comparison reuses both original ordered program banks. -/
example (canonicalPrograms sourcePrograms : VectorData RefinementProgram (partition edge).count)
    (canonicalAdmitted : ∀ index, (canonicalPrograms index).Admits
      ((canonicals.get index).turningCoefficient (forms 0).determinant))
    (sourceAdmitted : ∀ index, (sourcePrograms index).Admits
      ((originals.get index).turningCoefficient (forms 0).determinant)) :
    NamedEquivalent
      (RefinementProgram.outputSum
        ((List.ofFn (fun index : Fin (partition edge).count => index)).map (fun index => canonicalPrograms index))).name
      (RefinementProgram.outputSum
        ((List.ofFn (fun index : Fin (partition edge).count => index)).map (fun index => sourcePrograms index))).name :=
  (comparison canonicalPrograms sourcePrograms canonicalAdmitted sourceAdmitted).comparison

/-- The same actual cell's affine unit coordinate remains within the original whole image-segment interval. -/
private theorem source_inside (index : Fin (partition edge).count) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ (cell index).lower + ((cell index).upper - (cell index).lower) * time ∧
      (cell index).lower + ((cell index).upper - (cell index).lower) * time ≤ 1 := by
  have endpoints := (partition edge).interval_bounds (Line.Radial.cellAt_mem (partition edge) index)
  have result := Purelib.Geometry.Rational.Box.coordinate_between
    ⟨endpoints.1, (cell index).ordered.le.trans endpoints.2⟩
    ⟨endpoints.1.trans (cell index).ordered.le, endpoints.2⟩ ⟨lower, upper⟩
  change 0 ≤ (cell index).lower + time * ((cell index).upper - (cell index).lower) ∧
    (cell index).lower + time * ((cell index).upper - (cell index).lower) ≤ 1 at result
  rewrite [show (cell index).lower + time * ((cell index).upper - (cell index).lower) =
    (cell index).lower + ((cell index).upper - (cell index).lower) * time by ring1] at result
  exact result

/-- The same actual image curve reads the original Gram turn independently of its retained interval bounds. -/
private theorem source_position (index : Fin (partition edge).count) (time : Rational) :
    (originals.get index).position (forms 0).determinant time = (forms 0).turn ⟨1, 0⟩ (position edge time) := by
  dsimp only [Prepared.position, position]
  rewrite [imageCurves_eq, Line.metricSegment_point, ← curves_eq edge]
  rfl

/-- Both actual cells retain the same genuine original metric norm bounds throughout their normalized intervals. -/
private theorem source_uniform (index : Fin (partition edge).count) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    RadialBank.sourceLower ≤ ((originals.get index).position (forms 0).determinant
      ((cell index).lower + ((cell index).upper - (cell index).lower) * time)).norm ∧
    ((originals.get index).position (forms 0).determinant
      ((cell index).lower + ((cell index).upper - (cell index).lower) * time)).norm ≤ RadialBank.sourceUpper := by
  have inside := source_inside index time lower upper
  rewrite [source_position, Gram.turn_norm]
  exact ⟨Arithmetic.mul_le_mul_of_nonneg_left_direct
      (whole_path_bounds 0 edge _ inside.1 inside.2).1 (Gram.quadrance_nonneg _ (forms_positive 0) _),
    Arithmetic.mul_le_mul_of_nonneg_left_direct
      (whole_path_bounds 0 edge _ inside.1 inside.2).2 (Gram.quadrance_nonneg _ (forms_positive 0) _)⟩

/-- Cache each actual original image-cell coefficient expression once, in its original cut order. -/
private def allSourceExpressions := DependentVector.ofFn fun edge : Fin 4 =>
  if same : edge = 1 then by cases same; exact RadialBank.sourceExpressions
  else
    vectorOfFn fun index : Fin (partition edge).count =>
      let original := cell index
      Line.turningExpression (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (forms 0).determinant
        original.lower original.upper

/-- Read the same stored original edge row without reconstructing any entry cache. -/
private abbrev sourceExpressions := allSourceExpressions.get edge

/-- The same materialized original row reads its exact original entry without rebuilding that cache. -/
private theorem sourceExpressions_at (index : Fin (partition edge).count) :
    sourceExpressions index =
      let original := cell index
      Line.turningExpression (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (forms 0).determinant
        original.lower original.upper := by
  by_cases same : edge = 1
  · cases same
    dsimp only [sourceExpressions, allSourceExpressions]
    rewrite [DependentVector.ofFn_get, dite_eq_left rfl]
    let original : Fin radialPartition.count := ⟨index.val, index.isLt⟩
    change RadialBank.sourceExpressions original = _
    dsimp only [RadialBank.sourceExpressions]
    rewrite [vectorOfFn_apply]
    rfl
  · dsimp only [sourceExpressions, allSourceExpressions]
    rewrite [DependentVector.ofFn_get, dite_eq_right same, vectorOfFn_apply]
    rfl

/-- Adopt actual numerator readings from those same original expression caches to compute their squared bounds once. -/
private def allSourceNumeratorBounds := DependentVector.ofFn fun edge : Fin 4 =>
  if same : edge = 1 then by cases same; exact RadialBank.sourceNumeratorBounds
  else
    vectorOfFn fun index : Fin (partition edge).count =>
      (scalarEval 0 (sourceExpressions index).numerator) ^ 2

/-- Read the same stored original edge row without reconstructing any entry cache. -/
private abbrev sourceNumeratorBounds := allSourceNumeratorBounds.get edge

/-- The same materialized original row reads its exact original entry without rebuilding that cache. -/
private theorem sourceNumeratorBounds_at (index : Fin (partition edge).count) :
    sourceNumeratorBounds index =
      (scalarEval 0 (sourceExpressions index).numerator) ^ 2 := by
  by_cases same : edge = 1
  · cases same
    dsimp only [sourceNumeratorBounds, allSourceNumeratorBounds]
    rewrite [DependentVector.ofFn_get, dite_eq_left rfl]
    let original : Fin radialPartition.count := ⟨index.val, index.isLt⟩
    change RadialBank.sourceNumeratorBounds original = _
    dsimp only [RadialBank.sourceNumeratorBounds]
    rewrite [vectorOfFn_apply]
    rfl
  · dsimp only [sourceNumeratorBounds, allSourceNumeratorBounds]
    rewrite [DependentVector.ofFn_get, dite_eq_right same, vectorOfFn_apply]
    rfl

/-- The actual retained bound is the original expression's constant geometric numerator square. -/
private theorem source_numerator (index : Fin (partition edge).count) : sourceNumeratorBounds index =
    (((cell index).upper - (cell index).lower) *
      ((imageVertices 0 edge.castSucc).re * (imageVertices 0 edge.succ).im -
        (imageVertices 0 edge.castSucc).im * (imageVertices 0 edge.succ).re)) ^ 2 := by
  rewrite [sourceNumeratorBounds_at]
  have original := sourceExpressions_at index
  rewrite [original, Line.turningExpression_numerator,
    scalarEval_constant]
  rfl

/-- Every actual original source expression has genuine complete-cell denominator and numerator bounds. -/
private theorem source_bounds (index : Fin (partition edge).count) :
    RefinementProgram.RationalBounds (sourceExpressions index) RadialBank.sourceLower RadialBank.sourceUpper
      (sourceNumeratorBounds index) := by
  rewrite [source_numerator]
  exact Line.turningExpression_bounds (imageCurves 0 edge) (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ)
    source_eq
    (originals.get index) (forms 0).determinant (sourceExpressions index) (sourceExpressions_at index)
    RadialBank.sourceLower RadialBank.sourceUpper (by decide) (source_uniform index)

/-- Construct the actual original rational source program bank from those same stored expressions and proved bounds. -/
private def allSourcePrograms := DependentVector.ofFn fun edge : Fin 4 =>
  if same : edge = 1 then by cases same; exact RadialBank.sourcePrograms
  else
    vectorOfFn fun index : Fin (partition edge).count =>
      RefinementProgram.ofRational (sourceExpressions index) RadialBank.sourceLower RadialBank.sourceUpper
        (sourceNumeratorBounds index) (source_bounds index)

/-- Read the same stored original edge row without reconstructing any entry cache. -/
private abbrev sourcePrograms := allSourcePrograms.get edge

/-- The same materialized original row reads its exact original entry without rebuilding that cache. -/
private theorem sourcePrograms_at (index : Fin (partition edge).count) :
    sourcePrograms index =
      RefinementProgram.ofRational (sourceExpressions index) RadialBank.sourceLower RadialBank.sourceUpper
        (sourceNumeratorBounds index) (source_bounds index) := by
  by_cases same : edge = 1
  · cases same
    dsimp only [sourcePrograms, allSourcePrograms]
    rewrite [DependentVector.ofFn_get, dite_eq_left rfl]
    let original : Fin radialPartition.count := ⟨index.val, index.isLt⟩
    change RadialBank.sourcePrograms original = _
    dsimp only [RadialBank.sourcePrograms]
    rewrite [vectorOfFn_apply]
    rfl
  · dsimp only [sourcePrograms, allSourcePrograms]
    rewrite [DependentVector.ofFn_get, dite_eq_right same, vectorOfFn_apply]
    rfl

/-- Every original source program genuinely admits its same retained curve preparation's turning coefficient. -/
private theorem source_admitted (index : Fin (partition edge).count) :
    (sourcePrograms index).Admits ((originals.get index).turningCoefficient (forms 0).determinant) := by
  have admitted := (RefinementProgram.ofRational_admits (sourceExpressions index) RadialBank.sourceLower
    RadialBank.sourceUpper
    (sourceNumeratorBounds index) (source_bounds index)).congr
      (fun time lower upper => Line.turningExpression_coefficient
        (imageCurves 0 edge) (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) source_eq (originals.get index)
        (forms 0).determinant (sourceExpressions index) (sourceExpressions_at index) time
        ((by decide : (0 : Rational) < RadialBank.sourceLower).trans_le (source_uniform index time lower upper).1).ne')
  rewrite [sourcePrograms_at]
  exact admitted

/-- The actual original mapped canonical endpoints both belong to the original unit diamond-side interval. -/
private theorem canonical_endpoints (index : Fin (partition edge).count) :
    (0 ≤ Parameter.value (matrices index) (cell index).lower ∧
      Parameter.value (matrices index) (cell index).lower ≤ 1) ∧
    (0 ≤ Parameter.value (matrices index) (cell index).upper ∧
      Parameter.value (matrices index) (cell index).upper ≤ 1) := by
  have first := Line.Radial.parameter_between (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (partition
    edge) (oriented edge).ne'
    (Line.Radial.cellAt_mem (partition edge) index) (cell index).lower
    ⟨Basic.le_refl _, (cell index).ordered.le⟩
  have last := Line.Radial.parameter_between (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (partition
    edge) (oriented edge).ne'
    (Line.Radial.cellAt_mem (partition edge) index) (cell index).upper
    ⟨(cell index).ordered.le, Basic.le_refl _⟩
  have matrix : matrices index = Line.Radial.parameterMatrix
      (Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index))
      (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) := matrices_at index
  rewrite [← matrix] at first last
  exact ⟨first, last⟩

/-- Interpolating between those same original mapped endpoints stays on the actual unit canonical side. -/
private theorem canonical_inside (index : Fin (partition edge).count) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ Parameter.value (matrices index) (cell index).lower +
        (Parameter.value (matrices index) (cell index).upper -
          Parameter.value (matrices index) (cell index).lower) * time ∧
    Parameter.value (matrices index) (cell index).lower +
        (Parameter.value (matrices index) (cell index).upper -
          Parameter.value (matrices index) (cell index).lower) * time ≤ 1 := by
  have result := Purelib.Geometry.Rational.Box.coordinate_between
    (canonical_endpoints index).1 (canonical_endpoints index).2 ⟨lower, upper⟩
  rewrite [Fraction.Field.mul_comm time] at result
  exact result

/-- The canonical original curve owner is exactly its original physical segment at the actual bounded quadrant. -/
private theorem canonical_source (index : Fin (partition edge).count) : canonicalCurves index =
    Line.segment
      (vertices (Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell
        index)).castSucc)
      (vertices (Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index)).succ) :=
  (canonicalCurves_at index).trans (curves_eq _)

/-- The original canonical preparation reads the same diagonal norm on its actual physical curve coordinates. -/
private theorem canonical_norm (index : Fin (partition edge).count) (time : Rational) :
    ((canonicals.get index).position (forms 0).determinant time).norm =
      RadialBank.parameterForm.quadrance (position
        (Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index)) time) := by
  have curve : canonicalCurves index = curves
      (Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index)) :=
        canonicalCurves_at index
  dsimp only [Prepared.position]
  rewrite [curve]
  dsimp only [position, RadialBank.parameterForm]
  exact (Gram.diagonal_quadrance (forms 0).determinant
    (⟨((curves (Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index))).point
      time).re,
      ((curves (Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index))).point
        time).im⟩ :
        Point Rational)).symm

/-- Both actual canonical cells have genuine same-parameter norm bounds throughout their normalized intervals. -/
private theorem canonical_uniform (index : Fin (partition edge).count) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    RadialBank.canonicalLower ≤ ((canonicals.get index).position (forms 0).determinant
      (Parameter.value (matrices index) (cell index).lower +
        (Parameter.value (matrices index) (cell index).upper -
          Parameter.value (matrices index) (cell index).lower) * time)).norm ∧
    ((canonicals.get index).position (forms 0).determinant
      (Parameter.value (matrices index) (cell index).lower +
        (Parameter.value (matrices index) (cell index).upper -
          Parameter.value (matrices index) (cell index).lower) * time)).norm ≤ RadialBank.canonicalUpper := by
  let quadrant := Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index)
  let original := Parameter.value (matrices index) (cell index).lower +
    (Parameter.value (matrices index) (cell index).upper -
      Parameter.value (matrices index) (cell index).lower) * time
  have inside := canonical_inside index time lower upper
  have normalized := whole_path_normalized quadrant original inside.1 inside.2
  have norm := canonical_norm index original
  exact ⟨(RadialBank.parameterForm.quadrance_lower_of_l1 RadialBank.parameter_positive _ normalized).trans_eq norm.symm,
    norm.trans_le (RadialBank.parameterForm.quadrance_upper_of_l1 RadialBank.parameter_positive _ normalized)⟩

/-- Cache actual canonical coefficient expressions using the same original preparation's retained endpoint fields. -/
private def allCanonicalExpressions := DependentVector.ofFn fun edge : Fin 4 =>
  if same : edge = 1 then by cases same; exact RadialBank.canonicalExpressions
  else
    vectorOfFn fun index : Fin (partition edge).count =>
      let original := canonicals.get index
      let cleared := original.edge
      let quadrant := Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index)
      Line.turningExpression (vertices quadrant.castSucc) (vertices quadrant.succ) (forms 0).determinant
        cleared.start cleared.stop

/-- Read the same stored original edge row without reconstructing any entry cache. -/
private abbrev canonicalExpressions := allCanonicalExpressions.get edge

/-- The same materialized original row reads its exact original entry without rebuilding that cache. -/
private theorem canonicalExpressions_at (index : Fin (partition edge).count) :
    canonicalExpressions index =
      let original := canonicals.get index
      let cleared := original.edge
      let quadrant := Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index)
      Line.turningExpression (vertices quadrant.castSucc) (vertices quadrant.succ) (forms 0).determinant
        cleared.start cleared.stop := by
  by_cases same : edge = 1
  · cases same
    dsimp only [canonicalExpressions, allCanonicalExpressions]
    rewrite [DependentVector.ofFn_get, dite_eq_left rfl]
    let original : Fin radialPartition.count := ⟨index.val, index.isLt⟩
    change RadialBank.canonicalExpressions original = _
    dsimp only [RadialBank.canonicalExpressions]
    rewrite [vectorOfFn_apply]
    rfl
  · dsimp only [canonicalExpressions, allCanonicalExpressions]
    rewrite [DependentVector.ofFn_get, dite_eq_right same, vectorOfFn_apply]
    rfl

/-- Original endpoint readbacks bind each actual expression to the unchanged original canonical preparation. -/
private theorem canonical_expression (index : Fin (partition edge).count) : canonicalExpressions index =
    Line.turningExpression
      (vertices (Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell
        index)).castSucc)
      (vertices (Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index)).succ)
      (forms 0).determinant (Parameter.value (matrices index) (cell index).lower)
      (Parameter.value (matrices index) (cell index).upper) := by
  rewrite [canonicalExpressions_at]
  dsimp only []
  rewrite [Prepared.edge_start, Prepared.edge_stop]
  rfl

/-- Read and retain the actual canonical expressions' constant numerator squares from their same original tables. -/
private def allCanonicalNumeratorBounds := DependentVector.ofFn fun edge : Fin 4 =>
  if same : edge = 1 then by cases same; exact RadialBank.canonicalNumeratorBounds
  else
    vectorOfFn fun index : Fin (partition edge).count =>
      (scalarEval 0 (canonicalExpressions index).numerator) ^ 2

/-- Read the same stored original edge row without reconstructing any entry cache. -/
private abbrev canonicalNumeratorBounds := allCanonicalNumeratorBounds.get edge

/-- The same materialized original row reads its exact original entry without rebuilding that cache. -/
private theorem canonicalNumeratorBounds_at (index : Fin (partition edge).count) :
    canonicalNumeratorBounds index =
      (scalarEval 0 (canonicalExpressions index).numerator) ^ 2 := by
  by_cases same : edge = 1
  · cases same
    dsimp only [canonicalNumeratorBounds, allCanonicalNumeratorBounds]
    rewrite [DependentVector.ofFn_get, dite_eq_left rfl]
    let original : Fin radialPartition.count := ⟨index.val, index.isLt⟩
    change RadialBank.canonicalNumeratorBounds original = _
    dsimp only [RadialBank.canonicalNumeratorBounds]
    rewrite [vectorOfFn_apply]
    rfl
  · dsimp only [canonicalNumeratorBounds, allCanonicalNumeratorBounds]
    rewrite [DependentVector.ofFn_get, dite_eq_right same, vectorOfFn_apply]
    rfl

/-- Actual closed-cell metric norm estimates and original numerator tables certify every canonical rational source. -/
private theorem canonical_bounds (index : Fin (partition edge).count) :
    RefinementProgram.RationalBounds (canonicalExpressions index) RadialBank.canonicalLower RadialBank.canonicalUpper
      (canonicalNumeratorBounds index) := by
  rewrite [canonicalNumeratorBounds_at, canonical_expression, Line.turningExpression_numerator,
    scalarEval_constant]
  exact Line.turningExpression_bounds (canonicalCurves index) _ _ (canonical_source index)
    (canonicals.get index) (forms 0).determinant _ rfl RadialBank.canonicalLower RadialBank.canonicalUpper
    (RadialBank.parameterForm.quadranceLowerBound_pos RadialBank.parameter_positive) (canonical_uniform index)

/-- Construct every canonical original rational program from the same stored expression and genuine bounds. -/
private def allCanonicalPrograms := DependentVector.ofFn fun edge : Fin 4 =>
  if same : edge = 1 then by cases same; exact RadialBank.canonicalPrograms
  else
    vectorOfFn fun index : Fin (partition edge).count =>
      RefinementProgram.ofRational (canonicalExpressions index) RadialBank.canonicalLower RadialBank.canonicalUpper
        (canonicalNumeratorBounds index) (canonical_bounds index)

/-- Read the same stored original edge row without reconstructing any entry cache. -/
private abbrev canonicalPrograms := allCanonicalPrograms.get edge

/-- The same materialized original row reads its exact original entry without rebuilding that cache. -/
private theorem canonicalPrograms_at (index : Fin (partition edge).count) :
    canonicalPrograms index =
      RefinementProgram.ofRational (canonicalExpressions index) RadialBank.canonicalLower RadialBank.canonicalUpper
        (canonicalNumeratorBounds index) (canonical_bounds index) := by
  by_cases same : edge = 1
  · cases same
    dsimp only [canonicalPrograms, allCanonicalPrograms]
    rewrite [DependentVector.ofFn_get, dite_eq_left rfl]
    let original : Fin radialPartition.count := ⟨index.val, index.isLt⟩
    change RadialBank.canonicalPrograms original = _
    dsimp only [RadialBank.canonicalPrograms]
    rewrite [vectorOfFn_apply]
    rfl
  · dsimp only [canonicalPrograms, allCanonicalPrograms]
    rewrite [DependentVector.ofFn_get, dite_eq_right same, vectorOfFn_apply]
    rfl

/-- Actual original canonical programs genuinely admit the unchanged preparations' original turning coefficients. -/
private theorem canonical_admitted (index : Fin (partition edge).count) :
    (canonicalPrograms index).Admits ((canonicals.get index).turningCoefficient (forms 0).determinant) := by
  have admitted := (RefinementProgram.ofRational_admits (canonicalExpressions index) RadialBank.canonicalLower
    RadialBank.canonicalUpper
    (canonicalNumeratorBounds index) (canonical_bounds index)).congr
      (fun time lower upper => Line.turningExpression_coefficient
        (canonicalCurves index) _ _ (canonical_source index) (canonicals.get index)
        (forms 0).determinant (canonicalExpressions index) (canonical_expression index) time
        ((RadialBank.parameterForm.quadranceLowerBound_pos RadialBank.parameter_positive).trans_le
          (canonical_uniform index time lower upper).1).ne')
  rewrite [canonicalPrograms_at]
  exact admitted

/-- Both actual rational-program banks derive the original ordered comparison from their proved admissions. -/
private def admittedComparisons := DependentVector.ofFn fun edge : Fin 4 =>
  if same : edge = 1 then by cases same; exact RadialBank.admittedComparison
  else comparison (edge := edge) canonicalPrograms sourcePrograms canonical_admitted source_admitted

/-- All original cut occurrences now compare operationally without a supplied program admission or period balance. -/
example : NamedEquivalent
    (RefinementProgram.outputSum
      ((List.ofFn (fun index : Fin (partition edge).count => index)).map (fun index => canonicalPrograms index))).name
    (RefinementProgram.outputSum
      ((List.ofFn (fun index : Fin (partition edge).count => index)).map (fun index => sourcePrograms index))).name :=
  (admittedComparisons.get edge).comparison

/-- Retain each original bounded cell bank in the same source-edge order. -/
private def sourceWord (edge : Fin 4) :=
  (List.ofFn (fun index : Fin (partition edge).count => index)).map (fun index => sourcePrograms index)

/-- Read the original canonical occurrences in their actual mapped interval order. -/
private def canonicalWord (edge : Fin 4) :=
  (List.ofFn (fun index : Fin (partition edge).count => index)).map (fun index => canonicalPrograms index)

/-- Actual ordered row concatenation retains all six original source-cell occurrences. -/
private def sourcePieces := sourceWord 0 ++ (sourceWord 1 ++ (sourceWord 2 ++ sourceWord 3))

/-- The same actual six positions retain their original canonical source programs. -/
private def canonicalPieces := canonicalWord 0 ++ (canonicalWord 1 ++ (canonicalWord 2 ++ canonicalWord 3))

/-- The independently computed original axis partitions produce six actual ordered pieces on both sides. -/
example : sourcePieces.length = 6 ∧ canonicalPieces.length = 6 := by decide

/-- Materialize the actual source-row words without rebuilding their original programs. -/
private def sourceRows := vectorOfFn sourceWord

/-- Materialize the actual canonical-row words in the same original source-edge order. -/
private def canonicalRows := vectorOfFn canonicalWord

/-- Retain certified views of the original four already computed radial comparisons. -/
private def comparisonRows : DependentVector (fun edge : Fin 4 =>
    RefinementProgram.OutputSumComparison (canonicalRows edge) (sourceRows edge)) :=
  DependentVector.ofFn fun edge => by
    dsimp only [canonicalRows, sourceRows]
    rewrite [vectorOfFn_apply, vectorOfFn_apply]
    exact admittedComparisons.get edge

/-- Four displayed row occurrences flatten to their actual original concatenation. -/
private theorem four_rows (rows : VectorData (List RefinementProgram) 4) :
    ([0, 1, 2, 3] : List (Fin 4)).flatMap (fun edge => rows edge) =
      rows 0 ++ (rows 1 ++ (rows 2 ++ rows 3)) := by
  change rows 0 ++ (rows 1 ++ (rows 2 ++ (rows 3 ++ []))) = _
  rewrite [Purelib.Data.List.Append.append_nil (rows 3)]
  rfl

/-- Join the four original cached radial rows through the generic occurrence-preserving flattening operation. -/
private def piecesComparison : RefinementProgram.OutputSumComparison canonicalPieces sourcePieces :=
  let retained := RefinementProgram.OutputSumComparison.flatMap canonicalRows sourceRows comparisonRows [0, 1, 2, 3]
  have firstOrder : ([0, 1, 2, 3] : List (Fin 4)).flatMap (fun edge => canonicalRows edge) = canonicalPieces :=
    four_rows canonicalRows
  have lastOrder : ([0, 1, 2, 3] : List (Fin 4)).flatMap (fun edge => sourceRows edge) = sourcePieces :=
    four_rows sourceRows
  RefinementProgram.OutputSumComparison.ofOutputs retained.first retained.last
    (retained.source_eq.trans (congrArg RefinementProgram.outputSum firstOrder))
    (retained.target_eq.trans (congrArg RefinementProgram.outputSum lastOrder)) retained.equivalent

/-- Repeated source-edge occurrences retain their same actual radial row caches in the displayed order. -/
private def repeatedComparison :=
  RefinementProgram.OutputSumComparison.flatMap canonicalRows sourceRows comparisonRows [1, 0, 1]

/-- Repetition compares the actual ordered original programs, with no new geometric or program factory. -/
example : NamedEquivalent
    (RefinementProgram.outputSum (([1, 0, 1] : List (Fin 4)).flatMap (fun edge => canonicalRows edge))).name
    (RefinementProgram.outputSum (([1, 0, 1] : List (Fin 4)).flatMap (fun edge => sourceRows edge))).name :=
  repeatedComparison.comparison

/-- All six actual admitted occurrences compare without any supplied program admission, sample or period balance. -/
example : NamedEquivalent
    (RefinementProgram.outputSum canonicalPieces).name (RefinementProgram.outputSum sourcePieces).name :=
  piecesComparison.comparison

/-- Cache the original four physical preparations using the same retained derivative bank. -/
private def wholeCanonicals := DependentVector.ofFn fun edge : Fin 4 =>
  Prepared.ofDifferential (differentials.get edge) 0 1

/-- Actual full metric-image positions retain their same original Gram and physical point. -/
private theorem whole_source_position (edge : Fin 4) (time : Rational) :
    ((imagePreparations.get 0).get edge).position (forms 0).determinant time =
      (forms 0).turn ⟨1, 0⟩ (position edge time) := by
  dsimp only [Prepared.position, position]
  rewrite [imageCurves_eq, Line.metricSegment_point, ← curves_eq edge]
  rfl

/-- The full original image interval has the same already retained uniform metric floor and ceiling. -/
private theorem whole_source_uniform (edge : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    RadialBank.sourceLower ≤ (((imagePreparations.get 0).get edge).position (forms 0).determinant
      (0 + (1 - 0) * time)).norm ∧
    (((imagePreparations.get 0).get edge).position (forms 0).determinant (0 + (1 - 0) * time)).norm ≤
      RadialBank.sourceUpper := by
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1, whole_source_position, Gram.turn_norm]
  exact ⟨Arithmetic.mul_le_mul_of_nonneg_left_direct
      (whole_path_bounds 0 edge time lower upper).1 (Gram.quadrance_nonneg _ (forms_positive 0) _),
    Arithmetic.mul_le_mul_of_nonneg_left_direct
      (whole_path_bounds 0 edge time lower upper).2 (Gram.quadrance_nonneg _ (forms_positive 0) _)⟩

/-- The full original physical preparations read the same original determinant-five diagonal norm. -/
private theorem whole_canonical_norm (edge : Fin 4) (time : Rational) :
    ((wholeCanonicals.get edge).position (forms 0).determinant time).norm =
      RadialBank.parameterForm.quadrance (position edge time) := by
  dsimp only [Prepared.position, position, RadialBank.parameterForm]
  exact (Gram.diagonal_quadrance (forms 0).determinant
    (⟨((curves edge).point time).re, ((curves edge).point time).im⟩ : Point Rational)).symm

/-- The original canonical whole diamond has its same genuine uniform determinant-parameter bounds. -/
private theorem whole_canonical_uniform (edge : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    RadialBank.canonicalLower ≤ ((wholeCanonicals.get edge).position (forms 0).determinant
      (0 + (1 - 0) * time)).norm ∧
    ((wholeCanonicals.get edge).position (forms 0).determinant (0 + (1 - 0) * time)).norm ≤
      RadialBank.canonicalUpper := by
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1, whole_canonical_norm]
  have original := whole_path_normalized edge time lower upper
  exact ⟨RadialBank.parameterForm.quadrance_lower_of_l1 RadialBank.parameter_positive _ original,
    RadialBank.parameterForm.quadrance_upper_of_l1 RadialBank.parameter_positive _ original⟩

/-- Cache every full original image coefficient expression before its numerator bound or source program. -/
private def wholeSourceExpressions := vectorOfFn fun edge : Fin 4 =>
  Line.turningExpression (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (forms 0).determinant 0 1

/-- Read the same actual whole-expression numerator table once for its retained square bound. -/
private def wholeSourceBounds := vectorOfFn fun edge : Fin 4 =>
  (scalarEval 0 (wholeSourceExpressions edge).numerator) ^ 2

/-- True whole-curve bounds certify every original full-image expression. -/
private theorem whole_source_bounds (edge : Fin 4) :
    RefinementProgram.RationalBounds (wholeSourceExpressions edge) RadialBank.sourceLower RadialBank.sourceUpper
      (wholeSourceBounds edge) := by
  dsimp only [wholeSourceBounds]
  rewrite [vectorOfFn_apply]
  have original : wholeSourceExpressions edge = Line.turningExpression (imageVertices 0 edge.castSucc)
      (imageVertices 0 edge.succ) (forms 0).determinant 0 1 := vectorOfFn_apply _ edge
  rewrite [original, Line.turningExpression_numerator,
    scalarEval_constant]
  exact Line.turningExpression_bounds (imageCurves 0 edge) _ _ source_eq ((imagePreparations.get 0).get edge)
    (forms 0).determinant _ rfl RadialBank.sourceLower RadialBank.sourceUpper (by decide)
      (whole_source_uniform edge)

/-- Construct each original whole-image rational source once from its retained tables and genuine bounds. -/
private def wholeSourcePrograms := vectorOfFn fun edge : Fin 4 =>
  RefinementProgram.ofRational (wholeSourceExpressions edge) RadialBank.sourceLower RadialBank.sourceUpper
    (wholeSourceBounds edge) (whole_source_bounds edge)

/-- Every original full-image source admits its same original physical normalized turning coefficient. -/
private theorem whole_source_admitted (edge : Fin 4) :
    (wholeSourcePrograms edge).Admits (((imagePreparations.get 0).get edge).turningCoefficient (forms 0).determinant) :=
      by
  have admitted := (RefinementProgram.ofRational_admits (wholeSourceExpressions edge)
    RadialBank.sourceLower RadialBank.sourceUpper (wholeSourceBounds edge) (whole_source_bounds edge)).congr
      (fun time lower upper => Line.turningExpression_coefficient (imageCurves 0 edge) _ _ source_eq
        ((imagePreparations.get 0).get edge) (forms 0).determinant (wholeSourceExpressions edge)
        (vectorOfFn_apply _ edge) time
        ((by decide : (0 : Rational) < RadialBank.sourceLower).trans_le
          (whole_source_uniform edge time lower upper).1).ne')
  dsimp only [wholeSourcePrograms]
  rewrite [vectorOfFn_apply]
  exact admitted

/-- Cache the four original full canonical coefficient expressions with the unchanged determinant parameter. -/
private def wholeCanonicalExpressions := vectorOfFn fun edge : Fin 4 =>
  Line.turningExpression (vertices edge.castSucc) (vertices edge.succ) (forms 0).determinant 0 1

/-- Retain the actual original whole canonical numerator squares separately from its program entries. -/
private def wholeCanonicalBounds := vectorOfFn fun edge : Fin 4 =>
  (scalarEval 0 (wholeCanonicalExpressions edge).numerator) ^ 2

/-- Actual original canonical bounds certify all four original whole-side expressions. -/
private theorem whole_canonical_bounds (edge : Fin 4) :
    RefinementProgram.RationalBounds (wholeCanonicalExpressions edge) RadialBank.canonicalLower
      RadialBank.canonicalUpper (wholeCanonicalBounds edge) := by
  dsimp only [wholeCanonicalBounds]
  rewrite [vectorOfFn_apply]
  have original : wholeCanonicalExpressions edge = Line.turningExpression (vertices edge.castSucc)
      (vertices edge.succ) (forms 0).determinant 0 1 := vectorOfFn_apply _ edge
  rewrite [original, Line.turningExpression_numerator,
    scalarEval_constant]
  exact Line.turningExpression_bounds (curves edge) _ _ (curves_eq edge) (wholeCanonicals.get edge)
    (forms 0).determinant _ rfl RadialBank.canonicalLower RadialBank.canonicalUpper
    (RadialBank.parameterForm.quadranceLowerBound_pos RadialBank.parameter_positive) (whole_canonical_uniform edge)

/-- Construct the original full canonical program bank once from the same actual expressions and bound caches. -/
private def wholeCanonicalPrograms := vectorOfFn fun edge : Fin 4 =>
  RefinementProgram.ofRational (wholeCanonicalExpressions edge) RadialBank.canonicalLower RadialBank.canonicalUpper
    (wholeCanonicalBounds edge) (whole_canonical_bounds edge)

/-- Every actual original canonical program admits the same physical side and its retained differential. -/
private theorem whole_canonical_admitted (edge : Fin 4) :
    (wholeCanonicalPrograms edge).Admits ((wholeCanonicals.get edge).turningCoefficient (forms 0).determinant) := by
  have admitted := (RefinementProgram.ofRational_admits (wholeCanonicalExpressions edge)
    RadialBank.canonicalLower RadialBank.canonicalUpper (wholeCanonicalBounds edge) (whole_canonical_bounds edge)).congr
      (fun time lower upper => Line.turningExpression_coefficient (curves edge) _ _ (curves_eq edge)
        (wholeCanonicals.get edge) (forms 0).determinant (wholeCanonicalExpressions edge)
        (vectorOfFn_apply _ edge) time
        ((RadialBank.parameterForm.quadranceLowerBound_pos RadialBank.parameter_positive).trans_le
          (whole_canonical_uniform edge time lower upper).1).ne')
  dsimp only [wholeCanonicalPrograms]
  rewrite [vectorOfFn_apply]
  exact admitted

/-- Original whole/partial source views retain their actual curve and formal derivative owners. -/
private theorem source_partial_admitted (index : Fin (partition edge).count) (first last : Rational)
    (initial : (cell index).lower = first) (terminal : (cell index).upper = last) :
    (sourcePrograms index).Admits
      ((((imagePreparations.get 0).get edge).restrict first last).turningCoefficient (forms 0).determinant) :=
  (source_admitted index).congr (fun time _ _ => Prepared.turningCoefficient_congr (originals.get index)
    (((imagePreparations.get 0).get edge).restrict first last) rfl initial terminal (forms 0).determinant time)

/-- Original mapped canonical partial views retain their actual parent curve and both original endpoint indices. -/
private theorem canonical_partial_admitted (index : Fin (partition edge).count) (side : Fin 4) (first last : Rational)
    (original : canonicalCurves index = curves side)
    (initial : Parameter.value (matrices index) (cell index).lower = first)
    (terminal : Parameter.value (matrices index) (cell index).upper = last) :
    (canonicalPrograms index).Admits
      (((wholeCanonicals.get side).restrict first last).turningCoefficient (forms 0).determinant) :=
  (canonical_admitted index).congr (fun time _ _ => Prepared.turningCoefficient_congr (canonicals.get index)
    ((wholeCanonicals.get side).restrict first last) original initial terminal (forms 0).determinant time)

/-- Actual original source edge one reassembles from its two real axis-cut programs at one third. -/
private def source_cut_one := ((imagePreparations.get 0).get 1).cut_output_equivalent (forms 0).determinant
  (1 / 3) (by decide) (by decide) (wholeSourcePrograms 1) (sourcePrograms (edge := 1) ⟨0, by decide⟩)
  (sourcePrograms (edge := 1) ⟨1, by decide⟩) (whole_source_admitted 1)
  (source_partial_admitted (edge := 1) ⟨0, by decide⟩ 0 (1 / 3) (by decide) (by decide))
  (source_partial_admitted (edge := 1) ⟨1, by decide⟩ (1 / 3) 1 (by decide) (by decide))

/-- The actual opposite source edge has its independently retained cut at the same original parameter one third. -/
private def source_cut_three := ((imagePreparations.get 0).get 3).cut_output_equivalent (forms 0).determinant
  (1 / 3) (by decide) (by decide) (wholeSourcePrograms 3) (sourcePrograms (edge := 3) ⟨0, by decide⟩)
  (sourcePrograms (edge := 3) ⟨1, by decide⟩) (whole_source_admitted 3)
  (source_partial_admitted (edge := 3) ⟨0, by decide⟩ 0 (1 / 3) (by decide) (by decide))
  (source_partial_admitted (edge := 3) ⟨1, by decide⟩ (1 / 3) 1 (by decide) (by decide))

/-- Actual bounded quadrant readback identifies the unchanged original physical curve parent. -/
private theorem canonical_curve (index : Fin (partition edge).count) (side : Fin 4)
    (same : Line.Radial.quadrant (imageVertices 0 edge.castSucc) (imageVertices 0 edge.succ) (cell index) = side) :
    canonicalCurves index = curves side := (canonicalCurves_at index).trans (congrArg (fun side => curves side) same)

/-- Actual canonical side zero reassembles from two original image-edge occurrences at the computed half parameter. -/
private def canonical_cut_zero := (wholeCanonicals.get 0).cut_output_equivalent (forms 0).determinant
  (1 / 2) (by decide) (by decide) (wholeCanonicalPrograms 0) (canonicalPrograms (edge := 0) ⟨0, by decide⟩)
  (canonicalPrograms (edge := 1) ⟨0, by decide⟩) (whole_canonical_admitted 0)
  (canonical_partial_admitted (edge := 0) ⟨0, by decide⟩ 0 0 (1 / 2)
    (canonical_curve (edge := 0) ⟨0, by decide⟩ 0 (by decide)) (by decide) (by decide))
  (canonical_partial_admitted (edge := 1) ⟨0, by decide⟩ 0 (1 / 2) 1
    (canonical_curve (edge := 1) ⟨0, by decide⟩ 0 (by decide)) (by decide) (by decide))

/-- Actual canonical side two reassembles from the corresponding retained opposite occurrences and mapped half cut. -/
private def canonical_cut_two := (wholeCanonicals.get 2).cut_output_equivalent (forms 0).determinant
  (1 / 2) (by decide) (by decide) (wholeCanonicalPrograms 2) (canonicalPrograms (edge := 2) ⟨0, by decide⟩)
  (canonicalPrograms (edge := 3) ⟨0, by decide⟩) (whole_canonical_admitted 2)
  (canonical_partial_admitted (edge := 2) ⟨0, by decide⟩ 2 0 (1 / 2)
    (canonical_curve (edge := 2) ⟨0, by decide⟩ 2 (by decide)) (by decide) (by decide))
  (canonical_partial_admitted (edge := 3) ⟨0, by decide⟩ 2 (1 / 2) 1
    (canonical_curve (edge := 3) ⟨0, by decide⟩ 2 (by decide)) (by decide) (by decide))

/-- A full original source interval identifies independently retained whole and unbroken partial programs. -/
private def source_unbroken (index : Fin (partition edge).count)
    (initial : (cell index).lower = 0) (terminal : (cell index).upper = 1) :=
  (whole_source_admitted edge).output_equivalent ((source_admitted index).congr (fun time _ _ =>
    Prepared.turningCoefficient_congr (originals.get index) ((imagePreparations.get 0).get edge)
      rfl initial terminal (forms 0).determinant time))

/-- A full mapped original side similarly identifies both actual canonical source programs. -/
private def canonical_unbroken (index : Fin (partition edge).count) (side : Fin 4)
    (original : canonicalCurves index = curves side)
    (initial : Parameter.value (matrices index) (cell index).lower = 0)
    (terminal : Parameter.value (matrices index) (cell index).upper = 1) :=
  (whole_canonical_admitted side).output_equivalent ((canonical_admitted index).congr (fun time _ _ =>
    Prepared.turningCoefficient_congr (canonicals.get index) (wholeCanonicals.get side)
      original initial terminal (forms 0).determinant time))

/-- Read the six actual retained source program occurrences in their original partition order. -/
private abbrev s00 := sourcePrograms (edge := 0) ⟨0, by decide⟩
/-- Read the same original bounded program occurrence from its retained row. -/
private abbrev s10 := sourcePrograms (edge := 1) ⟨0, by decide⟩
/-- Read the same original bounded program occurrence from its retained row. -/
private abbrev s11 := sourcePrograms (edge := 1) ⟨1, by decide⟩
/-- Read the same original bounded program occurrence from its retained row. -/
private abbrev s20 := sourcePrograms (edge := 2) ⟨0, by decide⟩
/-- Read the same original bounded program occurrence from its retained row. -/
private abbrev s30 := sourcePrograms (edge := 3) ⟨0, by decide⟩
/-- Read the same original bounded program occurrence from its retained row. -/
private abbrev s31 := sourcePrograms (edge := 3) ⟨1, by decide⟩

/-- Read the corresponding original canonical programs without replacing either repeated side occurrence. -/
private abbrev c00 := canonicalPrograms (edge := 0) ⟨0, by decide⟩
/-- Read the same original bounded program occurrence from its retained row. -/
private abbrev c10 := canonicalPrograms (edge := 1) ⟨0, by decide⟩
/-- Read the same original bounded program occurrence from its retained row. -/
private abbrev c11 := canonicalPrograms (edge := 1) ⟨1, by decide⟩
/-- Read the same original bounded program occurrence from its retained row. -/
private abbrev c20 := canonicalPrograms (edge := 2) ⟨0, by decide⟩
/-- Read the same original bounded program occurrence from its retained row. -/
private abbrev c30 := canonicalPrograms (edge := 3) ⟨0, by decide⟩
/-- Read the same original bounded program occurrence from its retained row. -/
private abbrev c31 := canonicalPrograms (edge := 3) ⟨1, by decide⟩

/-- The original source word reads the actual ordered six program occurrences. -/
private theorem sourcePieces_eq : sourcePieces = [s00, s10, s11, s20, s30, s31] := rfl

/-- The original canonical word retains the same ordered six mapped occurrences. -/
private theorem canonicalPieces_eq : canonicalPieces = [c00, c10, c11, c20, c30, c31] := rfl

/-- Retain the original four whole-image source occurrences in their original edge order. -/
private def wholeSourceWord := [wholeSourcePrograms 0, wholeSourcePrograms 1,
  wholeSourcePrograms 2, wholeSourcePrograms 3]

/-- Retain the actual four whole canonical-side programs whose integral output defines this determinant-five period. -/
private def wholeCanonicalWord := [wholeCanonicalPrograms 0, wholeCanonicalPrograms 1,
  wholeCanonicalPrograms 2, wholeCanonicalPrograms 3]

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Arithmetic.Add (coherentAdd_assoc)

/-- Actual affine cuts and unchanged whole intervals reassemble the original four image outputs into all six pieces. -/
private def source_reassembly : NamedEquivalent (RefinementProgram.outputSum wholeSourceWord).name
    (RefinementProgram.outputSum sourcePieces).name := by
  rewrite [sourcePieces_eq]
  dsimp only [wholeSourceWord, RefinementProgram.outputSum]
  let zero := CoherentNamed.Coherence.exact 0
  have split (parent left right before after : CoherentNamed)
      (cut : NamedEquivalent parent.name (CoherentNamed.add left right).name)
      (tail : NamedEquivalent before.name after.name) :
      NamedEquivalent (CoherentNamed.add parent before).name
        (CoherentNamed.add left (CoherentNamed.add right after)).name :=
    ((Congruence.coherentAdd_respects parent (CoherentNamed.add left right) before after cut tail).trans
      (coherentAdd_assoc left right after))
  have last := split _ _ _ zero zero source_cut_three (NamedEquivalent.refl zero.name)
  have middle := Congruence.coherentAdd_respects _ _ _ _
    (source_unbroken (edge := 2) ⟨0, by decide⟩ (by decide) (by decide)) last
  have first := split _ _ _
    (CoherentNamed.add (wholeSourcePrograms 2).output (CoherentNamed.add (wholeSourcePrograms 3).output zero))
    (CoherentNamed.add s20.output (CoherentNamed.add s30.output (CoherentNamed.add s31.output zero)))
    source_cut_one middle
  exact Congruence.coherentAdd_respects _ _ _ _
    (source_unbroken (edge := 0) ⟨0, by decide⟩ (by decide) (by decide)) first

/-- The computed mapped half cuts reassemble all six canonical occurrences into the four original canonical sides. -/
private def canonical_reassembly : NamedEquivalent (RefinementProgram.outputSum wholeCanonicalWord).name
    (RefinementProgram.outputSum canonicalPieces).name := by
  rewrite [canonicalPieces_eq]
  dsimp only [wholeCanonicalWord, RefinementProgram.outputSum]
  let zero := CoherentNamed.Coherence.exact 0
  have split (parent left right before after : CoherentNamed)
      (cut : NamedEquivalent parent.name (CoherentNamed.add left right).name)
      (tail : NamedEquivalent before.name after.name) :
      NamedEquivalent (CoherentNamed.add parent before).name
        (CoherentNamed.add left (CoherentNamed.add right after)).name :=
    ((Congruence.coherentAdd_respects parent (CoherentNamed.add left right) before after cut tail).trans
      (coherentAdd_assoc left right after))
  have last := Congruence.coherentAdd_respects _ _ zero zero
    (canonical_unbroken (edge := 3) ⟨1, by decide⟩ 3
      (canonical_curve (edge := 3) ⟨1, by decide⟩ 3 (by decide)) (by decide) (by decide))
    (NamedEquivalent.refl zero.name)
  have middle := split _ _ _ (CoherentNamed.add (wholeCanonicalPrograms 3).output zero)
    (CoherentNamed.add c31.output zero) canonical_cut_two last
  have first := Congruence.coherentAdd_respects _ _ _ _
    (canonical_unbroken (edge := 1) ⟨1, by decide⟩ 1
      (canonical_curve (edge := 1) ⟨1, by decide⟩ 1 (by decide)) (by decide) (by decide)) middle
  exact split _ _ _
    (CoherentNamed.add (wholeCanonicalPrograms 1).output
      (CoherentNamed.add (wholeCanonicalPrograms 2).output (CoherentNamed.add (wholeCanonicalPrograms 3).output zero)))
    (CoherentNamed.add c11.output (CoherentNamed.add c20.output
      (CoherentNamed.add c30.output (CoherentNamed.add c31.output zero)))) canonical_cut_zero first

/-- The actual full metric-image source bank realizes the original four canonical source programs' period.

The comparison uses genuine bounded-program admissions, actual rational
radial tangent laws, computed axis/mapped cuts and affine source-cell
additivity. Independent original path scans remain separate evidence;
neither winding nor a desired period reading supplies the output equality.
-/
private def fullPeriodComparison : NamedEquivalent (RefinementProgram.outputSum wholeSourceWord).name
    (RefinementProgram.outputSum wholeCanonicalWord).name :=
  source_reassembly.trans (piecesComparison.comparison.symm.trans canonical_reassembly.symm)

/-- The full determinant-five image loop compares to its actual retained four-side canonical period source. -/
example : NamedEquivalent (RefinementProgram.outputSum wholeSourceWord).name
    (RefinementProgram.outputSum wholeCanonicalWord).name := fullPeriodComparison

open Purelib.RationalFunctions.Curve.Canonical.Line.Radial

/-- The existing retained physical curve bank is exactly the original canonical diamond in actual side order. -/
private theorem diamond_curves (index : Fin 4) : curves index = diamondSide index := by
  have indices : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices index with original | original | original | original
  all_goals cases original; rfl

/-- Construct the positive-parameter source from the already retained original physical preparations. -/
private def positiveSource := Diamond.Source.ofPrepared (forms 0).determinant (forms_positive 0).2
  curves diamond_curves wholeCanonicals

/-- The generic positive-parameter construction retains the existing physical curve and preparation banks. -/
example : positiveSource.curves = curves ∧ HEq positiveSource.preparations wholeCanonicals := ⟨rfl, HEq.rfl⟩

/-- Actual whole-cell admissions compare both independent program presentations on those same original sides. -/
private def positivePeriodComparison := positiveSource.compare wholeCanonicalPrograms whole_canonical_admitted

/-- The existing six-piece metric source realizes the genuinely constructed positive-floor canonical period.

Both original program banks and their finite operational comparison remain
retained. No floor is claimed for the old programs' early samples.
-/
example : NamedEquivalent (RefinementProgram.outputSum wholeSourceWord).name
    (RefinementProgram.outputSum positiveSource.word).name :=
  fullPeriodComparison.trans positivePeriodComparison.comparison.symm

/-- The actual new determinant-five stage bank has the two-thirds lower bound in its own retained units. -/
example (stage : Nat) : (2 / 3 : Rational) ≤
    ((RefinementProgram.geometricSum positiveSource.word).sample stage).re :=
  ((show (2 / 3 : Rational) = 4 / (1 + (forms 0).determinant) by decide).trans
    positiveSource.period_floor.symm).trans_le
    (positiveSource.period_sample_lower stage)

open Purelib.Integration
open Purelib.Approximation.Gaussian

/-- Every original radial row reassembles through its complete retained partition. -/
private def source_partition_reassembly (edge : Fin 4) :=
  ((imagePreparations.get 0).get edge).partition_output_equivalent (forms 0).determinant
    (partition edge) (fun index => cell index) (fun _ => rfl) originals
    (wholeSourcePrograms edge) (whole_source_admitted edge) sourcePrograms source_admitted
    (sourceWord edge) (by dsimp only [sourceWord]; exact Purelib.Data.List.OfFn.Basic.map_ofFn)
    (wholeSourcePrograms edge).output (RefinementProgram.outputSum (sourceWord edge)) rfl rfl

/-- All four original source-edge rows consume their same actual cell/preparation/program banks. -/
example (edge : Fin 4) : NamedEquivalent (wholeSourcePrograms edge).output.name
    (RefinementProgram.outputSum (sourceWord edge)).name := source_partition_reassembly edge

/-- Retain each original full-source singleton row in the same physical edge order. -/
private def wholeSourceRows := vectorOfFn fun edge : Fin 4 => [wholeSourcePrograms edge]

/-- Materialize each genuine whole-row fold once, outside the partition-comparison factory. -/
private def wholeSourceFolds := vectorOfFn fun edge : Fin 4 =>
  RefinementProgram.outputSum [wholeSourcePrograms edge]

/-- Actual partition admissions adopt the original whole folds and radial source-piece folds. -/
private def sourcePartitionRows : DependentVector (fun edge : Fin 4 =>
    RefinementProgram.OutputSumComparison (wholeSourceRows edge) (sourceRows edge)) :=
  DependentVector.ofFn fun edge => by
    dsimp only [wholeSourceRows, sourceRows]
    rewrite [vectorOfFn_apply, vectorOfFn_apply]
    exact ((imagePreparations.get 0).get edge).partition_compare (forms 0).determinant
      (partition edge) (fun index => cell index) (fun _ => rfl) originals
      (wholeSourcePrograms edge) (whole_source_admitted edge) sourcePrograms source_admitted
      (sourceWord edge) (by dsimp only [sourceWord]; exact Purelib.Data.List.OfFn.Basic.map_ofFn)
      (wholeSourceFolds edge) (admittedComparisons.get edge).last
      (vectorOfFn_apply _ edge) (admittedComparisons.get edge).target_eq

/-- Flatten the actual partition rows while retaining the same original whole and piece programs. -/
private def sourceBankComparison : RefinementProgram.OutputSumComparison wholeSourceWord sourcePieces :=
  let retained := RefinementProgram.OutputSumComparison.flatMap wholeSourceRows sourceRows sourcePartitionRows
    [0, 1, 2, 3]
  have firstOrder : ([0, 1, 2, 3] : List (Fin 4)).flatMap (fun edge => wholeSourceRows edge) = wholeSourceWord :=
    four_rows wholeSourceRows
  have lastOrder : ([0, 1, 2, 3] : List (Fin 4)).flatMap (fun edge => sourceRows edge) = sourcePieces :=
    four_rows sourceRows
  RefinementProgram.OutputSumComparison.ofOutputs retained.first retained.last
    (retained.source_eq.trans (congrArg RefinementProgram.outputSum firstOrder))
    (retained.target_eq.trans (congrArg RefinementProgram.outputSum lastOrder)) retained.equivalent

/-- Consecutive-cell reassembly derives the actual whole metric loop comparison from its retained original rows. -/
private def partition_source_reassembly : NamedEquivalent (RefinementProgram.outputSum wholeSourceWord).name
    (RefinementProgram.outputSum sourcePieces).name := sourceBankComparison.comparison

namespace Regrouping

/-- Select two actual unbroken canonical occurrences from the original radial banks. -/
private def occurrences : VectorData (Σ edge : Fin 4, Fin (partition edge).count) 2 :=
  .cons ⟨1, ⟨1, by decide⟩⟩ (.cons ⟨3, ⟨1, by decide⟩⟩ .nil)

/-- Retain their actual original canonical side indices separately from the radial occurrence indices. -/
private def sides : VectorData (Fin 4) 2 := .cons 1 (.cons 3 .nil)

/-- Read the original radial curve parents at the retained two occurrences. -/
private def sourceCurves := vectorOfFn fun index : Fin 2 =>
  canonicalCurves (edge := (occurrences index).1) (occurrences index).2

/-- Read each actual original mapped initial parameter. -/
private def sourceFirst := vectorOfFn fun index : Fin 2 => Parameter.value
  (matrices (edge := (occurrences index).1) (occurrences index).2)
  (cell (edge := (occurrences index).1) (occurrences index).2).lower

/-- Read each actual original mapped terminal parameter. -/
private def sourceLast := vectorOfFn fun index : Fin 2 => Parameter.value
  (matrices (edge := (occurrences index).1) (occurrences index).2)
  (cell (edge := (occurrences index).1) (occurrences index).2).upper

/-- Adopt both original radial preparation pointers through their exact curve and endpoint readbacks. -/
private def sourcePreparations : DependentVector (fun index : Fin 2 =>
    Prepared (sourceCurves index) (sourceFirst index) (sourceLast index)) :=
  DependentVector.ofFn fun index => by
    dsimp only [sourceCurves, sourceFirst, sourceLast]
    rewrite [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
    exact (canonicals (edge := (occurrences index).1)).get (occurrences index).2

/-- Read the same original physical side-curve parents. -/
private def targetCurves := vectorOfFn fun index : Fin 2 => curves (sides index)

/-- Retain the actual whole-side initial endpoints. -/
private def targetFirst : VectorData Rational 2 := .cons 0 (.cons 0 .nil)

/-- Retain the actual whole-side terminal endpoints. -/
private def targetLast : VectorData Rational 2 := .cons 1 (.cons 1 .nil)

/-- Retain each independent original whole-side preparation without restricting or rebuilding it. -/
private def targetPreparations : DependentVector (fun index : Fin 2 =>
    Prepared (targetCurves index) (targetFirst index) (targetLast index)) :=
  DependentVector.ofFn fun index => by
    have initial : targetFirst index = 0 := by
      refine Fin.cases rfl (fun index => ?_) index
      exact Fin.cases rfl (fun empty => Fin.elim0 empty) index
    have terminal : targetLast index = 1 := by
      refine Fin.cases rfl (fun index => ?_) index
      exact Fin.cases rfl (fun empty => Fin.elim0 empty) index
    dsimp only [targetCurves]
    rewrite [vectorOfFn_apply, initial, terminal]
    exact wholeCanonicals.get (sides index)

/-- Read both actual original radial programs through the retained bounded occurrence selectors. -/
private def sourcePrograms := vectorOfFn fun index : Fin 2 =>
  canonicalPrograms (edge := (occurrences index).1) (occurrences index).2

/-- Read both independently retained original whole-side programs. -/
private def targetPrograms := vectorOfFn fun index : Fin 2 => wholeCanonicalPrograms (sides index)

/-- Genuine radial admissions concern the same retained curve, differential and endpoint views. -/
private theorem source_admitted (index : Fin 2) :
    (sourcePrograms index).Admits ((sourcePreparations.get index).turningCoefficient (forms 0).determinant) := by
  dsimp only [sourcePrograms]
  rewrite [vectorOfFn_apply]
  apply (canonical_admitted (edge := (occurrences index).1) (occurrences index).2).congr
  intro time _ _
  exact Prepared.turningCoefficient_congr
    ((canonicals (edge := (occurrences index).1)).get (occurrences index).2) (sourcePreparations.get index)
    (vectorOfFn_apply (fun index : Fin 2 =>
      canonicalCurves (edge := (occurrences index).1) (occurrences index).2) index).symm
    (vectorOfFn_apply (fun index : Fin 2 => Parameter.value
      (matrices (edge := (occurrences index).1) (occurrences index).2)
      (cell (edge := (occurrences index).1) (occurrences index).2).lower) index).symm
    (vectorOfFn_apply (fun index : Fin 2 => Parameter.value
      (matrices (edge := (occurrences index).1) (occurrences index).2)
      (cell (edge := (occurrences index).1) (occurrences index).2).upper) index).symm
    (forms 0).determinant time

/-- Genuine whole-side admissions concern the same retained original full preparations. -/
private theorem target_admitted (index : Fin 2) :
    (targetPrograms index).Admits ((targetPreparations.get index).turningCoefficient (forms 0).determinant) := by
  have initial : (0 : Rational) = targetFirst index := by
    refine Fin.cases rfl (fun index => ?_) index
    exact Fin.cases rfl (fun empty => Fin.elim0 empty) index
  have terminal : (1 : Rational) = targetLast index := by
    refine Fin.cases rfl (fun index => ?_) index
    exact Fin.cases rfl (fun empty => Fin.elim0 empty) index
  dsimp only [targetPrograms]
  rewrite [vectorOfFn_apply]
  apply (whole_canonical_admitted (sides index)).congr
  intro time _ _
  exact Prepared.turningCoefficient_congr (wholeCanonicals.get (sides index)) (targetPreparations.get index)
    (vectorOfFn_apply (fun index : Fin 2 => curves (sides index)) index).symm
    initial terminal (forms 0).determinant time

/-- Swap the displayed occurrence order while retaining each same original index through both inverse maps. -/
private def bijection : Purelib.Data.List.Bijection.ListBijection
    ([0, 1] : List (Fin 2)) ([1, 0] : List (Fin 2)) :=
  let order : List.Perm ([0, 1] : List (Fin 2)) ([1, 0] : List (Fin 2)) := .swap _ _ _
  { forward := id, backward := id
    forward_mem := fun value member => (Purelib.Data.List.Permutation.mem_iff order value).mp member
    backward_mem := fun value member => (Purelib.Data.List.Permutation.mem_iff order value).mpr member
    backward_forward := fun _ _ => rfl, forward_backward := fun _ _ => rfl }

/-- Actual quadrant readbacks identify both original retained curve parents. -/
private theorem same_curve (index : Fin 2) : sourceCurves index = targetCurves (bijection.forward index) := by
  refine Fin.cases ?_ (fun index => ?_) index
  · change canonicalCurves (edge := 1) ⟨1, by decide⟩ = curves 1
    exact canonical_curve _ _ (by decide)
  · refine Fin.cases ?_ (fun empty => Fin.elim0 empty) index
    change canonicalCurves (edge := 3) ⟨1, by decide⟩ = curves 3
    exact canonical_curve _ _ (by decide)

/-- Both actual mapped initial parameters are the original whole-side initial endpoints. -/
private theorem same_first (index : Fin 2) : sourceFirst index = targetFirst (bijection.forward index) := by
  refine Fin.cases ?_ (fun index => ?_) index
  · decide
  · exact Fin.cases (by decide) (fun empty => Fin.elim0 empty) index

/-- Both actual mapped terminal parameters are the original whole-side terminal endpoints. -/
private theorem same_last (index : Fin 2) : sourceLast index = targetLast (bijection.forward index) := by
  refine Fin.cases ?_ (fun index => ?_) index
  · decide
  · exact Fin.cases (by decide) (fun empty => Fin.elim0 empty) index

/-- Actual geometry and admissions compare both retained program banks in their distinct occurrence orders. -/
private def comparison := Prepared.reindex_compare sourceCurves targetCurves sourceFirst sourceLast
  targetFirst targetLast sourcePreparations targetPreparations sourcePrograms targetPrograms
  (forms 0).determinant source_admitted target_admitted [0, 1] [1, 0] bijection (by decide) (by decide)
  same_curve same_first same_last

/-- Reordering is derived from original cell/curve/endpoint owners and never supplied as a source-output balance. -/
example : NamedEquivalent
    (RefinementProgram.outputSum (([0, 1] : List (Fin 2)).map (fun index => sourcePrograms index))).name
    (RefinementProgram.outputSum (([1, 0] : List (Fin 2)).map (fun index => targetPrograms index))).name :=
  comparison.comparison

end Regrouping

namespace CanonicalPartitions

open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (ofFn_congr ofFn_map_cast)

/-- Retain the actual determinant-five Gram turn's matrix entries on the original first physical axis. -/
private def map : Matrix2.Invertible Rational :=
  ⟨⟨(forms 0).matrix.a, (forms 0).matrix.b, 0, 1⟩, by decide⟩

/-- The same original Gram-turn matrix is positively oriented. -/
private theorem positive : 0 < map.matrix.determinant := by decide

/-- Retain the same original image vertex occurrences through their bounded physical-axis indices. -/
private def physicalVertices := vectorOfFn fun index : Fin 4 => imageVertices 0 index.castSucc

/-- Every original physical image occurrence reads the actual same retained matrix action. -/
private theorem physical_vertices (index : Fin 4) :
    physicalVertices index = Diamond.imageVertices map.matrix index := by
  have indices : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices index with rfl | rfl | rfl | rfl <;>
    rewrite [Diamond.imageVertices_at] <;> apply Purelib.Data.Gaussian.Basic.ext <;> decide

/-- The final original vertex occurrence closes onto the same first original axis occurrence. -/
private theorem next_vertex (index : Fin 4) :
    physicalVertices (Quadrant.next index) = imageVertices 0 index.succ := by
  have indices : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices index with rfl | rfl | rfl | rfl <;> rfl

/-- Adopt the actual original source partitions through exact original vertex readbacks. -/
private def sourcePartitions : Diamond.PartitionBank physicalVertices :=
  DependentVector.ofFn fun index =>
    let first : imageVertices 0 index.castSucc = physicalVertices index :=
      (vectorOfFn_apply (fun index : Fin 4 => imageVertices 0 index.castSucc) index).symm
    let last := (next_vertex index).symm
    let same := congrArg₂ Line.Radial.cuts first last
    (partition index).reindex same

/-- Compute the original matrix inverse once outside both vertex and partition entry factories. -/
private def inverse := map.inverse

/-- Materialize its actual four inverse-axis image points once. -/
private def preimages := Diamond.imageVertices inverse.matrix

/-- Compute the actual canonical-side cuts by the same original axis-event producer on the retained inverse images. -/
private def grouped := Diamond.partitions preimages

/-- The same original source partition views preserve their entire original cached interval lists. -/
private theorem source_intervals (index : Fin 4) :
    (sourcePartitions.get index).intervals = (partition index).intervals := by
  dsimp only [sourcePartitions]
  rewrite [DependentVector.ofFn_get]
  exact Purelib.Geometry.Rectangle.AxisPartition.reindex_intervals _ _

/-- Every supplied original bounded source cell remains an occurrence of the same retained partition view. -/
private theorem source_member (index : Fin 4) (position : Fin (partition index).count) :
    LoopBank.cell (edge := index) position ∈ (sourcePartitions.get index).intervals := by
  rewrite [source_intervals]
  exact Line.Radial.cellAt_mem (partition index) position

/-- The original source quadrant reads the same actual physical-vertex view at both retained endpoint occurrences. -/
private theorem source_quadrant (index : Fin 4) (position : Fin (partition index).count) :
    Line.Radial.quadrant (imageVertices 0 index.castSucc) (imageVertices 0 index.succ)
        (LoopBank.cell (edge := index) position) =
      Line.Radial.quadrant (physicalVertices index) (physicalVertices (Quadrant.next index))
        (LoopBank.cell (edge := index) position) := by
  rewrite [next_vertex]
  exact congrArg (fun first => Line.Radial.quadrant first (imageVertices 0 index.succ)
    (LoopBank.cell (edge := index) position))
      (vectorOfFn_apply (fun index : Fin 4 => imageVertices 0 index.castSucc) index).symm

/-- Every same original cached parameter matrix retains its literal equation under the physical-vertex views. -/
private theorem source_matrix (index : Fin 4) (position : Fin (partition index).count) :
    matrices (edge := index) position = Line.Radial.parameterMatrix
      (Line.Radial.quadrant (imageVertices 0 index.castSucc) (imageVertices 0 index.succ)
        (LoopBank.cell (edge := index) position))
      (physicalVertices index) (physicalVertices (Quadrant.next index)) := by
  have first : physicalVertices index = imageVertices 0 index.castSucc := vectorOfFn_apply _ index
  rewrite [first, next_vertex]
  exact matrices_at position

/-- Locate each original matched canonical cell using the same cached source matrix and general geometry. -/
private def matchedCell (index : Fin 4) (position : Fin (partition index).count) :=
  Diamond.imageCell map.matrix positive physicalVertices preimages physical_vertices sourcePartitions grouped index
    (Line.Radial.quadrant (imageVertices 0 index.castSucc) (imageVertices 0 index.succ)
      (LoopBank.cell (edge := index) position))
    (source_member index position) (source_quadrant index position) (matrices (edge := index) position)
    (source_matrix index position)

/-- Every computed matched cell derives its same original mapped endpoints, without a supplied pairing table. -/
example (index : Fin 4) (position : Fin (partition index).count) :
    (matchedCell index position).interval.lower =
        Parameter.value (matrices (edge := index) position) (LoopBank.cell (edge := index) position).lower ∧
      (matchedCell index position).interval.upper =
        Parameter.value (matrices (edge := index) position) (LoopBank.cell (edge := index) position).upper :=
  Diamond.imageCell_endpoints map inverse rfl positive physicalVertices preimages physical_vertices (fun _ => rfl)
    sourcePartitions grouped index _ (source_member index position) (source_quadrant index position)
    (matrices (edge := index) position) (source_matrix index position)

/-- Each computed matched cell derives its original source-side quadrant from the actual inverse-image geometry. -/
example (index : Fin 4) (position : Fin (partition index).count) :
    Line.Radial.quadrant
      (preimages (Line.Radial.quadrant (imageVertices 0 index.castSucc) (imageVertices 0 index.succ)
        (LoopBank.cell (edge := index) position)))
      (preimages (Quadrant.next (Line.Radial.quadrant (imageVertices 0 index.castSucc) (imageVertices 0 index.succ)
        (LoopBank.cell (edge := index) position)))) (matchedCell index position).interval = index :=
  Diamond.imageCell_quadrant map inverse rfl positive physicalVertices preimages physical_vertices (fun _ => rfl)
    sourcePartitions grouped index _ (source_member index position) (source_quadrant index position)
    (matrices (edge := index) position) (source_matrix index position)

/-- The computed inverse-image cuts produce the actual two/one/two/one canonical-side occurrences. -/
example : (grouped.get 0).count = 2 ∧ (grouped.get 1).count = 1 ∧
    (grouped.get 2).count = 2 ∧ (grouped.get 3).count = 1 := by decide

/-- Every actual source partition view preserves its same original retained cell count. -/
example (index : Fin 4) : (sourcePartitions.get index).count = (partition index).count := by
  dsimp only [sourcePartitions]
  rewrite [DependentVector.ofFn_get]
  exact Purelib.Geometry.Rectangle.AxisPartition.reindex_count _ _

/-- The actual inverse table maps each original canonical-side point back to its exact original source coordinate. -/
example (index : Fin 4) (time : Rational) :
    Point.Vector.transform map.matrix (Line.Radial.coordinates (preimages index)
      (preimages (Quadrant.next index)) time) =
        ⟨((Line.Radial.diamondSide index).point time).re, ((Line.Radial.diamondSide index).point time).im⟩ :=
  Diamond.inverse_image_coordinates map inverse rfl index time

/-- Every original inverse-image cell has a genuine positive radial denominator floor. -/
example (index : Fin 4) {interval : PartitionCell} (member : interval ∈ (grouped.get index).intervals) :
    0 < Line.Radial.floor (Line.Radial.quadrant (preimages index) (preimages (Quadrant.next index)) interval)
      (preimages index) (preimages (Quadrant.next index)) interval :=
  Diamond.cell_floor_positive inverse.matrix preimages (fun _ => rfl)
    (Diamond.inverse_oriented map inverse rfl positive) grouped index member

/-- Original bounded radial occurrences keep both original edge and original cell parents. -/
private abbrev Occurrence := Σ edge : Fin 4, Fin (partition edge).count

/-- Read an original canonical program through both of its retained bounded source indices. -/
private def programAt (original : Occurrence) := canonicalPrograms (edge := original.1) original.2

/-- Retain the actual original radial occurrences in the computed canonical-side groups. -/
private def occurrences : VectorData (List Occurrence) 4 :=
  .cons [⟨0, ⟨0, by decide⟩⟩, ⟨1, ⟨0, by decide⟩⟩]
    (.cons [⟨1, ⟨1, by decide⟩⟩]
      (.cons [⟨2, ⟨0, by decide⟩⟩, ⟨3, ⟨0, by decide⟩⟩]
        (.cons [⟨3, ⟨1, by decide⟩⟩] .nil)))

/-- Each actual inverse-image partition has exactly its retained original occurrence group's length. -/
private theorem occurrences_length : ∀ index : Fin 4, (occurrences index).length = (grouped.get index).count := by
  decide

/-- Read the same original source occurrence by its actual bounded canonical-group position. -/
private def occurrence (index : Fin 4) (position : Fin (grouped.get index).count) : Occurrence :=
  let actual := Fin.cast (occurrences_length index).symm position
  (occurrences index)[actual.val]'actual.isLt

/-- The bounded canonical-group enumeration reads its exact original retained occurrence list. -/
private theorem occurrence_rows (index : Fin 4) :
    List.ofFn (fun position : Fin (grouped.get index).count => occurrence index position) = occurrences index :=
  (ofFn_map_cast (occurrences index) (occurrences_length index).symm id).trans (Map.map_id (occurrences index))

/-- Read the same original inverse-image partition interval at its actual bounded occurrence. -/
private abbrev interval (index : Fin 4) (position : Fin (grouped.get index).count) :=
  Line.Radial.cellAt (grouped.get index) position

/-- Actual inverse/source quadrants and mapped endpoints certify each pair of original cells geometrically. -/
private theorem occurrence_geometry : ∀ (index : Fin 4) (position : Fin (grouped.get index).count),
    let original := occurrence index position
    Line.Radial.quadrant (preimages index) (preimages (Quadrant.next index)) (interval index position) = original.1 ∧
    Line.Radial.quadrant (imageVertices 0 original.1.castSucc) (imageVertices 0 original.1.succ)
      (LoopBank.cell (edge := original.1) original.2) = index ∧
    Parameter.value (matrices (edge := original.1) original.2)
      (LoopBank.cell (edge := original.1) original.2).lower = (interval index position).lower ∧
    Parameter.value (matrices (edge := original.1) original.2)
      (LoopBank.cell (edge := original.1) original.2).upper = (interval index position).upper := by
  decide

/-- Adopt each original radial preparation through the actual same curve and mapped endpoint readbacks. -/
private def preparations : DependentVector (fun index : Fin 4 =>
    DependentVector (fun position : Fin (grouped.get index).count =>
      Prepared (curves index) (interval index position).lower (interval index position).upper)) :=
  DependentVector.ofFn fun index => DependentVector.ofFn fun position => by
    let original := occurrence index position
    have geometry := occurrence_geometry index position
    have curve := canonical_curve (edge := original.1) original.2 index geometry.2.1
    rewrite [← curve, ← geometry.2.2.1, ← geometry.2.2.2]
    exact (canonicals (edge := original.1)).get original.2

/-- Select the same original canonical programs without constructing a second program or expression bank. -/
private def programs := DependentVector.ofFn fun index : Fin 4 =>
  vectorOfFn fun position : Fin (grouped.get index).count =>
    programAt (occurrence index position)

/-- Actual original radial admissions transport to the adopted same-parent canonical-group preparations. -/
private theorem admitted (index : Fin 4) (position : Fin (grouped.get index).count) :
    ((programs.get index) position).Admits
      (((preparations.get index).get position).turningCoefficient (forms 0).determinant) := by
  let original := occurrence index position
  have geometry := occurrence_geometry index position
  dsimp only [programs]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  apply (canonical_admitted (edge := original.1) original.2).congr
  intro time _ _
  exact Prepared.turningCoefficient_congr ((canonicals (edge := original.1)).get original.2)
    ((preparations.get index).get position)
    (canonical_curve (edge := original.1) original.2 index geometry.2.1)
    geometry.2.2.1 geometry.2.2.2 (forms 0).determinant time

/-- The materialized grouped program bank reads its same original bounded source program. -/
private theorem programs_at (index : Fin 4) (position : Fin (grouped.get index).count) :
    (programs.get index) position = programAt (occurrence index position) := by
  dsimp only [programs]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Retain each original canonical group's actual ordered program word once. -/
private def words := vectorOfFn fun index : Fin 4 =>
  List.ofFn (fun position : Fin (grouped.get index).count => (programs.get index) position)

/-- A grouped word maps the same original nominal occurrence list without unfolding any program record. -/
private theorem words_at (index : Fin 4) : words index = (occurrences index).map programAt := by
  have original := vectorOfFn_apply (fun index : Fin 4 =>
    List.ofFn (fun position : Fin (grouped.get index).count => (programs.get index) position)) index
  exact original.trans ((ofFn_congr (programs_at index)).trans
    (ofFn_map_cast (occurrences index) (occurrences_length index).symm programAt))

/-- Retain the actual original whole-side singleton words. -/
private def wholeWords := vectorOfFn fun index : Fin 4 => [wholeCanonicalPrograms index]

/-- Retain the original whole-side singleton output folds once. -/
private def wholeFolds := vectorOfFn fun index : Fin 4 => RefinementProgram.outputSum [wholeCanonicalPrograms index]

/-- Fold each actual canonical-group word once outside its admission comparison factory. -/
private def pieceFolds := vectorOfFn fun index : Fin 4 => RefinementProgram.outputSum (words index)

/-- Both actual admissions and the computed canonical partition derive each retained original row comparison. -/
private def comparisons : DependentVector (fun index : Fin 4 =>
    RefinementProgram.OutputSumComparison (wholeWords index) (words index)) :=
  DependentVector.ofFn fun index => by
    dsimp only [wholeWords]
    rewrite [vectorOfFn_apply]
    exact (wholeCanonicals.get index).partition_compare (forms 0).determinant
      (grouped.get index) (fun position => interval index position) (fun _ => rfl) (preparations.get index)
      (wholeCanonicalPrograms index) (whole_canonical_admitted index) (fun position => (programs.get index) position)
      (admitted index) (words index)
      (vectorOfFn_apply (fun index : Fin 4 =>
        List.ofFn (fun position : Fin (grouped.get index).count => (programs.get index) position)) index)
      (wholeFolds index) (pieceFolds index)
      (vectorOfFn_apply (fun index : Fin 4 => RefinementProgram.outputSum [wholeCanonicalPrograms index]) index)
      (vectorOfFn_apply (fun index : Fin 4 => RefinementProgram.outputSum (words index)) index)

/-- The computed canonical groups exhaust the same original source occurrences in their actual order. -/
private theorem occurrence_word :
    ([0, 1, 2, 3] : List (Fin 4)).flatMap (fun index =>
      List.ofFn (fun position : Fin (grouped.get index).count => occurrence index position)) =
    ([0, 1, 2, 3] : List (Fin 4)).flatMap (fun index =>
      List.ofFn (fun position : Fin (partition index).count => (⟨index, position⟩ : Occurrence))) := by
  decide

/-- The actual canonical-group word reads the same six original program occurrences. -/
private theorem program_word :
    ([0, 1, 2, 3] : List (Fin 4)).flatMap (fun index => words index) = canonicalPieces := by
  have rows := Flatten.flatMap_congr_direct (fun index => words index)
    (fun index => (occurrences index).map programAt) ([0, 1, 2, 3] : List (Fin 4))
      (fun index _ => words_at index)
  have mapped : ([0, 1, 2, 3] : List (Fin 4)).flatMap (fun index => (occurrences index).map programAt) =
      (([0, 1, 2, 3] : List (Fin 4)).flatMap (fun index => occurrences index)).map programAt := by
    change (occurrences 0).map programAt ++ ((occurrences 1).map programAt ++
      ((occurrences 2).map programAt ++ ((occurrences 3).map programAt ++ []))) =
      (occurrences 0 ++ (occurrences 1 ++ (occurrences 2 ++ (occurrences 3 ++ [])))).map programAt
    rewrite [Map.map_append, Map.map_append, Map.map_append, Map.map_append]
    rfl
  have originalRows := Flatten.flatMap_congr_direct
    (fun index => List.ofFn (fun position : Fin (grouped.get index).count => occurrence index position))
    (fun index => occurrences index) ([0, 1, 2, 3] : List (Fin 4)) (fun index _ => occurrence_rows index)
  let originalWord : List Occurrence := [⟨0, ⟨0, by decide⟩⟩, ⟨1, ⟨0, by decide⟩⟩,
    ⟨1, ⟨1, by decide⟩⟩, ⟨2, ⟨0, by decide⟩⟩, ⟨3, ⟨0, by decide⟩⟩, ⟨3, ⟨1, by decide⟩⟩]
  have sourceWord : ([0, 1, 2, 3] : List (Fin 4)).flatMap (fun index =>
      List.ofFn (fun position : Fin (partition index).count => (⟨index, position⟩ : Occurrence))) = originalWord := by
    decide
  have exhaustive := originalRows.symm.trans (occurrence_word.trans sourceWord)
  have actual : originalWord.map programAt = [c00, c10, c11, c20, c30, c31] := by rfl
  exact rows.trans (mapped.trans ((congrArg (List.map programAt) exhaustive).trans
    (actual.trans canonicalPieces_eq.symm)))

/-- Reassemble the full original canonical bank through its actual inverse-image partitions and cached programs. -/
private def comparison : RefinementProgram.OutputSumComparison wholeCanonicalWord canonicalPieces :=
  let retained := RefinementProgram.OutputSumComparison.flatMap wholeWords words comparisons [0, 1, 2, 3]
  have firstOrder : ([0, 1, 2, 3] : List (Fin 4)).flatMap (fun index => wholeWords index) = wholeCanonicalWord :=
    four_rows wholeWords
  RefinementProgram.OutputSumComparison.ofOutputs retained.first retained.last
    (retained.source_eq.trans (congrArg RefinementProgram.outputSum firstOrder))
    (retained.target_eq.trans (congrArg RefinementProgram.outputSum program_word)) retained.equivalent

/-- Genuine admissions and geometrically matched original occurrences derive the full canonical period reassembly. -/
example : NamedEquivalent (RefinementProgram.outputSum wholeCanonicalWord).name
    (RefinementProgram.outputSum canonicalPieces).name := comparison.comparison

end CanonicalPartitions

/-- Both actual partition banks and genuine radial admissions derive the original full metric-period comparison. -/
private def partitionFullPeriodComparison := partition_source_reassembly.trans
  (piecesComparison.comparison.symm.trans CanonicalPartitions.comparison.comparison.symm)

/-- Retain the existing genuine first cut-source program as the normalized metric-arc numerator. -/
private def numericalNumerator := s10.certifiedView

/-- Construct the positive determinant-five period model once from the same original physical banks. -/
private def numericalPeriod := positiveSource.periodProgram

/-- Fold the actual original full metric-image source once in its original ordered occurrences. -/
private def numericalSourceOutput := RefinementProgram.outputSum wholeSourceWord

/-- Adopt the existing positive-bank output cache and the genuinely derived full-source period comparison. -/
private def numericalComparison := RefinementProgram.OutputSumComparison.ofOutputs numericalSourceOutput
  positivePeriodComparison.first rfl positivePeriodComparison.source_eq (by
    rewrite [positivePeriodComparison.source_eq]
    exact partitionFullPeriodComparison.trans positivePeriodComparison.comparison.symm)

/-- Prepare the actual original metric-arc numerator and positive-bank denominator once for their quotient. -/
private def normalized (first last : CertifiedProgram.Request) :=
  let numerator := numericalNumerator.program.prepare first
  let period := numericalPeriod.prepare last
  positiveSource.normalizeOfPrepared numericalComparison numericalNumerator.program numerator numericalPeriod rfl period

/-- The numerator still belongs to its actual original cut path and genuine whole-cell turning admission. -/
example : s10.Admits (((originals (edge := 1)).get ⟨0, by decide⟩).turningCoefficient (forms 0).determinant) :=
  source_admitted (edge := 1) ⟨0, by decide⟩

/-- Both the original full metric source and retained positive bank remain the comparison's actual cached parents. -/
example : numericalComparison.first = numericalSourceOutput ∧
    numericalComparison.last = positivePeriodComparison.first :=
  ⟨rfl, rfl⟩

/-- This cache process presents the exact original admitted metric-arc program output. -/
example (request : CertifiedProgram.Request) : NamedEquivalent
    (numericalNumerator.program.channel (numericalNumerator.program.prepare request).toState).name s10.output.name :=
  numericalNumerator.program.channel_equivalent _

/-- Retain the first actual requested squared-error scale. -/
private def coarse : Observation.Request := Observation.Request.ofPositive 1 (by decide)

/-- Retain the genuinely smaller second request separately. -/
private def fine : Observation.Request := Observation.Request.ofPositive (1 / 4) (by decide)

/-- Both original request results retain their same actual quotient and chronological histories. -/
private def Requests (first last : CertifiedProgram.Request) :=
  let quotient := normalized first last
  let initial := Observation.Source.Recording.initial quotient.output.name.process quotient.output.name.state
  (before : Observation.Source.Recording.RequestResult initial coarse) ×
    Observation.Source.Recording.RequestResult before.next fine

/-- Execute the two actual requests once each, retaining the first and second original operand-cache states. -/
private def requests (first last : CertifiedProgram.Request) : Requests first last :=
  let quotient := normalized first last
  let initial := Observation.Source.Recording.initial quotient.output.name.process quotient.output.name.state
  let before := initial.prepareRequest coarse
  let after := before.next.prepareRequest fine
  ⟨before, after⟩

/-- Both actual determinant-five quotient replies pay their own original requested scale. -/
example (first last : CertifiedProgram.Request) :
    (requests first last).1.occurrence.reply.radiusSq < 1 ∧
      (requests first last).2.occurrence.reply.radiusSq < 1 / 4 := by
  constructor
  · have actual := (requests first last).1.occurrence.accurate
    rewrite [(requests first last).1.questionEq] at actual
    exact actual
  · have actual := (requests first last).2.occurrence.accurate
    rewrite [(requests first last).2.questionEq] at actual
    exact actual

/-- The final retained recording preserves both original ordered request occurrences. -/
example (first last : CertifiedProgram.Request) :
    (requests first last).2.next.occurrences =
      [(requests first last).1.occurrence, (requests first last).2.occurrence] := by
  rewrite [(requests first last).2.occurrencesEq, (requests first last).1.occurrencesEq]
  rfl

/-- The same retained final witness satisfies the initial original normalized metric-source predicate. -/
example (first last : CertifiedProgram.Request) :
    let quotient := normalized first last
    let final := (requests first last).2.next.current
    quotient.output.name.process.Possible quotient.output.name.state
      (quotient.output.name.process.witness final.state).val :=
  (requests first last).2.next.current.history.latest_witness_possible_initial

namespace UniformSources

/-- Retain the actual first-axis Gram image map for the original negative off-diagonal form. -/
private def map : Matrix2.Invertible Rational :=
  ⟨⟨(forms 2).matrix.a, (forms 2).matrix.b, 0, 1⟩, by decide⟩

/-- Cache the genuine inverse of that same original image map once. -/
private def inverse := map.inverse

/-- Both actual supplied endpoints retain the same original map and diamond incidence. -/
private theorem endpoints : ∀ side : Quadrant,
    imageVertices 2 side.castSucc = Diamond.imageVertices map.matrix side ∧
      imageVertices 2 side.succ = Diamond.imageVertices map.matrix (Quadrant.next side) := by decide

/-- The original image curves keep their same actual transformed adjacent endpoint parents. -/
private theorem original (side : Quadrant) : imageCurves 2 side =
    Line.segment (Diamond.imageVertices map.matrix side)
      (Diamond.imageVertices map.matrix (Quadrant.next side)) := by
  dsimp only [imageCurves]
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  exact congrArg₂ Line.segment (endpoints side).1 (endpoints side).2

/-- Construct the missing determinant-eleven canonical source once from the same old supplied preparations. -/
private def canonical : Diamond.Source (forms 2).determinant :=
  Diamond.Source.ofPrepared (forms 2).determinant (forms_positive 2).2
  curves diamond_curves wholeCanonicals

/-- Construct the genuine image/canonical cell programme bank using every original negative-cross-term curve cache. -/
private def source : Line.MetricSources (forms 2) map inverse (imageCurves 2) canonical :=
  Line.MetricSources.ofPrepared (forms 2) (forms_positive 2) map inverse rfl rfl
  (imageCurves 2) original (imagePreparations.get 2) canonical

/-- The new source bank retains the entire old image derivative/preparation bank. -/
example : source.whole = imagePreparations.get 2 :=
  Line.MetricSources.ofPrepared_whole (forms 2) (forms_positive 2) map inverse rfl rfl
    (imageCurves 2) original (imagePreparations.get 2) canonical

/-- The new canonical source retains the entire original canonical preparation bank. -/
example : HEq canonical.preparations wholeCanonicals :=
  Diamond.Source.ofPrepared_preparations (forms 2).determinant (forms_positive 2).2
    curves diamond_curves wholeCanonicals

/-- The actual shared trace bounds keep the true determinant-eleven image units. -/
example : source.lower = 33 / 16 ∧ source.upper = 36 := by
  have lower : (forms 2).quadrance ⟨1, 0⟩ * (forms 2).quadranceLowerBound = 33 / 16 := by
    change (3 : Rational) * (11 / 16) = 33 / 16
    decide
  have upper : (forms 2).quadrance ⟨1, 0⟩ * (forms 2).quadranceUpperBound = 36 := by
    change (3 : Rational) * 12 = 36
    decide
  exact ⟨source.lower_original.trans lower, source.upper_original.trans upper⟩

/-- Every genuinely constructed original image-side programme admits its same supplied quotient tangent. -/
example (side : Quadrant) :
    (source.wholeSources.get side).program.Admits ((source.whole.get side).turningCoefficient (forms 2).determinant) :=
  source.whole_admitted side

/-- The independently computed source and inverse cuts retain their actual two/one and one/two cell orders. -/
example : (source.sourcePartitions.get 0).count = 2 ∧ (source.sourcePartitions.get 1).count = 1 ∧
    (source.sourcePartitions.get 2).count = 2 ∧ (source.sourcePartitions.get 3).count = 1 ∧
    (source.targetPartitions.get 0).count = 1 ∧ (source.targetPartitions.get 1).count = 2 ∧
    (source.targetPartitions.get 2).count = 1 ∧ (source.targetPartitions.get 3).count = 2 := by
  have counts := Line.MetricSources.ofPrepared_counts (forms 2) (forms_positive 2) map inverse rfl rfl
    (imageCurves 2) original (imagePreparations.get 2) canonical
  exact ⟨(counts 0).1.trans (by decide), (counts 1).1.trans (by decide),
    (counts 2).1.trans (by decide), (counts 3).1.trans (by decide),
    (counts 0).2.trans (by decide), (counts 1).2.trans (by decide),
    (counts 2).2.trans (by decide), (counts 3).2.trans (by decide)⟩

end UniformSources

namespace UniformSources

open Purelib.Integration.Program
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- Adopt the reusable view of the same retained whole-image programmes. -/
private def wholePrograms := source.wholePrograms

/-- Each whole programme view is its same stored original programme. -/
private theorem whole_program_original (side : Quadrant) :
    wholePrograms side = (source.wholeSources.get side).program := source.wholePrograms_original side

/-- Adopt the reusable view of the same retained image-cell programmes. -/
private def cutPrograms := source.cellPrograms

/-- Each image-cell view retains the actual original programme. -/
private theorem cut_program_original (side : Quadrant) (entry : Fin (source.sourcePartitions.get side).count) :
    (cutPrograms.get side) entry = (source.cells.get side).program entry := source.cellPrograms_original side entry

/-- Adopt the reusable view of the independent original canonical-cell programmes. -/
private def canonicalCutPrograms := source.canonicalCellPrograms

/-- Each canonical-cell view retains the actual original programme. -/
private theorem canonical_program_original (side : Quadrant) (entry : Fin (source.targetPartitions.get side).count) :
    (canonicalCutPrograms.get side) entry = ((source.canonicalSources.get side).get entry).program :=
  source.canonicalCellPrograms_original side entry

/-- Complete only the missing whole-image geometric streams and controllers, adopting the existing output heads. -/
private def wholeObservations : DependentVector (fun side => (wholePrograms side).Observation) :=
  DependentVector.ofFn fun side =>
    let program := wholePrograms side
    let output := (source.wholeSources.get side).head
    have original : output = program.output :=
      (source.wholeSources.get side).head_original.trans
        (congrArg RefinementProgram.output (whole_program_original side).symm)
    let geometric := program.geometric
    let compared := Comparison.output_equivalent_geometric_ofObservations program output geometric original rfl
    RefinementProgram.Observation.ofCaches program output geometric original rfl compared rfl

/-- Complete the genuinely missing original canonical whole-side observations once. -/
private def wholeCanonicalObservations : DependentVector (fun side => (canonical.programs side).Observation) :=
  DependentVector.ofFn fun side => RefinementProgram.Observation.prepare (canonical.programs side)

/-- Complete missing source-cell streams and controllers while retaining each original head. -/
private def cutObservations : Diamond.ObservationBank source.vertices source.sourcePartitions cutPrograms :=
  DependentVector.ofFn fun side => DependentVector.ofFn fun entry =>
    let program := (cutPrograms.get side) entry
    let output := (source.cells.get side).head entry
    have original : output = program.output := ((source.cells.get side).head_original entry).trans
      (congrArg RefinementProgram.output (cut_program_original side entry).symm)
    let geometric := program.geometric
    let compared := Comparison.output_equivalent_geometric_ofObservations program output geometric original rfl
    RefinementProgram.Observation.ofCaches program output geometric original rfl compared rfl

/-- Adopt the same independent canonical-cell heads and construct only their missing geometric comparison data. -/
private def canonicalObservations : Diamond.ObservationBank source.preimages source.targetPartitions
    canonicalCutPrograms :=
  DependentVector.ofFn fun side => DependentVector.ofFn fun entry =>
    let program := (canonicalCutPrograms.get side) entry
    let output := ((source.canonicalSources.get side).get entry).head
    have original : output = program.output := ((source.canonicalSources.get side).get entry).head_original.trans
      (congrArg RefinementProgram.output (canonical_program_original side entry).symm)
    let geometric := program.geometric
    let compared := Comparison.output_equivalent_geometric_ofObservations program output geometric original rfl
    RefinementProgram.Observation.ofCaches program output geometric original rfl compared rfl

/-- Fold the original source-cell heads once in each actual row order. -/
private def sourceFolds := vectorOfFn fun side : Quadrant =>
  Sum.sumList (List.ofFn fun entry => ((cutObservations.get side).get entry).output)

/-- Fold the same canonical target heads once in their genuine paired source-row order. -/
private def pairedFolds := vectorOfFn fun side : Quadrant =>
  Sum.sumList (List.ofFn fun entry : Fin (source.sourcePartitions.get side).count =>
    let target := source.pairing.forward ⟨side, entry⟩
    ((canonicalObservations.get target.1).get target.2).output)

/-- Fold independent canonical-cell heads once in their original target-side order. -/
private def canonicalFolds := vectorOfFn fun side : Quadrant =>
  Sum.sumList (List.ofFn fun entry => ((canonicalObservations.get side).get entry).output)

/-- Retain each newly missing source-row geometric fold of the same original observations. -/
private def sourceGeometricFolds := vectorOfFn fun side : Quadrant =>
  Sum.geometricList (List.ofFn fun entry => ((cutObservations.get side).get entry).geometric)

/-- Retain each newly missing canonical-row geometric fold of the same original observations. -/
private def canonicalGeometricFolds := vectorOfFn fun side : Quadrant =>
  Sum.geometricList (List.ofFn fun entry => ((canonicalObservations.get side).get entry).geometric)

/-- Retain the new original image-period output fold of the same four supplied observations. -/
private def sourceOutput := Sum.sumList (List.ofFn fun side => (wholeObservations.get side).output)

/-- Retain the original determinant-eleven canonical-period output fold once. -/
private def canonicalOutput := Sum.sumList (List.ofFn fun side => (wholeCanonicalObservations.get side).output)

/-- Retain the new paired whole fold of those same canonical-cell heads. -/
private def pairedOutput := Sum.sumList
  (((Diamond.occurrences source.vertices source.sourcePartitions).map source.pairing.forward).map fun entry =>
    ((canonicalObservations.get entry.1).get entry.2).output)

/-- Retain the new independent whole fold of the same canonical-cell heads. -/
private def canonicalPiecesOutput := Sum.sumList
  ((Diamond.occurrences source.preimages source.targetPartitions).map fun entry =>
    ((canonicalObservations.get entry.1).get entry.2).output)

/-- Retain the new paired whole geometric fold without rebuilding any per-cell stream. -/
private def pairedGeometric := Sum.geometricList
  (((Diamond.occurrences source.vertices source.sourcePartitions).map source.pairing.forward).map fun entry =>
    ((canonicalObservations.get entry.1).get entry.2).geometric)

/-- Retain the independent whole geometric fold of the same canonical-cell streams. -/
private def canonicalGeometric := Sum.geometricList
  ((Diamond.occurrences source.preimages source.targetPartitions).map fun entry =>
    ((canonicalObservations.get entry.1).get entry.2).geometric)

/-- Actual positive-Gram geometry and supplied observations derive the image-to-period comparison once. -/
private def periodComparison : RefinementProgram.OutputSumComparison
    (List.ofFn fun side => wholePrograms side) (List.ofFn fun side => canonical.programs side) :=
  source.periodComparison
    wholeObservations
    wholeCanonicalObservations
    cutObservations
    canonicalObservations
    sourceFolds
    pairedFolds
    canonicalFolds
    (fun side => vectorOfFn_apply _ side)
    (fun side => vectorOfFn_apply _ side)
    (fun side => vectorOfFn_apply _ side)
    sourceGeometricFolds
    canonicalGeometricFolds
    (fun side => vectorOfFn_apply _ side)
    (fun side => vectorOfFn_apply _ side)
    sourceOutput
    canonicalOutput
    pairedOutput
    canonicalPiecesOutput
    rfl
    rfl
    rfl
    rfl
    pairedGeometric
    canonicalGeometric
    rfl
    rfl

/-- The complete actual period construction retains both independently cached whole output operands. -/
example : periodComparison.first = sourceOutput ∧ periodComparison.last = canonicalOutput :=
  Line.MetricSources.periodComparison_original source
    wholeObservations
    wholeCanonicalObservations
    cutObservations
    canonicalObservations
    sourceFolds
    pairedFolds
    canonicalFolds
    (fun side => vectorOfFn_apply _ side)
    (fun side => vectorOfFn_apply _ side)
    (fun side => vectorOfFn_apply _ side)
    sourceGeometricFolds
    canonicalGeometricFolds
    (fun side => vectorOfFn_apply _ side)
    (fun side => vectorOfFn_apply _ side)
    sourceOutput
    canonicalOutput
    pairedOutput
    canonicalPiecesOutput
    rfl
    rfl
    rfl
    rfl
    pairedGeometric
    canonicalGeometric
    rfl
    rfl

end UniformSources

namespace UniformSources

/-- The source bank's entire whole preparation record is the same original image cache. -/
private theorem scanned_preparations : source.whole = imagePreparations.get 2 :=
  Line.MetricSources.ofPrepared_whole (forms 2) (forms_positive 2) map inverse rfl rfl
    (imageCurves 2) original (imagePreparations.get 2) canonical

/-- The original metric-view edge retains its exact original supplied cleared polynomial edge. -/
private theorem scanned_edge (side : Quadrant) :
    (imagePrepared 2 side).edge = (source.whole.get side).edge := by
  have same := congrArg (fun whole => (whole.get side).edge) scanned_preparations
  exact (Prepared.cast_edge ((imagePreparations.get 2).get side) (imageCurves_eq 2 side)).trans same.symm

/-- Adopt each same already-cached original G11 scan through its erased original-edge equality. -/
private def retainedScans : source.ComparisonBank := DependentVector.ofFn fun side =>
  ((imageComparisons.get 2).get side).cast (scanned_edge side)

/-- Adoption retains every complete original comparison, including samples, cover and crossing cache. -/
private theorem retainedScans_original (side : Quadrant) :
    HEq (retainedScans.get side) ((imageComparisons.get 2).get side) := by
  dsimp only [retainedScans]
  rewrite [DependentVector.ofFn_get]
  exact Path.Winding.Comparison.cast_original ((imageComparisons.get 2).get side) (scanned_edge side)

/-- Read only the genuinely missing independent raw values from the same old original preparations. -/
private def rawReadings := Diamond.Source.Primitive.rawValues (imagePreparations.get 2)

/-- The raw cache retains its exact original supplied-preparation reading at every side. -/
private theorem rawReadings_original (side : Quadrant) :
    rawReadings side = (source.whole.get side).edge.doubledWinding := by
  have same := congrArg (fun whole => (whole.get side).edge.doubledWinding) scanned_preparations
  exact (Diamond.Source.Primitive.rawValues_get (imagePreparations.get 2) side).trans same.symm

/-- The old G11 scans, adopted without rescanning, derive their same complete geometric period. -/
example : Lifted.sum source.positive.2 (fun side => (retainedScans.get side).traversal.turn) [0, 1, 2, 3] =
    Lifted.fullTurn source.positive.2 := source.full_turn retainedScans

/-- Actual G11 retained raw values derive four from that same full lifted period. -/
example : ([0, 1, 2, 3] : List Quadrant).foldr (fun side total => rawReadings side + total) 0 = 4 :=
  source.raw_four retainedScans rawReadings rawReadings_original

/-- Actual old G11 scan counts retain the independent winding-one normalization. -/
example : Diamond.Source.Primitive.wordCrossings retainedScans [0, 1, 2, 3] = 1 :=
  source.crossings_one retainedScans

end UniformSources

end LoopBank

end TestPurelib.Geometry.Rational.MetricTurningBounds
