module

public import Purelib.Data.Rat.Fraction
import Purelib.Examples.Geometry.Sphere.FrameSources.ChordPrograms
public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.RationalFunctions.Curve.Basic
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.Algebra.Field.ExplicitField
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Geometry.Rational.Plane.Turn.Path.Cut
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Sign.Pair.Cut
import Purelib.Topology.Chain.PathBoundary
public import Purelib.RationalFunctions.Multivariate.Basic

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.RationalFunctions.Multivariate.Composition.Realization
import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Geometry.Plane.RationalForm.Curve
import Purelib.Integration.Program.Gaussian.Scale
import Purelib.RationalFunctions.Curve.Substitution
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source

import Purelib.Integration.Program.Comparison
import Purelib.Data.Rat.Sign.Jump
import Purelib.Data.Int.Arithmetic
import Purelib.Algebra.Quadratic.Pair.Norm
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Plane.Metric.Field
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Trace
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame.Denominator
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Bounds.Horner
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Field
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame
public import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.RationalFunctions.Curve.Scale
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.Approximation.Gaussian.Coherent.Additive
public import Purelib.RationalFunctions.Curve.Differential
public import Purelib.Geometry.Plane.Quadrant
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.RationalFunctions.Curve.Turning.Clearance
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Space.Sphere.Stereographic.Transition
import Purelib.Integration.Program.Gaussian.Arithmetic

import Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps

/-!
# Reference Curved Curvature Boundary on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Plane
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair
open Purelib.Geometry.Plane.Metric.Connection.Scaled (FrameChange)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.Canonical
open Reference.Seams.CutMaps
open Reference.Seams.ReferenceFrames.Chords.CornerInputs
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Reference.Seams.RadialStrips.Chords.Pairs

/-- A retained chord preparation and its actual frame trace share the old source differential.

The original reversed curve remains the index. The retained differential
identity keeps the same old source jet. This chord's existing trace factory
also identifies its output curve with its original horizontal restriction.
Programmes and observations are not fields or rebuilt.
-/
private abbrev GaugeChord (quarter : Quadrant) :=
  (prepared : Prepared (SideSources.reversedChords quarter) 0 1) ×
    { trace : FrameChange.Trace change prepared //
      prepared.differential = SideSources.reversedDifferentials.get quarter ∧
        trace.output.outputCurve = trace.output.horizontal.curve ∧
        trace.coordinate.coordinateComposition.isSome = true }

/-- Adopt a complete original path cache before constructing its missing preparation or trace.

The missing branch adopts the old reversed-chord differential and the
original frame-coordinate/form caches. Each preparation and trace is made
once; neither source programmes nor completed observations are queried.
-/
private def prepareGaugeChord (quarter : Quadrant) (cached : Option (GaugeChord quarter) := none) :
    GaugeChord quarter :=
  match cached with
  | some saved => saved
  | none =>
    let prepared := Prepared.ofDifferential (SideSources.reversedDifferentials.get quarter) 0 1
    let trace := FrameChange.Trace.ofFrameCaches change prepared change.coordinates rfl change.forms rfl
    ⟨prepared, trace, Prepared.ofDifferential_differential _ 0 1, rfl, rfl⟩

/-- The complete supplied path cache is returned before missing cache construction. -/
private theorem prepareGaugeChord_some (quarter : Quadrant) (saved : GaugeChord quarter) :
    prepareGaugeChord quarter (some saved) = saved := by rfl

/-- The missing path branch retains the entire original Differential and frame-cache factory values. -/
private theorem prepareGaugeChord_none (quarter : Quadrant) : prepareGaugeChord quarter none =
    let prepared := Prepared.ofDifferential (SideSources.reversedDifferentials.get quarter) 0 1
    let trace := FrameChange.Trace.ofFrameCaches change prepared change.coordinates rfl change.forms rfl
    (⟨prepared, trace, Prepared.ofDifferential_differential _ 0 1, rfl, rfl⟩ : GaugeChord quarter) := by rfl

/-- Every reflected chord keeps the original affine chord denominator at the true reflected time. -/
public theorem gauge_chord_defined (quarter : Quadrant) (time : Rational) :
    (SideSources.reversedChords quarter).denominatorAt time ≠ 0 := by
  rewrite [SideSources.reversed_original]
  exact (chords quarter).denominatorAt_precompose_ne SideSources.reflection time (1 - time)
    (SideSources.reflection_value time) (SideSources.chord_defined quarter (1 - time))

/-- Actual overlap and metric-frame caches define the original correction coordinates and positive norm.

The source point is the same retained reversed chord. Positivity comes from
its genuine stereographic overlap and original target metric frame, rather
than a projected phase or an assumed turning/output equation.
-/
private theorem gauge_chord_domains (quarter : Quadrant) (path : GaugeChord quarter) (time : Rational) :
    change.coordinates.Defined (path.1.chartPoint time) ∧
      0 < change.norm.eval (Point.environment (path.1.chartPoint time)) := by
  have overlap : Transition.Overlap (path.1.chartPoint time) := reversed_overlap quarter time
  let retained := Transition.differential (path.1.chartPoint time) overlap
  let target := Field.Differential.ofPoint metricPartials retained.image (metric_admitted retained.image)
  exact ⟨change.coordinates_defined (factor := densityFactor) retained (metric_admitted retained.image),
    change.norm_positive retained (densityFactor.frame target)⟩

/-- The original gauge programme admits the actual retained trace without replacing its source or jet.

The exact old differential readback identifies the physical form coefficient.
The same original frame trace then supplies its signed angular coefficient
on the whole original unit interval. No scanner count is an input.
-/
private theorem gauge_chord_admitted (quarter : Quadrant) (path : GaugeChord quarter) :
    gaugeProgram.Admits (path.2.val.output.outputPrepared.turningCoefficient 1) := by
  apply (gauge_admitted quarter).congr
  intro time _ _
  have domains := gauge_chord_domains quarter path time
  have phase := path.2.val.signed_coefficient_eq_of_coordinates time 1 (gauge_chord_defined quarter time)
    domains.1 domains.2.ne'
  change (1 : Canonical) * RationalForm.coefficient change.forms (SideSources.reversedChords quarter)
    path.1.differential time = (1 : Canonical) * path.2.val.output.outputPrepared.turningCoefficient 1 time at phase
  rewrite [Basic.one_mul, Basic.one_mul] at phase
  have source := congrArg
    (fun data => RationalForm.coefficient change.forms (SideSources.reversedChords quarter) data time)
    path.2.property.1
  exact source.symm.trans phase

/-- The genuine original overlap frame excludes a zero value on the same retained gauge path. -/
private theorem gauge_chord_nonzero (quarter : Quadrant) (path : GaugeChord quarter) (time : Rational) :
    path.2.val.output.outputPrepared.position 1 time ≠ 0 := by
  have overlap : Transition.Overlap (path.1.chartPoint time) := reversed_overlap quarter time
  let retained := Transition.differential (path.1.chartPoint time) overlap
  let target := Field.Differential.ofPoint metricPartials retained.image (metric_admitted retained.image)
  exact path.2.val.nonzero time (gauge_chord_defined quarter time) retained (densityFactor.frame target)

/-- The original overlap frame reads the positive-density negative-conjugate-square pair. -/
private theorem gauge_coordinates (point : Point Rational) (overlap : Transition.Overlap point) :
    (⟨(change.coordinates.eval point).x, (change.coordinates.eval point).y⟩ : Pair Rational 1) =
      Pair.scale (density.eval (Point.environment point))
        (⟨point.y * point.y - point.x * point.x, 2 * point.x * point.y⟩ : Pair Rational 1) := by
  let retained := Transition.differential point overlap
  let target := Field.Differential.ofPoint metricPartials retained.image (metric_admitted retained.image)
  have coordinates := Transition.frame_coordinates retained (densityFactor.frame target) change overlap
  rewrite [coordinates]
  rfl

/-- The same retained gauge path reads the actual positive-density negative-conjugate-square phase.

Its original source and target metric-frame caches determine the value at
all times on the genuine overlap. This is a geometric readback of the
original Trace, not a replacement polynomial or scanner owner.
-/
private theorem gauge_chord_position (quarter : Quadrant) (path : GaugeChord quarter) (time : Rational) :
    path.2.val.output.outputPrepared.position 1 time =
      let point := path.1.chartPoint time
      Pair.scale (density.eval (Point.environment point))
        (⟨point.y * point.y - point.x * point.x, 2 * point.x * point.y⟩ :
          Pair Rational 1) := by
  let point := path.1.chartPoint time
  have overlap : Transition.Overlap point := reversed_overlap quarter time
  have actual : path.2.val.output.outputPrepared.position 1 time =
      (⟨(change.coordinates.eval point).x, (change.coordinates.eval point).y⟩ : Pair Rational 1) :=
    path.2.val.position time (gauge_chord_defined quarter time) (gauge_chord_domains quarter path time).1
  exact actual.trans (gauge_coordinates point overlap)

/-- The same reflected affine chord keeps its actual unit denominator at the true reflected parameter. -/
public theorem gauge_chord_denominator (quarter : Quadrant) (time : Rational) :
    (SideSources.reversedChords quarter).denominatorAt time = 1 := by
  rewrite [SideSources.reversed_original,
    RationalCurve.denominatorAt_precompose _ _ time (1 - time) (SideSources.reflection_value time),
    chord_original, Line.segment_denominator]
  rfl

/-- The original chord's squared radius lies between its actual half-unit floor and unit ceiling.

Both bounds concern the same retained physical point at the original unit
time. The lower square identity and signed product retain the endpoints,
without inferring a uniform floor from mere nonvanishing.
-/
private theorem gauge_chord_radius (quarter : Quadrant) (path : GaugeChord quarter) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 / 2 : Rational) ≤ radiusSquared.eval (Point.environment (path.1.chartPoint time)) ∧
      radiusSquared.eval (Point.environment (path.1.chartPoint time)) ≤ 1 := by
  constructor
  · change (1 / 2 : Rational) ≤ radiusSquared.eval (Point.environment
      (⟨((SideSources.reversedChords quarter).point time).re,
        ((SideSources.reversedChords quarter).point time).im⟩ : Point Rational))
    rewrite [reversed_radius]
    apply (Fraction.Order.Field.div_le_iff_pos (by decide : (0 : Rational) < 2)).mpr
    exact Arithmetic.le_of_sub_nonneg_direct
      ((Arithmetic.sq_nonneg_direct (2 * time - 1)).trans_eq (by ring1))
  · change radiusSquared.eval (Point.environment
      (⟨((SideSources.reversedChords quarter).point time).re,
        ((SideSources.reversedChords quarter).point time).im⟩ : Point Rational)) ≤ 1
    rewrite [reversed_radius]
    have paid := Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) lower)
      (Arithmetic.sub_nonneg_direct upper)
    exact Arithmetic.le_of_sub_nonneg_direct (paid.trans_eq (by ring1))

/-- The actual retained gauge-position norm has its original density and squared-radius factors. -/
private theorem gauge_chord_norm (quarter : Quadrant) (path : GaugeChord quarter) (time : Rational) :
    (path.2.val.output.outputPrepared.position 1 time).norm =
      density.eval (Point.environment (path.1.chartPoint time)) ^ 2 *
        radiusSquared.eval (Point.environment (path.1.chartPoint time)) ^ 2 := by
  rewrite [gauge_chord_position, radiusSquared_eval]
  dsimp only [Pair.scale, Pair.norm]
  ring1

/-- The original sphere density has a unit floor along the same retained chord's actual unit domain. -/
private theorem gauge_chord_density (quarter : Quadrant) (path : GaugeChord quarter) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    1 ≤ density.eval (Point.environment (path.1.chartPoint time)) := by
  let point := path.1.chartPoint time
  let radius := radiusSquared.eval (Point.environment point)
  have bounds := gauge_chord_radius quarter path time lower upper
  have radiusNonnegative : 0 ≤ radius := (by decide : (0 : Rational) ≤ 1 / 2).trans bounds.1
  have sumPositive : 0 < 1 + radius :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) radiusNonnegative
  have sumUpper : 1 + radius ≤ 2 :=
    (Arithmetic.add_le_add_direct (by decide : (1 : Rational) ≤ 1) bounds.2).trans_eq (by decide)
  have squareUpper := Arithmetic.pow_le_pow_direct sumPositive.le sumUpper 2
  have ceiling : (1 + radius) ^ 2 ≤ (4 : Rational) := squareUpper.trans_eq (by decide)
  have positive := Arithmetic.pow_pos_direct sumPositive 2
  have fraction : (1 : Rational) ≤ 4 / ((1 + radius) ^ 2) :=
    (Fraction.Order.Field.le_div_iff_pos positive).mpr
      ((Fraction.Field.one_mul _).trans_le ceiling)
  have actual : density.eval (Point.environment point) = 4 / ((1 + radius) ^ 2) := by
    rewrite [density_eval]
    apply congrArg (fun denominator : Rational => 4 / denominator)
    dsimp only [radius]
    rewrite [radiusSquared_eval]
    ring1
  exact fraction.trans_eq actual.symm

/-- The original positive density and independently certified chord radius give the actual gauge norm floor. -/
private theorem gauge_chord_norm_lower (quarter : Quadrant) (path : GaugeChord quarter) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 / 4 : Rational) ≤ (path.2.val.output.outputPrepared.position 1 time).norm := by
  have radius := gauge_chord_radius quarter path time lower upper
  have densityFloor := gauge_chord_density quarter path time lower upper
  have first := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) densityFloor 2
  have second := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 / 2) radius.1 2
  have product := Arithmetic.mul_le_mul_direct first second
    (Arithmetic.sq_nonneg_direct (1 / 2 : Rational))
    (Arithmetic.sq_nonneg_direct (density.eval (Point.environment (path.1.chartPoint time))))
  exact (show (1 / 4 : Rational) = (1 : Rational) ^ 2 * (1 / 2) ^ 2 from by decide).trans_le
    (product.trans_eq (gauge_chord_norm quarter path time).symm)

/-- The actual two original frame-coordinate tables have their distinct subunit denominator floors.

The retained radius floor and true image density-denominator reading give
these bounds through the same original Jacobian/density factors. The
physical point and its overlap remain explicit; no quotient is reduced.
-/
private theorem gauge_chord_coordinate_floors (quarter : Quadrant) (path : GaugeChord quarter)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 / 2 : Rational) ^ 20 ≤ change.coordinates.x.denominator.eval
        (Point.environment (path.1.chartPoint time)) ∧
      (1 / 2 : Rational) ^ 18 ≤ change.coordinates.y.denominator.eval
        (Point.environment (path.1.chartPoint time)) := by
  let point := path.1.chartPoint time
  let image := Transition.map.eval point
  have overlap : Transition.Overlap point := reversed_overlap quarter time
  have tables := Transition.coordinates_denominator change point overlap
  have radius := gauge_chord_radius quarter path time lower upper
  have imageRadius : 0 ≤ radiusSquared.eval (Point.environment image) := by
    rewrite [radiusSquared_eval]
    have first := Arithmetic.sq_nonneg_direct image.x
    have last := Arithmetic.sq_nonneg_direct image.y
    rewrite [pow_two] at first last
    exact (show (0 : Rational) = 0 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct first last)
  have translated := Arithmetic.add_le_add_direct (by decide : (1 : Rational) ≤ 1) imageRadius
  have sumFloor : (1 : Rational) ≤ 1 + radiusSquared.eval (Point.environment image) :=
    (show (1 : Rational) = 1 + 0 by decide).trans_le translated
  have outerFloor : (1 : Rational) ≤ density.denominator.eval (Point.environment image) := by
    have squared := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) sumFloor 2
    change (1 : Rational) ≤ (1 + radiusSquared.eval (Point.environment image)) ^ 2 at squared
    exact squared.trans_eq (density_denominator_value image).symm
  have radiusNonnegative : 0 ≤ radiusSquared.eval (Point.environment point) :=
    (by decide : (0 : Rational) ≤ 1 / 2).trans radius.1
  constructor
  · have power := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 / 2) radius.1 20
    have product := Arithmetic.mul_le_mul_direct power outerFloor (by decide : (0 : Rational) ≤ 1)
      (Arithmetic.pow_nonneg_direct radiusNonnegative 20)
    rewrite [Fraction.Field.mul_one_direct] at product
    exact product.trans_eq tables.1.symm
  · have power := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 / 2) radius.1 18
    have product := Arithmetic.mul_le_mul_direct power outerFloor (by decide : (0 : Rational) ≤ 1)
      (Arithmetic.pow_nonneg_direct radiusNonnegative 18)
    rewrite [Fraction.Field.mul_one_direct] at product
    exact product.trans_eq tables.2.symm

/-- The same retained Trace output keeps a uniform floor on its actual quotient denominator quadrance.

The old affine source denominator is one. Its original converted map and
shared clearing bank therefore transport the two independent subunit outer
floors through the retained original or guarded composition. The horizontal
product readback supplies the actual output denominator, without unfolding
its constructor or replacing its curve owner.
-/
private theorem gauge_chord_image_denominator (quarter : Quadrant) (path : GaugeChord quarter)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (((1 / 2 : Rational) ^ 20) * ((1 / 2 : Rational) ^ 18)) ^ 2 ≤
      (path.2.val.output.outputCurve.denominatorAt time).normSq := by
  rewrite [path.2.property.2.1]
  let trace := path.2.val
  let input : Point Rational := ⟨time, 0⟩
  have original := gauge_chord_defined quarter time
  have sourceLower : ∀ axis, (1 : Rational) ≤
      (Point.environment trace.coordinate.source axis).denominator.eval (Point.environment input) := by
    intro axis
    rewrite [trace.coordinate.source_eq, path.1.rationalMap_denominator]
    change (1 : Rational) ≤ ((SideSources.reversedChords quarter).denominatorAt time).normSq
    rewrite [gauge_chord_denominator]
    decide
  have reading (polynomial : Sparse Rational 2) :
      polynomial.eval (fun axis => (Point.environment trace.coordinate.source axis).eval (Point.environment input)) =
        polynomial.eval (Point.environment (path.1.chartPoint time)) := by
    have pointwise := polynomial.eval_congr
      (fun axis => (Point.environment trace.coordinate.source axis).eval (Point.environment input))
      (Point.environment (trace.coordinate.source.eval input)) (by
        intro axis
        have cases : ∀ value : Fin 2, value = 0 ∨ value = 1 := by decide
        rcases cases axis with rfl | rfl <;> rfl)
    exact pointwise.trans (congrArg (fun point : Point Rational => polynomial.eval (Point.environment point))
      (trace.source_eval time original))
  have floors := gauge_chord_coordinate_floors quarter path time lower upper
  have first : (1 / 2 : Rational) ^ 20 ≤ change.coordinates.x.denominator.eval
      (fun axis => (Point.environment trace.coordinate.source axis).eval (Point.environment input)) :=
    floors.1.trans_eq (reading change.coordinates.x.denominator).symm
  have last : (1 / 2 : Rational) ^ 18 ≤ change.coordinates.y.denominator.eval
      (fun axis => (Point.environment trace.coordinate.source axis).eval (Point.environment input)) :=
    floors.2.trans_eq (reading change.coordinates.y.denominator).symm
  have firstPositive := Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 1 / 2) 20
  have lastPositive := Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 1 / 2) 18
  let composition := trace.coordinate.coordinateComposition.get path.2.property.2.2
  have firstBound := composition.first.denominator_lower (Point.environment input) sourceLower
    (firstPositive.le.trans first)
  have lastBound := composition.second.denominator_lower (Point.environment input) sourceLower
    (lastPositive.le.trans last)
  exact trace.output.horizontal.denominator_lower time ((1 / 2 : Rational) ^ 20) ((1 / 2 : Rational) ^ 18)
    firstPositive.le lastPositive.le (first.trans firstBound) (last.trans lastBound)

/-- The same original complex gauge curve has the retained frame-position norm floor. -/
private theorem gauge_chord_point_lower (quarter : Quadrant) (path : GaugeChord quarter)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 / 4 : Rational) ≤ (path.2.val.output.outputCurve.point time).normSq := by
  have original := gauge_chord_norm_lower quarter path time lower upper
  change (1 / 4 : Rational) ≤
    (path.2.val.output.outputCurve.point time).re * (path.2.val.output.outputCurve.point time).re +
      1 * (path.2.val.output.outputCurve.point time).im * (path.2.val.output.outputCurve.point time).im at original
  rewrite [Fraction.Field.one_mul] at original
  exact original

/-- Retain the scalar product floor derived from the two original coordinate-denominator tables. -/
private def gaugeChordDenominatorFloor : Rational :=
  (((1 / 2 : Rational) ^ 20) * ((1 / 2 : Rational) ^ 18)) ^ 2

/-- Both actual positive coordinate floors make their retained squared product positive. -/
private theorem gaugeChordDenominatorFloor_positive : 0 < gaugeChordDenominatorFloor :=
  Arithmetic.pow_pos_direct (Arithmetic.mul_pos_direct
    (Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 1 / 2) 20)
    (Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 1 / 2) 18)) 2

/-- The independently prepared gauge edge has the original proper unit span. -/
private theorem gauge_chord_proper (quarter : Quadrant) (path : GaugeChord quarter) :
    path.2.val.output.outputPrepared.edge.start < path.2.val.output.outputPrepared.edge.stop :=
  path.2.val.output.outputPrepared.edge_start.trans_lt
    ((by decide : (0 : Rational) < 1).trans_eq path.2.val.output.outputPrepared.edge_stop.symm)

/-- The same original gauge edge receives actual uniform curve-domain, denominator and position clearance.

Both independently derived floors refer to this output curve. The original
edge endpoints transport the true unit-time domain. The certificate keeps
the full unreduced coefficient tables and no proposed winding or count.
-/
private def gaugeChordClearance (quarter : Quadrant) (path : GaugeChord quarter)
    (proper : path.2.val.output.outputPrepared.edge.start < path.2.val.output.outputPrepared.edge.stop) :
    Clearance.Pair.Basic.Certificate path.2.val.output.outputPrepared.edge.realPart
      path.2.val.output.outputPrepared.edge.imagPart
        ⟨path.2.val.output.outputPrepared.edge.start, path.2.val.output.outputPrepared.edge.stop, proper.le⟩ :=
  path.2.val.output.outputPrepared.clearance
    ⟨path.2.val.output.outputPrepared.edge.start, path.2.val.output.outputPrepared.edge.stop, proper.le⟩
    gaugeChordDenominatorFloor (1 / 4) gaugeChordDenominatorFloor_positive (by decide)
    (fun time _ => path.2.val.defined time (gauge_chord_defined quarter time)
      (gauge_chord_domains quarter path time).1)
    (fun time inside => gauge_chord_image_denominator quarter path time
      (path.2.val.output.outputPrepared.edge_start ▸ inside.1) (path.2.val.output.outputPrepared.edge_stop ▸ inside.2))
    (fun time inside => gauge_chord_point_lower quarter path time
      (path.2.val.output.outputPrepared.edge_start ▸ inside.1) (path.2.val.output.outputPrepared.edge_stop ▸ inside.2))

/-- Adopt the same independent scan before any missing clearance or event-resolution construction.

The missing branch scans this actual retained Trace edge once using its
original full coefficient tables and genuine uniform clearance. No source
programme, observation, desired count or period is queried.
-/
private def prepareGaugeChordScan (quarter : Quadrant) (path : GaugeChord quarter)
    (cached : Option (Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) := none) :
    Comparison path.2.val.output.outputPrepared.edge (1 : Rational) :=
  match cached with
  | some saved => saved
  | none =>
    let proper := gauge_chord_proper quarter path
    let clearance := gaugeChordClearance quarter path proper
    Comparison.scan path.2.val.output.outputPrepared.edge (by decide) proper clearance

/-- A supplied complete independent comparison is returned without rescanning or replaying its cache. -/
private theorem prepareGaugeChordScan_some (quarter : Quadrant) (path : GaugeChord quarter)
    (saved : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :
    prepareGaugeChordScan quarter path (some saved) = saved := by rfl

/-- The complete missing scan factory retains the same actual edge, proper span and original clearance. -/
private theorem prepareGaugeChordScan_none (quarter : Quadrant) (path : GaugeChord quarter) :
    prepareGaugeChordScan quarter path none =
      let proper := gauge_chord_proper quarter path
      let clearance := gaugeChordClearance quarter path proper
      Comparison.scan path.2.val.output.outputPrepared.edge (by decide) proper clearance := by rfl

/-- The first original descending manifold chord reads its two actual source coordinates at every time. -/
private theorem gauge_chord_zero_source (path : GaugeChord 0) (time : Rational) :
    path.1.chartPoint time = (⟨time, 1 - time⟩ : Point Rational) := by
  have reflected := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational))
    (SideSources.reversed_point 0 time)
  have source := reflected.trans (chord_point 0 (1 - time))
  rewrite [Sector.Triangle.parameterize_readback, Quadrant.rotate_zero] at source
  exact source.trans (Point.ext (by change 1 - (1 - time) = time; ring1) rfl)

/-- The actual first gauge position has its positive original density times the genuine quadratic phase. -/
private theorem gauge_chord_zero_position (path : GaugeChord 0) (time : Rational) :
    path.2.val.output.outputPrepared.position 1 time =
      Pair.scale (density.eval (Point.environment (path.1.chartPoint time)))
        (⟨1 - 2 * time, 2 * time * (1 - time)⟩ : Pair Rational 1) := by
  have phase := congrArg (fun point : Point Rational =>
    (⟨point.y * point.y - point.x * point.x, 2 * point.x * point.y⟩ : Pair Rational 1))
    (gauge_chord_zero_source path time)
  have scalar : (⟨(1 - time) * (1 - time) - time * time, 2 * time * (1 - time)⟩ : Pair Rational 1) =
      ⟨1 - 2 * time, 2 * time * (1 - time)⟩ := by
    apply Pair.ext
    · change (1 - time) * (1 - time) - time * time = 1 - 2 * time
      ring1
    · rfl
  exact (gauge_chord_position 0 path time).trans
    (congrArg (Pair.scale (density.eval (Point.environment (path.1.chartPoint time)))) (phase.trans scalar))

/-- The actual clearing and original density multiply to the same time-dependent positive gauge scale. -/
private abbrev gaugeChordScale (path : GaugeChord 0) (time : Rational) : Rational :=
  (path.2.val.output.outputCurve.denominatorAt time).normSq *
    density.eval (Point.environment (path.1.chartPoint time))

/-- The same actual quotient domain and positive density make the retained gauge scale positive. -/
private theorem gaugeChordScale_positive (path : GaugeChord 0) (time : Rational) :
    0 < gaugeChordScale path time :=
  Arithmetic.mul_pos_direct (path.2.val.output.outputPrepared.scale_positive time
    (path.2.val.defined time (gauge_chord_defined 0 time) (gauge_chord_domains 0 path time).1))
    (density_positive (path.1.chartPoint time))

/-- The first independent polynomial owner reads the same original quadratic phase with its genuine positive scale. -/
private theorem gauge_chord_zero_value (path : GaugeChord 0) (time : Rational) :
    Turn.Path.value path.2.val.output.outputPrepared.edge 1 time =
      Pair.scale (gaugeChordScale path time) (⟨1 - 2 * time, 2 * time * (1 - time)⟩ : Pair Rational 1) := by
  have original := path.2.val.output.outputPrepared.value_eq 1 time
    (path.2.val.defined time (gauge_chord_defined 0 time) (gauge_chord_domains 0 path time).1)
  rewrite [gauge_chord_zero_position] at original
  exact original.trans (Pair.scale_scale _ _ _)

/-- The same actual cleared imaginary table stays nonnegative on its original complete unit interval. -/
private theorem gauge_chord_zero_imaginary (path : GaugeChord 0) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : 0 ≤ path.2.val.output.outputPrepared.edge.imagPart.eval time := by
  have original := congrArg Pair.im (gauge_chord_zero_value path time)
  change path.2.val.output.outputPrepared.edge.imagPart.eval time =
    gaugeChordScale path time * (2 * time * (1 - time)) at original
  exact (Arithmetic.mul_nonneg_direct (gaugeChordScale_positive path time).le
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) lower)
      (Arithmetic.sub_nonneg_direct upper))).trans_eq original.symm

/-- The original independent first gauge scan begins at its true retained East phase. -/
private theorem gauge_chord_zero_initial (path : GaugeChord 0)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :
    scan.traversal.initial.direction = Turn.Direction.one := by
  apply scan.traversal.initial.direction_eq_of_scale (gaugeChordScale path 0)
    (gaugeChordScale_positive path 0) Turn.Direction.one
  have endpoint := scan.start_eq.trans path.2.val.output.outputPrepared.edge_start
  have phase : (⟨1 - 2 * (0 : Rational), 2 * 0 * (1 - 0)⟩ : Pair Rational 1) =
      (Turn.Direction.one : Turn.Direction 1).value := by decide
  exact (congrArg (fun time : Rational => Turn.Path.value path.2.val.output.outputPrepared.edge 1 time) endpoint).trans
    ((gauge_chord_zero_value path 0).trans (congrArg (Pair.scale (gaugeChordScale path 0)) phase))

/-- The same first gauge scan terminates at the actual opposite phase, with its original density factor retained. -/
private theorem gauge_chord_zero_terminal (path : GaugeChord 0)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :
    scan.traversal.terminal.direction = Turn.Direction.one.opposite := by
  apply scan.traversal.terminal.direction_eq_of_scale (gaugeChordScale path 1)
    (gaugeChordScale_positive path 1) Turn.Direction.one.opposite
  have endpoint := scan.stop_eq.trans path.2.val.output.outputPrepared.edge_stop
  have phase : (⟨1 - 2 * (1 : Rational), 2 * 1 * (1 - 1)⟩ : Pair Rational 1) =
      (Turn.Direction.one : Turn.Direction 1).opposite.value := by decide
  exact (congrArg (fun time : Rational => Turn.Path.value path.2.val.output.outputPrepared.edge 1 time) endpoint).trans
    ((gauge_chord_zero_value path 1).trans (congrArg (Pair.scale (gaugeChordScale path 1)) phase))

/-- The genuine upper-half-plane geometry determines zero cuts in the same independently retained first gauge scan. -/
private theorem gauge_chord_zero_crossings (path : GaugeChord 0)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :
    scan.traversal.crossings = 0 := by
  apply scan.traversal.crossings_eq.trans
  apply scan.traversal.cover.crossings_of_imaginary_nonnegative
  intro time inside
  exact gauge_chord_zero_imaginary path time
    ((scan.start_eq.trans path.2.val.output.outputPrepared.edge_start) ▸ inside.1)
    ((scan.stop_eq.trans path.2.val.output.outputPrepared.edge_stop) ▸ inside.2)

/-- Remove only the one-entry ordered integer-fold zeros, keeping raw and phase values scalar. -/
private theorem gauge_raw_scalar (raw first last count : Int)
    (actual : 0 + raw = last - first + 4 * (0 + count)) : raw = last - first + 4 * count := by
  omega0

/-- The same original open gauge raw index retains both actual endpoint phases and its independently scanned count. -/
private theorem gauge_chord_zero_raw_open (path : GaugeChord 0)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :
    path.2.val.output.outputPrepared.edge.doubledWinding =
      Cut.quarterPhase (Sign.ofCoordinate scan.traversal.terminal.direction.value.re)
        (Sign.ofCoordinate scan.traversal.terminal.direction.value.im) -
      Cut.quarterPhase (Sign.ofCoordinate scan.traversal.initial.direction.value.re)
        (Sign.ofCoordinate scan.traversal.initial.direction.value.im) + 4 * scan.traversal.crossings := by
  have incidence : PathEndpoints (fun _ : Unit => scan.traversal.initial.direction)
      (fun _ : Unit => scan.traversal.terminal.direction) [()]
      scan.traversal.initial.direction scan.traversal.terminal.direction :=
    PathEndpoints.cons (.nil _)
  have original := Comparison.sum_raw_of_path (fun _ : Unit => scan) [()] incidence
  change (0 : Int) + path.2.val.output.outputPrepared.edge.doubledWinding = _ - _ +
    4 * (0 + scan.traversal.crossings) at original
  exact gauge_raw_scalar _ _ _ _ original

/-- Genuine East-to-opposite endpoint phases and upper-half-plane geometry give raw index two on the same gauge edge. -/
private theorem gauge_chord_zero_raw (path : GaugeChord 0)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :
    path.2.val.output.outputPrepared.edge.doubledWinding = 2 := by
  have endpointValue :
      Cut.quarterPhase (Sign.ofCoordinate scan.traversal.terminal.direction.value.re)
        (Sign.ofCoordinate scan.traversal.terminal.direction.value.im) -
      Cut.quarterPhase (Sign.ofCoordinate scan.traversal.initial.direction.value.re)
        (Sign.ofCoordinate scan.traversal.initial.direction.value.im) + 4 * scan.traversal.crossings = 2 := by
    rewrite [gauge_chord_zero_initial path scan, gauge_chord_zero_terminal path scan,
      gauge_chord_zero_crossings path scan]
    decide
  exact (gauge_chord_zero_raw_open path scan).trans endpointValue

/-- The same open gauge displacement retains its actual endpoint branch carry instead of a closure assumption. -/
private theorem gauge_chord_zero_winding (path : GaugeChord 0)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :
    scan.traversal.turn.winding +
      Turn.Direction.branchCarry (Turn.Direction.one : Turn.Direction 1) Turn.Direction.one.opposite = 0 := by
  have original := scan.crossings_eq_winding_add_cut
  rewrite [gauge_chord_zero_initial path scan, gauge_chord_zero_terminal path scan] at original
  exact original.symm.trans (gauge_chord_zero_crossings path scan)

/-- The first original gauge path and its independent scan share the same retained edge. -/
private abbrev GaugeStart := (path : GaugeChord 0) ×
  Comparison path.2.val.output.outputPrepared.edge (1 : Rational)

/-- Adopt the original first path and scan, or construct each missing cache once. -/
private def prepareGaugeStart (cached : Option GaugeStart := none) : GaugeStart :=
  match cached with
  | some saved => saved
  | none =>
    let path := prepareGaugeChord 0 none
    ⟨path, prepareGaugeChordScan 0 path none⟩

open Purelib.Integration.Program.Gaussian
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Reference.Seams
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- The same retained correction programme admits its original reciprocal-radius coefficient.

The coefficient is read from the original varying frame form and reversed
chord differential. No new programme, observation or angular approximation
is constructed by this admission transport.
-/
private theorem gauge_reciprocal_admitted : gaugeProgram.Admits
    (fun time => (⟨2 / ((1 - time) ^ 2 + time ^ 2), 0⟩ : Canonical)) :=
  (gauge_admitted 0).congr (fun time _ _ => gauge_coefficient 0 time)

/-- Three complete original observations compare the actual correction with two retained canonical quarters.

The original frame correction coefficient is twice the same genuine
parameter-one canonical side coefficient. Finite admission addition uses
all three saved heads, geometric streams and completed controllers; the
independent gauge scan is neither an input nor replaced by this comparison.
-/
private def gauge_quarters_meaning : NamedEquivalent gaugeObservation.output.name
    (CoherentNamed.add (Readings.canonicalObservations.get 0).output
      (Readings.canonicalObservations.get 1).output).name :=
  RefinementProgram.Admits.add_output_equivalent_ofObservations gauge_reciprocal_admitted
    (Realized.Canonical.canonical.unit_admitted 0) (Realized.Canonical.canonical.unit_admitted 1)
    (fun time _ _ => by
      apply Canonical.ext
      · change 2 / ((1 - time) ^ 2 + time ^ 2) =
          1 / ((1 - time) ^ 2 + time ^ 2) + 1 / ((1 - time) ^ 2 + time ^ 2)
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      · change (0 : Rational) = 0 + 0
        ring1)
    gaugeObservation (Readings.canonicalObservations.get 0) (Readings.canonicalObservations.get 1)

/-- The genuine old quotient scanner identifies its original negative-real initial phase.

This is a retained geometric readback of the independent old scanner and
its actual original Trace, not an endpoint selected from a source output.
-/
private theorem gaugeWestPhase :
    (QuotientTrace.quotientComparisons.get 0).traversal.initial.direction = Turn.Direction.one.opposite :=
  (Transition.FramePath.quotient_initial_direction
    (Purelib.Examples.Geometry.Sphere.preparations.get 0) (QuotientTrace.traces.get 0)
    (QuotientTrace.quotientComparisons.get 0)).trans (by decide)

/-- The same complete old negative-real endpoint is adopted at its scanner-certified phase. -/
private def gaugeWestAnchor := (Realized.Canonical.initials.get 0).cast gaugeWestPhase

/-- Phase transport preserves the complete old negative-real endpoint fold tuple. -/
private theorem gaugeWestAnchor_fold : gaugeWestAnchor.fold = (Realized.Canonical.initials.get 0).fold :=
  Endpoint.Observation.cast_fold gaugeWestPhase (Realized.Canonical.initials.get 0)

open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Riemann.Periods
open QuotientTrace.Sources.ChordPrograms.Weighted.Readings
open Reference.Seams.Links.Rows
open Corners.Scans.Radial.Readings.ReferenceHalves.Sources

/-- The actual correction reads half of the same old canonical period through retained quarter controllers.

Both original quarter observations and the old equal-quarter and doubled
half-period controllers are consumed unchanged. Exact scalar arithmetic
normalizes the same half head; no period programme, head or source bank
is prepared again.
-/
private def gauge_half_period : NamedEquivalent gaugeObservation.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (1 / 2)) Realized.Canonical.canonicalFolds.1).name := by
  let first := Realized.Canonical.canonicalHeads 0
  have firstRead : NamedEquivalent (Readings.canonicalObservations.get 0).output.name first.name :=
    Eq.mpr (congrArg (fun head : CoherentNamed => NamedEquivalent head.name first.name)
      (Readings.canonicalObservations_output 0)) (NamedEquivalent.refl _)
  have lastRead : NamedEquivalent (Readings.canonicalObservations.get 1).output.name first.name :=
    Eq.mpr (congrArg (fun head : CoherentNamed => NamedEquivalent head.name first.name)
      (Readings.canonicalObservations_output 1))
        (Weights.quarterMeanings.get 1).symm
  let sameHalf := Congruence.coherentAdd_respects
    (Readings.canonicalObservations.get 0).output first
    (Readings.canonicalObservations.get 1).output first firstRead lastRead
  exact gauge_quarters_meaning.trans (sameHalf.trans
    (Phase.native_half_of_doubled Weights.Euler.half Realized.Canonical.canonicalFolds.1 Weights.Euler.twiceHalf))

/-- The same complete old East anchor retains its saved output-to-geometric controller.

The original endpoint cast changes only its scanner-certified phase index.
The saved endpoint factor is transported through its complete fold equality;
its prefix, source, views and controller are not reconstructed.
-/
private def gaugeEastCompared : NamedEquivalent Links.anchor.fold.1.name
    (PeriodMatrix.geometricNamed Links.anchor.fold.2).name :=
  Eq.mpr (congrArg (fun fold : CoherentNamed × _ => NamedEquivalent fold.1.name
    (PeriodMatrix.geometricNamed fold.2).name) Links.anchor_fold)
      (Closed.initialCompared.get 1).2

/-- The old East anchor has zero canonical primitive value through its actual saved comparison.

The positive-axis primitive law consumes the same original canonical
period and endpoint. The conclusion concerns this complete retained
anchor; it does not replace the actual nonconstant gauge path.
-/
private def gaugeEastZero : NamedEquivalent Links.anchor.fold.1.name
    (CoherentNamed.Coherence.exact 0).name :=
  Endpoint.Observation.zero_ofComparison Realized.Canonical.canonical
    Closed.canonicalPeriod rfl Realized.Canonical.canonicalFolds rfl Turn.Direction.one rfl
    Links.anchor gaugeEastCompared

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- A supplied standalone old-prefix view feeds the existing negative-real canonical primitive law.

The endpoint, its complete prefix programme and both old folds remain
unchanged. The existing half-period operation consumes the supplied view
and same retained quarter caches; no endpoint or source programme is
prepared by this client.
-/
private def gaugeWestHalf (prefixView : GeometricApproximation)
    (prefixOriginal : prefixView = gaugeWestAnchor.initial.program.geometric) :
    NamedEquivalent gaugeWestAnchor.fold.1.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (1 / 2)) Realized.Canonical.canonicalFolds.1).name :=
  Endpoint.Observation.half_output_ofObservations Realized.Canonical.canonical
    Realized.Canonical.canonicalFolds gaugeWestAnchor Realized.Canonical.canonicalHeads
    (vectorOfFn_apply _) Corners.Scans.Radial.Readings.canonicalGeometries (vectorOfFn_apply _)
    prefixView prefixOriginal (Prod.ext Realized.Canonical.canonicalOutput_original rfl)

/-- Both saved outer endpoint observations read the actual nonconstant first correction source.

The correction admission compares its genuine coefficient with the old
canonical quarter sources. The original East and negative-real endpoint
primitive laws supply their independent endpoint difference.
Only afterward is the integer transported to the same independent scan's
proved zero cut count; the path is not replaced by a constant path.
-/
private def gauge_chord_zero_reading (path : GaugeChord 0)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational))
    (prefixView : GeometricApproximation)
    (prefixOriginal : prefixView = gaugeWestAnchor.initial.program.geometric) :
    Endpoint.Reading gaugeObservation.output Links.anchor.fold.1
      gaugeWestAnchor.fold.1 Realized.Canonical.canonicalFolds.1 scan.traversal.crossings := by
  let zero := CoherentNamed.Coherence.exact 0
  let terminal := gauge_half_period.trans (gaugeWestHalf prefixView prefixOriginal).symm
  let zeroResidual := (Congruence.coherentAdd_respects gaugeWestAnchor.fold.1 gaugeWestAnchor.fold.1
    (CoherentNamed.neg zero) zero (NamedEquivalent.refl _) (Neg.exactNeg 0)).trans
      (Add.coherentAdd_zero_right gaugeWestAnchor.fold.1)
  let zeroIncrement := Mul.coherentMul_zero_left Realized.Canonical.canonicalFolds.1
  let zeroTarget := (Congruence.coherentAdd_respects
    (subtractName gaugeWestAnchor.fold.1 zero) gaugeWestAnchor.fold.1
    (CoherentNamed.mul zero Realized.Canonical.canonicalFolds.1) zero zeroResidual zeroIncrement).trans
      (Add.coherentAdd_zero_right gaugeWestAnchor.fold.1)
  have based : Endpoint.Reading gaugeObservation.output zero
      gaugeWestAnchor.fold.1 Realized.Canonical.canonicalFolds.1 0 := terminal.trans zeroTarget.symm
  let anchored := Endpoint.Reading.reanchor gaugeObservation.output
    zero gaugeWestAnchor.fold.1 Links.anchor.fold.1 gaugeWestAnchor.fold.1
    Realized.Canonical.canonicalFolds.1 0 based gaugeEastZero.symm (NamedEquivalent.refl _)
  exact Eq.mpr (congrArg (fun count : Int => Endpoint.Reading
    gaugeObservation.output Links.anchor.fold.1 gaugeWestAnchor.fold.1
      Realized.Canonical.canonicalFolds.1 count) (gauge_chord_zero_crossings path scan)) anchored

/-- Retain the genuinely missing standalone geometric view of the same original West-prefix programme.

The old endpoint contains its raw whole geometric fold, not a projection
for this local prefix stream. The stream is retained once outside all
request and entry callbacks; the original prefix programme and head stay
unchanged, and no observation or reciprocal programme is constructed.
-/
private def firstGaugePrefixView : GeometricApproximation := gaugeWestAnchor.initial.program.geometric

/-- The retained standalone prefix view has its complete original geometric factory value. -/
private theorem firstGaugePrefixView_original :
    firstGaugePrefixView = gaugeWestAnchor.initial.program.geometric := by rfl

/-- Adopt the complete old East anchor at the first actual independent gauge scanner sample. -/
private def firstGaugeInitial (start : GaugeStart) := Links.anchor.cast
  (gauge_chord_zero_initial (start.1) (start.2)).symm

/-- Adopt the complete old West anchor at the same actual independent gauge scanner's terminal sample. -/
private def firstGaugeTerminal (start : GaugeStart) := gaugeWestAnchor.cast
  (gauge_chord_zero_terminal (start.1) (start.2)).symm

/-- Scanner-index transport retains both complete original endpoint fold tuples. -/
private theorem firstGaugeAnchors_original (start : GaugeStart) :
    (firstGaugeInitial start).fold = Links.anchor.fold ∧
      (firstGaugeTerminal start).fold = gaugeWestAnchor.fold :=
  ⟨Endpoint.Observation.cast_fold
    (gauge_chord_zero_initial (start.1) (start.2)).symm Links.anchor,
    Endpoint.Observation.cast_fold
      (gauge_chord_zero_terminal (start.1) (start.2)).symm gaugeWestAnchor⟩

/-- The same original Gauge observation reads both actual first scan endpoints and its independent signed count.

Both complete saved endpoint observations are reindexed by genuine
scanner readbacks. Erased fold transport preserves the entire paid source
Reading and all old source/controller owners, including the nonconstant
path and its raw index two. It asserts no whole boundary cancellation.
-/
private def firstGaugeReading (start : GaugeStart) : Endpoint.Reading gaugeObservation.output
    (firstGaugeInitial start).fold.1 (firstGaugeTerminal start).fold.1 Realized.Canonical.canonicalFolds.1
      (start.2).traversal.crossings :=
  Eq.mpr (congrArg₂ (fun (first last : CoherentNamed × GeometricApproximation) =>
    Endpoint.Reading gaugeObservation.output first.1 last.1
      Realized.Canonical.canonicalFolds.1 (start.2).traversal.crossings)
    (firstGaugeAnchors_original start).1 (firstGaugeAnchors_original start).2)
      (gauge_chord_zero_reading (start.1) (start.2) firstGaugePrefixView firstGaugePrefixView_original)

/-- The complete source Reading factory adopts the exact supplied old endpoints and prefix view. -/
private theorem firstGaugeReading_original (start : GaugeStart) : (firstGaugeReading start) =
    Eq.mpr (congrArg₂ (fun (first last : CoherentNamed × GeometricApproximation) =>
      Endpoint.Reading gaugeObservation.output first.1 last.1
        Realized.Canonical.canonicalFolds.1 (start.2).traversal.crossings)
      (firstGaugeAnchors_original start).1 (firstGaugeAnchors_original start).2)
      (gauge_chord_zero_reading (start.1) (start.2) firstGaugePrefixView
        firstGaugePrefixView_original) := by rfl

/-- The actual retained first path has its old source programme admission and independently computed raw index two. -/
private theorem firstGauge_meaning (start : GaugeStart) :
    gaugeProgram.Admits ((start.1).2.val.output.outputPrepared.turningCoefficient 1) ∧
      (start.2).traversal.crossings = 0 ∧ (start.1).2.val.output.outputPrepared.edge.doubledWinding = 2 :=
  ⟨gauge_chord_admitted 0 (start.1), gauge_chord_zero_crossings (start.1) (start.2),
    gauge_chord_zero_raw (start.1) (start.2)⟩

/-- The source interpretation keeps the complete original programme and completed observation factory values. -/
private theorem firstGaugeSource_original :
    gaugeProgram = (Readings.UnitSources.program (Fillings.corners 0)).scale 2 ∧
      gaugeObservation = RefinementProgram.Observation.prepare gaugeProgram :=
  ⟨programs_original.1, observations_original.2.2.2.2.1⟩

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.RationalFunctions.Curve.Canonical
open Reference.Seams.RadialStrips.Chords.Pairs

/-- Every original reversed chord retains its actual quadrant rotation of the same affine source segment. -/
private theorem gauge_rotated_source (quarter : Quadrant) (path : GaugeChord quarter) (time : Rational) :
    path.1.chartPoint time = Quadrant.rotate quarter (⟨time, 1 - time⟩ : Point Rational) := by
  have reflected := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational))
    (SideSources.reversed_point quarter time)
  have source := reflected.trans (chord_point quarter (1 - time))
  rewrite [Sector.Triangle.parameterize_readback] at source
  exact source.trans (congrArg (Quadrant.rotate quarter)
    (Point.ext (by change 1 - (1 - time) = time; ring1) rfl))

/-- The true quadrant rotation determines its original alternating frame phase on the whole affine chord.

This is an exact two-coordinate polynomial identity using the original
FramePath axis, not a new phase array or a value selected from a source
programme or endpoint count.
-/
private theorem gauge_rotated_phase (quarter : Quadrant) (time : Rational) :
    (⟨(Quadrant.rotate quarter (⟨time, 1 - time⟩ : Point Rational)).y ^ 2 -
        (Quadrant.rotate quarter (⟨time, 1 - time⟩ : Point Rational)).x ^ 2,
      2 * (Quadrant.rotate quarter (⟨time, 1 - time⟩ : Point Rational)).x *
        (Quadrant.rotate quarter (⟨time, 1 - time⟩ : Point Rational)).y⟩ : Pair Rational 1) =
      (FramePath.axis quarter).opposite.value * ⟨1 - 2 * time, 2 * time * (1 - time)⟩ := by
  have phases : ∀ value : Quadrant, (FramePath.axis value).opposite.value =
      (⟨if value.val = 0 ∨ value.val = 2 then 1 else -1, 0⟩ : Pair Rational 1) := by decide
  rewrite [phases quarter]
  have cases : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  rcases cases quarter with rfl | rfl | rfl | rfl
  all_goals
    simp only [Quadrant.rotate_zero, Quadrant.rotate_one, Quadrant.rotate_two, Quadrant.rotate_three]
    apply Pair.ext
  all_goals
    simp only [Pair.mul_re, Pair.mul_im]
    first | rewrite [ite_eq_left (by decide)] | rewrite [ite_eq_right (by decide)]
    ring1

/-- The same retained quotient denominator and sphere density define its actual positive scalar clearing. -/
private abbrev quarterGaugeScale {quarter : Quadrant} (path : GaugeChord quarter) (time : Rational) : Rational :=
  (path.2.val.output.outputCurve.denominatorAt time).normSq *
    density.eval (Point.environment (path.1.chartPoint time))

/-- The original quotient domain and actual sphere density make each same-path clearing strictly positive. -/
private theorem quarterGaugeScale_positive (quarter : Quadrant) (path : GaugeChord quarter) (time : Rational) :
    0 < quarterGaugeScale path time :=
  Arithmetic.mul_pos_direct (path.2.val.output.outputPrepared.scale_positive time
    (path.2.val.defined time (gauge_chord_defined quarter time) (gauge_chord_domains quarter path time).1))
    (density_positive (path.1.chartPoint time))

/-- Every original gauge edge reads its same true quadrant phase through its own positive clearing. -/
private theorem gauge_quarter_value (quarter : Quadrant) (path : GaugeChord quarter) (time : Rational) :
    Turn.Path.value path.2.val.output.outputPrepared.edge 1 time = Pair.scale (quarterGaugeScale path time)
      ((FramePath.axis quarter).opposite.value * ⟨1 - 2 * time, 2 * time * (1 - time)⟩) := by
  have original := path.2.val.output.outputPrepared.value_eq 1 time
    (path.2.val.defined time (gauge_chord_defined quarter time) (gauge_chord_domains quarter path time).1)
  have phase := congrArg (fun point : Point Rational =>
    (⟨point.y * point.y - point.x * point.x, 2 * point.x * point.y⟩ : Pair Rational 1))
    (gauge_rotated_source quarter path time)
  have rotated := gauge_rotated_phase quarter time
  have position := (gauge_chord_position quarter path time).trans
    (congrArg (Pair.scale (density.eval (Point.environment (path.1.chartPoint time))))
      (phase.trans (by rewrite [pow_two, pow_two] at rotated; exact rotated)))
  rewrite [position] at original
  exact original.trans (Pair.scale_scale _ _ _)

/-- The supplied independent scan begins at the actual opposite of its original retained frame axis. -/
private theorem gauge_quarter_initial (quarter : Quadrant) (path : GaugeChord quarter)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :
    scan.traversal.initial.direction = (FramePath.axis quarter).opposite := by
  apply scan.traversal.initial.direction_eq_of_scale (quarterGaugeScale path 0)
    (quarterGaugeScale_positive quarter path 0) (FramePath.axis quarter).opposite
  have phase : (FramePath.axis quarter).opposite.value *
      (⟨1 - 2 * (0 : Rational), 2 * 0 * (1 - 0)⟩ : Pair Rational 1) =
        (FramePath.axis quarter).opposite.value := by
    apply Pair.ext
    all_goals simp only [Pair.mul_re, Pair.mul_im]; ring1
  exact (congrArg (fun time : Rational => Turn.Path.value path.2.val.output.outputPrepared.edge 1 time)
    (scan.start_eq.trans path.2.val.output.outputPrepared.edge_start)).trans
      ((gauge_quarter_value quarter path 0).trans (congrArg (Pair.scale (quarterGaugeScale path 0)) phase))

/-- The same independently retained scan terminates at its genuine original frame axis. -/
private theorem gauge_quarter_terminal (quarter : Quadrant) (path : GaugeChord quarter)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :
    scan.traversal.terminal.direction = FramePath.axis quarter := by
  apply scan.traversal.terminal.direction_eq_of_scale (quarterGaugeScale path 1)
    (quarterGaugeScale_positive quarter path 1) (FramePath.axis quarter)
  have phase : (FramePath.axis quarter).opposite.value *
      (⟨1 - 2 * (1 : Rational), 2 * 1 * (1 - 1)⟩ : Pair Rational 1) =
        (FramePath.axis quarter).value := by
    apply Pair.ext
    all_goals
      simp only [Pair.mul_re, Pair.mul_im, Turn.Direction.opposite, Pair.neg_re, Pair.neg_im]
      ring1
  exact (congrArg (fun time : Rational => Turn.Path.value path.2.val.output.outputPrepared.edge 1 time)
    (scan.stop_eq.trans path.2.val.output.outputPrepared.edge_stop)).trans
      ((gauge_quarter_value quarter path 1).trans (congrArg (Pair.scale (quarterGaugeScale path 1)) phase))

/-- The two independently retained scans cover the same original proper unit interval. -/
private theorem gauge_quarter_interval (start : GaugeStart) (quarter : Quadrant) (path : GaugeChord quarter)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) : scan.interval = (start.2).interval := by
  have equal (left right : Interval.Bounds) (lower : left.lower = right.lower)
      (upper : left.upper = right.upper) : left = right := by
    rcases left with ⟨a, b, before⟩
    rcases right with ⟨c, d, after⟩
    change a = c at lower
    change b = d at upper
    cases lower
    cases upper
    rfl
  exact equal _ _ ((scan.start_eq.trans path.2.val.output.outputPrepared.edge_start).trans
    ((start.2).start_eq.trans (start.1).2.val.output.outputPrepared.edge_start).symm)
    ((scan.stop_eq.trans path.2.val.output.outputPrepared.edge_stop).trans
      ((start.2).stop_eq.trans (start.1).2.val.output.outputPrepared.edge_stop).symm)

/-- The two equal actual endpoint product corrections cancel while both raw readings stay opaque. -/
private theorem gauge_raw_correction (actual original correction : Int)
    (same : actual = original - correction + correction) : actual = original := by omega0

/-- Actual positive-scale quadrant multiplication relates two independent gauge scans and both open carries.

The old quarter-zero comparison is retained independently. Its original
full turn and raw index transfer through the genuine whole-time value
law; the signed crossing difference remains the difference of the two
actual endpoint branch carries. Neither comparison is identified with the
other and no target scan or count is supplied as an equality premise.
-/
private theorem gauge_quarter_scan (start : GaugeStart) (quarter : Quadrant) (path : GaugeChord quarter)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :
    scan.traversal.turn = (start.2).traversal.turn ∧
      scan.traversal.crossings - (start.2).traversal.crossings =
        Turn.Direction.branchCarry scan.traversal.initial.direction scan.traversal.terminal.direction -
          Turn.Direction.branchCarry (start.2).traversal.initial.direction
            (start.2).traversal.terminal.direction ∧
      path.2.val.output.outputPrepared.edge.doubledWinding =
        (start.1).2.val.output.outputPrepared.edge.doubledWinding := by
  let factor := fun time => quarterGaugeScale path time / gaugeChordScale (start.1) time
  have positive (time : Rational) (_inside : (start.2).interval.Contains time) : 0 < factor time :=
    Field.div_pos_direct (quarterGaugeScale_positive quarter path time)
      (gaugeChordScale_positive (start.1) time)
  have values (time : Rational) (_inside : (start.2).interval.Contains time) :
      Turn.Path.value path.2.val.output.outputPrepared.edge 1 time = Pair.scale (factor time)
        ((FramePath.axis quarter).opposite.value *
          Turn.Path.value (start.1).2.val.output.outputPrepared.edge 1 time) := by
    rewrite [gauge_quarter_value, gauge_chord_zero_value, Pair.mul_scale, Pair.scale_scale]
    exact congrArg (fun scalar : Rational => Pair.scale scalar
      ((FramePath.axis quarter).opposite.value * (⟨1 - 2 * time, 2 * time * (1 - time)⟩ : Pair Rational 1)))
        (Fraction.Field.div_mul_cancel_of_ne _ _ (gaugeChordScale_positive (start.1) time).ne').symm
  have proper : (start.2).interval.lower < (start.2).interval.upper := by
    exact ((start.2).start_eq.trans (start.1).2.val.output.outputPrepared.edge_start).trans_lt
      ((by decide : (0 : Rational) < 1).trans_eq
        ((start.2).stop_eq.trans (start.1).2.val.output.outputPrepared.edge_stop).symm)
  have reading := (start.2).similarity_readings scan ((gauge_quarter_interval start) quarter path scan) proper
    (FramePath.axis quarter).opposite.value (FramePath.axis quarter).opposite.nonzero factor positive values
  have imaginary : (FramePath.axis quarter).opposite.value.im = 0 :=
    (by decide : ∀ value : Quadrant, (FramePath.axis value).opposite.value.im = 0) quarter
  have raw := reading.2.2
  rewrite [imaginary, Fraction.Field.zero_mul_direct, Fraction.Field.zero_mul_direct,
    Fraction.Field.mul_zero_direct, Fraction.Field.mul_zero_direct] at raw
  exact ⟨reading.1, reading.2.1, gauge_raw_correction _ _ _ raw⟩

/-- The original alternating frame axes retain their actual open endpoint carry. -/
private theorem gauge_quarter_carry (quarter : Quadrant) :
    Turn.Direction.branchCarry (FramePath.axis quarter).opposite (FramePath.axis quarter) =
      (if quarter.val = 0 ∨ quarter.val = 2 then 0 else 1) :=
  (by decide : ∀ value : Quadrant,
    Turn.Direction.branchCarry (FramePath.axis value).opposite (FramePath.axis value) =
      (if value.val = 0 ∨ value.val = 2 then (0 : Int) else 1)) quarter

/-- Each independent gauge scan has its genuine quadrant cut count, with no programme-scale inference. -/
private theorem gauge_quarter_crossings (start : GaugeStart) (quarter : Quadrant) (path : GaugeChord quarter)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :
    scan.traversal.crossings = if quarter.val = 0 ∨ quarter.val = 2 then 0 else 1 := by
  have original := ((gauge_quarter_scan start) quarter path scan).2.1
  rewrite [gauge_quarter_initial, gauge_quarter_terminal, gauge_quarter_carry,
    gauge_chord_zero_crossings (start.1) (start.2),
    gauge_chord_zero_initial (start.1) (start.2),
    gauge_chord_zero_terminal (start.1) (start.2),
    show Turn.Direction.branchCarry (Turn.Direction.one : Turn.Direction 1) Turn.Direction.one.opposite = 0
      from by decide] at original
  have scalar (count target : Int) (same : count - 0 = target - 0) : count = target := by omega0
  exact scalar _ _ original

/-- Every original independently scanned quadrant chord has raw index two through its genuine scalar product law. -/
private theorem gauge_quarter_raw (start : GaugeStart) (quarter : Quadrant) (path : GaugeChord quarter)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :
    path.2.val.output.outputPrepared.edge.doubledWinding = 2 :=
  ((gauge_quarter_scan start) quarter path scan).2.2.trans (gauge_chord_zero_raw (start.1) (start.2))

open Purelib.Data.Vector (DependentVector)

/-- The original four quadrant indices retain their heterogeneous same-source gauge path caches. -/
private abbrev GaugeChords := DependentVector GaugeChord

/-- One original quadrant adopts the retained first cache or completes its genuinely missing path. -/
private def missingGaugeChord (start : GaugeStart) (quarter : Quadrant) : GaugeChord quarter :=
  prepareGaugeChord quarter
    (if same : quarter = 0 then some (Eq.mpr (congrArg GaugeChord same) (start.1)) else none)

/-- Adopt a supplied whole path column before completing only the three missing original quadrant paths. -/
private def prepareGaugeChords (start : GaugeStart) (cached : Option GaugeChords := none) : GaugeChords :=
  match cached with
  | some saved => saved
  | none => .ofFn (missingGaugeChord start)

/-- A supplied whole original path column is returned before entry callbacks. -/
private theorem prepareGaugeChords_some (start : GaugeStart) (saved : GaugeChords) :
    prepareGaugeChords start (some saved) = saved := by rfl

/-- The missing branch has its exact original finite-column factory value. -/
private theorem prepareGaugeChords_none (start : GaugeStart) :
    prepareGaugeChords start none = .ofFn (missingGaugeChord start) := by rfl

/-- The first genuinely retained original path is adopted exactly by the missing-column branch. -/
private theorem prepareGaugeChords_first (start : GaugeStart) :
    (prepareGaugeChords start none).get 0 = start.1 := by
  change (DependentVector.ofFn (missingGaugeChord start)).get 0 = (start.1)
  exact (DependentVector.ofFn_get (missingGaugeChord start) 0).trans (by rfl)

/-- An independent comparison retains the exact original quadrant and supplied path column. -/
private abbrev GaugeScanAt (paths : GaugeChords) (quarter : Quadrant) :=
  Comparison (paths.get quarter).2.val.output.outputPrepared.edge (1 : Rational)

/-- The independent scan column remains indexed by the same complete original path caches. -/
private abbrev GaugeScans (paths : GaugeChords) := DependentVector (GaugeScanAt paths)

/-- One original entry adopts its supplied first scan or independently scans its genuinely missing original edge. -/
private def missingGaugeScan (paths : GaugeChords) (first : GaugeScanAt paths 0)
    (quarter : Quadrant) : GaugeScanAt paths quarter :=
  prepareGaugeChordScan quarter (paths.get quarter)
    (if same : quarter = 0 then some (Eq.mpr (congrArg (GaugeScanAt paths) same) first) else none)

/-- Adopt a supplied whole scan column before any missing scan or entry callback.

The supplied first comparison is already indexed by its actual retained
path. Its original-path transport is a separate erased cache view outside
the column callbacks; each remaining edge is independently scanned once.
-/
private def prepareGaugeScans (paths : GaugeChords) (first : GaugeScanAt paths 0)
    (cached : Option (GaugeScans paths) := none) : GaugeScans paths :=
  match cached with
  | some saved => saved
  | none => .ofFn (missingGaugeScan paths first)

/-- A supplied whole independent scan column is returned before any scanner or entry callback. -/
private theorem prepareGaugeScans_some (paths : GaugeChords) (first : GaugeScanAt paths 0)
    (saved : GaugeScans paths) : prepareGaugeScans paths first (some saved) = saved := by rfl

/-- The missing scan column has its exact same-input finite-column factory value. -/
private theorem prepareGaugeScans_none (paths : GaugeChords) (first : GaugeScanAt paths 0) :
    prepareGaugeScans paths first none = .ofFn (missingGaugeScan paths first) := by rfl

/-- The first original independent comparison is adopted exactly by the missing-column branch. -/
private theorem prepareGaugeScans_first (paths : GaugeChords) (first : GaugeScanAt paths 0) :
    (prepareGaugeScans paths first none).get 0 = first := by
  change (DependentVector.ofFn (missingGaugeScan paths first)).get 0 = first
  exact (DependentVector.ofFn_get (missingGaugeScan paths first) 0).trans (by rfl)

/-- Cache only the missing three original reversed-chord gauge paths once. -/
private def gaugeChords (start : GaugeStart) : GaugeChords := prepareGaugeChords start none

/-- The same materialized path column retains the exact original first path. -/
private theorem gaugeChords_first (start : GaugeStart) : (gaugeChords start).get 0 = start.1 :=
  prepareGaugeChords_first start

/-- Adopt the original first independent scan at its supplied cached-path index. -/
private def gaugeFirstScan (start : GaugeStart) (paths : GaugeChords)
    (first : paths.get 0 = start.1) : GaugeScanAt paths 0 :=
  Eq.mpr (congrArg (fun path : GaugeChord 0 => Comparison path.2.val.output.outputPrepared.edge (1 : Rational))
    first) start.2

/-- Complete the independent scans using the supplied retained path column. -/
private def gaugeScans (start : GaugeStart) (paths : GaugeChords) (first : paths.get 0 = start.1) :
    GaugeScans paths := prepareGaugeScans paths (gaugeFirstScan start paths first) none

/-- The full path and independent scan factories retain their original first entries. -/
private theorem gauge_columns_original (start : GaugeStart) :
    gaugeChords start = prepareGaugeChords start none ∧
      gaugeScans start (gaugeChords start) (gaugeChords_first start) =
        prepareGaugeScans (gaugeChords start)
          (gaugeFirstScan start (gaugeChords start) (gaugeChords_first start)) none := ⟨rfl, rfl⟩

open Purelib.Examples.Geometry.Sphere (preparations boundaries)
open Purelib.Examples.Geometry.Sphere.QuotientTrace (traces quotientComparisons)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

/-- The two actual chord endpoints are the original next and current source axes. -/
private theorem gauge_source_endpoints (quarter : Quadrant) (path : GaugeChord quarter) :
    path.1.chartPoint 0 = Quadrant.axis (Quadrant.next quarter) ∧
      path.1.chartPoint 1 = Quadrant.axis quarter := by
  have endpoints : ∀ value : Quadrant,
      Quadrant.rotate value (⟨0, 1⟩ : Point Rational) = Quadrant.axis (Quadrant.next value) ∧
        Quadrant.rotate value (⟨1, 0⟩ : Point Rational) = Quadrant.axis value := by decide
  exact ⟨(gauge_rotated_source quarter path 0).trans (endpoints quarter).1,
    (gauge_rotated_source quarter path 1).trans (endpoints quarter).2⟩

/-- The actual old source arc and original reversed chord meet and close in their same source chart. -/
private theorem cap_gauge_source_incidence (quarter : Quadrant) (path : GaugeChord quarter) :
    (preparations.get quarter).chartPoint 1 = path.1.chartPoint 0 ∧
      path.1.chartPoint 1 = (preparations.get quarter).chartPoint 0 :=
  ⟨(boundaries.arc_endpoints quarter).2.trans (gauge_source_endpoints quarter path).1.symm,
    (gauge_source_endpoints quarter path).2.trans (boundaries.arc_endpoints quarter).1.symm⟩

/-- The actual two quotient Gauge curves meet and close through the same original frame-coordinate map.

True source-point incidence and each retained Trace's original coordinate
readback identify their positions. No formal jet is inferred from endpoint
or phase equality, and no transported-vector field is identified with this
frame-correction path.
-/
private theorem cap_gauge_position_incidence (quarter : Quadrant) (path : GaugeChord quarter) :
    (traces.get quarter).output.outputPrepared.position 1 1 = path.2.val.output.outputPrepared.position 1 0 ∧
      path.2.val.output.outputPrepared.position 1 1 = (traces.get quarter).output.outputPrepared.position 1 0 := by
  let coordinate := fun point : Point Rational =>
    (⟨(change.coordinates.eval point).x, (change.coordinates.eval point).y⟩ : Pair Rational 1)
  have source := cap_gauge_source_incidence quarter path
  have beforeDomain := (gauge_chord_domains quarter path 0).1
  have afterDomain := (gauge_chord_domains quarter path 1).1
  have oldFinish := (traces.get quarter).position 1 (boundaries.defined quarter 1 1)
    (source.1.symm ▸ beforeDomain)
  have newStart := path.2.val.position 0 (gauge_chord_defined quarter 0) beforeDomain
  have newFinish := path.2.val.position 1 (gauge_chord_defined quarter 1) afterDomain
  have oldStart := (traces.get quarter).position 0 (boundaries.defined quarter 1 0)
    (source.2 ▸ afterDomain)
  exact ⟨oldFinish.trans ((congrArg coordinate source.1).trans newStart.symm),
    newFinish.trans ((congrArg coordinate source.2).trans oldStart.symm)⟩

/-- The original neighboring frame axes are exactly opposite, with the same bounded quadrant index. -/
private theorem gauge_axis_next (quarter : Quadrant) :
    FramePath.axis (Quadrant.next quarter) = (FramePath.axis quarter).opposite :=
  (by decide : ∀ value : Quadrant, FramePath.axis (Quadrant.next value) = (FramePath.axis value).opposite) quarter

/-- The two independent original cap scans meet at their true retained frame phase and return to their first phase. -/
private theorem cap_gauge_scan_incidence (quarter : Quadrant) (path : GaugeChord quarter)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :
    (quotientComparisons.get quarter).traversal.terminal.direction = scan.traversal.initial.direction ∧
      scan.traversal.terminal.direction = (quotientComparisons.get quarter).traversal.initial.direction :=
  ⟨(FramePath.quotient_terminal_direction (preparations.get quarter) (traces.get quarter)
    (quotientComparisons.get quarter)).trans ((gauge_axis_next quarter).trans
      (gauge_quarter_initial quarter path scan).symm),
    (gauge_quarter_terminal quarter path scan).trans
      (FramePath.quotient_initial_direction (preparations.get quarter) (traces.get quarter)
        (quotientComparisons.get quarter)).symm⟩

/-- The actual cap correction keeps its original arc edge followed by the original reversed-chord edge. -/
private def capGaugeEdge (quarter : Quadrant) (path : GaugeChord quarter) (side : Bool) : PolynomialEdge :=
  if side then path.2.val.output.outputPrepared.edge else (traces.get quarter).output.outputPrepared.edge

/-- Read the same two independent comparisons without constructing or replaying either scan. -/
private def capGaugeComparison (quarter : Quadrant) (path : GaugeChord quarter)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) (side : Bool) :
    Comparison (capGaugeEdge quarter path side) 1 :=
  match side with
  | false => quotientComparisons.get quarter
  | true => scan

/-- The actual ordered two-edge cap correction is a closed path on its original normalized samples. -/
private theorem cap_gauge_path (quarter : Quadrant) (path : GaugeChord quarter)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :
    PathEndpoints (fun side => (capGaugeComparison quarter path scan side).traversal.initial.direction)
      (fun side => (capGaugeComparison quarter path scan side).traversal.terminal.direction)
      [false, true] (quotientComparisons.get quarter).traversal.initial.direction
        (quotientComparisons.get quarter).traversal.initial.direction := by
  have one : PathEndpoints
      (fun side => (capGaugeComparison quarter path scan side).traversal.initial.direction)
      (fun side => (capGaugeComparison quarter path scan side).traversal.terminal.direction)
      [true] scan.traversal.initial.direction scan.traversal.terminal.direction := .cons (.nil _)
  have tail := one.castStart (cap_gauge_scan_incidence quarter path scan).1.symm
  exact (PathEndpoints.cons tail).castFinish (cap_gauge_scan_incidence quarter path scan).2

/-- The actual cap's two independently scanned signed cut counts cancel in their original order. -/
private theorem cap_gauge_crossings (start : GaugeStart) (quarter : Quadrant) (path : GaugeChord quarter)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :
    ([false, true].map (fun side => (capGaugeComparison quarter path scan side).traversal.crossings)).foldl
      Int.add 0 = 0 := by
  change (0 + (quotientComparisons.get quarter).traversal.crossings) + scan.traversal.crossings = 0
  rewrite [FramePath.quotient_crossings (preparations.get quarter) (traces.get quarter)
    (quotientComparisons.get quarter), (gauge_quarter_crossings start)]
  by_cases even : quarter.val = 0 ∨ quarter.val = 2
  · rewrite [ite_eq_left even, ite_eq_left even]
    decide
  · rewrite [ite_eq_right even, ite_eq_right even]
    decide

/-- The same actual closed cap Gauge word has zero raw index through its independent count and raw factor four.

Both individual cut phases remain in the original path telescope until
true endpoint incidence cancels them. This is the nonconstant old arc
followed by the genuine reversed chord, not a constant replacement path.
-/
private theorem cap_gauge_raw (start : GaugeStart) (quarter : Quadrant) (path : GaugeChord quarter)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :
    ([false, true].map (fun side => (capGaugeEdge quarter path side).doubledWinding)).foldl Int.add 0 = 0 := by
  have original := Comparison.closed_sum_raw (capGaugeComparison quarter path scan) [false, true]
    (cap_gauge_path quarter path scan)
  exact original.trans (congrArg (fun count : Int => 4 * count)
    ((cap_gauge_crossings start) quarter path scan))

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open QuotientTrace.Sources.Radial
open QuotientTrace.Sources.ChordPrograms.Weighted.Readings
open Reference.Seams
open Corners.Scans.Radial.Readings.ReferenceHalves.Sources
open Purelib.Riemann.Periods

/-- The saved first source Reading is adopted at its exact original old endpoint folds and integer zero. -/
private def gaugeForwardReading (start : GaugeStart) : Endpoint.Reading gaugeObservation.output Links.anchor.fold.1
    gaugeWestAnchor.fold.1 Realized.Canonical.canonicalFolds.1 0 := by
  have original : Endpoint.Reading gaugeObservation.output Links.anchor.fold.1 gaugeWestAnchor.fold.1
      Realized.Canonical.canonicalFolds.1 (start.2).traversal.crossings :=
    Eq.mp (congrArg₂ (fun (first last : CoherentNamed × GeometricApproximation) =>
      Endpoint.Reading gaugeObservation.output first.1 last.1 Realized.Canonical.canonicalFolds.1
        (start.2).traversal.crossings) (firstGaugeAnchors_original start).1 (firstGaugeAnchors_original start).2)
          (firstGaugeReading start)
  exact Eq.mp (congrArg (fun count : Int => Endpoint.Reading gaugeObservation.output Links.anchor.fold.1
    gaugeWestAnchor.fold.1 Realized.Canonical.canonicalFolds.1 count)
      (gauge_chord_zero_crossings (start.1) (start.2))) original

/-- The same complete old West endpoint retains its saved output-to-geometric comparison. -/
private def gaugeWestCompared : NamedEquivalent gaugeWestAnchor.fold.1.name
    (PeriodMatrix.geometricNamed gaugeWestAnchor.fold.2).name :=
  Eq.mpr (congrArg (fun fold : CoherentNamed × GeometricApproximation => NamedEquivalent fold.1.name
    (PeriodMatrix.geometricNamed fold.2).name) gaugeWestAnchor_fold) (Closed.initialCompared.get 0).2

/-- Twice the same old correction head reads its actual old canonical period through the retained calibration. -/
private def gauge_double_period : NamedEquivalent
    (CoherentNamed.add gaugeObservation.output gaugeObservation.output).name
      Realized.Canonical.canonicalFolds.1.name := by
  let half := CoherentNamed.mul (CoherentNamed.Coherence.exact (1 / 2)) Realized.Canonical.canonicalFolds.1
  exact (Congruence.coherentAdd_respects gaugeObservation.output half gaugeObservation.output half
    gauge_half_period gauge_half_period).trans ((Mul.coherentMul_two_left half).symm.trans
      ((Phase.native_scale_compose 2 (1 / 2) 1 (by decide) Realized.Canonical.canonicalFolds.1).trans
        (Mul.coherentMul_one_left Realized.Canonical.canonicalFolds.1)))

/-- Retain the genuinely missing negative arithmetic channel of the same original correction observation once. -/
private def gaugeNegative : CoherentNamed := CoherentNamed.neg gaugeObservation.output

/-- The saved source Reading reverses with its actual retained negative head and both old endpoint folds. -/
private def gaugeReverseReading (forward : Endpoint.Reading gaugeObservation.output Links.anchor.fold.1
    gaugeWestAnchor.fold.1 Realized.Canonical.canonicalFolds.1 0) :
    Endpoint.Reading gaugeNegative gaugeWestAnchor.fold.1 Links.anchor.fold.1
    Realized.Canonical.canonicalFolds.1 0 := by
  let target := CoherentNamed.add (subtractName gaugeWestAnchor.fold.1 Links.anchor.fold.1)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact 0) Realized.Canonical.canonicalFolds.1)
  let negativeTarget := CoherentNamed.neg target
  let reversed := (coherentNeg_respects_ofCaches gaugeObservation.output target gaugeNegative negativeTarget
    rfl rfl forward).trans (Endpoint.reverseAnchored Links.anchor.fold.1 gaugeWestAnchor.fold.1
      Realized.Canonical.canonicalFolds.1 0)
  exact Eq.mp (congrArg (fun factor : Canonical => NamedEquivalent gaugeNegative.name
    (CoherentNamed.add (subtractName Links.anchor.fold.1 gaugeWestAnchor.fold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact factor) Realized.Canonical.canonicalFolds.1)).name)
      (show -(0 : Canonical) = 0 from by decide)) reversed

/-- The complementary open source Reading retains its full period correction and both actual old endpoint heads.

The actual twice-head comparison derives the complement analytically.
The original East-to-West Reading reverses, and one genuine canonical
period is retained. It is not discarded from a projected-phase identity
or a vanishing whole-word count.
-/
private def gaugeBackwardReading (reverse : Endpoint.Reading gaugeNegative gaugeWestAnchor.fold.1
    Links.anchor.fold.1 Realized.Canonical.canonicalFolds.1 0) :
    Endpoint.Reading gaugeObservation.output gaugeWestAnchor.fold.1
    Links.anchor.fold.1 Realized.Canonical.canonicalFolds.1 1 := by
  let head := gaugeObservation.output
  let period := Realized.Canonical.canonicalFolds.1
  let increment := CoherentNamed.mul (CoherentNamed.Coherence.exact 1) period
  let zero := CoherentNamed.Coherence.exact 0
  let complement := CoherentNamed.add gaugeNegative increment
  let replace := Congruence.coherentAdd_respects gaugeNegative gaugeNegative increment (CoherentNamed.add head head)
    (NamedEquivalent.refl _) ((Mul.coherentMul_one_left period).trans gauge_double_period.symm)
  let inverse := (Add.coherentAdd_comm gaugeNegative head).trans
    (Neg.coherentAdd_neg_right_ofCaches head gaugeNegative rfl)
  let reduce := (Congruence.coherentAdd_respects (CoherentNamed.add gaugeNegative head) zero head head
    inverse (NamedEquivalent.refl _)).trans (Add.coherentAdd_zero_left head)
  let complementToHead : NamedEquivalent complement.name head.name :=
    replace.trans ((Add.coherentAdd_assoc gaugeNegative head head).symm.trans reduce)
  let residual := subtractName Links.anchor.fold.1 gaugeWestAnchor.fold.1
  let empty := CoherentNamed.mul zero period
  let source := Congruence.coherentAdd_respects gaugeNegative (CoherentNamed.add residual empty)
    increment increment reverse (NamedEquivalent.refl _)
  let cancelEmpty := (Congruence.coherentAdd_respects empty zero increment increment
    (Mul.coherentMul_zero_left period) (NamedEquivalent.refl _)).trans (Add.coherentAdd_zero_left increment)
  exact complementToHead.symm.trans (source.trans ((Add.coherentAdd_assoc residual empty increment).trans
    (Congruence.coherentAdd_respects residual residual (CoherentNamed.add empty increment) increment
      (NamedEquivalent.refl _) cancelEmpty)))

/-- An original chord source Reading keeps the two old arc endpoint observations in reverse order. -/
private abbrev GaugeQuarterReading (quarter : Quadrant) := Endpoint.Reading gaugeObservation.output
  (Realized.Canonical.terminals.get quarter).fold.1 (Realized.Canonical.initials.get quarter).fold.1
    Realized.Canonical.canonicalFolds.1 (if quarter.val = 0 ∨ quarter.val = 2 then 0 else 1)

/-- The original East and West source anchors adopt their same saved canonical endpoint head values. -/
private theorem gauge_anchor_heads :
    Links.anchor.fold.1 = (Realized.Canonical.initials.get 1).fold.1 ∧
      gaugeWestAnchor.fold.1 = (Realized.Canonical.initials.get 0).fold.1 :=
  ⟨congrArg Prod.fst Links.anchor_fold, congrArg Prod.fst gaugeWestAnchor_fold⟩

/-- All four genuine original chord sources retain both independent endpoint observations and their full cut correction.

The old first Reading and its complementary-period Reading are shared.
Already retained meeting controllers are adopted for quarters zero and
three, while only genuinely missing equal-phase endpoint comparisons use
the existing canonical primitive engine. Complete old endpoint comparison
factors, programmes, period and observations remain the actual operands.
-/
private def gaugeQuarterReading
    (forward : Endpoint.Reading gaugeObservation.output Links.anchor.fold.1 gaugeWestAnchor.fold.1
      Realized.Canonical.canonicalFolds.1 0)
    (backward : Endpoint.Reading gaugeObservation.output gaugeWestAnchor.fold.1 Links.anchor.fold.1
      Realized.Canonical.canonicalFolds.1 1) (quarter : Quadrant) : GaugeQuarterReading quarter := by
  let compare := Endpoint.Observation.equivalent_ofComparisons Realized.Canonical.canonical
    Closed.canonicalPeriod rfl Realized.Canonical.canonicalFolds rfl
  have east : NamedEquivalent Links.anchor.fold.1.name (Realized.Canonical.initials.get 1).fold.1.name :=
    Eq.mpr (congrArg (fun head : CoherentNamed =>
      NamedEquivalent head.name (Realized.Canonical.initials.get 1).fold.1.name) gauge_anchor_heads.1)
        (NamedEquivalent.refl _)
  have west : NamedEquivalent gaugeWestAnchor.fold.1.name (Realized.Canonical.initials.get 0).fold.1.name :=
    Eq.mpr (congrArg (fun head : CoherentNamed =>
      NamedEquivalent head.name (Realized.Canonical.initials.get 0).fold.1.name) gauge_anchor_heads.2)
        (NamedEquivalent.refl _)
  refine Fin.cases ?_ (fun second => Fin.cases ?_
    (fun third => Fin.cases ?_ (fun fourth => Fin.cases ?_ (fun empty => Fin.elim0 empty) fourth) third) second)
      quarter
  · exact Endpoint.Reading.reanchor gaugeObservation.output Links.anchor.fold.1 gaugeWestAnchor.fold.1
      (Realized.Canonical.terminals.get 0).fold.1 (Realized.Canonical.initials.get 0).fold.1
      Realized.Canonical.canonicalFolds.1 0 forward (east.trans (Closed.meetings.get 0).symm) west
  · let before := compare Turn.Direction.one.opposite (quotientComparisons.get 1).traversal.terminal.direction
      ((FramePath.quotient_terminal_direction (preparations.get 1) (traces.get 1)
        (quotientComparisons.get 1)).trans (by decide)).symm gaugeWestAnchor
          (Realized.Canonical.terminals.get 1) gaugeWestCompared (Closed.terminalCompared.get 1).2
    exact Endpoint.Reading.reanchor gaugeObservation.output gaugeWestAnchor.fold.1 Links.anchor.fold.1
      (Realized.Canonical.terminals.get 1).fold.1 (Realized.Canonical.initials.get 1).fold.1
      Realized.Canonical.canonicalFolds.1 1 backward before east
  · let before := compare Turn.Direction.one (quotientComparisons.get 2).traversal.terminal.direction
      ((FramePath.quotient_terminal_direction (preparations.get 2) (traces.get 2)
        (quotientComparisons.get 2)).trans (by decide)).symm Links.anchor
          (Realized.Canonical.terminals.get 2) gaugeEastCompared (Closed.terminalCompared.get 2).2
    let after := compare Turn.Direction.one.opposite (quotientComparisons.get 2).traversal.initial.direction
      ((FramePath.quotient_initial_direction (preparations.get 2) (traces.get 2)
        (quotientComparisons.get 2)).trans (by decide)).symm gaugeWestAnchor
          (Realized.Canonical.initials.get 2) gaugeWestCompared (Closed.initialCompared.get 2).2
    exact Endpoint.Reading.reanchor gaugeObservation.output Links.anchor.fold.1 gaugeWestAnchor.fold.1
      (Realized.Canonical.terminals.get 2).fold.1 (Realized.Canonical.initials.get 2).fold.1
      Realized.Canonical.canonicalFolds.1 0 forward before after
  · let after := compare Turn.Direction.one (quotientComparisons.get 3).traversal.initial.direction
      ((FramePath.quotient_initial_direction (preparations.get 3) (traces.get 3)
        (quotientComparisons.get 3)).trans (by decide)).symm Links.anchor
          (Realized.Canonical.initials.get 3) gaugeEastCompared (Closed.initialCompared.get 3).2
    exact Endpoint.Reading.reanchor gaugeObservation.output gaugeWestAnchor.fold.1 Links.anchor.fold.1
      (Realized.Canonical.terminals.get 3).fold.1 (Realized.Canonical.initials.get 3).fold.1
      Realized.Canonical.canonicalFolds.1 1 backward (west.trans (Closed.meetings.get 3).symm) after

/-- The four original source Readings retain the same bounded quadrant indices and endpoint/programme owners. -/
private abbrev GaugeQuarterReadings := DependentVector GaugeQuarterReading

/-- Adopt a supplied whole source-Reading column before completing only genuinely missing comparison factors. -/
private def prepareGaugeQuarterReadings (start : GaugeStart) (cached : Option GaugeQuarterReadings := none) :
    GaugeQuarterReadings :=
  match cached with
  | some saved => saved
  | none =>
    let forward := gaugeForwardReading start
    let backward := gaugeBackwardReading (gaugeReverseReading forward)
    .ofFn (gaugeQuarterReading forward backward)

/-- A supplied complete source-Reading column is returned before any endpoint comparison callback. -/
private theorem prepareGaugeQuarterReadings_some (start : GaugeStart) (saved : GaugeQuarterReadings) :
    prepareGaugeQuarterReadings start (some saved) = saved := by rfl

/-- The missing source-Reading column has its complete same-owner factory value. -/
private theorem prepareGaugeQuarterReadings_none (start : GaugeStart) :
    prepareGaugeQuarterReadings start none =
      let forward := gaugeForwardReading start
      let backward := gaugeBackwardReading (gaugeReverseReading forward)
      .ofFn (gaugeQuarterReading forward backward) := by rfl

/-- Retain the missing source-Reading comparison factors once outside all cap and word callbacks. -/
private def gaugeQuarterReadings (start : GaugeStart) : GaugeQuarterReadings :=
  prepareGaugeQuarterReadings start none

/-- The actual chord source Reading is indexed by that same retained independent scan's signed cut count. -/
private def gauge_quarter_reading (start : GaugeStart) (quarter : Quadrant) (path : GaugeChord quarter)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) (reading : GaugeQuarterReading quarter) :
    Endpoint.Reading gaugeObservation.output (Realized.Canonical.terminals.get quarter).fold.1
      (Realized.Canonical.initials.get quarter).fold.1 Realized.Canonical.canonicalFolds.1
        scan.traversal.crossings :=
  Eq.mpr (congrArg (fun count : Int => Endpoint.Reading gaugeObservation.output
    (Realized.Canonical.terminals.get quarter).fold.1 (Realized.Canonical.initials.get quarter).fold.1
      Realized.Canonical.canonicalFolds.1 count) ((gauge_quarter_crossings start) quarter path scan))
        reading

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)

/-- Retain the four genuinely missing nonconstant arc-plus-chord arithmetic heads in their original order. -/
private def capGaugePairs : VectorData CoherentNamed 4 := vectorOfFn fun quarter =>
  CoherentNamed.add (QuotientTrace.Sources.banks.get quarter).output gaugeObservation.output

/-- Every retained pair head has its exact original two-head factory equation. -/
private theorem capGaugePairs_original (quarter : Quadrant) : capGaugePairs quarter =
    CoherentNamed.add (QuotientTrace.Sources.banks.get quarter).output gaugeObservation.output :=
  vectorOfFn_apply _ quarter

/-- The same ordered cut-fold equation removes only its initial scalar zero. -/
private theorem cap_gauge_count_scalar (first last : Int) (same : (0 + first) + last = 0) : first + last = 0 := by
  omega0

/-- The actual cap's saved arc and chord source Readings cancel their same original middle anchor.

The old arc Reading belongs to its same saved whole source bank. The chord
Reading belongs to the original correction observation and independent
scan. Exact scan counts, actual path incidence and the original endpoint
arithmetic give zero; no desired source balance is an input.
-/
private def cap_gauge_pair_zero (start : GaugeStart) (quarter : Quadrant) (path : GaugeChord quarter)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) (source : GaugeQuarterReading quarter) :
    NamedEquivalent (capGaugePairs quarter).name (CoherentNamed.Coherence.exact 0).name := by
  let pair := capGaugePairs quarter
  have pairOriginal : NamedEquivalent pair.name
      (CoherentNamed.add (QuotientTrace.Sources.banks.get quarter).output gaugeObservation.output).name :=
    Eq.mp (congrArg (fun head : CoherentNamed => NamedEquivalent pair.name head.name)
      (capGaugePairs_original quarter)) (NamedEquivalent.refl _)
  let reading := Endpoint.Reading.joined (Realized.Canonical.initials.get quarter).fold.1
    (Realized.Canonical.terminals.get quarter).fold.1 (Realized.Canonical.initials.get quarter).fold.1
    Realized.Canonical.canonicalFolds.1 (QuotientTrace.Sources.banks.get quarter).output gaugeObservation.output pair
    (quotientComparisons.get quarter).traversal.crossings scan.traversal.crossings pairOriginal
    (Anchored.readings.get quarter) ((gauge_quarter_reading start) quarter path scan source)
  have counts := (cap_gauge_crossings start) quarter path scan
  change (0 + (quotientComparisons.get quarter).traversal.crossings) + scan.traversal.crossings = 0 at counts
  have closed : Endpoint.Reading pair (Realized.Canonical.initials.get quarter).fold.1
      (Realized.Canonical.initials.get quarter).fold.1 Realized.Canonical.canonicalFolds.1 0 :=
    Eq.mp (congrArg (fun count : Int => Endpoint.Reading pair (Realized.Canonical.initials.get quarter).fold.1
      (Realized.Canonical.initials.get quarter).fold.1 Realized.Canonical.canonicalFolds.1 count)
        (cap_gauge_count_scalar _ _ counts)) reading
  exact closed.trans (Endpoint.Reading.empty (Realized.Canonical.initials.get quarter).fold.1
    Realized.Canonical.canonicalFolds.1).symm

/-- The saved complete cap correction output retains all four original ordered head occurrences. -/
private theorem cap_gauge_output_heads (quarter : Quadrant) : capGaugeOutputs quarter =
    CoherentNamed.add Phases.Source.output
      (CoherentNamed.add (QuotientTrace.Sources.banks.get quarter).output
        (CoherentNamed.add gaugeObservation.output
          (CoherentNamed.add Phases.Source.output (CoherentNamed.Coherence.exact 0)))) := by
  have folded : RefinementProgram.outputSum (Family.sidePrograms (capGaugePrograms quarter)) =
      CoherentNamed.add ((capGaugePrograms quarter).get 0).output
        (CoherentNamed.add ((capGaugePrograms quarter).get 1).output
          (CoherentNamed.add ((capGaugePrograms quarter).get 2).output
            (CoherentNamed.add ((capGaugePrograms quarter).get 3).output (CoherentNamed.Coherence.exact 0)))) := by rfl
  have heads := congrArg₂ CoherentNamed.add (cap_gauge_heads_original quarter 0).symm
    (congrArg₂ CoherentNamed.add (cap_gauge_heads_original quarter 1).symm
      (congrArg₂ CoherentNamed.add (cap_gauge_heads_original quarter 2).symm
        (congrArg (fun head : CoherentNamed => CoherentNamed.add head (CoherentNamed.Coherence.exact 0))
          (cap_gauge_heads_original quarter 3).symm)))
  exact (cap_boundary_outputs_original quarter).2.trans (folded.trans heads)

/-- The old complete four-source correction compares with its same retained nonconstant pair.

Both collapsed occurrences remain the exact original zero source head.
Their saved zero comparison and ordinary addition laws remove only those
occurrences and the exhaustive fold's terminal zero. No old programme,
observation, whole output or proper-tail factory is called again.
-/
private def cap_gauge_output_pair (quarter : Quadrant) :
    NamedEquivalent (capGaugeOutputs quarter).name (capGaugePairs quarter).name := by
  let zero := CoherentNamed.Coherence.exact 0
  let constant := Phases.Source.output
  let arc := (QuotientTrace.Sources.banks.get quarter).output
  let chord := gaugeObservation.output
  let tail := (Add.coherentAdd_zero_right constant).trans Phases.Source.output_reading
  let chordTail := (Congruence.coherentAdd_respects chord chord (CoherentNamed.add constant zero) zero
    (NamedEquivalent.refl _) tail).trans (Add.coherentAdd_zero_right chord)
  let pairTail := Congruence.coherentAdd_respects arc arc
    (CoherentNamed.add chord (CoherentNamed.add constant zero)) chord (NamedEquivalent.refl _) chordTail
  let normalized := (Congruence.coherentAdd_respects constant zero
    (CoherentNamed.add arc (CoherentNamed.add chord (CoherentNamed.add constant zero)))
    (CoherentNamed.add arc chord) Phases.Source.output_reading pairTail).trans
      (Add.coherentAdd_zero_left (CoherentNamed.add arc chord))
  have source : NamedEquivalent (capGaugeOutputs quarter).name (CoherentNamed.add arc chord).name :=
    Eq.mpr (congrArg (fun head : CoherentNamed => NamedEquivalent head.name
      (CoherentNamed.add arc chord).name) (cap_gauge_output_heads quarter)) normalized
  exact Eq.mpr (congrArg (fun head : CoherentNamed => NamedEquivalent (capGaugeOutputs quarter).name head.name)
    (capGaugePairs_original quarter)) source

/-- The genuine old complete cap correction has zero output through its original source Readings and scans. -/
private def cap_gauge_output_zero (start : GaugeStart) (quarter : Quadrant) (path : GaugeChord quarter)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) (source : GaugeQuarterReading quarter) :
    NamedEquivalent (capGaugeOutputs quarter).name (CoherentNamed.Coherence.exact 0).name :=
  (cap_gauge_output_pair quarter).trans ((cap_gauge_pair_zero start) quarter path scan source)

/-- Cache the four original correction comparisons from one retained path, scan and reading column. -/
private def capGaugeZeroComparisons (start : GaugeStart) :=
  let paths := gaugeChords start
  let scans := gaugeScans start paths (gaugeChords_first start)
  let readings := gaugeQuarterReadings start
  DependentVector.ofFn fun quarter : Quadrant =>
    cap_gauge_output_zero start quarter (paths.get quarter) (scans.get quarter) (readings.get quarter)

/-- The actual cap-area bank reads its original target boundary with the saved correction column. -/
private def capTargetComparisons (start : GaugeStart) :=
  let corrections := capGaugeZeroComparisons start
  DependentVector.ofFn fun quarter : Quadrant =>
    (capAreaBoundaryComparisons.get quarter).trans
      ((Congruence.coherentAdd_respects (capTargetOutputs quarter) (capTargetOutputs quarter)
        (capGaugeOutputs quarter) (CoherentNamed.Coherence.exact 0) (NamedEquivalent.refl _)
          (corrections.get quarter)).trans (Add.coherentAdd_zero_right (capTargetOutputs quarter)))

/-- Each retained correction uses the same original path, scan and reading factories. -/
private theorem capGaugeZeroComparisons_original (start : GaugeStart) (quarter : Quadrant) :
    (capGaugeZeroComparisons start).get quarter =
      let paths := gaugeChords start
      let scans := gaugeScans start paths (gaugeChords_first start)
      let readings := gaugeQuarterReadings start
      cap_gauge_output_zero start quarter (paths.get quarter) (scans.get quarter) (readings.get quarter) := by
  unfold capGaugeZeroComparisons
  exact DependentVector.ofFn_get _ quarter

/-- Every retained area comparison consumes its original saved correction. -/
private theorem capTargetComparisons_original (start : GaugeStart) (quarter : Quadrant) :
    (capTargetComparisons start).get quarter =
      (capAreaBoundaryComparisons.get quarter).trans
        ((Congruence.coherentAdd_respects (capTargetOutputs quarter) (capTargetOutputs quarter)
          (capGaugeOutputs quarter) (CoherentNamed.Coherence.exact 0) (NamedEquivalent.refl _)
            ((capGaugeZeroComparisons start).get quarter)).trans
              (Add.coherentAdd_zero_right (capTargetOutputs quarter))) := by
  unfold capTargetComparisons
  exact DependentVector.ofFn_get _ quarter

/-- Construct the original cap comparisons from one adopted or freshly prepared first path and scan.

The same start is passed to the retained path, scan and reading columns, so
all four correction comparisons use the original selected cache family.
-/
private def prepareCapTargetComparisons (cached : Option GaugeStart := none) :=
  let start := prepareGaugeStart cached
  capTargetComparisons start

/-- Adopt the complete original arc-terminal observation at the same independent chord scan's initial phase. -/
private def gaugeQuarterInitial (quarter : Quadrant) (path : GaugeChord quarter)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :=
  (Realized.Canonical.terminals.get quarter).cast (cap_gauge_scan_incidence quarter path scan).1

/-- Adopt the complete original arc-initial observation at the same independent chord scan's terminal phase. -/
private def gaugeQuarterTerminal (quarter : Quadrant) (path : GaugeChord quarter)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :=
  (Realized.Canonical.initials.get quarter).cast (cap_gauge_scan_incidence quarter path scan).2.symm

/-- Both exact scanner-index views preserve their complete original normalized endpoint fold tuples. -/
private theorem gaugeQuarterAnchors_original (quarter : Quadrant) (path : GaugeChord quarter)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) :
    (gaugeQuarterInitial quarter path scan).fold = (Realized.Canonical.terminals.get quarter).fold ∧
      (gaugeQuarterTerminal quarter path scan).fold = (Realized.Canonical.initials.get quarter).fold :=
  ⟨Endpoint.Observation.cast_fold (cap_gauge_scan_incidence quarter path scan).1
    (Realized.Canonical.terminals.get quarter),
    Endpoint.Observation.cast_fold (cap_gauge_scan_incidence quarter path scan).2.symm
      (Realized.Canonical.initials.get quarter)⟩

/-- The same complete source Reading adopts both independently scanned endpoint observations by erased transport. -/
private def gaugeQuarterScanReading (start : GaugeStart) (quarter : Quadrant) (path : GaugeChord quarter)
    (scan : Comparison path.2.val.output.outputPrepared.edge (1 : Rational)) (source : GaugeQuarterReading quarter) :
    Endpoint.Reading gaugeObservation.output (gaugeQuarterInitial quarter path scan).fold.1
      (gaugeQuarterTerminal quarter path scan).fold.1 Realized.Canonical.canonicalFolds.1
        scan.traversal.crossings :=
  Eq.mpr (congrArg₂ (fun (first last : CoherentNamed × GeometricApproximation) =>
    Endpoint.Reading gaugeObservation.output first.1 last.1 Realized.Canonical.canonicalFolds.1
      scan.traversal.crossings) (gaugeQuarterAnchors_original quarter path scan).1
        (gaugeQuarterAnchors_original quarter path scan).2) ((gauge_quarter_reading start) quarter path scan source)

/-- The original reversed chords form the actual clockwise source-boundary order, starting with quarter zero. -/
private def gaugeChordWord : List Quadrant := [0, 3, 2, 1]

/-- Adjacent original reversed chords meet at their genuine same-chart source points. -/
private theorem gauge_chord_source_meeting (left right : Quadrant) (first : GaugeChord left)
    (last : GaugeChord right) (adjacent : Quadrant.next right = left) :
    first.1.chartPoint 1 = last.1.chartPoint 0 :=
  (gauge_source_endpoints left first).2.trans
    ((congrArg Quadrant.axis adjacent.symm).trans (gauge_source_endpoints right last).1.symm)

/-- The same retained frame-coordinate map identifies the actual adjacent quotient Gauge positions. -/
private theorem gauge_chord_position_meeting (left right : Quadrant) (first : GaugeChord left)
    (last : GaugeChord right) (adjacent : Quadrant.next right = left) :
    first.2.val.output.outputPrepared.position 1 1 = last.2.val.output.outputPrepared.position 1 0 := by
  have source := gauge_chord_source_meeting left right first last adjacent
  have beforeDomain := (gauge_chord_domains left first 1).1
  have afterDomain := (gauge_chord_domains right last 0).1
  have before := first.2.val.position 1 (gauge_chord_defined left 1) beforeDomain
  have after := last.2.val.position 0 (gauge_chord_defined right 0) afterDomain
  exact before.trans ((congrArg (fun point : Point Rational =>
    (⟨(change.coordinates.eval point).x, (change.coordinates.eval point).y⟩ : Pair Rational 1)) source).trans
      after.symm)

/-- The true original index incidence gives the same independently normalized chord endpoint directions. -/
private theorem gauge_chord_scan_meeting (left right : Quadrant) (first : GaugeChord left)
    (last : GaugeChord right) (before : Comparison first.2.val.output.outputPrepared.edge (1 : Rational))
    (after : Comparison last.2.val.output.outputPrepared.edge (1 : Rational))
    (adjacent : Quadrant.next right = left) :
    before.traversal.terminal.direction = after.traversal.initial.direction :=
  (gauge_quarter_terminal left first before).trans
    ((congrArg FramePath.axis adjacent.symm).trans
      ((gauge_axis_next right).trans (gauge_quarter_initial right last after).symm))

/-- The original four-chord boundary has all actual quotient Gauge endpoint incidences, including closure. -/
private theorem gauge_chord_word_positions (paths : GaugeChords) :
    (paths.get 0).2.val.output.outputPrepared.position 1 1 = (paths.get 3).2.val.output.outputPrepared.position 1 0 ∧
      (paths.get 3).2.val.output.outputPrepared.position 1 1 = (paths.get 2).2.val.output.outputPrepared.position 1 0 ∧
      (paths.get 2).2.val.output.outputPrepared.position 1 1 = (paths.get 1).2.val.output.outputPrepared.position 1 0 ∧
      (paths.get 1).2.val.output.outputPrepared.position 1 1 = (paths.get 0).2.val.output.outputPrepared.position 1 0 :=
  ⟨gauge_chord_position_meeting 0 3 (paths.get 0) (paths.get 3) (by decide),
    gauge_chord_position_meeting 3 2 (paths.get 3) (paths.get 2) (by decide),
    gauge_chord_position_meeting 2 1 (paths.get 2) (paths.get 1) (by decide),
    gauge_chord_position_meeting 1 0 (paths.get 1) (paths.get 0) (by decide)⟩

/-- The same actual clockwise source boundary gives a closed path of its four independent Gauge scans. -/
private theorem gauge_chord_word_path (paths : GaugeChords) (scans : GaugeScans paths) :
    PathEndpoints (fun quarter => (scans.get quarter).traversal.initial.direction)
      (fun quarter => (scans.get quarter).traversal.terminal.direction) gaugeChordWord
      (scans.get 0).traversal.initial.direction (scans.get 0).traversal.initial.direction := by
  let initial := fun quarter => (scans.get quarter).traversal.initial.direction
  let terminal := fun quarter => (scans.get quarter).traversal.terminal.direction
  have last : PathEndpoints initial terminal [1] (initial 1) (terminal 1) := .cons (.nil _)
  have second : PathEndpoints initial terminal [2, 1] (initial 2) (terminal 1) :=
    .cons (last.castStart
      (gauge_chord_scan_meeting 2 1 (paths.get 2) (paths.get 1) (scans.get 2) (scans.get 1) (by decide)).symm)
  have third : PathEndpoints initial terminal [3, 2, 1] (initial 3) (terminal 1) :=
    .cons (second.castStart
      (gauge_chord_scan_meeting 3 2 (paths.get 3) (paths.get 2) (scans.get 3) (scans.get 2) (by decide)).symm)
  have fourth : PathEndpoints initial terminal [0, 3, 2, 1] (initial 0) (terminal 1) :=
    .cons (third.castStart
      (gauge_chord_scan_meeting 0 3 (paths.get 0) (paths.get 3) (scans.get 0) (scans.get 3) (by decide)).symm)
  exact fourth.castFinish
    (gauge_chord_scan_meeting 1 0 (paths.get 1) (paths.get 0) (scans.get 1) (scans.get 0) (by decide))

/-- The original four independent chord scans have signed total two in their genuine boundary order. -/
private theorem gauge_chord_word_crossings (start : GaugeStart) (paths : GaugeChords) (scans : GaugeScans paths) :
    (gaugeChordWord.map (fun quarter => (scans.get quarter).traversal.crossings)).foldl Int.add 0 = 2 := by
  change (((0 + (scans.get 0).traversal.crossings) + (scans.get 3).traversal.crossings) +
    (scans.get 2).traversal.crossings) + (scans.get 1).traversal.crossings = 2
  rewrite [(gauge_quarter_crossings start) 0 (paths.get 0) (scans.get 0),
    (gauge_quarter_crossings start) 3 (paths.get 3) (scans.get 3),
    (gauge_quarter_crossings start) 2 (paths.get 2) (scans.get 2),
    (gauge_quarter_crossings start) 1 (paths.get 1) (scans.get 1)]
  decide

/-- The same closed four-chord Gauge path has raw index eight, exactly four times its independently scanned count.

This nonzero correction belongs to the chord boundary alone. It remains
distinct from each complete cap correction, whose original arc and return
chord have zero combined count. Neither statement asserts transported-W
closure or a global curvature/holonomy identity.
-/
private theorem gauge_chord_word_raw (start : GaugeStart) (paths : GaugeChords) (scans : GaugeScans paths) :
    (gaugeChordWord.map (fun quarter => (paths.get quarter).2.val.output.outputPrepared.edge.doubledWinding)).foldl
      Int.add 0 = 8 := by
  have original := Comparison.closed_sum_raw (fun quarter => scans.get quarter) gaugeChordWord
    (gauge_chord_word_path paths scans)
  exact original.trans ((congrArg (fun count : Int => 4 * count)
    ((gauge_chord_word_crossings start) paths scans)).trans (by decide))

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Data.Gaussian.Basic (one_mul mul_one mul_re mul_im)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)

/-- The actual rational length factor of the retained stereographic metric. -/
@[expose] public def capLengthScale : RationalFunction 2 :=
  RationalFunction.div (RationalFunction.constant 2) denominator

/-- The original positive stereographic denominator certifies the same length factor everywhere. -/
public theorem capLengthScale_defined (point : Point Rational) :
    capLengthScale.Defined (Point.environment point) :=
  RationalFunction.defined_div _ _ _ (RationalFunction.defined_constant _ _) (denominator_positive point).ne'

/-- The length factor reads the same original denominator without changing the density expression. -/
public theorem capLengthScale_eval (point : Point Rational) :
    capLengthScale.eval (Point.environment point) = 2 / denominator.eval (Point.environment point) := by
  dsimp only [capLengthScale]
  rewrite [RationalFunction.eval_div _ _ _ (denominator_defined point) (denominator_positive point).ne',
    RationalFunction.eval_constant]
  rfl

/-- The retained length factor is strictly positive at every original source point. -/
public theorem capLengthScale_positive (point : Point Rational) :
    0 < capLengthScale.eval (Point.environment point) := by
  rewrite [capLengthScale_eval]
  exact Field.div_pos_direct (by decide) (denominator_positive point)

/-- Its square is the actual original metric density, retaining both rational expression owners. -/
public theorem capLengthScale_square (point : Point Rational) :
    capLengthScale.eval (Point.environment point) ^ 2 = density.eval (Point.environment point) := by
  rewrite [capLengthScale_eval, denominator_eval, density_eval,
    Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  ring1

/-- Every original cap source curve keeps its own denominator domain on the whole rational parameter line. -/
public theorem cap_source_defined (quarter : Quadrant) (side : Fin 4) (time : Rational) :
    ((SideSources.capCurves quarter).get side).denominatorAt time ≠ 0 := by
  have cases : ∀ value : Fin 4, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  rcases cases side with rfl | rfl | rfl | rfl
  · change (SideSources.axes quarter).denominatorAt time ≠ 0
    rewrite [show SideSources.axes quarter = Line.segment (Sector.base quarter) (Sector.base quarter)
      from vectorOfFn_apply _ quarter]
    exact Line.segment_defined _ _ _
  · exact Cells.boundary_defined boundaries ⟨Cells.primaryFace quarter, 1⟩ time
  · change (SideSources.reversedChords quarter).denominatorAt time ≠ 0
    exact gauge_chord_defined quarter time
  · change (SideSources.axes quarter).denominatorAt time ≠ 0
    rewrite [show SideSources.axes quarter = Line.segment (Sector.base quarter) (Sector.base quarter)
      from vectorOfFn_apply _ quarter]
    exact Line.segment_defined _ _ _

/-- The two nonconstant cap occurrences retain their true signed initial connection coefficient. -/
@[expose] public def capFrozen (side : Fin 4) : Rational := if side.val = 1 then -2 else if side.val = 2 then 1 else 0

/-- A same-source preparation and physical multiplier retain the original cap curve and quotient differential.

The source programme and its admission remain the existing cap owners.
This tuple constructs a finite frozen step, whose connection residual is
not asserted to vanish.
-/
@[expose] public def CapStep (quarter : Quadrant) (side : Fin 4) : Type :=
  (prepared : { value : Prepared ((SideSources.capCurves quarter).get side) 0 1 //
    value.differential = (SideSources.capDifferentials quarter).get side }) ×
      Step.Values capLengthScale (prepared.val.rationalMap 0) 1 (capFrozen side) 0

/-- Adopt the complete original-source step before building any missing preparation or physical cache. -/
public def prepareCapStep (quarter : Quadrant) (side : Fin 4) (cached : Option (CapStep quarter side) := none) :
    CapStep quarter side :=
  match cached with
  | some retained => retained
  | none =>
    let prepared := Prepared.ofDifferential ((SideSources.capDifferentials quarter).get side) 0 1
    ⟨⟨prepared, Prepared.ofDifferential_differential _ _ _⟩,
      Step.Values.ofMap capLengthScale (prepared.rationalMap 0) 1 (capFrozen side) 0⟩

/-- A supplied complete cap step returns unchanged before either missing-cache factory is used. -/
private theorem prepareCapStep_some (quarter : Quadrant) (side : Fin 4) (cached : CapStep quarter side) :
    prepareCapStep quarter side (some cached) = cached := by rfl

/-- Every retained cap-step preparation preserves the exact old quotient derivative owner. -/
public theorem capStep_source (quarter : Quadrant) (side : Fin 4) (step : CapStep quarter side) :
    step.1.val.differential = (SideSources.capDifferentials quarter).get side := step.1.property

/-- The same source coordinate map has its genuine denominator domain without replacing the original curve. -/
public theorem capStep_map_defined (quarter : Quadrant) (side : Fin 4) (step : CapStep quarter side)
    (time : Rational) : (step.1.val.rationalMap 0).Defined (⟨time, 0⟩ : Point Rational) :=
  step.1.val.rationalMap_defined 0 _ (cap_source_defined quarter side time)

/-- The source map reads exactly the same original cap quotient point at the original time. -/
public theorem capStep_map_point (quarter : Quadrant) (side : Fin 4) (step : CapStep quarter side)
    (time : Rational) : (step.1.val.rationalMap 0).eval (⟨time, 0⟩ : Point Rational) =
      step.1.val.chartPoint time :=
  step.1.val.rationalMap_eval 0 _ (cap_source_defined quarter side time)

/-- The cached physical multiplier retains its actual original-source metric ratio and Cayley rotation. -/
public theorem capStep_point (quarter : Quadrant) (side : Fin 4) (step : CapStep quarter side)
    (time : Rational) : step.2.curve.point time =
      (⟨1 / capLengthScale.eval (Point.environment (step.1.val.chartPoint time)), 0⟩ : Canonical) *
        (Step.rotation (capFrozen side) 0).point time := by
  have actual := step.2.point time (capStep_map_defined quarter side step time)
    (capLengthScale_defined _) (capLengthScale_positive _).ne'
  rewrite [capStep_map_point quarter side step time] at actual
  exact actual

/-- The finite multiplier preserves the same actual sphere metric quadrance at every original cap point. -/
private theorem capStep_metric (quarter : Quadrant) (side : Fin 4) (step : CapStep quarter side)
    (time : Rational) : density.eval (Point.environment (step.1.val.chartPoint time)) *
      (step.2.curve.point time).normSq = 1 := by
  have actual := step.2.quadrance time (capStep_map_defined quarter side step time)
    (capLengthScale_defined _) (capLengthScale_positive _).ne'
  rewrite [capStep_map_point quarter side step time, capLengthScale_square] at actual
  exact actual

/-- The genuine original cap arc has squared radius one at every retained physical time. -/
public theorem capStep_arc_radius (quarter : Quadrant) (step : CapStep quarter 1) (time : Rational) :
    radiusSquared.eval (Point.environment (step.1.val.chartPoint time)) = 1 := by
  change radiusSquared.eval (Point.environment
    (boundaries.point (Cells.quadrant (Cells.primaryFace quarter)) 1 time)) = 1
  rewrite [Cells.quadrant_primary]
  exact boundaries.arc_radius quarter time

/-- The same original descending chord reads its true rotated affine source position. -/
public theorem capStep_chord_position (quarter : Quadrant) (step : CapStep quarter 2) (time : Rational) :
    step.1.val.chartPoint time = Quadrant.rotate quarter (⟨time, 1 - time⟩ : Point Rational) := by
  have reflected := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational))
    (SideSources.reversed_point quarter time)
  have source := reflected.trans (chord_point quarter (1 - time))
  rewrite [Sector.Triangle.parameterize_readback] at source
  exact source.trans (congrArg (Quadrant.rotate quarter)
    (Point.ext (by change 1 - (1 - time) = time; ring1) rfl))

/-- Both original descending chord endpoints have the actual unit-radius metric scale. -/
private theorem capStep_chord_endpoint_radius (quarter : Quadrant) (step : CapStep quarter 2) :
    radiusSquared.eval (Point.environment (step.1.val.chartPoint 0)) = 1 ∧
      radiusSquared.eval (Point.environment (step.1.val.chartPoint 1)) = 1 := by
  constructor
  all_goals
    rewrite [radiusSquared_eval, capStep_chord_position,
      Quadrant.rotate_radius]
    decide

/-- An actual unit-radius source point removes only its proved metric normalizer from the retained W value. -/
public theorem capStep_point_unit (quarter : Quadrant) (side : Fin 4) (step : CapStep quarter side)
    (time : Rational) (unit : radiusSquared.eval (Point.environment (step.1.val.chartPoint time)) = 1) :
    step.2.curve.point time = (Step.rotation (capFrozen side) 0).point time := by
  have denominatorValue : denominator.eval (Point.environment (step.1.val.chartPoint time)) = 2 := by
    have radius := radiusSquared_eval (step.1.val.chartPoint time)
    rewrite [unit] at radius
    have scalar (x y : Rational) (original : 1 = x * x + y * y) : 1 + x * x + y * y = 2 :=
      (show 1 + x * x + y * y = 1 + (x * x + y * y) by ring1).trans
        ((congrArg (fun value : Rational => 1 + value) original.symm).trans (by decide))
    exact (denominator_eval _).trans (scalar _ _ radius)
  have factor : capLengthScale.eval (Point.environment (step.1.val.chartPoint time)) = 1 := by
    rewrite [capLengthScale_eval, denominatorValue]
    decide
  rewrite [capStep_point, factor, show (⟨1 / (1 : Rational), 0⟩ : Canonical) = 1 by decide,
    one_mul]
  rfl

/-- The actual finite arc multiplier starts at its original identity vector. -/
private theorem capStep_arc_initial (quarter : Quadrant) (step : CapStep quarter 1) :
    step.2.curve.point 0 = 1 :=
  (capStep_point_unit quarter 1 step 0 (capStep_arc_radius quarter step 0)).trans
    (Step.rotation_initial _ _)

/-- The actual finite descending multiplier starts at its original identity vector. -/
private theorem capStep_chord_initial (quarter : Quadrant) (step : CapStep quarter 2) :
    step.2.curve.point 0 = 1 :=
  (capStep_point_unit quarter 2 step 0 (capStep_chord_endpoint_radius quarter step).1).trans
    (Step.rotation_initial _ _)

/-- The retained signed arc coefficient gives its actual finite quarter-turn terminal value. -/
public theorem capStep_arc_terminal (quarter : Quadrant) (step : CapStep quarter 1) :
    step.2.curve.point 1 = (⟨0, 1⟩ : Canonical) := by
  have actual := capStep_point_unit quarter 1 step 1 (capStep_arc_radius quarter step 1)
  have argument : -capFrozen 1 * ((1 : Rational) - 0) / 2 = 1 := by decide
  have position := (Step.rotation_point (capFrozen 1) 0 1).trans
    (congrArg (Circle.circle 1).point argument)
  have coordinates := Circle.circle_one_coordinates 1
  have closed : (Circle.circle 1).point 1 = (⟨0, 1⟩ : Canonical) := by
    apply Canonical.ext
    · exact coordinates.1.trans (by decide)
    · exact coordinates.2.trans (by decide)
  exact actual.trans (position.trans closed)

/-- The genuine descending frozen coefficient retains its nontrivial finite Cayley endpoint. -/
private theorem capStep_chord_terminal (quarter : Quadrant) (step : CapStep quarter 2) :
    step.2.curve.point 1 = (⟨3 / 5, -4 / 5⟩ : Canonical) := by
  have actual := capStep_point_unit quarter 2 step 1 (capStep_chord_endpoint_radius quarter step).2
  have argument : -capFrozen 2 * ((1 : Rational) - 0) / 2 = -1 / 2 := by decide
  have position := (Step.rotation_point (capFrozen 2) 0 1).trans
    (congrArg (Circle.circle 1).point argument)
  have coordinates := Circle.circle_one_coordinates (-1 / 2)
  have closed : (Circle.circle 1).point (-1 / 2) = (⟨3 / 5, -4 / 5⟩ : Canonical) := by
    apply Canonical.ext
    · exact coordinates.1.trans (by decide)
    · exact coordinates.2.trans (by decide)
  exact actual.trans (position.trans closed)

/-- The two actual original-source steps and one missing chronological image curve retain their genuine caches. -/
public structure CapContinuation (quarter : Quadrant) : Type where
  /-- The retained cap arc step cache. -/
  arc : CapStep quarter 1
  /-- The retained descending chord step cache. -/
  chord : CapStep quarter 2
  /-- The chronologically continued curve obtained by scaling the descending curve by the arc terminal value. -/
  continued : RationalCurve
  /-- The continued curve equals the scaled descending multiplier curve. -/
  continued_eq : continued = chord.2.curve.scale (arc.2.curve.point 1)
  /-- The retained formal differential of the continued curve. -/
  differential : Differential continued

/-- Adopt a whole continuation and supplied steps before constructing the missing scaled curve and jet. -/
public def prepareCapContinuation (quarter : Quadrant) (cached : Option (CapContinuation quarter) := none)
    (arc : Option (CapStep quarter 1) := none) (chord : Option (CapStep quarter 2) := none) :
    CapContinuation quarter :=
  match cached with
  | some retained => retained
  | none =>
    let arc := prepareCapStep quarter 1 arc
    let chord := prepareCapStep quarter 2 chord
    let continued := chord.2.curve.scale (arc.2.curve.point 1)
    ⟨arc, chord, continued, rfl, Differential.ofCurve continued⟩

/-- Whole-cache adoption preserves the original continuation before any per-source callback or factory. -/
private theorem prepareCapContinuation_some (quarter : Quadrant) (cached : CapContinuation quarter)
    (arc : Option (CapStep quarter 1)) (chord : Option (CapStep quarter 2)) :
    prepareCapContinuation quarter (some cached) arc chord = cached := by rfl

/-- Chronological continuation uses exactly the retained arc endpoint and the same descending multiplier curve. -/
public theorem capContinuation_point (quarter : Quadrant) (cached : CapContinuation quarter) (time : Rational) :
    cached.continued.point time = cached.arc.2.curve.point 1 * cached.chord.2.curve.point time := by
  rewrite [cached.continued_eq]
  exact RationalCurve.scale_point _ _ _

/-- The continuing W field genuinely meets the arc W field at the original cap seam. -/
public theorem capContinuation_meeting (quarter : Quadrant) (cached : CapContinuation quarter) :
    cached.continued.point 0 = cached.arc.2.curve.point 1 := by
  rewrite [capContinuation_point, capStep_chord_initial, mul_one]
  rfl

/-- The continued finite field retains its true open terminal product, rather than inheriting source-point closure. -/
public theorem capContinuation_terminal (quarter : Quadrant) (cached : CapContinuation quarter) :
    cached.continued.point 1 = (⟨4 / 5, 3 / 5⟩ : Canonical) := by
  rewrite [capContinuation_point, capStep_arc_terminal, capStep_chord_terminal]
  apply Canonical.ext <;> decide

/-- The same actual finite field is open even though the original cap source boundary closes. -/
private theorem capContinuation_open (quarter : Quadrant) (cached : CapContinuation quarter) :
    cached.continued.point 1 ≠ cached.arc.2.curve.point 0 := by
  rewrite [capContinuation_terminal, capStep_arc_initial]
  intro same
  have imaginary := congrArg Canonical.im same
  exact (by decide : (3 / 5 : Rational) ≠ 0) imaginary

/-- The unchanged original arc differential gives its actual signed physical connection coefficient. -/
public theorem cap_arc_connection (quarter : Quadrant) (time : Rational) :
    RationalForm.coefficient scaled.forms ((SideSources.capCurves quarter).get 1)
      ((SideSources.capDifferentials quarter).get 1) time =
        (⟨-(2 / (1 + time ^ 2)), 0⟩ : Canonical) := by
  apply Canonical.ext
  · change Faces.connectionValue ⟨Cells.primaryFace quarter, 1⟩ time = -(2 / (1 + time ^ 2))
    exact Faces.arc_value _ time
  · rfl

/-- The unchanged original descending differential gives its actual positive physical connection coefficient. -/
public theorem cap_chord_connection (quarter : Quadrant) (time : Rational) :
    RationalForm.coefficient scaled.forms ((SideSources.capCurves quarter).get 2)
      ((SideSources.capDifferentials quarter).get 2) time =
        (⟨1 / (1 - time + time * time), 0⟩ : Canonical) :=
  SideSources.reversed_coefficient quarter time

/-- The arc multiplier freezes exactly the same original physical connection coefficient at its original start. -/
private theorem cap_arc_frozen_original (quarter : Quadrant) : capFrozen 1 =
    (RationalForm.coefficient scaled.forms ((SideSources.capCurves quarter).get 1)
      ((SideSources.capDifferentials quarter).get 1) 0).re := by
  have actual := congrArg Canonical.re (cap_arc_connection quarter 0)
  exact (by decide : capFrozen 1 = -(2 / (1 + (0 : Rational) ^ 2))).trans actual.symm

/-- The descending multiplier freezes exactly its own original physical connection coefficient at the same start. -/
private theorem cap_chord_frozen_original (quarter : Quadrant) : capFrozen 2 =
    (RationalForm.coefficient scaled.forms ((SideSources.capCurves quarter).get 2)
      ((SideSources.capDifferentials quarter).get 2) 0).re := by
  have actual := congrArg Canonical.re (cap_chord_connection quarter 0)
  exact (by decide : capFrozen 2 = 1 / (1 - (0 : Rational) + 0 * 0)).trans actual.symm

/-- The actual finite frozen generator differs from the genuine descending connection at the retained midpoint.

This is the signed scalar discrepancy, before assigning a field residual
or a payment. It does not assert a parallel equation or an obstruction to
all rational representations.
-/
public theorem cap_chord_generator_discrepancy (quarter : Quadrant) :
    (RationalForm.coefficient scaled.forms ((SideSources.capCurves quarter).get 2)
      ((SideSources.capDifferentials quarter).get 2) (1 / 2)).re -
        capFrozen 2 / ((-capFrozen 2 * ((1 / 2 : Rational) - 0) / 2) ^ 2 + 1) = 20 / 51 := by
  have actual := congrArg Canonical.re (cap_chord_connection quarter (1 / 2))
  have scalar : (1 / (1 - (1 / 2 : Rational) + (1 / 2) * (1 / 2))) -
      capFrozen 2 / ((-capFrozen 2 * ((1 / 2 : Rational) - 0) / 2) ^ 2 + 1) = 20 / 51 := by
    have first : 1 - (1 / 2 : Rational) + (1 / 2) * (1 / 2) = 3 / 4 := by decide
    have frozen : capFrozen 2 = 1 := by decide
    have parameter : -1 * ((1 / 2 : Rational) - 0) / 2 = -1 / 4 := by decide
    have last : (-1 / 4 : Rational) ^ 2 + 1 = 17 / 16 := by decide
    rewrite [first, frozen, parameter, last]
    have left : (1 : Rational) / (3 / 4) = 4 / 3 := by decide
    have right : (1 : Rational) / (17 / 16) = 16 / 17 := by decide
    rewrite [left, right]
    have denominator : (51 : Rational) = 3 * 17 := by ring1
    have cancelThree := Fraction.Field.mul_inv_cancel (3 : Rational) (by decide)
    have cancelSeventeen := Fraction.Field.mul_inv_cancel (17 : Rational) (by decide)
    have finish (x y : Rational) (three : 3 * x = 1) (seventeen : 17 * y = 1) :
        4 * x - 16 * y = 20 * (x * y) := by
      calc
        _ = 4 * x * (17 * y) - 16 * y * (3 * x) := by rewrite [three, seventeen]; ring1
        _ = _ := by ring1
    rewrite [denominator, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
    exact finish _ _ cancelThree cancelSeventeen
  exact (congrArg (fun coefficient : Rational => coefficient -
    capFrozen 2 / ((-capFrozen 2 * ((1 / 2 : Rational) - 0) / 2) ^ 2 + 1)) actual).trans scalar

/-- Every supplied finite multiplier keeps its actual original quotient domain, independently of source closure. -/
public theorem capStep_defined (quarter : Quadrant) (side : Fin 4) (step : CapStep quarter side)
    (time : Rational) : step.2.curve.denominatorAt time ≠ 0 :=
  step.2.defined time (capStep_map_defined quarter side step time)
    (capLengthScale_defined _) (capLengthScale_positive _).ne'

/-- The continuing W quotient retains the same descending multiplier domain under its actual constant prefix. -/
public theorem capContinuation_defined (quarter : Quadrant) (cached : CapContinuation quarter) (time : Rational) :
    cached.continued.denominatorAt time ≠ 0 := by
  rewrite [cached.continued_eq]
  exact RationalCurve.scale_defined _ _ time (capStep_defined quarter 2 cached.chord time)

/-- The continuation's saved quotient jet is the same original descending jet multiplied by its retained prefix. -/
public theorem capContinuation_tangent (quarter : Quadrant) (cached : CapContinuation quarter) (time : Rational) :
    cached.differential.tangent time = cached.arc.2.curve.point 1 * cached.chord.2.differential.tangent time := by
  have actual := cached.chord.2.differential.tangent_scale (cached.arc.2.curve.point 1)
    (cached.differential.cast cached.continued_eq) time
  rewrite [Differential.cast_tangent] at actual
  exact actual

/-- The actual continued W field keeps unit sphere quadrance at the same descending source point. -/
private theorem capContinuation_metric (quarter : Quadrant) (cached : CapContinuation quarter) (time : Rational) :
    density.eval (Point.environment (cached.chord.1.val.chartPoint time)) *
      (cached.continued.point time).normSq = 1 := by
  have normProduct (first second : Canonical) : (first * second).normSq = first.normSq * second.normSq := by
    dsimp only [Canonical.normSq]
    simp only [mul_re, mul_im]
    ring1
  have firstNorm : (cached.arc.2.curve.point 1).normSq = 1 := by
    rewrite [capStep_arc_terminal]
    decide
  have actual := capStep_metric quarter 2 cached.chord time
  rewrite [capContinuation_point, normProduct, firstNorm]
  exact (show density.eval (Point.environment (cached.chord.1.val.chartPoint time)) *
      (1 * (cached.chord.2.curve.point time).normSq) =
    density.eval (Point.environment (cached.chord.1.val.chartPoint time)) *
      (cached.chord.2.curve.point time).normSq by ring1).trans actual

/-- The continuation is nonzero on its actual source metric domain without an endpoint or output premise. -/
private theorem capContinuation_nonzero (quarter : Quadrant) (cached : CapContinuation quarter) (time : Rational) :
    cached.continued.point time ≠ 0 := by
  intro zero
  have actual := capContinuation_metric quarter cached time
  have zeroNorm : (cached.continued.point time).normSq = 0 :=
    (congrArg Canonical.normSq zero).trans (by decide)
  rewrite [zeroNorm] at actual
  have scalar : density.eval (Point.environment (cached.chord.1.val.chartPoint time)) * 0 = 0 := by
    ring1
  exact (by decide : (0 : Rational) ≠ 1) (scalar.symm.trans actual)

/-- The optional-cache constructor retains its complete exact original two-step and continuation factory. -/
private theorem prepareCapContinuation_original (quarter : Quadrant)
    (cached : Option (CapContinuation quarter)) (arc : Option (CapStep quarter 1))
    (chord : Option (CapStep quarter 2)) : prepareCapContinuation quarter cached arc chord =
    match cached with
    | some retained => retained
    | none =>
      let arc := prepareCapStep quarter 1 arc
      let chord := prepareCapStep quarter 2 chord
      let continued := chord.2.curve.scale (arc.2.curve.point 1)
      ⟨arc, chord, continued, rfl, Differential.ofCurve continued⟩ := by rfl

/-- The actual original sphere Gram form reads its retained density times the same coordinate quadrance. -/
public theorem capMetric_quadrance (point : Point Rational) (vector : Canonical) :
    (metric.formAt point).quadrance ⟨vector.re, vector.im⟩ =
      density.eval (Point.environment point) * vector.normSq := by
  dsimp only [metric, Metric.Field.formAt,
    Metric.Gram.quadrance, Metric.Gram.pairing,
    Metric.Gram.ofCoefficients, Metric.Gram.ofMatrix]
  rewrite [RationalFunction.eval_constant]
  dsimp only [Canonical.normSq]
  ring1

/-- The continued W field preserves the same original metric form on its genuine descending source curve. -/
private theorem capContinuation_quadrance (quarter : Quadrant) (cached : CapContinuation quarter)
    (time : Rational) : (metric.formAt (cached.chord.1.val.chartPoint time)).quadrance
      ⟨(cached.continued.point time).re, (cached.continued.point time).im⟩ = 1 :=
  (capMetric_quadrance _ _).trans (capContinuation_metric quarter cached time)

/-- One genuine first-cap realization retains its original arc, descending source and both physical caches once. -/
@[expose] public def firstCapTransport : CapContinuation 0 := prepareCapContinuation 0

/-- The actual retained first-cap realization has the same proved open finite endpoint. -/
private theorem firstCapTransport_terminal : firstCapTransport.continued.point 1 =
    (⟨4 / 5, 3 / 5⟩ : Canonical) :=
  capContinuation_terminal 0 firstCapTransport

/-- The step constructor preserves the entire missing-cache factory with its original source differential. -/
private theorem prepareCapStep_original (quarter : Quadrant) (side : Fin 4)
    (cached : Option (CapStep quarter side)) : prepareCapStep quarter side cached =
    match cached with
    | some retained => retained
    | none =>
      let prepared := Prepared.ofDifferential ((SideSources.capDifferentials quarter).get side) 0 1
      ⟨⟨prepared, Prepared.ofDifferential_differential _ _ _⟩,
        Step.Values.ofMap capLengthScale (prepared.rationalMap 0) 1 (capFrozen side) 0⟩ := by rfl

/-- Supplied arc and descending caches remain the complete original pair inside a newly continued field. -/
private theorem prepareCapContinuation_steps (quarter : Quadrant) (arc : CapStep quarter 1)
    (chord : CapStep quarter 2) :
    (prepareCapContinuation quarter none (some arc) (some chord)).arc = arc ∧
      (prepareCapContinuation quarter none (some arc) (some chord)).chord = chord := ⟨rfl, rfl⟩

/-- The original cap arc preparation reads the same source position as its retained sector boundary. -/
private theorem capStep_arc_position (quarter : Quadrant) (step : CapStep quarter 1) (time : Rational) :
    step.1.val.chartPoint time = boundaries.point quarter 1 time := by
  change boundaries.point (Cells.quadrant (Cells.primaryFace quarter)) 1 time = _
  rewrite [Cells.quadrant_primary]
  rfl

/-- The same original descending chord joins the true terminal and initial axes of its cap arc. -/
private theorem capStep_chord_endpoints (quarter : Quadrant) (step : CapStep quarter 2) :
    step.1.val.chartPoint 0 = Quadrant.axis (Quadrant.next quarter) ∧
      step.1.val.chartPoint 1 = Quadrant.axis quarter := by
  constructor
  · exact (capStep_chord_position quarter step 0).trans
      ((congrArg (Quadrant.rotate quarter)
        (Point.ext (by decide : (0 : Rational) = 0) (by decide : (1 : Rational) - 0 = 1))).trans
          (Quadrant.next_axis quarter).symm)
  · exact (capStep_chord_position quarter step 1).trans
      (congrArg (Quadrant.rotate quarter)
        (Point.ext (by decide : (1 : Rational) = 1) (by decide : (1 : Rational) - 1 = 0)))

/-- The retained source curves genuinely meet and close while their constructed finite W field remains open.

Both original source point owners are retained. The seam and base equalities
come from their actual cap/sector endpoint laws, independently of the W
multiplier product, source programmes and Gauge correction.
-/
private theorem capContinuation_source_incidence (quarter : Quadrant) (cached : CapContinuation quarter) :
    cached.arc.1.val.chartPoint 1 = cached.chord.1.val.chartPoint 0 ∧
      cached.chord.1.val.chartPoint 1 = cached.arc.1.val.chartPoint 0 :=
  ⟨(capStep_arc_position quarter cached.arc 1).trans
      ((boundaries.arc_endpoints quarter).2.trans (capStep_chord_endpoints quarter cached.chord).1.symm),
    (capStep_chord_endpoints quarter cached.chord).2.trans
      ((boundaries.arc_endpoints quarter).1.symm.trans (capStep_arc_position quarter cached.arc 0).symm)⟩

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources
