module
public import Purelib.Approximation.Matrix.Operational.Named

import Purelib.Examples.Geometry.Sphere.FrameSources.ChordPrograms
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.Integration.Partition.Affine
import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.Polynomial.Ascending.Rational.Secant
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.RationalFunctions.Ascending.Rational.Bounds
import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path.Refinement
import Purelib.Algebra.Field.ExplicitField
import Purelib.Polynomial.Dense.Basic
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quadratic
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Turning
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Conformal
import Purelib.Geometry.Plane.Metric.Connection.Transport.Step
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Topology.Chain.PathBoundary
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Geometry.Plane.Sector.Splitting

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Data.Gaussian.Cast
import Purelib.Geometry.Plane.RationalForm.Curve
import Purelib.Integration.Program.Gaussian.Scale
import Purelib.Geometry.Plane.Point.Determinant

import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Integration.Program.Comparison
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Algebra.Quadratic.Pair.Norm
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Geometry.Plane.Metric.Field
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.List.Map
import Purelib.Data.Vector.Dependent
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Bounds.Horner
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization.Chain
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Fold
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Polynomial.Dense.Derivative
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.Path
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.RationalFunctions.Curve.Scale
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Geometry.Plane.RationalForm
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.RationalFunctions.Curve.Turning.Clearance
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.RationalFunctions.Ascending.Rational.Evaluation
import Purelib.Geometry.Surfaces.Atlas

import Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Transport
import Purelib.Examples.Geometry.Sphere.Reference.Seams.Jets

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Reference Curved Curvature Cap on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data
open Purelib.Data.Rat hiding Interval
open Purelib.Data.Rat.Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration.Partition (Interval)
open Purelib.Integration.Partition.Uniform

/-- The same real quadratic has its positive whole-axis lower bound from its exact square completion. -/
private theorem cap_quadratic_floor (time : Rational) : (3 / 4 : Rational) ≤ 1 - time + time * time := by
  have coefficient (time half base : Rational) (linear : half + half = 1) (constant : base + half * half = 1) :
      base + (time - half) ^ 2 = 1 - time + time * time := by
    calc
      _ = (base + half * half) - time * (half + half) + time * time := by ring1
      _ = _ := by rewrite [constant, linear]; ring1
  have nonnegative := Arithmetic.sq_nonneg_direct (time - 1 / 2)
  exact ((show (3 / 4 : Rational) = 3 / 4 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (3 / 4)) nonnegative)).trans_eq
      (coefficient time (1 / 2) (3 / 4) (by decide) (by decide))

/-- The exact original constant numerator retains its scalar Horner reading. -/
private theorem cap_numerator_reading (expression : RationalPolynomial)
    (original : expression.numerator = (⟨[1]⟩ : CoefficientPolynomial)) (time : Rational) :
    GaussianEvaluation.eval expression.numerator (Gaussian.Cast.Path.ofCoordinate time) = (1 : Canonical) := by
  rewrite [original]
  change Gaussian.Scale.scale 1 (1 : Canonical) + Gaussian.Cast.Path.ofCoordinate time * 0 = 1
  apply Canonical.ext
  all_goals
    simp only [Gaussian.Scale.scale_re, Gaussian.Scale.scale_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.one_re, Gaussian.Basic.one_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im]
    ring1

/-- The same descending-chord denominator table retains its actual real Horner value. -/
private theorem cap_denominator_reading (expression : RationalPolynomial)
    (original : expression.denominator = (⟨[1, -1, 1]⟩ : CoefficientPolynomial)) (time : Rational) :
    GaussianEvaluation.eval expression.denominator (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨1 - time + time * time, 0⟩ : Canonical) := by
  rewrite [original]
  change Gaussian.Scale.scale 1 (1 : Canonical) + Gaussian.Cast.Path.ofCoordinate time *
    (Gaussian.Scale.scale (-1) 1 + Gaussian.Cast.Path.ofCoordinate time *
      (Gaussian.Scale.scale 1 1 + Gaussian.Cast.Path.ofCoordinate time * 0)) = _
  apply Canonical.ext
  all_goals
    simp only [Gaussian.Scale.scale_re, Gaussian.Scale.scale_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.one_re, Gaussian.Basic.one_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1

/-- The actual displayed denominator has a positive squared floor, before any quotient cancellation. -/
private theorem cap_denominator_floor (expression : RationalPolynomial)
    (original : expression.denominator = (⟨[1, -1, 1]⟩ : CoefficientPolynomial)) (time : Rational) :
    (9 / 16 : Rational) ≤
      (GaussianEvaluation.eval expression.denominator (Gaussian.Cast.Path.ofCoordinate time)).normSq := by
  have lower := cap_quadratic_floor time
  have nonnegative : (0 : Rational) ≤ 1 - time + time * time :=
    (show (0 : Rational) ≤ 3 / 4 by decide).trans lower
  have squared := Arithmetic.mul_le_mul_direct lower lower
    (show (0 : Rational) ≤ 3 / 4 by decide) nonnegative
  rewrite [cap_denominator_reading expression original]
  change (9 / 16 : Rational) ≤ (1 - time + time * time) * (1 - time + time * time) + 0 * 0
  exact (show (9 / 16 : Rational) = (3 / 4) * (3 / 4) by decide).trans_le
    (squared.trans_eq (by ring1))

/-- The same finite quotient has its actual whole-axis denominator domain. -/
private theorem cap_expression_defined (expression : RationalPolynomial)
    (original : expression.denominator = (⟨[1, -1, 1]⟩ : CoefficientPolynomial)) (time : Rational) :
    expression.Defined (Gaussian.Cast.Path.ofCoordinate time) := by
  intro zero
  have norm := congrArg Canonical.normSq zero
  have floor := cap_denominator_floor expression original time
  rewrite [norm] at floor
  change (9 / 16 : Rational) ≤ 0 at floor
  exact (by decide : ¬ (9 / 16 : Rational) ≤ 0) floor

/-- The same original constant numerator has zero finite divided difference. -/
private theorem cap_numerator_kernel (expression : RationalPolynomial)
    (original : expression.numerator = (⟨[1]⟩ : CoefficientPolynomial)) (first second : Canonical) :
    Secant.polynomialKernel expression.numerator first second = 0 := by
  rewrite [original]
  dsimp only [Secant.polynomialKernel]
  rewrite [Secant.coefficientsKernel_cons, Secant.coefficientsKernel_nil,
    GaussianEvaluation.evalCoefficients_nil]
  ring1

/-- The original quadratic table has its genuine two-point finite divided difference. -/
private theorem cap_denominator_kernel (expression : RationalPolynomial)
    (original : expression.denominator = (⟨[1, -1, 1]⟩ : CoefficientPolynomial)) (first second : Rational) :
    Secant.polynomialKernel expression.denominator (Gaussian.Cast.Path.ofCoordinate first)
      (Gaussian.Cast.Path.ofCoordinate second) = (⟨first + second - 1, 0⟩ : Canonical) := by
  rewrite [original]
  dsimp only [Secant.polynomialKernel]
  repeat first
    | rewrite [Secant.coefficientsKernel_cons]
    | rewrite [Secant.coefficientsKernel_nil]
    | rewrite [GaussianEvaluation.evalCoefficients_cons]
    | rewrite [GaussianEvaluation.evalCoefficients_nil]
  apply Canonical.ext
  all_goals
    simp only [Gaussian.Scale.scale_re, Gaussian.Scale.scale_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.one_re, Gaussian.Basic.one_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1

/-- Two actual unit times bound the same quotient's finite secant numerator. -/
private theorem cap_secant_square (first second : Rational) (firstLower : 0 ≤ first) (firstUpper : first ≤ 1)
    (secondLower : 0 ≤ second) (secondUpper : second ≤ 1) : (1 - first - second) ^ 2 ≤ 1 := by
  have lower : 0 ≤ first + second := (show (0 : Rational) = 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct firstLower secondLower)
  have upper : first + second ≤ 2 :=
    (Arithmetic.add_le_add_direct firstUpper secondUpper).trans_eq (by ring1)
  have complement : 0 ≤ 2 - first - second :=
    (Arithmetic.sub_nonneg_direct upper).trans_eq (by ring1)
  have product := Arithmetic.mul_nonneg_direct lower complement
  exact Arithmetic.le_of_sub_nonneg_direct (product.trans_eq (by ring1))

/-- Original denominator and numerator tables supply the true coefficient's finite whole-unit value payment. -/
private theorem cap_expression_value_bounds (expression : RationalPolynomial)
    (numerator : expression.numerator = (⟨[1]⟩ : CoefficientPolynomial))
    (denominator : expression.denominator = (⟨[1, -1, 1]⟩ : CoefficientPolynomial)) (time : Rational) :
    expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate time) (9 / 16) 1 := by
  refine ⟨by decide, cap_denominator_floor expression denominator time, ?_⟩
  rewrite [cap_numerator_reading expression numerator]
  change (1 : Rational) ≤ 1
  exact Fraction.Order.Basic.le_refl _

/-- Original two-point Horner and divided-difference readings supply the true whole-unit secant payment. -/
private theorem cap_expression_secant_bounds (expression : RationalPolynomial)
    (numerator : expression.numerator = (⟨[1]⟩ : CoefficientPolynomial))
    (denominator : expression.denominator = (⟨[1, -1, 1]⟩ : CoefficientPolynomial))
    (first second : Rational) (firstLower : 0 ≤ first) (firstUpper : first ≤ 1)
    (secondLower : 0 ≤ second) (secondUpper : second ≤ 1) :
    expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate first) (Gaussian.Cast.Path.ofCoordinate second)
      (9 / 16) 1 := by
  refine ⟨by decide, cap_denominator_floor expression denominator first,
    cap_denominator_floor expression denominator second, ?_⟩
  rewrite [cap_numerator_kernel expression numerator, cap_numerator_reading expression numerator,
    cap_denominator_kernel expression denominator, Gaussian.Basic.zero_mul, Gaussian.Basic.one_mul]
  have bound := cap_secant_square first second firstLower firstUpper secondLower secondUpper
  exact (show ((0 : Canonical) - ⟨first + second - 1, 0⟩).normSq = (1 - first - second) ^ 2 by
    change (0 - (first + second - 1)) * (0 - (first + second - 1)) + (0 - 0) * (0 - 0) = _
    ring1).trans_le bound

/-- The original coefficient quotient retains its actual real value on its genuinely certified domain. -/
private theorem cap_expression_value (expression : RationalPolynomial)
    (numerator : expression.numerator = (⟨[1]⟩ : CoefficientPolynomial))
    (denominator : expression.denominator = (⟨[1, -1, 1]⟩ : CoefficientPolynomial)) (time : Rational) :
    expression.eval (Gaussian.Cast.Path.ofCoordinate time) = (⟨1 / (1 - time + time * time), 0⟩ : Canonical) := by
  have positive : 0 < 1 - time + time * time :=
    (show (0 : Rational) < 3 / 4 by decide).trans_le (cap_quadratic_floor time)
  change GaussianEvaluation.eval expression.numerator (Gaussian.Cast.Path.ofCoordinate time) /
    GaussianEvaluation.eval expression.denominator (Gaussian.Cast.Path.ofCoordinate time) = _
  rewrite [cap_numerator_reading expression numerator, cap_denominator_reading expression denominator]
  exact (Gaussian.RationalEmbedding.coordinate_div 1 (1 - time + time * time) positive.ne').symm

/-- Original physical domains and the displayed coefficient tables assemble the existing whole-unit bound contract. -/
private theorem cap_expression_unitBounds
    (scale : RationalFunction 2)
    (map : RationalMap) (expression : RationalPolynomial)
    (numerator : expression.numerator = (⟨[1]⟩ : CoefficientPolynomial))
    (denominator : expression.denominator = (⟨[1, -1, 1]⟩ : CoefficientPolynomial))
    (domain : ∀ time, 0 ≤ time → time ≤ 1 →
      Step.Domain scale map time) :
    Word.UnitBounds scale map expression (9 / 16) 1 1 :=
  ⟨by decide, by decide, by decide, domain,
    fun first second firstLower firstUpper secondLower secondUpper =>
      cap_expression_secant_bounds expression numerator denominator first second firstLower firstUpper
        secondLower secondUpper,
    fun time _ _ => cap_expression_value_bounds expression numerator denominator time⟩

/-- The original cap-map cache and its horizontal quotient retain their genuine formal derivative.

The original prepared source remains the parent. The map carries its exact
factory equation; the horizontal curve and its own Differential retain
their actual nominal owners, without identifying them with the old curve.
-/
private structure CapWordSource {quarter : Quadrant} (step : CapStep quarter 2) where
  /-- The retained source coordinate rational map. -/
  coordinates : RationalMap
  /-- The retained map equals the prepared step's coordinate map. -/
  coordinates_eq : coordinates = step.1.val.rationalMap 0
  /-- The horizontal curve restriction of the retained coordinate map. -/
  horizontal : RationalMap.Horizontal coordinates 0
  /-- The formal differential of the horizontal curve. -/
  differential : horizontal.curve.Differential

/-- Adopt a complete original source view before computing only its missing map, horizontal quotient and formal jet. -/
private def prepareCapWordSource {quarter : Quadrant} (step : CapStep quarter 2)
    (cached : Option (CapWordSource step)) : CapWordSource step :=
  match cached with
  | some original => original
  | none =>
    let coordinates := step.1.val.rationalMap 0
    let horizontal := RationalMap.Horizontal.ofMap coordinates 0
    let differential := RationalCurve.Differential.ofCurve horizontal.curve
    ⟨coordinates, rfl, horizontal, differential⟩

/-- The saved source coordinates retain exactly the original prepared cap's full map factory. -/
private theorem cap_word_map_original {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) : source.coordinates = step.1.val.rationalMap 0 := source.coordinates_eq

/-- The same stored source map retains its genuine original two-coordinate domain at every physical cap time. -/
private theorem cap_word_map_defined {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (time : Rational) : source.coordinates.Defined (⟨time, 0⟩ : Point Rational) :=
  Eq.mpr (congrArg (fun map : RationalMap => map.Defined (⟨time, 0⟩ : Point Rational)) source.coordinates_eq)
    (capStep_map_defined quarter 2 step time)

/-- The original cap source map and scale supply the existing step domain with no metric-owner coercion. -/
private theorem cap_word_domain {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (time : Rational) : Step.Domain capLengthScale source.coordinates time :=
  ⟨cap_word_map_defined step source time, capLengthScale_defined _, capLengthScale_positive _⟩

/-- The actual saved horizontal quotient retains its own denominator witness from the original source-map domain. -/
private theorem cap_word_source_defined {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (time : Rational) : source.horizontal.curve.denominatorAt time ≠ 0 :=
  source.horizontal.defined time (cap_word_map_defined step source time)

/-- Both source curves read the same original physical point through the exact retained map factory. -/
private theorem cap_word_source_point {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (time : Rational) :
    source.horizontal.curve.point time = ((SideSources.capCurves quarter).get 2).point time := by
  have coordinates := congrArg (fun map : RationalMap => map.eval (⟨time, 0⟩ : Point Rational)) source.coordinates_eq
  have original := coordinates.trans (capStep_map_point quarter 2 step time)
  exact (source.horizontal.point time (cap_word_map_defined step source time)).trans
    (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Canonical)) original)

/-- The finite proper-interval coefficient identity identifies the two genuine saved formal source jets.

Both original denominator domains and the old source Differential remain
explicit. The existing finite cross-polynomial argument differentiates its
coefficient identity; pointwise equality alone is not differentiated.
-/
private theorem cap_word_source_tangent {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (time : Rational) :
    source.differential.tangent time = step.1.val.differential.tangent time := by
  apply RationalCurve.Differential.tangent_eq_of_interval step.1.val.differential source.differential
    0 1 (by decide) ?_ time (cap_source_defined quarter 2 time) (cap_word_source_defined step source time)
  intro parameter _ _
  exact ⟨cap_source_defined quarter 2 parameter, cap_word_source_defined step source parameter,
    cap_word_source_point step source parameter⟩

/-- The complete supplied source view returns with its original map, quotient and derivative caches. -/
private theorem prepareCapWordSource_saved {quarter : Quadrant} (step : CapStep quarter 2)
    (saved : CapWordSource step) : prepareCapWordSource step (some saved) = saved := by rfl

/-- The factory computes each missing source object once with its original parent equation. -/
private theorem prepareCapWordSource_original {quarter : Quadrant} (step : CapStep quarter 2)
    (cached : Option (CapWordSource step)) : prepareCapWordSource step cached =
      match cached with
      | some original => original
      | none =>
        let coordinates := step.1.val.rationalMap 0
        let horizontal := RationalMap.Horizontal.ofMap coordinates 0
        let differential := RationalCurve.Differential.ofCurve horizontal.curve
        (⟨coordinates, rfl, horizontal, differential⟩ : CapWordSource step) := by rfl

/-- The genuine descending source jet has its exact oriented unit cross contraction. -/
private theorem capStep_chord_cross (quarter : Quadrant) (step : CapStep quarter 2) (time : Rational) :
    (step.1.val.chartPoint time).y * (step.1.val.chartTangent time).x -
      (step.1.val.chartPoint time).x * (step.1.val.chartTangent time).y = 1 := by
  have point := capStep_chord_complex quarter step time
  have velocity := capStep_chord_velocity quarter step time
  have first := congrArg Canonical.re point
  have last := congrArg Canonical.im point
  have firstJet := congrArg Canonical.re velocity
  have lastJet := congrArg Canonical.im velocity
  have cross := congrArg₂ (fun first last : Rational => first - last)
    (congrArg₂ (fun first last : Rational => first * last) last firstJet)
    (congrArg₂ (fun first last : Rational => first * last) first lastJet)
  have scalar (a b t : Rational) (unit : a * a + b * b = 1) :
      (a * (1 - t) + b * t) * (a * 1 - b * (-1)) -
        (a * t - b * (1 - t)) * (a * (-1) + b * 1) = 1 := by
    exact (show _ = a * a + b * b by ring1).trans unit
  exact cross.trans (by
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
    exact scalar (Sector.base quarter).re (Sector.base quarter).im time (Quadrant.axis_radius quarter))

/-- The actual original scale and descending source jet give the positive connection generator without a metric cast. -/
private theorem capStep_chord_squareAngular (quarter : Quadrant) (step : CapStep quarter 2) (time : Rational) :
    Conformal.Square.angular capLengthScale (step.1.val.chartPoint time) (step.1.val.chartTangent time) =
      1 / (1 - time + time * time) := by
  apply Fraction.Field.mul_right_cancel_of_ne (capLengthScale_positive (step.1.val.chartPoint time)).ne'
  calc
    _ = (capLengthScale.derivative 0).eval (Point.environment (step.1.val.chartPoint time)) *
          (step.1.val.chartTangent time).y -
        (capLengthScale.derivative 1).eval (Point.environment (step.1.val.chartPoint time)) *
          (step.1.val.chartTangent time).x :=
      ExplicitField.div_mul_cancel _ (capLengthScale_positive _).ne'
    _ = _ := by
      rewrite [capLengthScale_derivative, capLengthScale_derivative, capStep_chord_denominator,
        capStep_chord_length]
      simp only [Point.environment_zero, Point.environment_one, Fraction.Field.inv_mul_direct,
        Fraction.Field.div_eq_mul_inv_direct]
      have scalar (x y vx vy half inverse : Rational) (cross : y * vx - x * vy = 1)
          (halfOriginal : 4 * half * half = 1) :
          (-4 * x * (half * inverse) * (half * inverse)) * vy -
            (-4 * y * (half * inverse) * (half * inverse)) * vx = inverse * inverse := by
        calc
          _ = (4 * half * half) * (y * vx - x * vy) * (inverse * inverse) := by ring1
          _ = _ := by rewrite [halfOriginal, cross]; ring1
      exact (scalar _ _ _ _ (2 : Rational)⁻¹ _ (capStep_chord_cross quarter step time) (by decide)).trans
        (by ring1)

/-- The retained horizontal source's own formal jet reads the actual positive descending generator. -/
private theorem cap_word_angular {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (time : Rational) :
    Conformal.Square.curveAngular capLengthScale source.differential time = 1 / (1 - time + time * time) := by
  dsimp only [Conformal.Square.curveAngular]
  rewrite [cap_word_source_point step source time, cap_word_source_tangent step source time]
  exact capStep_chord_squareAngular quarter step time

/-- The saved source's actual zero-time scale agrees with the original cap Values initial index. -/
private theorem cap_word_initialScale {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) :
    capLengthScale.eval (Point.environment (source.coordinates.eval (⟨0, 0⟩ : Point Rational))) = 1 := by
  have coordinates := (congrArg (fun map : RationalMap => map.eval (⟨0, 0⟩ : Point Rational))
    source.coordinates_eq).trans (capStep_map_point quarter 2 step 0)
  exact (congrArg (fun point : Point Rational => capLengthScale.eval (Point.environment point)) coordinates).trans
    ((capStep_chord_length quarter step 0).trans (by decide))

/-- The genuine original source jet agrees with the retained cap Values frozen initial generator. -/
private theorem cap_word_initialFrozen {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) :
    Conformal.Square.curveAngular capLengthScale source.differential 0 = capFrozen 2 :=
  (cap_word_angular step source 0).trans (by decide)

/-- The existing unit-step owner uses the same actual map and genuine source restriction jet. -/
private def CapWordValues {quarter : Quadrant} (step : CapStep quarter 2) (source : CapWordSource step) : Type :=
  Word.At capLengthScale source.horizontal source.differential Grid.unitInterval

/-- The original grid endpoint law identifies the full unit-step index before its coefficient is reduced. -/
private theorem capWordValues_atZero {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) : CapWordValues step source =
      Step.Values capLengthScale source.coordinates
        (capLengthScale.eval (Point.environment (source.coordinates.eval (⟨0, 0⟩ : Point Rational))))
        (Conformal.Square.curveAngular capLengthScale source.differential 0) 0 :=
  congrArg (fun start : Rational => Step.Values capLengthScale source.coordinates
    (capLengthScale.eval (Point.environment (source.coordinates.eval (⟨start, 0⟩ : Point Rational))))
    (Conformal.Square.curveAngular capLengthScale source.differential start) start) Grid.unitInterval_endpoints.1

/-- Adopt the complete original cap Values by exact map-factory and two genuine scalar-index equations.

All original normalizer, rotation, product curves and three formal
Differentials remain the same cached value. The stored source map keeps
its exact prepared-map equation; no physical field or owner is rebuilt.
-/
private def capWordValues {quarter : Quadrant} (step : CapStep quarter 2) (source : CapWordSource step) :
    CapWordValues step source := by
  let mapped : Step.Values capLengthScale source.coordinates 1 (capFrozen 2) 0 :=
    Eq.mpr (congrArg (fun map : RationalMap => Step.Values capLengthScale map 1 (capFrozen 2) 0)
      source.coordinates_eq) step.2
  let frozen : Step.Values capLengthScale source.coordinates 1
      (Conformal.Square.curveAngular capLengthScale source.differential 0) 0 :=
    Eq.mpr (congrArg (fun coefficient : Rational => Step.Values capLengthScale source.coordinates 1 coefficient 0)
      (cap_word_initialFrozen step source)) mapped
  let actual : Step.Values capLengthScale source.coordinates
      (capLengthScale.eval (Point.environment (source.coordinates.eval (⟨0, 0⟩ : Point Rational))))
      (Conformal.Square.curveAngular capLengthScale source.differential 0) 0 :=
    Eq.mpr (congrArg (fun initial : Rational => Step.Values capLengthScale source.coordinates initial
      (Conformal.Square.curveAngular capLengthScale source.differential 0) 0)
      (cap_word_initialScale step source)) frozen
  exact Eq.mpr (capWordValues_atZero step source) actual

/-- The complete original Values cache survives every genuine map/scalar-index transport. -/
private theorem capWordValues_heq {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) : HEq (capWordValues step source) step.2 := by
  have retained (first last : Type) (original : first = last) (value : last) :
      HEq (Eq.mpr original value) value := by
    cases original
    rfl
  dsimp only [capWordValues]
  exact (retained _ _ _ _).trans ((retained _ _ _ _).trans
    ((retained _ _ _ _).trans (retained _ _ _ _)))

/-- The complete Values factory preserves the exact retained original value and its three index transports. -/
private theorem capWordValues_original {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) : capWordValues step source =
      Eq.mpr (capWordValues_atZero step source)
        (Eq.mpr (congrArg (fun initial : Rational => Step.Values capLengthScale source.coordinates initial
          (Conformal.Square.curveAngular capLengthScale source.differential 0) 0) (cap_word_initialScale step source))
          (Eq.mpr (congrArg (fun frozen : Rational => Step.Values capLengthScale source.coordinates 1 frozen 0)
            (cap_word_initialFrozen step source))
            (Eq.mpr (congrArg (fun map : RationalMap => Step.Values capLengthScale map 1 (capFrozen 2) 0)
              source.coordinates_eq) step.2))) := by rfl

/-- The existing unit-word bank remains indexed by the same actual retained cap source. -/
private def CapWordBank {quarter : Quadrant} (step : CapStep quarter 2) (source : CapWordSource step) : Type :=
  Word.Bank capLengthScale source.horizontal source.differential

/-- Adopt a complete original unit-word bank or compute only its missing ordered entry and product caches. -/
private def prepareCapWordBank {quarter : Quadrant} (step : CapStep quarter 2) (source : CapWordSource step)
    (cached : Option (CapWordBank step source)) : CapWordBank step source :=
  match cached with
  | some original => original
  | none => Word.Bank.ofUnit (capWordValues step source)

/-- A supplied whole bank returns with every original ordered entry, factor and product unchanged. -/
private theorem prepareCapWordBank_saved {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (saved : CapWordBank step source) :
    prepareCapWordBank step source (some saved) = saved := by rfl

/-- The complete source-word factory adopts the exact old Values once on its genuinely missing-bank branch. -/
private theorem prepareCapWordBank_original {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (cached : Option (CapWordBank step source)) :
    prepareCapWordBank step source cached =
      match cached with
      | some original => original
      | none => Word.Bank.ofUnit (capWordValues step source) := by rfl

/-- The coefficient expression converts the same retained reciprocal curve's real coefficient tables once. -/
private def capCoefficientExpression : RationalPolynomial :=
  ⟨⟨(Components.realPart capLambdaCurve.numerator).coeffs.reverse⟩,
    ⟨(Components.realPart capLambdaCurve.denominator).coeffs.reverse⟩⟩

/-- The original reciprocal numerator has its exact constant real coefficient table. -/
private theorem capCoefficientExpression_numerator :
    capCoefficientExpression.numerator = (⟨[1]⟩ : CoefficientPolynomial) := by rfl

/-- The same original reciprocal denominator has its exact ordered real coefficient table. -/
private theorem capCoefficientExpression_denominator :
    capCoefficientExpression.denominator = (⟨[1, -1, 1]⟩ : CoefficientPolynomial) := by rfl

/-- The complete expression factory retains both actual old reciprocal coefficient-table parents. -/
private theorem capCoefficientExpression_original : capCoefficientExpression =
    (⟨⟨(Components.realPart capLambdaCurve.numerator).coeffs.reverse⟩,
      ⟨(Components.realPart capLambdaCurve.denominator).coeffs.reverse⟩⟩ : RationalPolynomial) := by rfl

/-- The same genuine original source domains and coefficient tables supply the whole-unit bound contract. -/
private theorem cap_word_unitBounds {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) :
    Word.UnitBounds capLengthScale source.coordinates capCoefficientExpression (9 / 16) 1 1 :=
  cap_expression_unitBounds capLengthScale source.coordinates capCoefficientExpression
    capCoefficientExpression_numerator capCoefficientExpression_denominator
    (fun time _ _ => cap_word_domain step source time)

/-- The retained expression reads the actual source-jet generator at the same original physical time. -/
private theorem cap_word_coefficient_value {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (time : Rational) :
    capCoefficientExpression.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨Conformal.Square.curveAngular capLengthScale source.differential time, 0⟩ : Canonical) :=
  (cap_expression_value capCoefficientExpression capCoefficientExpression_numerator
    capCoefficientExpression_denominator time).trans
      (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) (cap_word_angular step source time).symm)

/-- The original angular-defect factory gives the exact squared-width scale for these displayed tables. -/
private def capResidualScale : Rational := Word.Quadratic.angularScale 1 (9 / 16) 1 1

/-- The actual residual scale retains the original factory and the same squared-denominator units. -/
private theorem capResidualScale_original : capResidualScale = Word.Quadratic.angularScale 1 (9 / 16) 1 1 := by rfl

/-- The original squared-width residual scale is positive before a finite tolerance request is paid. -/
private theorem capResidualScale_positive : (0 : Rational) < capResidualScale := by decide

/-- Read the same original sphere connection on a retained word's actual prefixed value and formal tangent. -/
private def capWordDefect {quarter : Quadrant} (step : CapStep quarter 2) (source : CapWordSource step)
    {bank : CapWordBank step source} (reading : Word.Path bank) (index : Word.Path.Index bank)
    (factor : Canonical) (time : Rational) (numeric : CapPointValues step time) : Point Rational :=
  let value := factor * reading.point index time
  let derivative := factor * reading.tangent index time
  numeric.connection.covariantDerivative (step.1.val.chartTangent time)
    ⟨value.re, value.im⟩ ⟨derivative.re, derivative.im⟩

/-- True source jets and the retained factor derivatives identify the actual normalized covariant residual.

The original sphere metric and connection remain unchanged. The word's
initial scale and complete physical prefix multiply the actual saved
rotation defect; no parallel equation or residual premise is supplied.
-/
private theorem cap_word_normalized_defect {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source}
    (reading : Word.Path bank) (index : Word.Path.Index bank) (factor : Canonical) (time : Rational)
    (numeric : CapPointValues step time) :
    (⟨capLengthScale.eval (Point.environment (step.1.val.chartPoint time)) *
        (capWordDefect step source reading index factor time numeric).x,
      capLengthScale.eval (Point.environment (step.1.val.chartPoint time)) *
        (capWordDefect step source reading index factor time numeric).y⟩ : Canonical) =
      (factor * reading.physicalPrefix index.val index.isLt.le *
        (⟨capLengthScale.eval (Point.environment
          (source.coordinates.eval (⟨(reading.entry index).interval.start, 0⟩ : Point Rational))), 0⟩ : Canonical)) *
          ((reading.entry index).values.rotationDifferential.tangent time +
            (⟨0, Conformal.Square.curveAngular capLengthScale source.differential time⟩ : Canonical) *
              (reading.entry index).values.rotation.point time) := by
  let entry := reading.entry index
  let initial := capLengthScale.eval
    (Point.environment (source.coordinates.eval (⟨entry.interval.start, 0⟩ : Point Rational)))
  let normalizing := capLengthScale.eval (Point.environment (step.1.val.chartPoint time))
  let dilation := (step.1.val.chartTangent time).x * Conformal.slope density (step.1.val.chartPoint time) 0 +
    (step.1.val.chartTangent time).y * Conformal.slope density (step.1.val.chartPoint time) 1
  let angular := RationalForm.value scaled.forms (step.1.val.chartPoint time) (step.1.val.chartTangent time)
  let frozen := Conformal.Square.curveAngular capLengthScale source.differential entry.interval.start
  let rate := -frozen / ((-frozen * (time - entry.interval.start) / 2) ^ 2 + 1)
  let rotation := entry.values.rotation.point time
  let previous := factor * reading.physicalPrefix index.val index.isLt.le
  let position := previous * (⟨initial, 0⟩ : Canonical) * rotation
  have domain := cap_word_domain step source time
  have sourcePoint := (congrArg (fun map : RationalMap => map.eval (⟨time, 0⟩ : Point Rational))
    source.coordinates_eq).trans (capStep_map_point quarter 2 step time)
  have sourceJet := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational))
    (cap_word_source_tangent step source time)
  have point := entry.values.point time domain.1 domain.2.1 domain.2.2.ne'
  have tangent := entry.values.tangent capTransportCircleDifferential source.horizontal source.differential time
    domain.1 domain.2.1 domain.2.2.ne'
  have rotated := Step.rotation_tangent capTransportCircleDifferential frozen entry.interval.start
    (entry.values.rotationDifferential.cast entry.values.rotation_eq) time
  rewrite [RationalCurve.Differential.cast_tangent] at rotated
  have rotationPoint := congrArg (fun curve : RationalCurve => curve.point time) entry.values.rotation_eq
  rewrite [sourcePoint, ← rotationPoint] at point
  rewrite [sourcePoint, sourceJet, capLengthScale_variation, ← rotationPoint] at tangent
  rewrite [← rotationPoint] at rotated
  have scalar (previous rotation : Canonical) (initial normalizing dilation rate : Rational) :
      previous * ((⟨initial / normalizing, 0⟩ : Canonical) * rotation) =
        (⟨1 / normalizing, 0⟩ : Canonical) * (previous * (⟨initial, 0⟩ : Canonical) * rotation) ∧
      previous * ((⟨-(initial * (normalizing * dilation)) / (normalizing * normalizing), 0⟩ : Canonical) * rotation +
        (⟨initial / normalizing, 0⟩ : Canonical) * ((⟨0, rate⟩ : Canonical) * rotation)) =
        (⟨-(normalizing * dilation) / (normalizing * normalizing), 0⟩ : Canonical) *
          (previous * (⟨initial, 0⟩ : Canonical) * rotation) +
        (⟨1 / normalizing, 0⟩ : Canonical) *
          ((⟨0, rate⟩ : Canonical) * (previous * (⟨initial, 0⟩ : Canonical) * rotation)) := by
    constructor
    all_goals
      apply Canonical.ext
      all_goals
        simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
          Fraction.Field.div_eq_mul_inv_direct]
        ring1
  have shaped := scalar previous rotation initial normalizing dilation rate
  have wordPoint : factor * reading.point index time = (⟨1 / normalizing, 0⟩ : Canonical) * position := by
    dsimp only [Word.Path.point]
    rewrite [point]
    exact (Gaussian.Basic.mul_assoc _ _ _).symm.trans shaped.1
  have wordJet : factor * reading.tangent index time =
      (⟨-(normalizing * dilation) / (normalizing * normalizing), 0⟩ : Canonical) * position +
        (⟨1 / normalizing, 0⟩ : Canonical) * ((⟨0, rate⟩ : Canonical) * position) := by
    dsimp only [Word.Path.tangent]
    rewrite [tangent]
    exact (Gaussian.Basic.mul_assoc _ _ _).symm.trans shaped.2
  have actual := cap_normalized_scalar normalizing dilation angular rate position (capLengthScale_positive _).ne'
  dsimp only at actual
  have normalized :
      (⟨normalizing * (capWordDefect step source reading index factor time numeric).x,
        normalizing * (capWordDefect step source reading index factor time numeric).y⟩ : Canonical) =
      (⟨0, angular + rate⟩ : Canonical) * position := by
    dsimp only [capWordDefect, Metric.Connection.covariantDerivative]
    rewrite [cap_connection_along _ _ numeric, wordPoint, wordJet]
    exact actual
  have coefficient : Conformal.Square.curveAngular capLengthScale source.differential time = angular :=
    (cap_word_angular step source time).trans ((capStep_chord_angular quarter step time numeric).symm.trans
      (cap_connection_value (step.1.val.chartPoint time) (step.1.val.chartTangent time) numeric).symm)
  exact normalized.trans (by
    rewrite [rotated, coefficient]
    change (⟨0, angular + rate⟩ : Canonical) * position =
      (previous * (⟨initial, 0⟩ : Canonical)) *
        ((⟨0, rate⟩ : Canonical) * rotation + (⟨0, angular⟩ : Canonical) * rotation)
    apply Canonical.ext
    all_goals
      dsimp only [position]
      simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
      ring1)

/-- The original chronological scale telescope retains the supplied initial factor's exact squared norm. -/
private theorem cap_word_prefix_norm {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source}
    (reading : Word.Path bank) (index : Word.Path.Index bank) (factor : Canonical)
    (chain : Interval.Chain 0 1 (bank.entries.map Word.Entry.interval)) :
    (factor * reading.physicalPrefix index.val index.isLt.le *
      (⟨capLengthScale.eval (Point.environment
        (source.coordinates.eval (⟨(reading.entry index).interval.start, 0⟩ : Point Rational))),
          0⟩ : Canonical)).normSq =
      factor.normSq := by
  let initial := capLengthScale.eval
    (Point.environment (source.coordinates.eval (⟨(reading.entry index).interval.start, 0⟩ : Point Rational)))
  have prefixRead :=  reading.physicalPrefix_normalization index 0 1 chain (cap_word_domain step source 0)
    (fun entry _ => ⟨cap_word_domain step source entry.interval.start,
      cap_word_domain step source entry.interval.finish⟩)
  rewrite [cap_word_initialScale step source] at prefixRead
  have cancel := Fraction.Field.div_mul_cancel_of_ne 1 initial
    (cap_word_domain step source (reading.entry index).interval.start).2.2.ne'
  have realProduct : (⟨1 / initial, 0⟩ : Canonical) * ⟨initial, 0⟩ = 1 := by
    apply Canonical.ext
    · change (1 / initial) * initial - 0 * 0 = (1 : Rational)
      exact (show (1 / initial) * initial - 0 * 0 = (1 / initial) * initial by ring1).trans cancel
    · change (1 / initial) * 0 + 0 * initial = (0 : Rational)
      ring1
  have normalized : reading.physicalPrefix index.val index.isLt.le * (⟨initial, 0⟩ : Canonical) =
      reading.rotationPrefix index.val index.isLt.le := by
    rewrite [prefixRead]
    calc
      _ = ((⟨1 / initial, 0⟩ : Canonical) * ⟨initial, 0⟩) *
          reading.rotationPrefix index.val index.isLt.le := by ring1
      _ = _ := by rewrite [realProduct, Gaussian.Basic.one_mul]; rfl
  have factorized : factor * reading.physicalPrefix index.val index.isLt.le * (⟨initial, 0⟩ : Canonical) =
      factor * reading.rotationPrefix index.val index.isLt.le :=
    (Gaussian.Basic.mul_assoc _ _ _).trans (congrArg (factor * ·) normalized)
  exact (congrArg Canonical.normSq factorized).trans
    ((Canonical.normSq_mul _ _).trans (by
      rewrite [reading.rotationPrefix_normSq, Fraction.Field.mul_one_direct]
      rfl))

/-- The original sphere metric measures the genuine word residual by its saved normalized rotation defect.

The original initial factor and both path endpoints remain operands. Only
its actual squared norm scales the angular residual; the physical metric
is not reindexed by a square-coefficient representation.
-/
private theorem cap_word_defect_quadrance {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source}
    (reading : Word.Path bank) (index : Word.Path.Index bank) (factor : Canonical) (time : Rational)
    (numeric : CapPointValues step time) (chain : Interval.Chain 0 1 (bank.entries.map Word.Entry.interval)) :
    numeric.data.form.quadrance (capWordDefect step source reading index factor time numeric) =
      factor.normSq * ((reading.entry index).values.rotationDifferential.tangent time +
        (⟨0, Conformal.Square.curveAngular capLengthScale source.differential time⟩ : Canonical) *
          (reading.entry index).values.rotation.point time).normSq := by
  have actual := congrArg Canonical.normSq
    (cap_word_normalized_defect step source reading index factor time numeric)
  rewrite [Canonical.normSq_mul, cap_word_prefix_norm step source reading index factor chain] at actual
  have measured : capLengthScale.eval (Point.environment (step.1.val.chartPoint time)) ^ 2 *
      (⟨(capWordDefect step source reading index factor time numeric).x,
        (capWordDefect step source reading index factor time numeric).y⟩ : Canonical).normSq =
      factor.normSq * ((reading.entry index).values.rotationDifferential.tangent time +
        (⟨0, Conformal.Square.curveAngular capLengthScale source.differential time⟩ : Canonical) *
          (reading.entry index).values.rotation.point time).normSq := by
    exact (show _ = (⟨capLengthScale.eval (Point.environment (step.1.val.chartPoint time)) *
        (capWordDefect step source reading index factor time numeric).x,
      capLengthScale.eval (Point.environment (step.1.val.chartPoint time)) *
        (capWordDefect step source reading index factor time numeric).y⟩ : Canonical).normSq by
      dsimp only [Canonical.normSq]
      ring1).trans actual
  have form := congrArg (fun form : Metric.Gram Rational =>
    form.quadrance (capWordDefect step source reading index factor time numeric)) numeric.data.form_eq
  have metricRead := capMetric_point_quadrance (step.1.val.chartPoint time)
    (capWordDefect step source reading index factor time numeric)
  have factorRead := congrArg (fun value : Rational => value *
    (⟨(capWordDefect step source reading index factor time numeric).x,
      (capWordDefect step source reading index factor time numeric).y⟩ : Canonical).normSq)
        (capLengthScale_square (step.1.val.chartPoint time)).symm
  exact form.trans (metricRead.trans (factorRead.trans measured))

/-- The original coefficient tables pay a retained default-Cayley occurrence's genuine squared-width angular defect.

The parameter-one view is used only in the proof. It adopts every saved
curve and formal derivative field and changes only its genuine rotation
factory equation. The original runtime entry and bank remain unchanged.
-/
private theorem cap_word_angular_bound {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source}
    (reading : Word.Path bank) (index : Word.Path.Index bank) (time : Rational)
    (within : (reading.entry index).interval.Within 0 1)
    (lower : (reading.entry index).interval.start ≤ time) (upper : time ≤ (reading.entry index).interval.finish)
    (widthLe : (reading.entry index).interval.finish - (reading.entry index).interval.start ≤ 1) :
    ((reading.entry index).values.rotationDifferential.tangent time +
      (⟨0, Conformal.Square.curveAngular capLengthScale source.differential time⟩ : Canonical) *
        (reading.entry index).values.rotation.point time).normSq ≤
      capResidualScale * ((reading.entry index).interval.finish - (reading.entry index).interval.start) ^ 2 := by
  let entry := reading.entry index
  let initial := capLengthScale.eval
    (Point.environment (source.coordinates.eval (⟨entry.interval.start, 0⟩ : Point Rational)))
  let frozen := Conformal.Square.curveAngular capLengthScale source.differential entry.interval.start
  let framed : Word.Entry capLengthScale source.horizontal source.differential
      (Conformal.Square.curveAngular capLengthScale source.differential) (Step.Gram.rotation 1) :=
    ⟨entry.interval, Step.Values.ofCurves capLengthScale source.coordinates initial frozen entry.interval.start
      entry.values.normalizer entry.values.normalizerDifferential entry.values.rotation
      (entry.values.rotation_eq.trans (Step.Gram.rotation_one frozen entry.interval.start).symm)
      entry.values.rotationDifferential entry.values.curve entry.values.curve_eq entry.values.differential
      entry.values.normalizerMap⟩
  have timeLower := within.1.trans lower
  have timeUpper := upper.trans within.2.2
  have startUpper := within.2.1.trans within.2.2
  have paid := framed.quadratic_angular_defect_unit_le (by decide)
    (capTransportCircleDifferential.cast Circle.quadratic_one.symm) capCoefficientExpression (9 / 16) 1 1
    (by decide) (by decide) time lower upper widthLe
    (cap_expression_defined capCoefficientExpression capCoefficientExpression_denominator entry.interval.start)
    (cap_expression_defined capCoefficientExpression capCoefficientExpression_denominator time)
    (cap_word_coefficient_value step source entry.interval.start) (cap_word_coefficient_value step source time)
    (cap_expression_secant_bounds capCoefficientExpression capCoefficientExpression_numerator
      capCoefficientExpression_denominator time entry.interval.start timeLower timeUpper within.1 startUpper)
    (cap_expression_value_bounds capCoefficientExpression capCoefficientExpression_numerator
      capCoefficientExpression_denominator entry.interval.start)
  change ((⟨(entry.values.rotationDifferential.tangent time).re,
      (entry.values.rotationDifferential.tangent time).im⟩ : Pair Rational 1) +
    (⟨0, Conformal.Square.curveAngular capLengthScale source.differential time⟩ : Pair Rational 1) *
      ⟨(entry.values.rotation.point time).re, (entry.values.rotation.point time).im⟩).norm ≤
        capResidualScale * (entry.interval.finish - entry.interval.start) ^ 2 at paid
  have norm : (entry.values.rotationDifferential.tangent time +
      (⟨0, Conformal.Square.curveAngular capLengthScale source.differential time⟩ : Canonical) *
        entry.values.rotation.point time).normSq =
      ((⟨(entry.values.rotationDifferential.tangent time).re,
          (entry.values.rotationDifferential.tangent time).im⟩ : Pair Rational 1) +
        (⟨0, Conformal.Square.curveAngular capLengthScale source.differential time⟩ : Pair Rational 1) *
          ⟨(entry.values.rotation.point time).re, (entry.values.rotation.point time).im⟩).norm := by
    dsimp only [Canonical.normSq, Pair.norm]
    simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Pair.add_re, Pair.add_im, Pair.mul_re, Pair.mul_im]
    ring1
  exact norm.trans_le paid

/-- The original cap source and metric give a uniform actual residual bound at every retained unit-word stage. -/
private theorem cap_word_unit_residual {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (depth : Nat) (bank : CapWordBank step source)
    (original : bank = (Word.Bank.ofUnit (capWordValues step source)).advance depth)
    (reading : Word.Path bank) (index : Word.Path.Index bank) (factor : Canonical) (factorNorm : factor.normSq = 1)
    (time : Rational) (numeric : CapPointValues step time)
    (lower : (reading.entry index).interval.start ≤ time) (upper : time ≤ (reading.entry index).interval.finish) :
    numeric.data.form.quadrance (capWordDefect step source reading index factor time numeric) ≤
      quarterRadius capResidualScale depth := by
  let seed := Word.Bank.ofUnit (capWordValues step source)
  have chainOriginal := seed.advance_chain 0 1 (Word.Bank.ofUnit_chain (capWordValues step source)) depth
  have chain : Interval.Chain 0 1 (bank.entries.map Word.Entry.interval) :=
    Eq.mpr (congrArg (fun selected : CapWordBank step source =>
      Interval.Chain 0 1 (selected.entries.map Word.Entry.interval)) original) chainOriginal
  have member : reading.entry index ∈ (seed.advance depth).entries :=
    Eq.mp (congrArg (fun selected : CapWordBank step source => reading.entry index ∈ selected.entries) original)
      (List.getElem_mem index.isLt)
  have within := seed.advance_within 0 1 (Word.Bank.ofUnit_within (capWordValues step source)) depth _ member
  have width := seed.advance_width (Word.Bank.ofUnit_width (capWordValues step source)) depth _ member
  have bound := cap_word_angular_bound step source reading index time within lower upper
    (width.trans_le (Word.dyadic_width_bounds depth).2)
  have measured := cap_word_defect_quadrance step source reading index factor time numeric chain
  rewrite [factorNorm, Fraction.Field.one_mul] at measured
  exact measured.trans_le (bound.trans_eq (by
    rewrite [width, Word.dyadic_width_square, quarterRadius_eq_mul_pow,
      quarterRadius_eq_mul_pow, Fraction.Field.one_mul]
    rfl))

/-- Advance only the actual saved cap bank's new dyadic tail to pay a positive squared residual tolerance.

The original word, current stage and actual coefficient/source caches remain
execution operands. The existing quarter-radius search and bank advancement
supply the finite request; the old seed is not reconstructed by this call.
-/
private def capWordRefineFor {quarter : Quadrant} (step : CapStep quarter 2) (source : CapWordSource step)
    (saved : CapWordBank step source) (current : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    Word.Bank.Paid saved current capResidualScale (tolerance ^ 2) :=
  saved.refineFor current capResidualScale capResidualScale_positive.le (tolerance ^ 2)
    (Arithmetic.pow_pos_direct positive 2)

/-- The complete cap request is the same original search and tail-advancement operation with all original starts. -/
private theorem capWordRefineFor_original {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (saved : CapWordBank step source) (current : Nat)
    (tolerance : Rational) (positive : 0 < tolerance) :
    capWordRefineFor step source saved current tolerance positive =
      saved.refineFor current capResidualScale capResidualScale_positive.le (tolerance ^ 2)
        (Arithmetic.pow_pos_direct positive 2) := by rfl

/-- The selected actual cap bank pays its genuine original-metric covariant residual at every retained occurrence. -/
private theorem cap_word_paid_residual {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (saved : CapWordBank step source) (current : Nat)
    (tolerance : Rational) (paid : Word.Bank.Paid saved current capResidualScale (tolerance ^ 2))
    (savedOriginal : saved = (Word.Bank.ofUnit (capWordValues step source)).advance current)
    (reading : Word.Path paid.bank) (index : Word.Path.Index paid.bank)
    (factor : Canonical) (factorNorm : factor.normSq = 1) (time : Rational) (numeric : CapPointValues step time)
    (lower : (reading.entry index).interval.start ≤ time) (upper : time ≤ (reading.entry index).interval.finish) :
    numeric.data.form.quadrance (capWordDefect step source reading index factor time numeric) < tolerance ^ 2 :=
  (cap_word_unit_residual step source paid.index paid.bank (paid.seed_eq savedOriginal) reading index factor factorNorm
    time numeric lower upper).trans_lt paid.payment

/-- The actual original metric preserves the retained word field's initial squared norm at every physical time. -/
private theorem cap_word_metric {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source}
    (reading : Word.Path bank) (index : Word.Path.Index bank) (factor : Canonical) (time : Rational)
    (numeric : CapPointValues step time) (chain : Interval.Chain 0 1 (bank.entries.map Word.Entry.interval)) :
    numeric.data.form.quadrance
      (⟨(factor * reading.point index time).re, (factor * reading.point index time).im⟩ : Point Rational) =
        factor.normSq := by
  let normalizing := capLengthScale.eval (Point.environment (step.1.val.chartPoint time))
  have sourcePoint := (congrArg (fun map : RationalMap => map.eval (⟨time, 0⟩ : Point Rational))
    source.coordinates_eq).trans (capStep_map_point quarter 2 step time)
  have position := reading.normalization index 0 1 time chain (cap_word_domain step source 0)
    (cap_word_domain step source time) (fun entry _ =>
      ⟨cap_word_domain step source entry.interval.start, cap_word_domain step source entry.interval.finish⟩)
  rewrite [cap_word_initialScale step source, sourcePoint] at position
  have coordinateNorm : (⟨1 / normalizing, 0⟩ : Canonical).normSq = (1 / normalizing) ^ 2 := by
    dsimp only [Canonical.normSq]
    ring1
  have norm : normalizing ^ 2 * (factor * reading.point index time).normSq = factor.normSq := by
    rewrite [position, Canonical.normSq_mul, Canonical.normSq_mul, reading.rotation_normSq, coordinateNorm]
    have cancel := Fraction.Field.mul_inv_cancel normalizing (capLengthScale_positive _).ne'
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = factor.normSq * (normalizing * normalizing⁻¹) * (normalizing * normalizing⁻¹) := by ring1
      _ = _ := by rewrite [cancel]; ring1
  have form := congrArg (fun form : Metric.Gram Rational => form.quadrance
    (⟨(factor * reading.point index time).re, (factor * reading.point index time).im⟩ : Point Rational))
      numeric.data.form_eq
  have metricRead := capMetric_point_quadrance (step.1.val.chartPoint time)
    (⟨(factor * reading.point index time).re, (factor * reading.point index time).im⟩ : Point Rational)
  have factorRead := congrArg (fun value : Rational => value * (factor * reading.point index time).normSq)
    (capLengthScale_square (step.1.val.chartPoint time)).symm
  exact form.trans (metricRead.trans (factorRead.trans norm))

/-- Retain the actual first descending cap's missing source-map and formal restriction caches once. -/
private def firstCapWordSource : CapWordSource firstCapTransport.chord :=
  prepareCapWordSource firstCapTransport.chord none

/-- The actual source cache uses only its original cap preparation and the existing missing-view factory. -/
private theorem firstCapWordSource_original :
    firstCapWordSource = prepareCapWordSource firstCapTransport.chord none := by rfl

/-- The actual requested cap bank keeps its original source/cache indices. -/
private def FirstCapWordBank : Type := CapWordBank firstCapTransport.chord firstCapWordSource

/-- Retain the genuine unit seed once, adopting the complete old descending Values. -/
private def firstCapWordSeed : FirstCapWordBank :=
  prepareCapWordBank firstCapTransport.chord firstCapWordSource none

/-- The stored unit seed retains the exact existing word factory on the same old Values. -/
private theorem firstCapWordSeed_original : firstCapWordSeed =
    Word.Bank.ofUnit (capWordValues firstCapTransport.chord firstCapWordSource) := by rfl

/-- The actual word seed adopts the complete original descending Values across its genuine indices. -/
private theorem firstCapWordValues_heq :
    HEq (capWordValues firstCapTransport.chord firstCapWordSource) firstCapTransport.chord.2 :=
  capWordValues_heq firstCapTransport.chord firstCapWordSource

/-- The retained continuation phase is the genuine original arc endpoint, with exact value i. -/
private def firstCapWordInitial : Canonical := ⟨0, 1⟩

/-- The initial-factor cache reads the same old physical arc endpoint, not a chosen replacement phase. -/
private theorem firstCapWordInitial_original : firstCapWordInitial = firstCapTransport.arc.2.curve.point 1 :=
  (capStep_arc_terminal 0 firstCapTransport.arc).symm

/-- The genuine original continuation phase has unit squared norm. -/
private theorem firstCapWordInitial_norm : firstCapWordInitial.normSq = 1 := by decide

/-- A finite cap request retains the actual saved bank, current stage and original squared-error payment. -/
private def FirstCapWordPaid (saved : FirstCapWordBank) (current : Nat) (tolerance : Rational) : Type :=
  Word.Bank.Paid saved current capResidualScale (tolerance ^ 2)

/-- Pay the real first cap's request from its supplied saved stage without reconstructing any earlier bank. -/
private def firstCapWordRefineFor (saved : FirstCapWordBank) (current : Nat)
    (_savedOriginal : saved =
      (Word.Bank.ofUnit (capWordValues firstCapTransport.chord firstCapWordSource)).advance current)
    (tolerance : Rational) (positive : 0 < tolerance) : FirstCapWordPaid saved current tolerance :=
  capWordRefineFor firstCapTransport.chord firstCapWordSource saved current tolerance positive

/-- The complete first-cap controller is the existing finite tail request with its original saved bank and start. -/
private theorem firstCapWordRefineFor_original (saved : FirstCapWordBank) (current : Nat)
    (savedOriginal : saved =
      (Word.Bank.ofUnit (capWordValues firstCapTransport.chord firstCapWordSource)).advance current)
    (tolerance : Rational) (positive : 0 < tolerance) :
    firstCapWordRefineFor saved current savedOriginal tolerance positive =
      capWordRefineFor firstCapTransport.chord firstCapWordSource saved current tolerance positive := by rfl

/-- The actual first-cap paid bank satisfies the requested original-metric covariant residual allowance. -/
private theorem firstCapWordPaid_residual (saved : FirstCapWordBank) (current : Nat) (tolerance : Rational)
    (paid : FirstCapWordPaid saved current tolerance)
    (savedOriginal : saved =
      (Word.Bank.ofUnit (capWordValues firstCapTransport.chord firstCapWordSource)).advance current)
    (reading : Word.Path paid.bank) (index : Word.Path.Index paid.bank) (time : Rational)
    (numeric : CapPointValues firstCapTransport.chord time)
    (lower : (reading.entry index).interval.start ≤ time) (upper : time ≤ (reading.entry index).interval.finish) :
    numeric.data.form.quadrance
      (capWordDefect firstCapTransport.chord firstCapWordSource reading index firstCapWordInitial time numeric) <
        tolerance ^ 2 :=
  cap_word_paid_residual firstCapTransport.chord firstCapWordSource saved current tolerance paid savedOriginal
    reading index firstCapWordInitial firstCapWordInitial_norm time numeric lower upper

/-- The same actual continued field begins at the original stored continuation's initial value. -/
private theorem firstCapWord_initial (bank : FirstCapWordBank) (reading : Word.Path bank)
    (nonempty : 0 < bank.entries.length) (chain : Interval.Chain 0 1 (bank.entries.map Word.Entry.interval)) :
    firstCapWordInitial * reading.point ⟨0, nonempty⟩ 0 = firstCapTransport.continued.point 0 := by
  have initial := reading.initial nonempty 0 1 chain (cap_word_domain firstCapTransport.chord firstCapWordSource 0)
  exact (congrArg (firstCapWordInitial * ·) initial).trans
    ((Gaussian.Basic.mul_one _).trans
      (firstCapWordInitial_original.trans (capContinuation_meeting 0 firstCapTransport).symm))

/-- The actual first-cap field preserves its genuine original unit metric norm at every retained time. -/
private theorem firstCapWord_metric (bank : FirstCapWordBank) (reading : Word.Path bank)
    (index : Word.Path.Index bank) (time : Rational) (numeric : CapPointValues firstCapTransport.chord time)
    (chain : Interval.Chain 0 1 (bank.entries.map Word.Entry.interval)) :
    numeric.data.form.quadrance
      (⟨(firstCapWordInitial * reading.point index time).re,
        (firstCapWordInitial * reading.point index time).im⟩ : Point Rational) = 1 :=
  (cap_word_metric firstCapTransport.chord firstCapWordSource reading index firstCapWordInitial
    time numeric chain).trans firstCapWordInitial_norm

/-- The actual word retains its genuine open terminal product without imposing closure or a winding count. -/
private theorem firstCapWord_endpoint (bank : FirstCapWordBank) (reading : Word.Path bank)
    (last : Word.Path.Index bank) (terminal : last.val + 1 = bank.entries.length)
    (chain : Interval.Chain 0 1 (bank.entries.map Word.Entry.interval)) :
    firstCapWordInitial * reading.point last 1 = firstCapWordInitial * bank.cached.physicalProduct :=
  congrArg (firstCapWordInitial * ·) (reading.endpoint last terminal 0 1 chain)

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data
open Purelib.Data.Rat hiding Interval
open Purelib.Data.Rat.Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration.Partition
open Purelib.Integration.Partition.Uniform
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration
open Purelib.Data.Gaussian
open Purelib.Data.List
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Algebra.FiniteSum.Rational

/-- The original whole-chord programme admits the same retained cap word's true connection coefficient. -/
private theorem firstCapWordConnection_admitted : SideSources.chordProgram.Admits (fun time =>
    (⟨Conformal.Square.curveAngular capLengthScale firstCapWordSource.differential time, 0⟩ : Canonical)) := by
  apply (SideSources.reversed_admitted 0).congr
  intro time _ _
  rewrite [SideSources.reversed_coefficient, cap_word_angular]
  rfl

/-- The actual saved Cayley source keeps its true signed affine coefficient error on the original cap interval.

The same retained source expression and programme remain indexed by the
original physical entry. Its exact frozen coefficient and secant/value
readbacks derive the fourth-width payment; no source-output relation or
replacement metric is an input.
-/
private theorem capWordSource_error {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (index : Word.Path.Index bank) (angular : Word.Bank.AngularSources bank) (parameter : Rational)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1)
    (within : (reading.entry index).interval.Within 0 1) :
    Gaussian.Norm.Basic.normSq
      ((⟨(angular.get index).width * Conformal.Square.curveAngular capLengthScale source.differential
        (Affine.sourceParameter (reading.entry index).interval parameter), 0⟩ : Canonical) -
          (angular.get index).expression.eval ⟨parameter, 0⟩) ≤
      capResidualScale * (angular.get index).width ^ 4 := by
  let entry := reading.entry index
  let time := Affine.sourceParameter entry.interval parameter
  have span := within.sourceParameter_bounds parameter lower upper
  have timeLower := within.1.trans span.1
  have timeUpper := span.2.trans within.2.2
  have startUpper := within.2.1.trans within.2.2
  have affineTime : time = entry.interval.start + (angular.get index).width * parameter := by
    rewrite [(angular.get index).width_eq]
    rfl
  have actual := (angular.get index).error_le capTransportCircleDifferential capCoefficientExpression
    (9 / 16) 1 1 (by decide) (by decide) time parameter affineTime span.1 span.2
    (by
      have order := Arithmetic.sub_le_sub_right_direct within.2.2 entry.interval.start
      have origin := Arithmetic.sub_le_sub_left_direct within.1 1
      exact order.trans (origin.trans_eq (by ring1)))
    (cap_expression_defined capCoefficientExpression capCoefficientExpression_denominator entry.interval.start)
    (cap_expression_defined capCoefficientExpression capCoefficientExpression_denominator time)
    (cap_word_coefficient_value step source entry.interval.start)
    (cap_word_coefficient_value step source time)
    (cap_expression_secant_bounds capCoefficientExpression capCoefficientExpression_numerator
      capCoefficientExpression_denominator time entry.interval.start timeLower timeUpper within.1 startUpper)
    (cap_expression_value_bounds capCoefficientExpression capCoefficientExpression_numerator
      capCoefficientExpression_denominator entry.interval.start)
  rewrite [← capResidualScale_original] at actual
  exact actual

/-- The actual cap's retained whole source compares with its selected angular word through the saved controllers.

Exact affine occurrence maps and their true jets derive the primitive
endpoint telescope. Original coefficient tables give a fourth-width error;
the actual dyadic occurrence count pays its finite ordered sum. The source
observation, all angular observations and their complete supplied fold stay
execution operands with three independent starts. No connection-source
leaf programme, physical bank, head or comparison factor is rebuilt.
-/
private def capWordSource_comparison {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (saved : CapWordBank step source) (current : Nat)
    (tolerance : Rational) (paid : Word.Bank.Paid saved current capResidualScale (tolerance ^ 2))
    (savedOriginal : saved = (Word.Bank.ofUnit (capWordValues step source)).advance current)
    (reading : Word.Path paid.bank) (angular : Word.Bank.AngularSources paid.bank)
    (indices : List (Word.Path.Index paid.bank)) (inventory : indices = List.ofFn (fun index => index))
    (programs : Word.Path.Index paid.bank → RefinementProgram)
    (programOriginal : ∀ index, programs index = (angular.get index).program)
    (observations : ∀ index, (programs index).Observation)
    (fold : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) indices)
    (epsilon : Rational) (positive : 0 < epsilon) (allocation : 8 * tolerance ^ 2 ≤ epsilon / 512)
    (sourceStart leftStart rightStart : Nat) :
    Equivalence.Comparison (Name.Sampling.approximation sourceObservation.output.name)
      (Name.Sampling.approximation fold.value.name) leftStart rightStart epsilon := by
  let seed := Word.Bank.ofUnit (capWordValues step source)
  have original := paid.seed_eq savedOriginal
  have chain : Interval.Chain 0 1 (paid.bank.entries.map Word.Entry.interval) :=
    Eq.mpr (congrArg (fun selected : CapWordBank step source =>
      Interval.Chain 0 1 (selected.entries.map Word.Entry.interval)) original)
      (seed.advance_chain 0 1 (Word.Bank.ofUnit_chain (capWordValues step source)) paid.index)
  have within (index : Word.Path.Index paid.bank) : (reading.entry index).interval.Within 0 1 := by
    have member := List.getElem_mem index.isLt
    have selected : reading.entry index ∈ (seed.advance paid.index).entries :=
      Eq.mp (congrArg (fun selected : CapWordBank step source => reading.entry index ∈ selected.entries) original)
        member
    exact seed.advance_within 0 1 (Word.Bank.ofUnit_within (capWordValues step source)) paid.index _ selected
  let width := (1 / 2 : Rational) ^ paid.index
  have widths (index : Word.Path.Index paid.bank) :
      (reading.entry index).interval.finish - (reading.entry index).interval.start = width := by
    have selected : reading.entry index ∈ (seed.advance paid.index).entries :=
      Eq.mp (congrArg (fun selected : CapWordBank step source => reading.entry index ∈ selected.entries) original)
        (List.getElem_mem index.isLt)
    exact seed.advance_width (Word.Bank.ofUnit_width (capWordValues step source)) paid.index _ selected
  let map (index : Word.Path.Index paid.bank) (time : Rational) :=
    Affine.sourceParameter (reading.entry index).interval time
  let tangent (index : Word.Path.Index paid.bank) (_ : Rational) :=
    (reading.entry index).interval.finish - (reading.entry index).interval.start
  have endpoints (index : Word.Path.Index paid.bank) :
      (⟨map index 0, map index 1⟩ : Interval) = (reading.entry index).interval := by
    have first : map index 0 = (reading.entry index).interval.start := by
      dsimp only [map, Affine.sourceParameter]
      ring1
    have last : map index 1 = (reading.entry index).interval.finish := by
      dsimp only [map, Affine.sourceParameter]
      ring1
    exact congrArg₂ Interval.mk first last
  have listed : indices.map (fun index => (reading.entry index).interval) =
      paid.bank.entries.map Word.Entry.interval := by
    have mappedInventory := congrArg (List.map (fun index => (reading.entry index).interval)) inventory
    have indexMap := OfFn.Basic.map_ofFn (function := fun index : Word.Path.Index paid.bank => index)
      (transform := fun index => (reading.entry index).interval)
    have entryMap := OfFn.Basic.map_ofFn
      (function := fun index : Fin paid.bank.entries.length => paid.bank.entries[index.val]'index.isLt)
      (transform := Word.Entry.interval)
    have entries := congrArg (List.map Word.Entry.interval) (OfFn.Basic.ofFn_getElem paid.bank.entries)
    exact mappedInventory.trans (indexMap.trans (entryMap.symm.trans entries))
  have intervalOriginal : indices.map (fun index => (⟨map index 0, map index 1⟩ : Interval)) =
      paid.bank.entries.map Word.Entry.interval :=
    (Map.map_congr_left (fun index _ => endpoints index)).trans listed
  have mappedChain : Interval.Chain 0 1 (indices.map (fun index => (⟨map index 0, map index 1⟩ : Interval))) :=
    Eq.mpr (congrArg (Interval.Chain 0 1) intervalOriginal) chain
  let second (index : Word.Path.Index paid.bank) (time : Rational) :=
    (angular.get index).expression.eval ⟨time, 0⟩
  have admitted (index : Word.Path.Index paid.bank) : (programs index).Admits (second index) := by
    rewrite [programOriginal index]
    apply (Step.Angular.admits (angular.get index).program (angular.get index).frozen (angular.get index).width
      (angular.get index).expression (angular.get index).expression_eq (angular.get index).program_eq).congr
    intro time _ _
    dsimp only [second]
    rewrite [(angular.get index).expression_eq]
    exact (Step.Angular.eval _ _ time).symm
  let coefficient (time : Rational) :=
    (⟨Conformal.Square.curveAngular capLengthScale source.differential time, 0⟩ : Canonical)
  let error := capResidualScale * width ^ 4
  have coefficientError (index : Word.Path.Index paid.bank) (time : Rational)
      (lower : 0 ≤ time) (upper : time ≤ 1) : Norm.Basic.normSq
      (coefficient (map index time) * (⟨tangent index time, 0⟩ : Canonical) - second index time) ≤ error := by
    have actual := capWordSource_error step source reading index angular time lower upper (within index)
    have scalar (first last : Rational) :
        (⟨first, 0⟩ : Canonical) * ⟨last, 0⟩ = (⟨last * first, 0⟩ : Canonical) := by
      apply Canonical.ext
      · change first * last - 0 * 0 = last * first
        ring1
      · change first * 0 + 0 * last = 0
        ring1
    let omega := Conformal.Square.curveAngular capLengthScale source.differential
      (Affine.sourceParameter (reading.entry index).interval time)
    let expressionValue := (angular.get index).expression.eval ⟨time, 0⟩
    have angularWidth : (angular.get index).width =
        (reading.entry index).interval.finish - (reading.entry index).interval.start := (angular.get index).width_eq
    have bound : Norm.Basic.normSq
        ((⟨(angular.get index).width * omega, 0⟩ : Canonical) - expressionValue) ≤ error :=
      actual.trans_eq (congrArg (fun selected : Rational => capResidualScale * selected ^ 4)
        (angularWidth.trans (widths index)))
    have spanBound := Eq.mp (congrArg (fun span : Rational =>
      Norm.Basic.normSq ((⟨span * omega, 0⟩ : Canonical) - expressionValue) ≤ error) angularWidth) bound
    exact (congrArg (fun value : Canonical => Norm.Basic.normSq (value - expressionValue))
      (scalar omega ((reading.entry index).interval.finish - (reading.entry index).interval.start))).trans_le spanBound
  have inside (index : Word.Path.Index paid.bank) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ map index time ∧ map index time ≤ 1 := by
    have bounds := (within index).sourceParameter_bounds time lower upper
    exact ⟨(within index).1.trans bounds.1, bounds.2.trans (within index).2.2⟩
  have tangentBound (index : Word.Path.Index paid.bank) (time : Rational) (_ : 0 ≤ time) (_ : time ≤ 1) :
      tangent index time ^ 2 ≤ width ^ 2 := (congrArg (· ^ 2) (widths index)).le
  have displacement (index : Word.Path.Index paid.bank) (x y : Rational)
      (_ : 0 ≤ x) (_ : x ≤ 1) (_ : 0 ≤ y) (_ : y ≤ 1) :
      (map index x - map index y) ^ 2 ≤ width ^ 2 * (x - y) ^ 2 := by
    have difference : map index x - map index y =
        ((reading.entry index).interval.finish - (reading.entry index).interval.start) * (x - y) := by
      dsimp only [map, Affine.sourceParameter]
      ring1
    rewrite [difference, widths index]
    exact (show (width * (x - y)) ^ 2 = width ^ 2 * (x - y) ^ 2 by ring1).le
  have remainder (index : Word.Path.Index paid.bank) (x y : Rational)
      (_ : 0 ≤ x) (_ : x ≤ 1) (_ : 0 ≤ y) (_ : y ≤ 1) :
      (map index x - map index y - tangent index y * (x - y)) ^ 2 ≤ 0 * (x - y) ^ 4 := by
    have difference : map index x - map index y - tangent index y * (x - y) = 0 := by
      dsimp only [map, tangent, Affine.sourceParameter]
      ring1
    rewrite [difference]
    exact (show (0 : Rational) ^ 2 = 0 * (x - y) ^ 4 by ring1).le
  let occurrenceCount : Rational := indices.length
  let tangentScale := width ^ 2 * SideSources.chordProgram.errorScale
  let scale := occurrenceCount * Squares.coordinateSum (indices.map (fun index =>
    8 * (tangentScale + (programs index).errorScale)))
  have scaleNonnegative : 0 ≤ scale :=
    Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
      (Squares.coordinateSum_map_nonnegative _ indices (fun index _ =>
        Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 8)
          ((show (0 : Rational) = 0 + 0 by decide).trans_le
            (Arithmetic.add_le_add_direct
              (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct width)
                SideSources.chordProgram.errorScale_nonneg) (programs index).errorScale_nonneg))))
  let totalError := 8 * quarterRadius capResidualScale paid.index
  have count : indices.length = 2 ^ paid.index := by
    have length := (congrArg List.length inventory).trans OfFn.Basic.length_ofFn
    apply length.trans
    rewrite [congrArg Word.Bank.entries original, Word.Bank.advance_length]
    exact (congrArg (fun length : Nat => 2 ^ paid.index * length)
      (Word.Bank.ofUnit_length (capWordValues step source))).trans (Nat.mul_one _)
  have totalOriginal : totalError =
      8 * (indices.length : Rational) * Squares.coordinateSum (indices.map (fun _ => error)) := by
    have sum := Squares.coordinateSum_map_const indices error
    have countOriginal := congrArg (fun length : Nat => (length : Rational)) count
    have actual := Word.dyadic_count_fourth capResidualScale paid.index
    have associate (count fourth : Rational) : 8 * count * (count * (capResidualScale * fourth)) =
        8 * (count * (count * (capResidualScale * fourth))) := by ring1
    apply Eq.symm
    change 8 * (indices.length : Rational) * Squares.coordinateSum (indices.map (fun _ => error)) = _
    rewrite [sum, countOriginal]
    exact (associate _ _).trans (congrArg (8 * ·) actual)
  have physicalPaid : totalError ≤ epsilon / 512 :=
    (Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 8) paid.payment).le.trans allocation
  exact RefinementProgram.Admits.chain_reparameterization_comparison_ofObservedFold
    (by
      apply (SideSources.reversed_admitted quarter).congr
      intro time _ _
      dsimp only [coefficient]
      rewrite [SideSources.reversed_coefficient, cap_word_angular]
      rfl)
    programs indices map tangent mappedChain (fun _ => width ^ 2) (fun _ => width ^ 2) (fun _ => 0)
    second admitted (fun _ => error) coefficientError inside
    (fun _ => Arithmetic.sq_nonneg_direct width) (fun _ => by decide) tangentBound displacement remainder
    sourceObservation.output sourceObservation.output_original sourceObservation observations fold
    scale totalError scaleNonnegative rfl totalOriginal epsilon positive physicalPaid sourceStart leftStart rightStart

/-- The actual first-cap request pays its saved whole source against the same selected angular observations.

The physical residual target is the original tolerance squared. Its finite
source-output allocation is 512 times eight times that squared tolerance;
the two quantities remain distinct. All original saved banks, source and
angular controllers, chronological starts and complete word folds remain
supplied caches. No winding or endpoint-closure assertion is used.
-/
private def firstCapWordSource_comparison (saved : FirstCapWordBank) (current : Nat)
    (tolerance : Rational) (positive : 0 < tolerance) (paid : FirstCapWordPaid saved current tolerance)
    (savedOriginal : saved =
      (Word.Bank.ofUnit (capWordValues firstCapTransport.chord firstCapWordSource)).advance current)
    (reading : Word.Path paid.bank) (angular : Word.Bank.AngularSources paid.bank)
    (indices : List (Word.Path.Index paid.bank)) (inventory : indices = List.ofFn (fun index => index))
    (programs : Word.Path.Index paid.bank → RefinementProgram)
    (programOriginal : ∀ index, programs index = (angular.get index).program)
    (observations : ∀ index, (programs index).Observation)
    (fold : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) indices)
    (sourceStart leftStart rightStart : Nat) :
    Equivalence.Comparison (Name.Sampling.approximation sourceObservation.output.name)
      (Name.Sampling.approximation fold.value.name) leftStart rightStart (512 * (8 * tolerance ^ 2)) := by
  have squarePositive := Arithmetic.pow_pos_direct positive 2
  have eightPositive := Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 8) squarePositive
  have divisorPositive : (0 : Rational) < 512 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 512) (by decide)
  have epsilonPositive := Arithmetic.mul_pos_direct divisorPositive eightPositive
  have cancel : (512 : Rational) * (512 : Rational)⁻¹ = 1 :=
    Fraction.Field.mul_inv_cancel _ divisorPositive.ne'
  have allocation (target : Rational) : 8 * target ≤ 512 * (8 * target) / 512 := by
    have scalar : 512 * (8 * target) / 512 = 8 * target := by
      rewrite [Fraction.Field.div_eq_mul_inv_direct]
      calc
        _ = (512 * (512 : Rational)⁻¹) * (8 * target) := by ring1
        _ = _ := by rewrite [cancel, Fraction.Field.one_mul]; rfl
    exact scalar.symm.le
  exact capWordSource_comparison firstCapTransport.chord firstCapWordSource saved current tolerance paid
    savedOriginal reading angular indices inventory programs programOriginal observations fold
    (512 * (8 * tolerance ^ 2)) epsilonPositive (allocation (tolerance ^ 2)) sourceStart leftStart rightStart

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data
open Purelib.Data.Rat hiding Interval
open Purelib.Data.Rat.Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Gaussian
open Purelib.Data.List
open Purelib.Geometry.Plane
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison quarterPhase)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Data.Rat renaming Interval → RationalInterval
open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Chain
open Purelib.Integration.Partition

/-- The same original descending coefficient has its positive whole-axis upper bound. -/
private theorem capWord_coefficient_bounds {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (time : Rational) :
    0 ≤ Conformal.Square.curveAngular capLengthScale source.differential time ∧
      Conformal.Square.curveAngular capLengthScale source.differential time ≤ 4 / 3 := by
  rewrite [cap_word_angular]
  have positive : 0 < 1 - time + time * time := (by decide : (0 : Rational) < 3 / 4).trans_le
    (cap_quadratic_floor time)
  exact ⟨Field.div_nonneg_direct (by decide) positive.le,
    (Field.div_le_div_of_nonneg_left_direct (by decide) (by decide : (0 : Rational) < 3 / 4)
      (cap_quadratic_floor time)).trans_eq (by decide)⟩

/-- Every actual retained partial cap increment has its uniform squared-width payment. -/
private theorem capWord_entry_increment {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (entry : Word.Entry capLengthScale
      source.horizontal source.differential) (time width : Rational) (lower : entry.interval.start ≤ time)
    (upper : time - entry.interval.start ≤ width) :
    (entry.values.rotation.point time - 1).normSq ≤ (16 / 9 : Rational) * width ^ 2 := by
  have rotationIncrement (frozen start time : Rational) :
      ((Step.rotation frozen start).point time - 1).normSq ≤ frozen ^ 2 * (time - start) ^ 2 := by
    have actual := Circle.quadratic_product_difference_norm_le (parameter := 1) (by decide)
      (-frozen * (time - start) / 2) 0 0
    rewrite [Circle.quadratic_one, Circle.circle_point_zero] at actual
    let point := (Circle.circle 1).point (-frozen * (time - start) / 2)
    have norm : (point - 1).normSq =
        ((⟨point.re, point.im⟩ : Pair Rational 1) -
          (⟨(1 : Canonical).re, (1 : Canonical).im⟩ : Pair Rational 1) *
            ⟨(1 : Canonical).re, (1 : Canonical).im⟩).norm := by
      dsimp only [Canonical.normSq, Pair.norm]
      simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.one_re,
        Gaussian.Basic.one_im, Pair.sub_re, Pair.sub_im, Pair.mul_re, Pair.mul_im]
      ring1
    rewrite [Step.rotation_point]
    apply norm.trans_le (actual.trans_eq ?_)
    calc
      _ = (4 * (2 : Rational)⁻¹ * (2 : Rational)⁻¹) * frozen ^ 2 * (time - start) ^ 2 := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = _ := by rewrite [show 4 * (2 : Rational)⁻¹ * (2 : Rational)⁻¹ = 1 by decide]; ring1
  have coefficients := capWord_coefficient_bounds step source entry.interval.start
  have coefficient := Arithmetic.pow_le_pow_direct coefficients.1 coefficients.2 2
  have span := Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct lower) upper 2
  have paid := Arithmetic.mul_le_mul_direct coefficient span
    (Arithmetic.pow_nonneg_direct (Arithmetic.sub_nonneg_direct lower) 2) (by decide)
  rewrite [entry.values.rotation_eq]
  exact (rotationIncrement _ _ _).trans
    (paid.trans_eq (by rewrite [show (4 / 3 : Rational) ^ 2 = 16 / 9 by decide]; rfl))

/-- Every original refined prefix and partial cap rotation stays a fixed distance from the identity.

The count and width belong to the same retained dyadic bank. Each full
and partial factor uses its original frozen coefficient and unit norm;
no coarse scan, endpoint comparison or desired count is transported.
-/
private theorem capWord_rotation_displacement {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (depth : Nat) (bank : CapWordBank step source)
    (original : bank = (Word.Bank.ofUnit (capWordValues step source)).advance depth)
    (reading : Word.Path bank) (index : Word.Path.Index bank) (time : Rational)
    (lower : (reading.entry index).interval.start ≤ time)
    (upper : time ≤ (reading.entry index).interval.finish) :
    (reading.rotation index time - 1).normSq ≤ (16 / 9 : Rational) := by
  have countWidth (depth : Nat) :
      ((2 ^ depth : Nat) : Rational) * (((2 ^ depth : Nat) : Rational) *
        (((1 / 2 : Rational) ^ depth) ^ 2)) = 1 := by
    have widthPositive := Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 1 / 2) depth
    have squarePositive := Arithmetic.pow_pos_direct widthPositive 2
    apply Fraction.Field.mul_right_cancel_of_ne squarePositive.ne'
    have actual := Word.dyadic_count_fourth 1 depth
    rewrite [← Word.dyadic_width_square] at actual
    have reassociate (count width : Rational) :
        (count * (count * width ^ 2)) * width ^ 2 = count * (count * (1 * width ^ 4)) := by ring1
    exact (reassociate _ _).trans (actual.trans (Fraction.Field.one_mul _).symm)
  let seed := Word.Bank.ofUnit (capWordValues step source)
  let width := (1 / 2 : Rational) ^ depth
  have spans : ∀ entry ∈ bank.entries, entry.interval.Within 0 1 ∧
      entry.interval.finish - entry.interval.start = width := by
    intro entry member
    have selected : entry ∈ (seed.advance depth).entries :=
      Eq.mp (congrArg (fun selected : CapWordBank step source => entry ∈ selected.entries) original) member
    exact ⟨seed.advance_within 0 1 (Word.Bank.ofUnit_within (capWordValues step source)) depth _ selected,
      seed.advance_width (Word.Bank.ofUnit_width (capWordValues step source)) depth _ selected⟩
  have full : ∀ entry ∈ bank.entries.take index.val,
      (entry.rotation - 1).normSq ≤ (16 / 9 : Rational) * width ^ 2 := by
    intro entry member
    have actual := spans entry (List.mem_of_mem_take member)
    exact capWord_entry_increment step source entry entry.interval.finish width actual.1.2.1 actual.2.le
  have actual := spans (reading.entry index) (List.getElem_mem index.isLt)
  have partialBound := capWord_entry_increment step source (reading.entry index) time width lower
    ((Arithmetic.sub_le_sub_right_direct upper (reading.entry index).interval.start).trans_eq actual.2)
  have paid := reading.rotation_sub_one_le index time ((16 / 9 : Rational) * width ^ 2) full partialBound
  have count : bank.entries.length = 2 ^ depth := by
    rewrite [congrArg Word.Bank.entries original, Word.Bank.advance_length]
    exact (congrArg (fun length : Nat => 2 ^ depth * length)
      (Word.Bank.ofUnit_length (capWordValues step source))).trans (Nat.mul_one _)
  have occurrence : index.val + 1 ≤ 2 ^ depth := (Nat.succ_le_of_lt index.isLt).trans_eq count
  have indexLe := Fraction.Cast.Order.natCast_le_direct occurrence
  rewrite [Fraction.Cast.natCast_add_direct] at indexLe
  have indexNonnegative : 0 ≤ (index.val : Rational) + 1 :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le (Arithmetic.add_le_add_direct
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) (by decide))
  have squared := Arithmetic.pow_le_pow_direct indexNonnegative indexLe 2
  have boundNonnegative := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 16 / 9)
    (Arithmetic.pow_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide : (0 : Rational) ≤ 1 / 2) depth) 2)
  apply paid.trans
  have dominated := Arithmetic.mul_le_mul_of_nonneg_right_direct squared boundNonnegative
  apply (show _ = ((index.val : Rational) + 1) ^ 2 * ((16 / 9 : Rational) * width ^ 2) by ring1).trans_le
  apply dominated.trans_eq
  have cancel := countWidth depth
  calc
    _ = (16 / 9 : Rational) * (((2 ^ depth : Nat) : Rational) *
      (((2 ^ depth : Nat) : Rational) * width ^ 2)) := by ring1
    _ = _ := by rewrite [cancel]; ring1

/-- The same normalized cap rotation has its genuine uniform positive real floor. -/
private theorem capWord_rotation_real_lower {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (depth : Nat) (bank : CapWordBank step source)
    (original : bank = (Word.Bank.ofUnit (capWordValues step source)).advance depth)
    (reading : Word.Path bank) (index : Word.Path.Index bank) (time : Rational)
    (lower : (reading.entry index).interval.start ≤ time)
    (upper : time ≤ (reading.entry index).interval.finish) :
    (1 / 9 : Rational) ≤ (reading.rotation index time).re := by
  have paid := capWord_rotation_displacement step source depth bank original reading index time lower upper
  have unit := reading.rotation_normSq index time
  have identity (value : Canonical) (unit : value.normSq = 1) :
      2 - (value - 1).normSq = 2 * value.re := by
    have scalar : 2 - (value - 1).normSq = 2 * value.re + (1 - value.normSq) := by
      dsimp only [Canonical.normSq]
      simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.one_re, Gaussian.Basic.one_im]
      ring1
    exact scalar.trans (by rewrite [unit]; ring1)
  have bound := Arithmetic.sub_le_sub_left_direct paid 2
  rewrite [identity _ unit, show (2 : Rational) - 16 / 9 = 2 * (1 / 9) by decide] at bound
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := 2) _ (by decide)
  exact (show (1 / 9 : Rational) * 2 = 2 * (1 / 9) by ring1).trans_le
    (bound.trans_eq (by ring1))

/-- The original retained source map reads the same actual chord length factor. -/
private theorem capWord_length_reading {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (time : Rational) :
    capLengthScale.eval (Point.environment (source.coordinates.eval (⟨time, 0⟩ : Point Rational))) =
      1 / (1 - time + time * time) := by
  have point := (congrArg (fun map : Point.RationalMap => map.eval (⟨time, 0⟩ : Point Rational))
    source.coordinates_eq).trans (capStep_map_point quarter 2 step time)
  exact (congrArg (fun point : Point Rational => capLengthScale.eval (Point.environment point)) point).trans
    (capStep_chord_length quarter step time)

/-- Initial phase i and the positive true radial factor put the actual refined physical field above a fixed line.

The retained physical prefix telescopes with the same original cap source
and metric scale. This is the actual field value, independent of source
observations, winding counts and every coarse physical scan.
-/
private theorem capWord_physical_imag_lower {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (depth : Nat) (bank : CapWordBank step source)
    (original : bank = (Word.Bank.ofUnit (capWordValues step source)).advance depth)
    (reading : Word.Path bank) (index : Word.Path.Index bank) (time : Rational)
    (lower : (reading.entry index).interval.start ≤ time)
    (upper : time ≤ (reading.entry index).interval.finish) :
    (1 / 12 : Rational) ≤ ((⟨0, 1⟩ : Canonical) * reading.point index time).im := by
  let seed := Word.Bank.ofUnit (capWordValues step source)
  have chain : Interval.Chain 0 1 (bank.entries.map Word.Entry.interval) :=
    Eq.mpr (congrArg (fun selected : CapWordBank step source =>
      Interval.Chain 0 1 (selected.entries.map Word.Entry.interval)) original)
      (seed.advance_chain 0 1 (Word.Bank.ofUnit_chain (capWordValues step source)) depth)
  have actual := reading.normalization index 0 1 time chain (cap_word_domain step source 0)
    (cap_word_domain step source time) (fun entry _ =>
      ⟨cap_word_domain step source entry.interval.start, cap_word_domain step source entry.interval.finish⟩)
  rewrite [cap_word_initialScale, capWord_length_reading] at actual
  have reciprocal (value : Rational) (positive : 0 < value) : 1 / (1 / value) = value := by
    have inversePositive := Field.div_pos_direct (by decide : (0 : Rational) < 1) positive
    apply Fraction.Field.mul_right_cancel_of_ne inversePositive.ne'
    calc
      _ = 1 := ExplicitField.div_mul_cancel _ inversePositive.ne'
      _ = _ := by
        rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul]
        exact (Fraction.Field.mul_inv_cancel value positive.ne').symm
  rewrite [reciprocal _ ((by decide : (0 : Rational) < 3 / 4).trans_le (cap_quadratic_floor time))] at actual
  have imaginary : ((⟨0, 1⟩ : Canonical) * reading.point index time).im =
      (1 - time + time * time) * (reading.rotation index time).re := by
    rewrite [actual]
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
    ring1
  have real := capWord_rotation_real_lower step source depth bank original reading index time lower upper
  have bound := Arithmetic.mul_le_mul_direct (cap_quadratic_floor time) real
    (show (0 : Rational) ≤ 1 / 9 by decide)
    ((show (0 : Rational) ≤ 3 / 4 by decide).trans (cap_quadratic_floor time))
  exact (show (1 / 12 : Rational) = (3 / 4) * (1 / 9) by decide).trans_le (bound.trans_eq imaginary.symm)

/-- Every initial scalar retains the same literal normalizer denominator table. -/
private theorem capWord_normalizer_denominator (initial : Rational) :
    (RationalFunction.div (RationalFunction.constant initial) capLengthScale).denominator = Sparse.constant 2 := by
  rfl

/-- The actual source coordinates give every retained step's original normalizer its positive denominator floors. -/
private theorem capWord_normalizer_floors {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (initial time : Rational) :
    (4 : Rational) ≤ (Step.normalizerMap capLengthScale source.coordinates initial).x.denominator.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 ∧
    (1 : Rational) ≤ (Step.normalizerMap capLengthScale source.coordinates initial).y.denominator.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 := by
  let input := RationalFunction.div (RationalFunction.constant initial) capLengthScale
  let environment := Point.environment (⟨time, 0⟩ : Point Rational)
  let coordinates := Point.environment source.coordinates
  have coordinateBounds (axis : Fin 2) : (1 : Rational) ≤
      (coordinates axis).denominator.eval environment := by
    dsimp only [coordinates, environment]
    rewrite [source.coordinates_eq]
    exact cap_source_map_denominator_lower quarter 2 step time axis
  have outer : input.denominator.eval (fun axis => (coordinates axis).eval environment) = 2 := by
    rewrite [capWord_normalizer_denominator, Sparse.eval_constant]
    rfl
  have first := input.compose_denominator_lower coordinates environment coordinateBounds
    ((by decide : (0 : Rational) ≤ 2).trans_eq outer.symm)
  constructor
  · have bound : (2 : Rational) ≤ (Step.normalizerMap capLengthScale source.coordinates initial).x.denominator.eval
        environment := outer.symm.le.trans first
    exact (show (4 : Rational) = 2 ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide) bound 2)
  · change (1 : Rational) ≤ (Sparse.constant 1).eval environment ^ 2
    rewrite [Sparse.eval_constant]
    decide

/-- The actual scaled-prefix physical curve retains its original denominator floor and every pole. -/
private theorem capWord_physical_denominator_lower {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (index : Word.Path.Index bank) (time : Rational) :
    (4 : Rational) ≤ ((reading.physicalCurve index (⟨0, 1⟩ : Canonical)).denominatorAt time).normSq := by
  have floors := capWord_normalizer_floors step source
    (capLengthScale.eval (Point.environment (source.coordinates.eval
      (⟨(reading.entry index).interval.start, 0⟩ : Point Rational)))) time
  have paid := (reading.entry index).values.physical_denominator_lower time 4 1
    (by decide) (by decide) floors.1 floors.2
  rewrite [Fraction.Field.mul_one_direct] at paid
  rewrite [reading.physicalCurve_original]
  exact paid

/-- The same retained physical quotient is genuinely defined at every rational source time. -/
private theorem capWord_physical_defined {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (index : Word.Path.Index bank) (time : Rational) :
    (reading.physicalCurve index (⟨0, 1⟩ : Canonical)).denominatorAt time ≠ 0 := by
  intro zero
  have paid := capWord_physical_denominator_lower step source reading index time
  rewrite [zero] at paid
  change (4 : Rational) ≤ 0 at paid
  exact (by decide : ¬ (4 : Rational) ≤ 0) paid

/-- The independently established imaginary floor bounds the same physical quotient norm. -/
private theorem capWord_physical_point_lower {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (depth : Nat) (bank : CapWordBank step source)
    (original : bank = (Word.Bank.ofUnit (capWordValues step source)).advance depth)
    (reading : Word.Path bank) (index : Word.Path.Index bank) (time : Rational)
    (lower : (reading.entry index).interval.start ≤ time)
    (upper : time ≤ (reading.entry index).interval.finish) :
    (1 / 12 : Rational) ^ 2 ≤ ((reading.physicalCurve index (⟨0, 1⟩ : Canonical)).point time).normSq := by
  have imaginary := capWord_physical_imag_lower step source depth bank original reading index time lower upper
  have squared := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 / 12) imaginary 2
  have norm (value : Canonical) : value.im ^ 2 ≤ value.normSq := by
    exact (show value.im ^ 2 = 0 + value.im ^ 2 by ring1).trans_le
      ((Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct value.re)
        (Basic.le_refl (value.im ^ 2))).trans_eq (by dsimp only [Canonical.normSq]; ring1))
  exact (squared.trans (norm _)).trans_eq (congrArg Canonical.normSq
    (reading.physicalCurve_point index (⟨0, 1⟩ : Canonical) time).symm)

/-- A retained actual physical curve/preparation pair keeps the original bounded occurrence and product jet.

This exact tuple view contains only the missing physical curve and its
existing Prepared owner, with both original factory equations. A supplied
complete pair is adopted before either curve or preparation is computed.
-/
private def CapWordPhysical {quarter : Quadrant} (step : CapStep quarter 2) (source : CapWordSource step)
    {bank : CapWordBank step source} (reading : Word.Path bank) (index : Word.Path.Index bank) : Type :=
  Σ target : { curve : RationalCurve // curve = reading.physicalCurve index (⟨0, 1⟩ : Canonical) },
    { prepared : Prepared target.val (reading.entry index).interval.start (reading.entry index).interval.finish //
      prepared.differential = reading.physicalDifferential index (⟨0, 1⟩ : Canonical) target.val target.property }

/-- Adopt the original physical pair or prepare its missing curve and scaled numerator jet once. -/
private def prepareCapWordPhysical {quarter : Quadrant} (step : CapStep quarter 2) (source : CapWordSource step)
    {bank : CapWordBank step source} (reading : Word.Path bank) (index : Word.Path.Index bank)
    (cached : Option (CapWordPhysical step source reading index)) : CapWordPhysical step source reading index :=
  match cached with
  | some saved => saved
  | none =>
    let target := reading.physicalCurve index (⟨0, 1⟩ : Canonical)
    let differential := reading.physicalDifferential index (⟨0, 1⟩ : Canonical) target rfl
    let prepared := Prepared.ofDifferential differential
      (reading.entry index).interval.start (reading.entry index).interval.finish
    ⟨⟨target, rfl⟩, ⟨prepared, Prepared.ofDifferential_differential _ _ _⟩⟩

/-- The complete supplied actual physical pair survives the constructor unchanged. -/
private theorem prepareCapWordPhysical_saved {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (index : Word.Path.Index bank) (cached : CapWordPhysical step source reading index) :
    prepareCapWordPhysical step source reading index (some cached) = cached := by rfl

/-- The complete missing-data factory retains the original physical curve and shares its supplied denominator jet. -/
private theorem prepareCapWordPhysical_original {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (index : Word.Path.Index bank) (cached : Option (CapWordPhysical step source reading index)) :
    prepareCapWordPhysical step source reading index cached =
      match cached with
      | some saved => saved
      | none =>
        let target := reading.physicalCurve index (⟨0, 1⟩ : Canonical)
        let differential := reading.physicalDifferential index (⟨0, 1⟩ : Canonical) target rfl
        let prepared := Prepared.ofDifferential differential
          (reading.entry index).interval.start (reading.entry index).interval.finish
        (⟨⟨target, rfl⟩, ⟨prepared, Prepared.ofDifferential_differential _ _ _⟩⟩ :
          CapWordPhysical step source reading index) := by rfl

/-- The same selected physical interval is genuinely proper by its retained dyadic width. -/
private theorem capWordPhysical_proper {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (depth : Nat) (bank : CapWordBank step source)
    (original : bank = (Word.Bank.ofUnit (capWordValues step source)).advance depth)
    (reading : Word.Path bank) (index : Word.Path.Index bank)
    (cached : CapWordPhysical step source reading index) : cached.2.val.edge.start < cached.2.val.edge.stop := by
  have member : reading.entry index ∈ ((Word.Bank.ofUnit (capWordValues step source)).advance depth).entries :=
    Eq.mp (congrArg (fun selected : CapWordBank step source => reading.entry index ∈ selected.entries) original)
      (List.getElem_mem index.isLt)
  have width := (Word.Bank.ofUnit (capWordValues step source)).advance_width
    (Word.Bank.ofUnit_width (capWordValues step source)) depth _ member
  rewrite [cached.2.val.edge_start, cached.2.val.edge_stop]
  exact Arithmetic.lt_of_sub_pos_direct (width.symm ▸
    Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 1 / 2) depth)

/-- The actual cached physical curve carries its original comparison type without replacing an occurrence owner. -/
private def CapWordComparison {quarter : Quadrant} (step : CapStep quarter 2) (source : CapWordSource step)
    {bank : CapWordBank step source} (reading : Word.Path bank) (index : Word.Path.Index bank)
    (cached : CapWordPhysical step source reading index) : Type := Comparison cached.2.val.edge (1 : Rational)

/-- Actual denominator and imaginary floors construct clearance of the same retained quotient preparation. -/
private def capWordPhysicalClearance {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (depth : Nat) (bank : CapWordBank step source)
    (original : bank = (Word.Bank.ofUnit (capWordValues step source)).advance depth)
    (reading : Word.Path bank) (index : Word.Path.Index bank)
    (cached : CapWordPhysical step source reading index) (interval : RationalInterval.Bounds)
    (inside : ∀ time, interval.Contains time →
      (reading.entry index).interval.start ≤ time ∧ time ≤ (reading.entry index).interval.finish) :
    Certificate cached.2.val.edge.realPart cached.2.val.edge.imagPart interval :=
  cached.2.val.clearance interval 4 ((1 / 12) ^ 2) (by decide)
    (Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 1 / 12) 2)
    (fun time _ => Eq.mpr (congrArg (fun curve : RationalCurve => curve.denominatorAt time ≠ 0)
      cached.1.property) (capWord_physical_defined step source reading index time))
    (fun time _ => Eq.mpr (congrArg (fun curve : RationalCurve => (4 : Rational) ≤
      (curve.denominatorAt time).normSq) cached.1.property)
        (capWord_physical_denominator_lower step source reading index time))
    (fun time member => Eq.mpr (congrArg (fun curve : RationalCurve => (1 / 12 : Rational) ^ 2 ≤
      (curve.point time).normSq) cached.1.property)
        (capWord_physical_point_lower step source depth bank original reading index time
          (inside time member).1 (inside time member).2))

/-- Scan one missing original physical comparison after deriving its true interval and quantitative clearance. -/
private def capWordComparisonOfPhysical {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (depth : Nat) (bank : CapWordBank step source)
    (original : bank = (Word.Bank.ofUnit (capWordValues step source)).advance depth)
    (reading : Word.Path bank) (index : Word.Path.Index bank)
    (cached : CapWordPhysical step source reading index) : CapWordComparison step source reading index cached := by
  have proper := capWordPhysical_proper step source depth bank original reading index cached
  let interval : RationalInterval.Bounds := ⟨cached.2.val.edge.start, cached.2.val.edge.stop, proper.le⟩
  have inside (time : Rational) (member : interval.Contains time) :
      (reading.entry index).interval.start ≤ time ∧ time ≤ (reading.entry index).interval.finish :=
    ⟨Eq.mp (congrArg (fun bound : Rational => bound ≤ time) cached.2.val.edge_start) member.1,
      Eq.mp (congrArg (fun bound : Rational => time ≤ bound) cached.2.val.edge_stop) member.2⟩
  let clearance := capWordPhysicalClearance step source depth bank original reading index cached interval inside
  exact Comparison.scan cached.2.val.edge (by decide) proper clearance

/-- Adopt an independent actual physical comparison before computing its genuinely missing clearance or scan.

The existing scanner retains its original resolution, endpoint samples,
cut convention and raw reading. No scan is transported from the old coarse
cap or reset rotation, and the original physical curve remains an operand.
-/
private def prepareCapWordComparison {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (depth : Nat) (bank : CapWordBank step source)
    (original : bank = (Word.Bank.ofUnit (capWordValues step source)).advance depth)
    (reading : Word.Path bank) (index : Word.Path.Index bank)
    (cached : CapWordPhysical step source reading index)
    (retained : Option (CapWordComparison step source reading index cached)) :
    CapWordComparison step source reading index cached :=
  match retained with
  | some saved => saved
  | none => capWordComparisonOfPhysical step source depth bank original reading index cached

/-- An independent supplied physical comparison returns before any preparation or scan. -/
private theorem prepareCapWordComparison_saved {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (depth : Nat) (bank : CapWordBank step source)
    (original : bank = (Word.Bank.ofUnit (capWordValues step source)).advance depth)
    (reading : Word.Path bank) (index : Word.Path.Index bank)
    (cached : CapWordPhysical step source reading index) (retained : Comparison cached.2.val.edge (1 : Rational)) :
    prepareCapWordComparison step source depth bank original reading index cached (some retained) = retained := by rfl

/-- The complete independent-scan factory adopts a supplied comparison before its missing-data operation. -/
private theorem prepareCapWordComparison_original {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (depth : Nat) (bank : CapWordBank step source)
    (original : bank = (Word.Bank.ofUnit (capWordValues step source)).advance depth)
    (reading : Word.Path bank) (index : Word.Path.Index bank)
    (cached : CapWordPhysical step source reading index)
    (retained : Option (CapWordComparison step source reading index cached)) :
    prepareCapWordComparison step source depth bank original reading index cached retained =
      match retained with
      | some saved => saved
      | none => capWordComparisonOfPhysical step source depth bank original reading index cached := by rfl

/-- The retained actual curve keeps both open physical-prefix endpoints and its original product-jet equation. -/
private theorem capWordPhysical_endpoints {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (index : Word.Path.Index bank) (cached : CapWordPhysical step source reading index) :
    cached.1.val.point (reading.entry index).interval.start =
      (⟨0, 1⟩ : Canonical) * reading.physicalPrefix index.val index.isLt.le ∧
    cached.1.val.point (reading.entry index).interval.finish =
      (⟨0, 1⟩ : Canonical) * reading.physicalPrefix (index.val + 1) index.isLt ∧
    cached.2.val.differential =
      reading.physicalDifferential index (⟨0, 1⟩ : Canonical) cached.1.val cached.1.property :=
  ⟨reading.physicalCurve_start index (⟨0, 1⟩ : Canonical) cached.1.val cached.1.property
    (cap_word_domain step source _), reading.physicalCurve_finish index (⟨0, 1⟩ : Canonical)
      cached.1.val cached.1.property, cached.2.property⟩

/-- The independent physical scan has zero cut crossings by the actual cleared-edge imaginary sign. -/
private theorem capWordPhysical_crossings {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (depth : Nat) (bank : CapWordBank step source)
    (original : bank = (Word.Bank.ofUnit (capWordValues step source)).advance depth)
    (reading : Word.Path bank) (index : Word.Path.Index bank)
    (cached : CapWordPhysical step source reading index) (comparison : Comparison cached.2.val.edge (1 : Rational)) :
    comparison.traversal.crossings = 0 := by
  have lowerTime := comparison.start_eq.trans cached.2.val.edge_start
  have upperTime := comparison.stop_eq.trans cached.2.val.edge_stop
  have signs (time : Rational) (member : comparison.interval.Contains time) :
      Sign.ofCoordinate (cached.2.val.edge.imagPart.eval time) = .positive := by
    have lower := Eq.mp (congrArg (fun bound : Rational => bound ≤ time) lowerTime) member.1
    have upper := Eq.mp (congrArg (fun bound : Rational => time ≤ bound) upperTime) member.2
    have defined : cached.1.val.denominatorAt time ≠ 0 :=
      Eq.mpr (congrArg (fun curve : RationalCurve => curve.denominatorAt time ≠ 0) cached.1.property)
        (capWord_physical_defined step source reading index time)
    have actual := (by decide : (0 : Rational) < 1 / 12).trans_le
      (capWord_physical_imag_lower step source depth bank original reading index time lower upper)
    have point : 0 < (cached.1.val.point time).im :=
      Eq.mpr (congrArg (fun curve : RationalCurve => 0 < (curve.point time).im) cached.1.property)
        (actual.trans_eq (congrArg Canonical.im
          (reading.physicalCurve_point index (⟨0, 1⟩ : Canonical) time).symm))
    exact Sign.ofCoordinate_of_pos (cached.2.val.imagPart_pos time defined point)
  exact comparison.traversal.crossings_eq.trans
    (comparison.traversal.cover.crossings_eq_zero_of_imaginary_sign .positive signs)

/-- The independent raw index retains both actual endpoint phases and its original factor four. -/
private theorem capWordPhysical_raw {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (index : Word.Path.Index bank) (cached : CapWordPhysical step source reading index)
    (comparison : Comparison cached.2.val.edge (1 : Rational)) :
    cached.2.val.edge.doubledWinding =
      quarterPhase cached.2.val.edge cached.2.val.edge.stop -
        quarterPhase cached.2.val.edge cached.2.val.edge.start + 4 * comparison.traversal.crossings :=
  comparison.raw_eq

/-- Zero cut crossings retain the actual open endpoint branch carry in the full winding. -/
private theorem capWordPhysical_winding {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (depth : Nat) (bank : CapWordBank step source)
    (original : bank = (Word.Bank.ofUnit (capWordValues step source)).advance depth)
    (reading : Word.Path bank) (index : Word.Path.Index bank)
    (cached : CapWordPhysical step source reading index) (comparison : Comparison cached.2.val.edge (1 : Rational)) :
    comparison.traversal.turn.winding =
      -Turn.Direction.branchCarry comparison.traversal.initial.direction comparison.traversal.terminal.direction := by
  have zero : comparison.traversal.crossings = 0 :=
    capWordPhysical_crossings step source depth bank original reading index cached comparison
  have scalar (winding carry : Int) (balance : 0 = winding + carry) : winding = -carry := by
    calc
      _ = winding + carry - carry := by ring1
      _ = _ := by rewrite [← balance]; ring1
  exact scalar comparison.traversal.turn.winding
    (Turn.Direction.branchCarry comparison.traversal.initial.direction comparison.traversal.terminal.direction)
    (zero.symm.trans comparison.crossings_eq_winding_add_cut)

/-- The actual requested first cap keeps its original i continuation and derives its independent physical scan reading.

The paid bank is the same retained dyadic successor used for residual and
source payments. Neither the old complete observations nor their starts
are changed. The result retains the open endpoint correction and does not
assert vector closure, zero winding or an exact parallel solution.
-/
private theorem firstCapWordPhysical_reading (saved : FirstCapWordBank) (current : Nat)
    (tolerance : Rational) (paid : Word.Bank.Paid saved current capResidualScale (tolerance ^ 2))
    (savedOriginal : saved =
      (Word.Bank.ofUnit (capWordValues firstCapTransport.chord firstCapWordSource)).advance current)
    (reading : Word.Path paid.bank) (index : Word.Path.Index paid.bank)
    (cached : CapWordPhysical firstCapTransport.chord firstCapWordSource reading index)
    (comparison : Comparison cached.2.val.edge (1 : Rational)) :
    comparison.traversal.crossings = 0 ∧
      cached.2.val.edge.doubledWinding = quarterPhase cached.2.val.edge cached.2.val.edge.stop -
        quarterPhase cached.2.val.edge cached.2.val.edge.start + 4 * comparison.traversal.crossings ∧
      comparison.traversal.turn.winding =
        -Turn.Direction.branchCarry comparison.traversal.initial.direction comparison.traversal.terminal.direction := by
  have original := paid.seed_eq savedOriginal
  exact ⟨capWordPhysical_crossings firstCapTransport.chord firstCapWordSource paid.index paid.bank original
    reading index cached comparison, capWordPhysical_raw firstCapTransport.chord firstCapWordSource
      reading index cached comparison, capWordPhysical_winding firstCapTransport.chord firstCapWordSource
        paid.index paid.bank original reading index cached comparison⟩

/-- The saved angular programme admits the negative turning coefficient of the independently scanned physical cache.

The retained physical curve and its Prepared differential are the original
source of both the angular coefficient and scan. The old programme and its
complete observations are untouched; no affine source or controller is
prepared to obtain this admission.
-/
private theorem capWordPhysical_admitted {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (depth : Nat) (bank : CapWordBank step source)
    (original : bank = (Word.Bank.ofUnit (capWordValues step source)).advance depth)
    (reading : Word.Path bank) (index : Word.Path.Index bank)
    (cached : CapWordPhysical step source reading index) (angular : Word.Bank.AngularSources bank) :
    (angular.get index).program.Admits (fun parameter => -cached.2.val.turningCoefficient 1 parameter) := by
  let seed := Word.Bank.ofUnit (capWordValues step source)
  have chain : Interval.Chain 0 1 (bank.entries.map Word.Entry.interval) :=
    Eq.mpr (congrArg (fun selected : CapWordBank step source =>
      Interval.Chain 0 1 (selected.entries.map Word.Entry.interval)) original)
      (seed.advance_chain 0 1 (Word.Bank.ofUnit_chain (capWordValues step source)) depth)
  have factorNonzero : (⟨0, 1⟩ : Canonical) ≠ 0 := by
    intro zero
    exact (by decide : (1 : Rational) ≠ 0) (congrArg Canonical.im zero)
  have actual := reading.physical_angularSource_admits index (angular.get index)
    (⟨0, 1⟩ : Canonical) factorNonzero cached.1.val cached.1.property cached.2.val.differential
    capTransportCircleDifferential 0 1 chain (cap_word_domain step source 0)
    (fun entry _ => ⟨cap_word_domain step source entry.interval.start,
      cap_word_domain step source entry.interval.finish⟩)
    (fun parameter _ _ => cap_word_domain step source
      (Affine.sourceParameter (reading.entry index).interval parameter))
  apply actual.congr
  intro parameter _ _
  dsimp only [Prepared.turningCoefficient, Prepared.position, Prepared.tangent, Affine.sourceParameter]
  apply Canonical.ext <;> simp only [Gaussian.Basic.neg_re, Gaussian.Basic.neg_im] <;> ring1

/-- Adjacent original physical occurrences meet through the SAME retained prefix object, independently of scans. -/
private theorem capWordPhysical_meeting {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (before after : Word.Path.Index bank) (adjacent : before.val + 1 = after.val)
    (first : CapWordPhysical step source reading before) (last : CapWordPhysical step source reading after) :
    first.1.val.point (reading.entry before).interval.finish =
      last.1.val.point (reading.entry after).interval.start := by
  have prefixReading (first last : Nat) (firstBound : first ≤ bank.entries.length)
      (lastBound : last ≤ bank.entries.length) (same : first = last) :
      reading.physicalPrefix first firstBound = reading.physicalPrefix last lastBound := by
    cases same
    rfl
  have same := prefixReading _ _ before.isLt after.isLt.le adjacent
  exact (capWordPhysical_endpoints step source reading before first).2.1.trans
    ((congrArg ((⟨0, 1⟩ : Canonical) * ·) same).trans
      (capWordPhysical_endpoints step source reading after last).1.symm)

/-- Distinct adjacent physical comparisons retain their own samples and agree by genuine physical endpoint incidence. -/
private theorem capWordPhysical_samples_meet {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (before after : Word.Path.Index bank) (adjacent : before.val + 1 = after.val)
    (first : CapWordPhysical step source reading before) (last : CapWordPhysical step source reading after)
    (firstScan : Comparison first.2.val.edge (1 : Rational)) (lastScan : Comparison last.2.val.edge (1 : Rational)) :
    firstScan.traversal.terminal.direction = lastScan.traversal.initial.direction := by
  have firstTime := firstScan.stop_eq.trans first.2.val.edge_stop
  have lastTime := lastScan.start_eq.trans last.2.val.edge_start
  have meeting := (congrArg first.1.val.point firstTime).trans
    ((capWordPhysical_meeting step source reading before after adjacent first last).trans
      (congrArg last.1.val.point lastTime).symm)
  have firstDefined : first.1.val.denominatorAt firstScan.interval.upper ≠ 0 :=
    Eq.mpr (congrArg (fun curve : RationalCurve => curve.denominatorAt firstScan.interval.upper ≠ 0)
      first.1.property) (capWord_physical_defined step source reading before firstScan.interval.upper)
  have lastDefined : last.1.val.denominatorAt lastScan.interval.lower ≠ 0 :=
    Eq.mpr (congrArg (fun curve : RationalCurve => curve.denominatorAt lastScan.interval.lower ≠ 0)
      last.1.property) (capWord_physical_defined step source reading after lastScan.interval.lower)
  exact first.2.val.sample_direction_eq_of_point_eq last.2.val 1 firstScan.interval.upper lastScan.interval.lower
    firstScan.traversal.terminal lastScan.traversal.initial firstDefined lastDefined meeting

/-- The original ordered bounded occurrence view constructs the genuine non-reset physical scan path.

The final occurrence and its original bound are supplied explicitly. No
closed bank length is normalized, no final index is rebuilt, and all
source/curve/preparation/comparison owners remain the supplied families.
-/
private theorem capWordPhysical_path {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (last : Word.Path.Index bank) (terminal : last.val + 1 = bank.entries.length)
    (indices : List (Word.Path.Index bank))
    (inventory : indices = List.ofFn (fun index : Word.Path.Index bank => index))
    (cached : ∀ index, CapWordPhysical step source reading index)
    (comparisons : ∀ index, Comparison (cached index).2.val.edge (1 : Rational)) :
    PathEndpoints (fun index => (comparisons index).traversal.initial.direction)
      (fun index => (comparisons index).traversal.terminal.direction)
      indices
      (comparisons ⟨0, (Nat.zero_lt_succ last.val).trans_eq terminal⟩).traversal.initial.direction
      (comparisons last).traversal.terminal.direction := by
  let indexAt (index : Fin (last.val + 1)) : Word.Path.Index bank :=
    ⟨index.val, index.isLt.trans_eq terminal⟩
  have adjacent (index : Fin last.val) :
      (comparisons (indexAt index.castSucc)).traversal.terminal.direction =
        (comparisons (indexAt index.succ)).traversal.initial.direction :=
    capWordPhysical_samples_meet step source reading (indexAt index.castSucc) (indexAt index.succ) rfl
      (cached _) (cached _) (comparisons _) (comparisons _)
  have path := PathBoundary.pathEndpoints_ofFn (fun index => (comparisons index).traversal.initial.direction)
    (fun index => (comparisons index).traversal.terminal.direction) indexAt adjacent
  have same : indexAt (Fin.last last.val) = last := Fin.ext rfl
  have complete := path.castFinish (congrArg (fun index => (comparisons index).traversal.terminal.direction) same)
  have views (first last : Nat) (same : first = last) :
      List.ofFn (fun index : Fin first => (⟨index.val, index.isLt.trans_eq same⟩ : Fin last)) =
        List.ofFn (fun index : Fin last => index) := by
    cases same
    rfl
  have word : List.ofFn indexAt = indices := (views _ _ terminal).trans inventory.symm
  exact Eq.mp (congrArg (fun word : List (Word.Path.Index bank) => PathEndpoints
    (fun index => (comparisons index).traversal.initial.direction)
    (fun index => (comparisons index).traversal.terminal.direction) word
    (comparisons ⟨0, (Nat.zero_lt_succ last.val).trans_eq terminal⟩).traversal.initial.direction
    (comparisons last).traversal.terminal.direction) word) complete

/-- The same independent physical comparisons derive zero cut sum on every original ordered occurrence list.

Repeated original occurrences remain separate list entries. The raw
endpoint and full-lift laws consume the genuine path above through the
existing Comparison.sum_raw_of_path and sum_winding_of_path engines;
this cut sum does not erase their open endpoint terms or branch carry.
-/
private theorem capWordPhysical_cutSum {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (depth : Nat) (bank : CapWordBank step source)
    (original : bank = (Word.Bank.ofUnit (capWordValues step source)).advance depth)
    (reading : Word.Path bank) (cached : ∀ index, CapWordPhysical step source reading index)
    (comparisons : ∀ index, Comparison (cached index).2.val.edge (1 : Rational))
    (indices : List (Word.Path.Index bank)) :
    (indices.map (fun index => (comparisons index).traversal.crossings)).foldl Int.add 0 = 0 := by
  induction indices with
  | nil => rfl
  | cons index tail previous =>
      change (tail.map (fun index => (comparisons index).traversal.crossings)).foldl Int.add
        (0 + (comparisons index).traversal.crossings) = 0
      have current : (comparisons index).traversal.crossings = 0 :=
        capWordPhysical_crossings step source depth bank original reading index (cached index) (comparisons index)
      have initial : 0 + (comparisons index).traversal.crossings = 0 :=
        (congrArg (fun value : Int => 0 + value) current).trans (by rfl)
      exact (congrArg (fun start : Int =>
        (tail.map (fun index => (comparisons index).traversal.crossings)).foldl Int.add start) initial).trans previous

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources
namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical mul_re mul_im neg_re neg_im one_re one_im)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The saved negative-angular observation compares with the retained formal turning source through supplied caches.

Original coordinate partials and quotient domains derive the positive
formal programme admission. Its genuine scaled programme and completed
observation give the negative coefficient. Both old/new observation
controllers and the supplied arithmetic negative-head factor are adopted;
no source, head, observation or scaled programme is prepared here.
-/
private def capWordPhysical_formal_comparison {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (depth : Nat) (bank : CapWordBank step source)
    (original : bank = (Word.Bank.ofUnit (capWordValues step source)).advance depth)
    (reading : Word.Path bank) (index : Word.Path.Index bank)
    (cached : CapWordPhysical step source reading index) (angular : Word.Bank.AngularSources bank)
    (angularObservation : (angular.get index).program.Observation)
    (partials : VectorData CoordinatePolynomial 2) (partialsOriginal : partials = cached.2.val.edge.derivatives)
    (raw : RationalPolynomial) (rawOriginal : raw = cached.2.val.turningExpression partials 1)
    (floor upper numerator : Rational)
    (whole : RefinementProgram.AffineSource raw (reading.entry index).interval floor upper numerator)
    (wholeObservation : whole.program.Observation)
    (negativeProgram : RefinementProgram) (negativeProgramOriginal : negativeProgram = whole.program.scale (-1))
    (negativeObservation : negativeProgram.Observation) (negativeHead : CoherentNamed)
    (minusOne : Equivalence.NamedEquivalent
      (Arithmetic.Mul.scaleName (-1) wholeObservation.output).name negativeHead.name) :
    Equivalence.NamedEquivalent angularObservation.output.name negativeHead.name := by
  have admitted := cached.2.val.turningExpression_affineSource_admitted_of_domain partials partialsOriginal
    raw rawOriginal floor upper numerator whole (fun parameter _ _ =>
      Eq.mpr (congrArg (fun curve : RationalCurve => curve.denominatorAt
        ((reading.entry index).interval.start +
          ((reading.entry index).interval.finish - (reading.entry index).interval.start) * parameter) ≠ 0)
        cached.1.property) (capWord_physical_defined step source reading index _)) (by decide)
  have scaled : (whole.program.scale (-1)).Admits
      (fun parameter => -cached.2.val.turningCoefficient 1 parameter) :=
    (admitted.scale (-1)).congr (fun parameter _ _ => by
    apply Canonical.ext <;>
      simp only [mul_re, mul_im, neg_re, neg_im, one_re, one_im] <;> ring1)
  have negativeAdmitted : negativeProgram.Admits (fun parameter => -cached.2.val.turningCoefficient 1 parameter) :=
    Eq.mpr (congrArg (fun program : RefinementProgram =>
      program.Admits (fun parameter => -cached.2.val.turningCoefficient 1 parameter)) negativeProgramOriginal) scaled
  have originalAdmitted := capWordPhysical_admitted step source depth bank original reading index cached angular
  let same := originalAdmitted.observations_equivalent negativeAdmitted angularObservation negativeObservation
  let tail := Program.Comparison.scaledProgram_output_equivalent_ofComparisons (-1) whole.program negativeProgram
    negativeProgramOriginal wholeObservation.output negativeObservation.output wholeObservation.geometric
    negativeObservation.geometric wholeObservation.geometric_original negativeObservation.geometric_original
    wholeObservation.comparison negativeObservation.comparison negativeHead minusOne
  exact same.trans tail

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources
namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat renaming Interval → RationalInterval
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared (CoverSources)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive

/-- A formal source cover retains the same physical scan, curve and original leaf occurrences. -/
private abbrev CapWordCover {quarter : Quadrant} (step : CapStep quarter 2) (source : CapWordSource step)
    {bank : CapWordBank step source} (reading : Word.Path bank) (index : Word.Path.Index bank)
    (cached : CapWordPhysical step source reading index)
    (comparison : CapWordComparison step source reading index cached)
    (raw : RationalPolynomial) (floor upper numeratorFactor : Rational) :=
  CoverSources cached.2.val comparison.interval comparison.traversal.cover comparison.traversal.cover.leaves
    (fun leaf => (comparison.traversal.cover.leaves[leaf.val]'leaf.isLt).interval) raw floor upper numeratorFactor

/-- The original physical source and its ordered restrictions consume their saved observation controllers.

The independently retained scan supplies the actual cover and endpoint
intervals. Original partials, domain evidence and normalized interval
provenance derive the coefficient and finite sample relations internally.
The whole observation and complete leaf fold are adopted without replay.
-/
private def capWordPhysical_cover_comparison {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) (depth : Nat) (bank : CapWordBank step source)
    (original : bank = (Word.Bank.ofUnit (capWordValues step source)).advance depth)
    (reading : Word.Path bank) (index : Word.Path.Index bank) (cached : CapWordPhysical step source reading index)
    (comparison : CapWordComparison step source reading index cached)
    (partials : VectorData CoordinatePolynomial 2) (partialsOriginal : partials = cached.2.val.edge.derivatives)
    (raw : RationalPolynomial) (rawOriginal : raw = cached.2.val.turningExpression partials 1)
    (floor upper numeratorFactor : Rational)
    (covered : CapWordCover step source reading index cached comparison raw floor upper numeratorFactor)
    (chords : CoverSources.Chords covered 1) (whole : covered.whole.program.Observation)
    (observations : ∀ leaf, (covered.sources.get leaf).program.Observation)
    (positions : List (Fin comparison.traversal.cover.leaves.length))
    (positionsOriginal : positions = chords.positions)
    (fold : Sum.ObservedFold (fun leaf => (observations leaf).output)
      (fun leaf => (observations leaf).geometric) positions)
    (reciprocal : Rational)
    (reciprocalOriginal : reciprocal =
      ((reading.entry index).interval.finish - (reading.entry index).interval.start)⁻¹)
    (normalized : List Partition.Interval)
    (occurrences : Fin normalized.length → Fin comparison.traversal.cover.leaves.length)
    (inventory : positions = List.ofFn occurrences)
    (normalizedOriginal : ∀ leaf : Fin normalized.length, normalized[leaf.val]'leaf.isLt =
      Partition.Affine.normalize (reading.entry index).interval reciprocal reciprocalOriginal
        (comparison.traversal.cover.leaves[(occurrences leaf).val]'(occurrences leaf).isLt).interval)
    (word : List RefinementProgram)
    (wordOriginal : word = positions.map (fun leaf => (covered.sources.get leaf).program)) :
    Equivalence.NamedEquivalent whole.output.name fold.value.name := by
  have first := comparison.start_eq.trans cached.2.val.edge_start
  have last := comparison.stop_eq.trans cached.2.val.edge_stop
  have proper := Eq.mp (congrArg₂ (fun a b : Rational => a < b)
    cached.2.val.edge_start cached.2.val.edge_stop)
      (capWordPhysical_proper step source depth bank original reading index cached)
  have domain (time : Rational) : cached.1.val.denominatorAt time ≠ 0 :=
    Eq.mpr (congrArg (fun curve : RationalCurve => curve.denominatorAt time ≠ 0) cached.1.property)
      (capWord_physical_defined step source reading index time)
  have admitted := covered.whole_admitted partials partialsOriginal rawOriginal
    (fun time _ _ => domain _) (by decide : (0 : Rational) < 1)
  exact covered.output_equivalent_ofObservedFold partials covered.whole.program whole observations positions
    fold reciprocal normalized occurrences word partialsOriginal rawOriginal first last proper
    (fun _ time _ _ => domain _) (by decide : (0 : Rational) < 1) admitted
    (positionsOriginal.trans chords.positions_original) reciprocalOriginal inventory normalizedOriginal wordOriginal

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources
namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Curves.Hyperelliptic.Periods
open QuotientTrace.Sources.Radial.Realized.Canonical
open QuotientTrace.Sources.ChordPrograms.Weighted.Readings.Closed
open Reference.Seams.ReferenceFrames.Chords.CornerInputs.Readings
open Reference.Curved.Corners.Scans

/-- A canonical endpoint retains its original complete observation and its paid geometric controller. -/
private def CapCanonicalEndpoint (phase : Direction (1 : Rational)) : Type 1 :=
  (actual : Endpoint.Observation canonical canonicalFolds phase) ×
    NamedEquivalent actual.fold.1.name (geometricNamed actual.fold.2).name

/-- The original canonical quarter observations supply their exact stored comparison pointers. -/
private def capCanonicalQuarterCompared (quarter : Quadrant) :
    NamedEquivalent (canonicalHeads quarter).name
      (geometricNamed (Radial.Readings.canonicalGeometries quarter)).name :=
  Eq.mp (congrArg₂ (fun head view => NamedEquivalent head.name (geometricNamed view).name)
    (canonicalObservations_output quarter) (canonicalObservations_geometric quarter))
      (canonicalObservations.get quarter).comparison

/-- Prepare only a missing endpoint prefix using the same original period and retained quarter observations.

A supplied complete endpoint/controller pair is returned before any
prefix, programme, observation or fold is constructed. The missing branch
completes its own prefix once, adopts the saved quarter heads and views,
and consumes the original quarter and period comparison pointers.
-/
private def prepareCapCanonicalEndpoint (phase : Direction (1 : Rational))
    (cached : Option (CapCanonicalEndpoint phase)) : CapCanonicalEndpoint phase :=
  match cached with
  | some actual => actual
  | none =>
    let initial := Endpoint.Prefix.ofDirection canonical phase
    let prefixObservation := RefinementProgram.Observation.prepare initial.program
    let raw := Endpoint.foldsOfObservations initial.quadrant canonicalHeads prefixObservation.output
      Radial.Readings.canonicalGeometries prefixObservation.geometric
    have rawOriginal : raw = Endpoint.folds canonical initial.quadrant initial.program canonicalHeads
        prefixObservation.output :=
      Endpoint.foldsOfObservations_eq canonical initial.quadrant initial.program canonicalHeads prefixObservation.output
        Radial.Readings.canonicalGeometries prefixObservation.geometric
        (vectorOfFn_apply _) prefixObservation.geometric_original
    let normalized := Endpoint.ofFolds initial.quadrant initial.time raw canonicalFolds
    have rawOutput := (congrArg Prod.fst rawOriginal).trans
        (Endpoint.folds_output canonical initial.quadrant initial.program canonicalHeads prefixObservation.output
          (vectorOfFn_apply _) prefixObservation.output_original)
    have rawGeometric := (congrArg Prod.snd rawOriginal).trans
      (Endpoint.folds_geometric canonical initial.quadrant initial.program canonicalHeads prefixObservation.output)
    let actual := Endpoint.Observation.ofCaches initial prefixObservation.output prefixObservation.output_original raw
      rawOutput rawGeometric normalized rfl
    have stored := Endpoint.Observation.ofCaches_readback initial prefixObservation.output
      prefixObservation.output_original raw rawOutput rawGeometric
      normalized rfl
    have prefixOriginal := prefixObservation.geometric_original.trans
      (congrArg (fun value => value.program.geometric) stored.1).symm
    have prefixCompared := Eq.mpr (congrArg (fun head : CoherentNamed =>
      NamedEquivalent head.name (geometricNamed prefixObservation.geometric).name) stored.2.1)
        prefixObservation.comparison
    let compared := Endpoint.Observation.compared_ofHeadComparisons canonical canonicalFolds phase actual
      canonicalHeads (vectorOfFn_apply _) Radial.Readings.canonicalGeometries
      (vectorOfFn_apply _) capCanonicalQuarterCompared prefixObservation.geometric prefixOriginal
      prefixCompared periodCompared
    ⟨actual, compared⟩

/-- A supplied complete endpoint observation and controller are returned with their exact original value. -/
private theorem prepareCapCanonicalEndpoint_some (phase : Direction (1 : Rational))
    (cached : CapCanonicalEndpoint phase) : prepareCapCanonicalEndpoint phase (some cached) = cached := by rfl

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources
namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared (CoverSources)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- The retained physical cap preparation keeps its true original quotient domain at every time. -/
private theorem capWordPhysical_defined {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (index : Word.Path.Index bank) (cached : CapWordPhysical step source reading index) (time : Rational) :
    cached.1.val.denominatorAt time ≠ 0 :=
  Eq.mpr (congrArg (fun curve : RationalCurve => curve.denominatorAt time ≠ 0) cached.1.property)
    (capWord_physical_defined step source reading index time)

/-- A covered cap leaf compares its saved source observation with its actual endpoint-chord observation.

The original root partials and actual physical quotient domain derive the
source admission. The retained chord expression and geometric bounds
derive its admission. Supplied quotient and common-kernel caches feed the
existing weighted comparison, retaining both complete observation factors.
-/
private def capWordPhysical_chord_comparison {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (index : Word.Path.Index bank) (cached : CapWordPhysical step source reading index)
    (comparison : CapWordComparison step source reading index cached)
    (rootPartials : VectorData CoordinatePolynomial 2)
    (rootPartialsOriginal : rootPartials = cached.2.val.edge.derivatives)
    (raw : RationalPolynomial) (rawOriginal : raw = cached.2.val.turningExpression rootPartials 1)
    (floor upper numeratorFactor : Rational)
    (covered : CapWordCover step source reading index cached comparison raw floor upper numeratorFactor)
    (chords : CoverSources.Chords covered 1) (leaf : Fin comparison.traversal.cover.leaves.length)
    (expression : RationalPolynomial)
    (expressionOriginal : expression = Line.turningExpression
      (chords.first leaf) (chords.last leaf) 1 0 1)
    (ceiling : Rational)
    (ceilingOriginal : ceiling =
      (⟨(chords.first leaf).re, (chords.first leaf).im⟩ : Pair Rational 1).norm +
        (⟨(chords.last leaf).re, (chords.last leaf).im⟩ : Pair Rational 1).norm)
    (numerator : Rational)
    (numeratorOriginal : numerator = ((1 - 0) *
      ((chords.first leaf).re * (chords.last leaf).im - (chords.first leaf).im * (chords.last leaf).re)) ^ 2)
    (target : chords.QuadraticSource leaf (by decide)
      (fun time _ => capWordPhysical_defined step source reading index cached time)
      expression expressionOriginal ceiling ceilingOriginal numerator numeratorOriginal)
    (partials : Fin 2 → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ side, partials side = (chords.pairedPreparations leaf side).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin 2 → CoordinatePolynomial)
    (pivotsOriginal : ∀ side, pivots side = if (chords.cell leaf).axis then
      (chords.pairedPreparations leaf side).edge.imagPart else (chords.pairedPreparations leaf side).edge.realPart)
    (transversesOriginal : ∀ side, transverses side = if (chords.cell leaf).axis then
      DensePolynomial.scale (-1 / (1 : Rational)) (chords.pairedPreparations leaf side).edge.realPart else
        (chords.pairedPreparations leaf side).edge.imagPart)
    (pivotDerivativesOriginal : ∀ side,
      pivotDerivatives side = Dense.Derivative.derivative (pivots side))
    (transverseDerivativesOriginal : ∀ side,
      transverseDerivatives side = Dense.Derivative.derivative (transverses side))
    (values : ∀ side, Quotient.Values (transverses side) (pivots side)
      (transverseDerivatives side) (pivotDerivatives side) (chords.pairedIntervals leaf side))
    (radius factor : Rational)
    (radiusOriginal : radius =
      (values 0).numeratorBounds.value / (chords.cell leaf).pivotCertificate.squaredFloor + 1)
    (factorOriginal : factor = 1 / (2 * radius)) (common : RefinementProgram)
    (commonAdmitted : common.Admits (fun time =>
      (⟨2 * radius / (1 + (1 : Rational) * (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical)))
    (sourceObservation : (covered.sources.get leaf).program.Observation)
    (targetObservation : target.program.Observation) :
    NamedEquivalent sourceObservation.output.name targetObservation.output.name :=
  chords.quadratic_output_equivalent_ofObservations leaf (by decide)
    (fun time _ => capWordPhysical_defined step source reading index cached time)
    expression expressionOriginal ceiling ceilingOriginal numerator numeratorOriginal target
    rootPartials rootPartialsOriginal rawOriginal
    (fun leaf time _ _ => capWordPhysical_defined step source reading index cached _)
    partials partialsOriginal pivots transverses pivotDerivatives transverseDerivatives pivotsOriginal
    transversesOriginal pivotDerivativesOriginal transverseDerivativesOriginal values radius factor radiusOriginal
    factorOriginal common commonAdmitted sourceObservation targetObservation

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources
namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared (CoverSources)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- The actual ordered cap-leaf fold compares with its saved endpoint-chord fold through genuine quotient caches.

All per-leaf comparisons are derived from the original physical and chord
admissions, true paired jets, quotient bounds and common-kernel programmes.
Both supplied whole folds and every original observation factor remain
operands; the existing finite ordered-sum constructor builds only tails.
-/
private def capWordPhysical_chord_fold {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (index : Word.Path.Index bank) (cached : CapWordPhysical step source reading index)
    (comparison : CapWordComparison step source reading index cached)
    (rootPartials : VectorData CoordinatePolynomial 2)
    (rootPartialsOriginal : rootPartials = cached.2.val.edge.derivatives)
    (raw : RationalPolynomial) (rawOriginal : raw = cached.2.val.turningExpression rootPartials 1)
    (floor upper numeratorFactor : Rational)
    (covered : CapWordCover step source reading index cached comparison raw floor upper numeratorFactor)
    (chords : CoverSources.Chords covered 1)
    (expressions : VectorData RationalPolynomial comparison.traversal.cover.leaves.length)
    (expressionsOriginal : ∀ leaf, expressions leaf = Line.turningExpression
      (chords.first leaf) (chords.last leaf) 1 0 1)
    (ceilings numerators : VectorData Rational comparison.traversal.cover.leaves.length)
    (ceilingsOriginal : ∀ leaf, ceilings leaf =
      (⟨(chords.first leaf).re, (chords.first leaf).im⟩ : Pair Rational 1).norm +
        (⟨(chords.last leaf).re, (chords.last leaf).im⟩ : Pair Rational 1).norm)
    (numeratorsOriginal : ∀ leaf, numerators leaf = ((1 - 0) *
      ((chords.first leaf).re * (chords.last leaf).im - (chords.first leaf).im * (chords.last leaf).re)) ^ 2)
    (targets : DependentVector fun leaf => chords.QuadraticSource leaf (by decide)
      (fun time _ => capWordPhysical_defined step source reading index cached time)
      (expressions leaf) (expressionsOriginal leaf) (ceilings leaf) (ceilingsOriginal leaf)
      (numerators leaf) (numeratorsOriginal leaf))
    (partials : Fin comparison.traversal.cover.leaves.length → Fin 2 → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ leaf side, partials leaf side = (chords.pairedPreparations leaf side).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives :
      Fin comparison.traversal.cover.leaves.length → Fin 2 → CoordinatePolynomial)
    (pivotsOriginal : ∀ leaf side, pivots leaf side = if (chords.cell leaf).axis then
      (chords.pairedPreparations leaf side).edge.imagPart else (chords.pairedPreparations leaf side).edge.realPart)
    (transversesOriginal : ∀ leaf side, transverses leaf side = if (chords.cell leaf).axis then
      DensePolynomial.scale (-1 / (1 : Rational)) (chords.pairedPreparations leaf side).edge.realPart else
        (chords.pairedPreparations leaf side).edge.imagPart)
    (pivotDerivativesOriginal : ∀ leaf side,
      pivotDerivatives leaf side = Dense.Derivative.derivative (pivots leaf side))
    (transverseDerivativesOriginal : ∀ leaf side,
      transverseDerivatives leaf side = Dense.Derivative.derivative (transverses leaf side))
    (values : ∀ leaf side, Quotient.Values (transverses leaf side) (pivots leaf side)
      (transverseDerivatives leaf side) (pivotDerivatives leaf side) (chords.pairedIntervals leaf side))
    (radii factors : VectorData Rational comparison.traversal.cover.leaves.length)
    (radiiOriginal : ∀ leaf, radii leaf =
      (values leaf 0).numeratorBounds.value / (chords.cell leaf).pivotCertificate.squaredFloor + 1)
    (factorsOriginal : ∀ leaf, factors leaf = 1 / (2 * radii leaf))
    (commons : Fin comparison.traversal.cover.leaves.length → RefinementProgram)
    (commonAdmitted : ∀ leaf, (commons leaf).Admits (fun time =>
      (⟨2 * radii leaf / (1 + (1 : Rational) * (-radii leaf + 2 * radii leaf * time) ^ 2), 0⟩ : Canonical)))
    (observations : ∀ leaf, (covered.sources.get leaf).program.Observation)
    (targetObservations : ∀ leaf, (targets.get leaf).program.Observation)
    (positions : List (Fin comparison.traversal.cover.leaves.length))
    (fold : Sum.ObservedFold (fun leaf => (observations leaf).output)
      (fun leaf => (observations leaf).geometric) positions)
    (targetFold : Sum.ObservedFold (fun leaf => (targetObservations leaf).output)
      (fun leaf => (targetObservations leaf).geometric) positions) :
    NamedEquivalent fold.value.name targetFold.value.name := by
  let sourcePrograms := fun leaf => (covered.sources.get leaf).program
  let targetPrograms := fun leaf => (targets.get leaf).program
  let compared leaf := capWordPhysical_chord_comparison step source reading index cached comparison
    rootPartials rootPartialsOriginal raw rawOriginal floor upper numeratorFactor covered chords leaf
    (expressions leaf) (expressionsOriginal leaf) (ceilings leaf) (ceilingsOriginal leaf)
    (numerators leaf) (numeratorsOriginal leaf) (targets.get leaf) (partials leaf) (partialsOriginal leaf)
    (pivots leaf) (transverses leaf) (pivotDerivatives leaf) (transverseDerivatives leaf)
    (pivotsOriginal leaf) (transversesOriginal leaf) (pivotDerivativesOriginal leaf)
    (transverseDerivativesOriginal leaf) (values leaf) (radii leaf) (factors leaf) (radiiOriginal leaf)
    (factorsOriginal leaf) (commons leaf) (commonAdmitted leaf) (observations leaf) (targetObservations leaf)
  have firstOriginal := RefinementProgram.observedFold_output sourcePrograms observations positions fold
  have lastOriginal := RefinementProgram.observedFold_output targetPrograms targetObservations positions targetFold
  let actual := RefinementProgram.outputSum_map_compare_ofObservations sourcePrograms targetPrograms
    (fun leaf => (observations leaf).output) (fun leaf => (targetObservations leaf).output)
    (fun leaf => (observations leaf).output_original) (fun leaf => (targetObservations leaf).output_original)
    compared positions fold.value targetFold.value firstOriginal lastOriginal
  have retained := RefinementProgram.outputSum_map_compare_ofObservations_original sourcePrograms targetPrograms
    (fun leaf => (observations leaf).output) (fun leaf => (targetObservations leaf).output)
    (fun leaf => (observations leaf).output_original) (fun leaf => (targetObservations leaf).output_original)
    compared positions fold.value targetFold.value firstOriginal lastOriginal
  exact actual.onOutputs fold.value targetFold.value retained.1 retained.2

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources
namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared (CoverSources)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- One original cap chord pays its actual saved exhaustive radial-cell fold using the retained column tables.

The supplied chord source derives its genuine admitted coefficient from
the original physical endpoint geometry. Original radial table readbacks
derive every piece admission while retaining the explicit programme column,
whole observation, complete cell observations and saved fold controller.
-/
private def capWordPhysical_chord_cells {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (index : Word.Path.Index bank) (cached : CapWordPhysical step source reading index)
    (comparison : CapWordComparison step source reading index cached)
    (raw : RationalPolynomial) (floor upper numeratorFactor : Rational)
    (covered : CapWordCover step source reading index cached comparison raw floor upper numeratorFactor)
    (chords : CoverSources.Chords covered 1) (leaf : Fin comparison.traversal.cover.leaves.length)
    (expression : RationalPolynomial)
    (expressionOriginal : expression = Line.turningExpression (chords.first leaf) (chords.last leaf) 1 0 1)
    (ceiling : Rational)
    (ceilingOriginal : ceiling =
      (⟨(chords.first leaf).re, (chords.first leaf).im⟩ : Pair Rational 1).norm +
        (⟨(chords.last leaf).re, (chords.last leaf).im⟩ : Pair Rational 1).norm)
    (numerator : Rational)
    (numeratorOriginal : numerator = ((1 - 0) *
      ((chords.first leaf).re * (chords.last leaf).im - (chords.first leaf).im * (chords.last leaf).re)) ^ 2)
    (target : chords.QuadraticSource leaf (by decide)
      (fun time _ => capWordPhysical_defined step source reading index cached time)
      expression expressionOriginal ceiling ceilingOriginal numerator numeratorOriginal)
    (parts : DependentVector fun leaf : Fin comparison.traversal.cover.leaves.length =>
      AxisPartition 0 1 (cuts (chords.first leaf) (chords.last leaf)))
    (radial : DependentVector fun leaf : Fin comparison.traversal.cover.leaves.length =>
      CellPrograms (chords.curves leaf) (chords.first leaf) (chords.last leaf) 1 (parts.get leaf))
    (tables : CellPrograms.Tables radial)
    (programs : DependentVector fun leaf : Fin comparison.traversal.cover.leaves.length =>
      VectorData RefinementProgram (parts.get leaf).count)
    (programsOriginal : ∀ leaf, programs.get leaf = (CellPrograms.Tables.programs radial tables).get leaf)
    (whole : target.program.Observation)
    (observations : ∀ cell : Fin (parts.get leaf).count, ((programs.get leaf) cell).Observation)
    (word : List RefinementProgram) (wordOriginal : word = List.ofFn (programs.get leaf))
    (fold : Sum.ObservedFold (fun cell => (observations cell).output)
      (fun cell => (observations cell).geometric) (List.ofFn fun cell : Fin (parts.get leaf).count => cell)) :
    NamedEquivalent whole.output.name fold.value.name := by
  have admitted := chords.quadraticSource_admitted leaf (by decide)
    (fun time _ => capWordPhysical_defined step source reading index cached time)
    expression expressionOriginal ceiling ceilingOriginal numerator numeratorOriginal target
  have piecesAdmitted (cell : Fin (parts.get leaf).count) : ((programs.get leaf) cell).Admits
      ((((CellPrograms.Tables.physicals radial tables).get leaf).get cell).turningCoefficient 1) :=
    Eq.mpr (congrArg (fun program : RefinementProgram => program.Admits
      ((((CellPrograms.Tables.physicals radial tables).get leaf).get cell).turningCoefficient 1))
        (congrArg (fun values : VectorData RefinementProgram (parts.get leaf).count => values cell)
          (programsOriginal leaf))) (CellPrograms.Tables.programs_admitted radial tables leaf cell)
  have mapped : (List.ofFn fun cell : Fin (parts.get leaf).count => cell).map (programs.get leaf) = word :=
    (map_ofFn (function := fun cell : Fin (parts.get leaf).count => cell)
      (transform := programs.get leaf)).trans wordOriginal.symm
  exact (chords.preparations.get leaf).partition_output_equivalent_ofObservedFold 1 (parts.get leaf)
    (cellAt (parts.get leaf)) (fun _ => rfl) ((CellPrograms.Tables.physicals radial tables).get leaf)
    target.program admitted (programs.get leaf) piecesAdmitted
    (List.ofFn fun cell : Fin (parts.get leaf).count => cell) word mapped wordOriginal whole observations fold

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Integration
open QuotientTrace.Sources.Radial.Realized.Canonical
open QuotientTrace.Sources.ChordPrograms.Weighted.Readings.Closed
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared (CoverSources)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- The actual retained first-cap request has a canonical negative-angular reading on its same refined physical scan.

The original paid successor, continuation initial value i, programme bank,
complete angular observation and independently scanned physical curve
remain operands. Genuine source and chord/cell cache comparisons are
constructed once before the existing endpoint reading and signed negation;
neither the fixed coarse scan nor any vector-closure claim is used.
-/
private def firstCapWordPhysical_canonical_reading (saved : FirstCapWordBank) (current : Nat)
    (tolerance : Rational) (paid : FirstCapWordPaid saved current tolerance)
    (savedOriginal : saved =
      (Word.Bank.ofUnit (capWordValues firstCapTransport.chord firstCapWordSource)).advance current)
    (reading : Word.Path paid.bank)
    (index : Word.Path.Index paid.bank) (cached : CapWordPhysical firstCapTransport.chord firstCapWordSource reading
      index)
    (comparison : CapWordComparison firstCapTransport.chord firstCapWordSource reading index cached)
    (rootPartials : VectorData CoordinatePolynomial 2)
    (rootPartialsOriginal : rootPartials = cached.2.val.edge.derivatives)
    (raw : RationalPolynomial) (rawOriginal : raw = cached.2.val.turningExpression rootPartials 1)
    (floor upper numeratorFactor : Rational)
    (covered : CapWordCover firstCapTransport.chord firstCapWordSource reading index cached comparison raw floor upper
      numeratorFactor)
    (chords : CoverSources.Chords covered 1)
    (expressions : VectorData RationalPolynomial comparison.traversal.cover.leaves.length)
    (expressionsOriginal : ∀ leaf, expressions leaf = Line.turningExpression
      (chords.first leaf) (chords.last leaf) 1 0 1)
    (ceilings numerators : VectorData Rational comparison.traversal.cover.leaves.length)
    (ceilingsOriginal : ∀ leaf, ceilings leaf =
      (⟨(chords.first leaf).re, (chords.first leaf).im⟩ : Pair Rational 1).norm +
        (⟨(chords.last leaf).re, (chords.last leaf).im⟩ : Pair Rational 1).norm)
    (numeratorsOriginal : ∀ leaf, numerators leaf = ((1 - 0) *
      ((chords.first leaf).re * (chords.last leaf).im - (chords.first leaf).im * (chords.last leaf).re)) ^ 2)
    (targets : DependentVector fun leaf => chords.QuadraticSource leaf (by decide)
      (fun time _ => capWordPhysical_defined firstCapTransport.chord firstCapWordSource reading index cached time)
      (expressions leaf) (expressionsOriginal leaf) (ceilings leaf) (ceilingsOriginal leaf)
      (numerators leaf) (numeratorsOriginal leaf))
    (partials : Fin comparison.traversal.cover.leaves.length → Fin 2 → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ leaf side, partials leaf side = (chords.pairedPreparations leaf side).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives :
      Fin comparison.traversal.cover.leaves.length → Fin 2 → CoordinatePolynomial)
    (pivotsOriginal : ∀ leaf side, pivots leaf side = if (chords.cell leaf).axis then
      (chords.pairedPreparations leaf side).edge.imagPart else (chords.pairedPreparations leaf side).edge.realPart)
    (transversesOriginal : ∀ leaf side, transverses leaf side = if (chords.cell leaf).axis then
      DensePolynomial.scale (-1 / (1 : Rational)) (chords.pairedPreparations leaf side).edge.realPart else
        (chords.pairedPreparations leaf side).edge.imagPart)
    (pivotDerivativesOriginal : ∀ leaf side,
      pivotDerivatives leaf side = Dense.Derivative.derivative (pivots leaf side))
    (transverseDerivativesOriginal : ∀ leaf side,
      transverseDerivatives leaf side = Dense.Derivative.derivative (transverses leaf side))
    (values : ∀ leaf side, Quotient.Values (transverses leaf side) (pivots leaf side)
      (transverseDerivatives leaf side) (pivotDerivatives leaf side) (chords.pairedIntervals leaf side))
    (radii factors : VectorData Rational comparison.traversal.cover.leaves.length)
    (radiiOriginal : ∀ leaf, radii leaf =
      (values leaf 0).numeratorBounds.value / (chords.cell leaf).pivotCertificate.squaredFloor + 1)
    (factorsOriginal : ∀ leaf, factors leaf = 1 / (2 * radii leaf))
    (commons : Fin comparison.traversal.cover.leaves.length → RefinementProgram)
    (commonAdmitted : ∀ leaf, (commons leaf).Admits (fun time =>
      (⟨2 * radii leaf / (1 + (1 : Rational) * (-radii leaf + 2 * radii leaf * time) ^ 2), 0⟩ : Canonical)))
    (angular : Word.Bank.AngularSources paid.bank)
    (angularObservation : (angular.get index).program.Observation)
    (whole : covered.whole.program.Observation)
    (negativeProgram : RefinementProgram)
    (negativeProgramOriginal : negativeProgram = covered.whole.program.scale (-1))
    (negativeObservation : negativeProgram.Observation)
    (negativeHead : CoherentNamed) (negativeOriginal : negativeHead = CoherentNamed.neg whole.output)
    (minusOne : NamedEquivalent (Arithmetic.Mul.scaleName (-1) whole.output).name negativeHead.name)
    (observations : ∀ leaf, (covered.sources.get leaf).program.Observation)
    (targetObservations : ∀ leaf, (targets.get leaf).program.Observation)
    (positions : List (Fin comparison.traversal.cover.leaves.length))
    (positionsOriginal : positions = chords.positions)
    (fold : Sum.ObservedFold (fun leaf => (observations leaf).output)
      (fun leaf => (observations leaf).geometric) positions)
    (targetFold : Sum.ObservedFold (fun leaf => (targetObservations leaf).output)
      (fun leaf => (targetObservations leaf).geometric) positions)
    (reciprocal : Rational)
    (reciprocalOriginal : reciprocal =
      ((reading.entry index).interval.finish - (reading.entry index).interval.start)⁻¹)
    (normalized : List Partition.Interval)
    (occurrences : Fin normalized.length → Fin comparison.traversal.cover.leaves.length)
    (inventory : positions = List.ofFn occurrences)
    (normalizedOriginal : ∀ leaf : Fin normalized.length, normalized[leaf.val]'leaf.isLt =
      Partition.Affine.normalize (reading.entry index).interval reciprocal reciprocalOriginal
        (comparison.traversal.cover.leaves[(occurrences leaf).val]'(occurrences leaf).isLt).interval)
    (word : List RefinementProgram)
    (wordOriginal : word = positions.map (fun leaf => (covered.sources.get leaf).program))
    (parts : DependentVector fun leaf : Fin comparison.traversal.cover.leaves.length =>
      AxisPartition 0 1 (cuts (chords.first leaf) (chords.last leaf)))
    (radial : DependentVector fun leaf : Fin comparison.traversal.cover.leaves.length =>
      CellPrograms (chords.curves leaf) (chords.first leaf) (chords.last leaf) 1 (parts.get leaf))
    (tables : CellPrograms.Tables radial)
    (programs : DependentVector fun leaf : Fin comparison.traversal.cover.leaves.length =>
      VectorData RefinementProgram (parts.get leaf).count)
    (programsOriginal : ∀ leaf, programs.get leaf = (CellPrograms.Tables.programs radial tables).get leaf)
    (cellObservations : ∀ cell : Primitive.CellOccurrence
      (point := fun point : Canonical => point) (starts := chords.first) (finishes := chords.last) parts,
        ((programs.get cell.1) cell.2).Observation)
    (rowWords : VectorData (List RefinementProgram) comparison.traversal.cover.leaves.length)
    (rowWordsOriginal : ∀ leaf, rowWords leaf = List.ofFn (programs.get leaf))
    (rowFolds : ∀ leaf, Sum.ObservedFold (fun cell => (cellObservations ⟨leaf, cell⟩).output)
      (fun cell => (cellObservations ⟨leaf, cell⟩).geometric)
        (List.ofFn fun cell : Fin (parts.get leaf).count => cell))
    (cells : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := chords.first) (finishes := chords.last) parts))
    (cellsOriginal : cells = Primitive.wordCells (point := fun point : Canonical => point)
      (starts := chords.first) (finishes := chords.last) parts chords.positions)
    (cellFold : Sum.ObservedFold (fun cell => (cellObservations cell).output)
      (fun cell => (cellObservations cell).geometric) cells)
    (initial : CapCanonicalEndpoint comparison.traversal.initial.direction)
    (terminal : CapCanonicalEndpoint comparison.traversal.terminal.direction) :
    Endpoint.Reading angularObservation.output (CoherentNamed.neg initial.1.fold.1)
      (CoherentNamed.neg terminal.1.fold.1) canonicalFolds.1 (-comparison.traversal.crossings) := by
  have domain (time : Rational) := capWordPhysical_defined
    firstCapTransport.chord firstCapWordSource reading index cached time
  have sourceAdmission := covered.whole_admitted rootPartials rootPartialsOriginal rawOriginal
    (fun _ _ _ => domain _) (by decide : (0 : Rational) < 1)
  have chordAdmission (leaf : Fin comparison.traversal.cover.leaves.length) :=
    chords.quadraticSource_admitted leaf (by decide : (0 : Rational) < 1)
      (fun time _ => domain time) (expressions leaf) (expressionsOriginal leaf) (ceilings leaf)
      (ceilingsOriginal leaf) (numerators leaf) (numeratorsOriginal leaf) (targets.get leaf)
  have proper := Eq.mp (congrArg₂ (fun a b : Rational => a < b)
    cached.2.val.edge_start cached.2.val.edge_stop)
      (capWordPhysical_proper firstCapTransport.chord firstCapWordSource paid.index paid.bank
        (paid.seed_eq savedOriginal) reading index cached)
  let positive := chords.admitted_reading_ofObservations (by decide : (0 : Rational) < 1)
    comparison rfl rfl comparison (fun time _ => domain time) proper rootPartials rootPartialsOriginal rawOriginal
    covered.whole.program sourceAdmission whole observations (fun leaf => (targets.get leaf).program)
    chordAdmission targetObservations partials partialsOriginal pivots transverses pivotDerivatives
    transverseDerivatives pivotsOriginal transversesOriginal pivotDerivativesOriginal transverseDerivativesOriginal
    values (fun leaf => radii leaf) (fun leaf => factors leaf) radiiOriginal factorsOriginal commons commonAdmitted
    positions positionsOriginal fold targetFold reciprocal reciprocalOriginal normalized occurrences inventory
    normalizedOriginal word wordOriginal parts radial tables programs programsOriginal cellObservations
    (fun leaf => rowWords leaf) rowWordsOriginal rowFolds cells cellsOriginal cellFold
    canonical canonical.periodProgram rfl canonicalFolds canonicalOutput_original rfl
    initial.1 terminal.1 initial.2 terminal.2 periodCompared
  let formal := capWordPhysical_formal_comparison firstCapTransport.chord firstCapWordSource paid.index paid.bank
    (paid.seed_eq savedOriginal) reading index cached angular angularObservation rootPartials rootPartialsOriginal
    raw rawOriginal floor upper
    (((reading.entry index).interval.finish - (reading.entry index).interval.start) ^ 2 * numeratorFactor)
    covered.whole whole negativeProgram negativeProgramOriginal negativeObservation negativeHead minusOne
  exact formal.trans (Endpoint.Reading.negate_ofHead whole.output initial.1.fold.1 terminal.1.fold.1
    canonicalFolds.1 comparison.traversal.crossings negativeHead negativeOriginal positive)

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical re im)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.Topology.Chain.PathBoundary
open Purelib.Data.List (Path)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Curves.Hyperelliptic.Periods

/-- Transport only the phase index of the same complete canonical endpoint and its original controller. -/
private def castCapCanonicalEndpoint {first last : Direction (1 : Rational)} (same : first = last)
    (actual : CapCanonicalEndpoint first) : CapCanonicalEndpoint last :=
  Eq.ndrec (motive := CapCanonicalEndpoint) actual same

/-- Phase transport preserves the entire supplied endpoint/controller tuple through its exact index. -/
private theorem castCapCanonicalEndpoint_original {first last : Direction (1 : Rational)} (same : first = last)
    (actual : CapCanonicalEndpoint first) : HEq (castCapCanonicalEndpoint same actual) actual := by
  cases same
  rfl

/-- Whole-cache phase transport is exactly the original endpoint observation's index cast. -/
private theorem castCapCanonicalEndpoint_observation {first last : Direction (1 : Rational)} (same : first = last)
    (actual : CapCanonicalEndpoint first) : (castCapCanonicalEndpoint same actual).1 = actual.1.cast same := by
  cases same
  exact (Endpoint.Observation.cast_rfl actual.1).symm

/-- A genuine adjacent physical seam adopts the preceding terminal endpoint as the next initial endpoint.

The original sample meeting follows from the same retained physical
prefix and source-curve endpoint equations. Only the endpoint index and
its saved comparison type are transported; no prefix, programme,
observation, geometric fold or controller is reconstructed.
-/
private def capWordPhysical_nextEndpoint {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (before after : Word.Path.Index bank) (adjacent : before.val + 1 = after.val)
    (first : CapWordPhysical step source reading before) (last : CapWordPhysical step source reading after)
    (firstScan : CapWordComparison step source reading before first)
    (lastScan : CapWordComparison step source reading after last)
    (endpoint : CapCanonicalEndpoint firstScan.traversal.terminal.direction) :
    CapCanonicalEndpoint lastScan.traversal.initial.direction :=
  castCapCanonicalEndpoint
    (capWordPhysical_samples_meet step source reading before after adjacent first last firstScan lastScan) endpoint

/-- Adjacent endpoint adoption retains the complete preceding terminal observation and paid controller. -/
private theorem capWordPhysical_nextEndpoint_original {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (before after : Word.Path.Index bank) (adjacent : before.val + 1 = after.val)
    (first : CapWordPhysical step source reading before) (last : CapWordPhysical step source reading after)
    (firstScan : CapWordComparison step source reading before first)
    (lastScan : CapWordComparison step source reading after last)
    (endpoint : CapCanonicalEndpoint firstScan.traversal.terminal.direction) :
    HEq (capWordPhysical_nextEndpoint step source reading before after adjacent first last firstScan lastScan endpoint)
      endpoint :=
  castCapCanonicalEndpoint_original
    (capWordPhysical_samples_meet step source reading before after adjacent first last firstScan lastScan) endpoint

/-- The actual first independent physical sample has the retained continuation phase i.

The same physical prefix at position zero is the identity. Original
quotient endpoint and positive-clearance readbacks identify the original
scan's normalized direction; no source reading or cut count is used.
-/
private theorem capWordPhysical_initial_north {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (nonempty : 0 < bank.entries.length)
    (cached : CapWordPhysical step source reading ⟨0, nonempty⟩)
    (comparison : CapWordComparison step source reading ⟨0, nonempty⟩ cached) :
    comparison.traversal.initial.direction.value = (⟨0, 1⟩ : Pair Rational 1) := by
  have initial := comparison.start_eq.trans cached.2.val.edge_start
  have point := (congrArg cached.1.val.point initial).trans
    ((capWordPhysical_endpoints step source reading ⟨0, nonempty⟩ cached).1.trans
      ((congrArg (fun value : Canonical => (⟨0, 1⟩ : Canonical) * value) reading.physicalPrefix_zero).trans
        (Basic.mul_one _)))
  have position : cached.2.val.position 1 comparison.interval.lower = (⟨0, 1⟩ : Pair Rational 1) := by
    apply Pair.ext
    · exact congrArg re point
    · exact congrArg im point
  have read := congrArg Direction.value comparison.traversal.initial.direction_eq
  have normalized := cached.2.val.normalized_sample 1 comparison.interval.lower comparison.traversal.initial
    (capWordPhysical_defined step source reading ⟨0, nonempty⟩ cached comparison.interval.lower)
  exact read.symm.trans (normalized.trans ((congrArg Direction.normalizedPair position).trans
    (by decide : Direction.normalizedPair (⟨0, 1⟩ : Pair Rational 1) = ⟨0, 1⟩)))

/-- The same independently scanned physical word retains its original bounded labels in a dependent path view.

The supplied index list, final original bound and actual sample meeting
derive its endpoint certificate. The existing path view follows that same
list without constructing another phase array, scanner or source word.
-/
private def capWordPhysical_dependent_path {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (last : Word.Path.Index bank) (terminal : last.val + 1 = bank.entries.length)
    (indices : List (Word.Path.Index bank))
    (inventory : indices = List.ofFn (fun index : Word.Path.Index bank => index))
    (cached : ∀ index, CapWordPhysical step source reading index)
    (comparisons : ∀ index, CapWordComparison step source reading index (cached index)) :
    Path (fun first last => {index : Word.Path.Index bank //
      (comparisons index).traversal.initial.direction = first ∧
        (comparisons index).traversal.terminal.direction = last}) (fun _ => True)
      (comparisons ⟨0, (Nat.zero_lt_succ last.val).trans_eq terminal⟩).traversal.initial.direction
      (indices.map fun index => (comparisons index).traversal.terminal.direction) :=
  PathEndpoints.toPath (fun index => (comparisons index).traversal.initial.direction)
    (fun index => (comparisons index).traversal.terminal.direction) indices
    (capWordPhysical_path step source reading last terminal indices inventory cached comparisons)

/-- The dependent view retains the same original open physical terminal sample. -/
private theorem capWordPhysical_dependent_path_terminal {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (last : Word.Path.Index bank) (terminal : last.val + 1 = bank.entries.length)
    (indices : List (Word.Path.Index bank))
    (inventory : indices = List.ofFn (fun index : Word.Path.Index bank => index))
    (cached : ∀ index, CapWordPhysical step source reading index)
    (comparisons : ∀ index, CapWordComparison step source reading index (cached index)) :
    (capWordPhysical_dependent_path step source reading last terminal indices inventory cached comparisons).terminal =
      (comparisons last).traversal.terminal.direction :=
  PathEndpoints.toPath_terminal (fun index => (comparisons index).traversal.initial.direction)
    (fun index => (comparisons index).traversal.terminal.direction) indices
    (capWordPhysical_path step source reading last terminal indices inventory cached comparisons)

/-- The dependent view reads exactly the same original ordered bounded occurrences, without relabeling. -/
private theorem capWordPhysical_dependent_path_labels {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (last : Word.Path.Index bank) (terminal : last.val + 1 = bank.entries.length)
    (indices : List (Word.Path.Index bank))
    (inventory : indices = List.ofFn (fun index : Word.Path.Index bank => index))
    (cached : ∀ index, CapWordPhysical step source reading index)
    (comparisons : ∀ index, CapWordComparison step source reading index (cached index)) :
    (capWordPhysical_dependent_path step source reading last terminal indices inventory cached comparisons).readSteps
      (fun actual => actual.val) = indices :=
  PathEndpoints.toPath_readSteps (fun index => (comparisons index).traversal.initial.direction)
    (fun index => (comparisons index).traversal.terminal.direction) indices
    (capWordPhysical_path step source reading last terminal indices inventory cached comparisons)

/-- The original complete angular observation fold is the same source operand on the actual dependent physical path.

The readback follows the original bounded labels in order. It retains the
same supplied angular programmes, observations and whole-fold head; no
output, observer, path head or arithmetic fold is prepared again.
-/
private theorem capWordPhysical_dependent_path_output {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (last : Word.Path.Index bank) (terminal : last.val + 1 = bank.entries.length)
    (indices : List (Word.Path.Index bank))
    (inventory : indices = List.ofFn (fun index : Word.Path.Index bank => index))
    (cached : ∀ index, CapWordPhysical step source reading index)
    (comparisons : ∀ index, CapWordComparison step source reading index (cached index))
    (programs : Word.Path.Index bank → RefinementProgram)
    (observations : ∀ index, (programs index).Observation)
    (fold : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) indices) :
    fold.value = Sum.sumList
      ((capWordPhysical_dependent_path step source reading last terminal indices inventory cached comparisons).readSteps
        (fun actual => (observations actual.val).output)) := by
  let path := capWordPhysical_dependent_path step source reading last terminal indices inventory cached comparisons
  have words : path.readSteps (fun actual => (observations actual.val).output) =
      indices.map (fun index => (observations index).output) :=
    (Path.map_readSteps (fun actual => actual.val) (fun index => (observations index).output) path).symm.trans
      (congrArg (List.map (fun index => (observations index).output))
        (capWordPhysical_dependent_path_labels step source reading last terminal indices inventory cached comparisons))
  exact fold.value_eq.trans (congrArg Sum.sumList words).symm

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator.Stars

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Space.Sphere.Stereographic

/-- The selected-row adopter returns the complete same original closed occurrence as the retained total-family factory.

The original rich query, selected slot and actual ray/gate owners stay
unchanged. Only the selected occurrence's genuine jet certificates are
passed to the new constructor; no other gate row, chart or query runs.
-/
private theorem closedOccurrence_factory (quarter : Quadrant) (vector : Point Rational)
    (saved : Cells.Equator.Bounds quarter vector) (value : PhysicalCover quarter vector saved) :
    closedOccurrence quarter vector saved value =
      (show { index : Index quarter // 0 ≤ positionDeterminant (initial (occurrence quarter index)) vector ∧
      0 ≤ positionDeterminant vector (terminal (occurrence quarter index)) } from by
      let original (index : Cells.Equator.Index quarter) := occurrence quarter (originalIndex quarter index)
      let firstSide (index : Cells.Equator.Index quarter) : Fin 2 :=
        if (original index).position.val = 1 then 1 else 0
      let lastSide (index : Cells.Equator.Index quarter) : Fin 2 :=
        if (original index).position.val = 1 then 0 else 1
      let coefficients (index : Cells.Equator.Index quarter) (side : Fin 2) : Point Rational :=
        ⟨Cells.Equator.slopes quarter ⟨1, 0⟩ index side, Cells.Equator.slopes quarter ⟨0, 1⟩ index side⟩
      have firstZero (index : Cells.Equator.Index quarter) :
          (coefficients index (firstSide index)).x * (initial (original index)).x +
            (coefficients index (firstSide index)).y * (initial (original index)).y = 0 :=
        (gate_linear quarter index (firstSide index) _).trans (curve_gate_annihilates quarter index).1
      have firstInward (index : Cells.Equator.Index quarter) :
          0 < (coefficients index (firstSide index)).x * (terminal (original index)).x +
            (coefficients index (firstSide index)).y * (terminal (original index)).y :=
        (curve_gate_inward_signs quarter index).1.trans_eq (gate_linear quarter index (firstSide index) _).symm
      have lastZero (index : Cells.Equator.Index quarter) :
          (coefficients index (lastSide index)).x * (terminal (original index)).x +
            (coefficients index (lastSide index)).y * (terminal (original index)).y = 0 :=
        (gate_linear quarter index (lastSide index) _).trans (curve_gate_annihilates quarter index).2
      have lastInward (index : Cells.Equator.Index quarter) :
          0 < (coefficients index (lastSide index)).x * (initial (original index)).x +
            (coefficients index (lastSide index)).y * (initial (original index)).y :=
        (curve_gate_inward_signs quarter index).2.trans_eq (gate_linear quarter index (lastSide index) _).symm
      exact value.sectorSelection ⟨value.cached.index, rfl⟩
        (originalIndex quarter) (fun index => initial (occurrence quarter index))
        (fun index => terminal (occurrence quarter index)) firstSide lastSide coefficients vector
        (fun index side => (gate_linear quarter index side vector).symm) (curve_gate_orientation quarter)
        firstZero firstInward lastZero lastInward
) := by
  let original (index : Cells.Equator.Index quarter) := occurrence quarter (originalIndex quarter index)
  let firstSide (index : Cells.Equator.Index quarter) : Fin 2 :=
    if (original index).position.val = 1 then 1 else 0
  let lastSide (index : Cells.Equator.Index quarter) : Fin 2 :=
    if (original index).position.val = 1 then 0 else 1
  let coefficients (index : Cells.Equator.Index quarter) (side : Fin 2) : Point Rational :=
    ⟨Cells.Equator.slopes quarter ⟨1, 0⟩ index side, Cells.Equator.slopes quarter ⟨0, 1⟩ index side⟩
  have firstZero (index : Cells.Equator.Index quarter) :
      (coefficients index (firstSide index)).x * (initial (original index)).x +
        (coefficients index (firstSide index)).y * (initial (original index)).y = 0 :=
    (gate_linear quarter index (firstSide index) _).trans (curve_gate_annihilates quarter index).1
  have firstInward (index : Cells.Equator.Index quarter) :
      0 < (coefficients index (firstSide index)).x * (terminal (original index)).x +
        (coefficients index (firstSide index)).y * (terminal (original index)).y :=
    (curve_gate_inward_signs quarter index).1.trans_eq (gate_linear quarter index (firstSide index) _).symm
  have lastZero (index : Cells.Equator.Index quarter) :
      (coefficients index (lastSide index)).x * (terminal (original index)).x +
        (coefficients index (lastSide index)).y * (terminal (original index)).y = 0 :=
    (gate_linear quarter index (lastSide index) _).trans (curve_gate_annihilates quarter index).2
  have lastInward (index : Cells.Equator.Index quarter) :
      0 < (coefficients index (lastSide index)).x * (initial (original index)).x +
        (coefficients index (lastSide index)).y * (initial (original index)).y :=
    (curve_gate_inward_signs quarter index).2.trans_eq (gate_linear quarter index (lastSide index) _).symm
  exact (value.sectorSelection_of_gates ⟨value.cached.index, rfl⟩
    (originalIndex quarter) (fun index => initial (occurrence quarter index))
    (fun index => terminal (occurrence quarter index)) firstSide lastSide coefficients vector
    (fun index side => (gate_linear quarter index side vector).symm) (curve_gate_orientation quarter)
    firstZero firstInward lastZero lastInward).symm

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator.Stars

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Plane.Metric.Connection.Transport

/-- Materialize only a missing original endpoint column, retaining every supplied complete entry verbatim. -/
private def prepareCapCanonicalEndpointColumn {count : Nat} (phases : Fin count → Direction (1 : Rational))
    (cached : Option (DependentVector (fun index => CapCanonicalEndpoint (phases index)))) :
    DependentVector (fun index => CapCanonicalEndpoint (phases index)) :=
  match cached with
  | some actual => actual
  | none => DependentVector.ofFn (fun index => prepareCapCanonicalEndpoint (phases index) none)

/-- Retain one first endpoint and one stored terminal endpoint for each original physical occurrence.

The tuple uses the original bounded occurrence family and actual independent
scan directions. Interior initial endpoints are adopted from these same
terminal entries through the genuine physical seam, so no junction prefix
is prepared twice.
-/
private def CapWordEndpointCaches {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (last : Word.Path.Index bank) (lastOriginal : last.val + 1 = bank.entries.length)
    (physical : ∀ index, CapWordPhysical step source reading index)
    (scans : ∀ index, CapWordComparison step source reading index (physical index)) :=
  CapCanonicalEndpoint
    (scans ⟨0, (Nat.zero_lt_succ last.val).trans_eq lastOriginal⟩).traversal.initial.direction ×
      DependentVector (fun index => CapCanonicalEndpoint (scans index).traversal.terminal.direction)

/-- Adopt retained endpoint columns before preparing only the missing original chronological anchors.

A supplied complete tuple is returned before inspecting either column.
A supplied first or terminal column is retained verbatim. Otherwise the
existing endpoint constructor is called once for the first boundary and
once per terminal while materializing the original dependent vector.
-/
private def prepareCapWordEndpointCaches {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (last : Word.Path.Index bank) (lastOriginal : last.val + 1 = bank.entries.length)
    (physical : ∀ index, CapWordPhysical step source reading index)
    (scans : ∀ index, CapWordComparison step source reading index (physical index))
    (cached : Option (CapWordEndpointCaches step source reading last lastOriginal physical scans))
    (first : Option (CapCanonicalEndpoint
      (scans ⟨0, (Nat.zero_lt_succ last.val).trans_eq lastOriginal⟩).traversal.initial.direction))
    (terminals : Option (DependentVector
      (fun index => CapCanonicalEndpoint (scans index).traversal.terminal.direction))) :
    CapWordEndpointCaches step source reading last lastOriginal physical scans :=
  match cached with
  | some actual => actual
  | none =>
      let initial : CapCanonicalEndpoint
          (scans ⟨0, (Nat.zero_lt_succ last.val).trans_eq lastOriginal⟩).traversal.initial.direction :=
        prepareCapCanonicalEndpoint
          (scans ⟨0, (Nat.zero_lt_succ last.val).trans_eq lastOriginal⟩).traversal.initial.direction first
      let final := prepareCapCanonicalEndpointColumn
        (fun index => (scans index).traversal.terminal.direction) terminals
      (initial, final)

/-- The complete supplied endpoint tuple is returned unchanged before either missing-column branch. -/
private theorem prepareCapWordEndpointCaches_some {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (last : Word.Path.Index bank) (lastOriginal : last.val + 1 = bank.entries.length)
    (physical : ∀ index, CapWordPhysical step source reading index)
    (scans : ∀ index, CapWordComparison step source reading index (physical index))
    (actual : CapWordEndpointCaches step source reading last lastOriginal physical scans)
    (first : Option (CapCanonicalEndpoint
      (scans ⟨0, (Nat.zero_lt_succ last.val).trans_eq lastOriginal⟩).traversal.initial.direction))
    (terminals : Option (DependentVector
      (fun index => CapCanonicalEndpoint (scans index).traversal.terminal.direction))) :
    prepareCapWordEndpointCaches step source reading last lastOriginal physical scans (some actual) first terminals =
      actual := by rfl

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source

/-- Select the first endpoint or adopt the same preceding chronological terminal at the genuine physical seam.

Only an erased exact bound view uses the supplied final original index.
The first complete cache and the terminal cache family remain operands;
each successor returns its preceding terminal through the actual sample
meeting. No endpoint, prefix, head, observation or controller is prepared.
-/
private def capWordInitialEndpoint {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (last : Word.Path.Index bank) (lastOriginal : last.val + 1 = bank.entries.length)
    (physical : ∀ index, CapWordPhysical step source reading index)
    (scans : ∀ index, CapWordComparison step source reading index (physical index))
    (first : CapCanonicalEndpoint
      (scans ⟨0, (Nat.zero_lt_succ last.val).trans_eq lastOriginal⟩).traversal.initial.direction)
    (terminals : ∀ index, CapCanonicalEndpoint (scans index).traversal.terminal.direction)
    (index : Word.Path.Index bank) : CapCanonicalEndpoint (scans index).traversal.initial.direction := by
  let indexAt (position : Fin (last.val + 1)) : Word.Path.Index bank := Fin.cast lastOriginal position
  let selected : Fin (last.val + 1) := Fin.cast lastOriginal.symm index
  let original : (position : Fin (last.val + 1)) →
      CapCanonicalEndpoint (scans (indexAt position)).traversal.initial.direction := fun position =>
    Fin.cases first (fun previous : Fin last.val =>
      capWordPhysical_nextEndpoint step source reading (indexAt previous.castSucc) (indexAt previous.succ) rfl
        (physical _) (physical _) (scans _) (scans _) (terminals (indexAt previous.castSucc))) position
  have same : indexAt selected = index := Fin.ext rfl
  exact castCapCanonicalEndpoint
    (congrArg (fun selected : Word.Path.Index bank => (scans selected).traversal.initial.direction) same)
    (original selected)

/-- The zero occurrence adopts its complete supplied first cache exactly. -/
private theorem capWordInitialEndpoint_zero {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (last : Word.Path.Index bank) (lastOriginal : last.val + 1 = bank.entries.length)
    (physical : ∀ index, CapWordPhysical step source reading index)
    (scans : ∀ index, CapWordComparison step source reading index (physical index))
    (first : CapCanonicalEndpoint
      (scans ⟨0, (Nat.zero_lt_succ last.val).trans_eq lastOriginal⟩).traversal.initial.direction)
    (terminals : ∀ index, CapCanonicalEndpoint (scans index).traversal.terminal.direction) :
    capWordInitialEndpoint step source reading last lastOriginal physical scans first terminals
      ⟨0, (Nat.zero_lt_succ last.val).trans_eq lastOriginal⟩ = first := by rfl

/-- Every successor adopts the actual preceding terminal through the same original meeting constructor. -/
private theorem capWordInitialEndpoint_succ {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (last : Word.Path.Index bank) (lastOriginal : last.val + 1 = bank.entries.length)
    (physical : ∀ index, CapWordPhysical step source reading index)
    (scans : ∀ index, CapWordComparison step source reading index (physical index))
    (first : CapCanonicalEndpoint
      (scans ⟨0, (Nat.zero_lt_succ last.val).trans_eq lastOriginal⟩).traversal.initial.direction)
    (terminals : ∀ index, CapCanonicalEndpoint (scans index).traversal.terminal.direction)
    (previous : Fin last.val) :
    capWordInitialEndpoint step source reading last lastOriginal physical scans first terminals
      (Fin.cast lastOriginal previous.succ) =
    capWordPhysical_nextEndpoint step source reading
      (Fin.cast lastOriginal previous.castSucc) (Fin.cast lastOriginal previous.succ) rfl
      (physical _) (physical _) (scans _) (scans _) (terminals (Fin.cast lastOriginal previous.castSucc)) := by rfl

/-- Genuine chronological endpoint adoption preserves the same full original fold at every seam. -/
private theorem capWordInitialEndpoint_meeting {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (last : Word.Path.Index bank) (lastOriginal : last.val + 1 = bank.entries.length)
    (physical : ∀ index, CapWordPhysical step source reading index)
    (scans : ∀ index, CapWordComparison step source reading index (physical index))
    (first : CapCanonicalEndpoint
      (scans ⟨0, (Nat.zero_lt_succ last.val).trans_eq lastOriginal⟩).traversal.initial.direction)
    (terminals : ∀ index, CapCanonicalEndpoint (scans index).traversal.terminal.direction)
    (before after : Word.Path.Index bank) (adjacent : before.val + 1 = after.val) :
    (terminals before).1.fold =
      (capWordInitialEndpoint step source reading last lastOriginal physical scans first terminals after).1.fold := by
  have bound : before.val + 1 < last.val + 1 :=
    Eq.mp (congrArg₂ (fun a b : Nat => a < b) adjacent.symm lastOriginal.symm) after.isLt
  let previous : Fin last.val := ⟨before.val, Nat.lt_of_succ_lt_succ bound⟩
  have firstIndex : Fin.cast lastOriginal previous.castSucc = before := Fin.ext rfl
  have lastIndex : Fin.cast lastOriginal previous.succ = after := Fin.ext adjacent
  have selected := congrArg (fun endpoint => endpoint.1.fold)
    (capWordInitialEndpoint_succ step source reading last lastOriginal physical scans first terminals previous)
  have phase := capWordPhysical_samples_meet step source reading
    (Fin.cast lastOriginal previous.castSucc) (Fin.cast lastOriginal previous.succ) rfl
    (physical _) (physical _) (scans _) (scans _)
  have retained := (congrArg Endpoint.Observation.fold
    (castCapCanonicalEndpoint_observation phase (terminals (Fin.cast lastOriginal previous.castSucc)))).trans
      (Endpoint.Observation.cast_fold phase (terminals (Fin.cast lastOriginal previous.castSucc)).1)
  have joinedRead := selected.trans retained
  exact (congrArg (fun index => (terminals index).1.fold) firstIndex).symm.trans
    (joinedRead.symm.trans (congrArg (fun index =>
      (capWordInitialEndpoint step source reading last lastOriginal physical scans first terminals index).1.fold)
        lastIndex))

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Read the first cached negative primitive head or the same preceding chronological terminal head. -/
private def capWordInitialHead {quarter : Quadrant} (step : CapStep quarter 2) (source : CapWordSource step)
    {bank : CapWordBank step source} (last : Word.Path.Index bank)
    (lastOriginal : last.val + 1 = bank.entries.length) (first : CoherentNamed)
    (terminals : VectorData CoherentNamed bank.entries.length) (index : Word.Path.Index bank) : CoherentNamed :=
  Fin.cases first (fun previous : Fin last.val => terminals (Fin.cast lastOriginal previous.castSucc))
    (Fin.cast lastOriginal.symm index)

/-- The first negative anchor is read from its supplied complete head cache. -/
private theorem capWordInitialHead_zero {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (last : Word.Path.Index bank)
    (lastOriginal : last.val + 1 = bank.entries.length) (first : CoherentNamed)
    (terminals : VectorData CoherentNamed bank.entries.length) :
    capWordInitialHead step source last lastOriginal first terminals
      ⟨0, (Nat.zero_lt_succ last.val).trans_eq lastOriginal⟩ = first := by rfl

/-- Every successor reads the same preceding terminal's negative head without another arithmetic construction. -/
private theorem capWordInitialHead_succ {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (last : Word.Path.Index bank)
    (lastOriginal : last.val + 1 = bank.entries.length) (first : CoherentNamed)
    (terminals : VectorData CoherentNamed bank.entries.length) (previous : Fin last.val) :
    capWordInitialHead step source last lastOriginal first terminals (Fin.cast lastOriginal previous.succ) =
      terminals (Fin.cast lastOriginal previous.castSucc) := by rfl

/-- Every shared negative head is the true negative primitive of its same retained endpoint observation. -/
private theorem capWordInitialHead_original {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (last : Word.Path.Index bank) (lastOriginal : last.val + 1 = bank.entries.length)
    (physical : ∀ index, CapWordPhysical step source reading index)
    (scans : ∀ index, CapWordComparison step source reading index (physical index))
    (first : CapCanonicalEndpoint
      (scans ⟨0, (Nat.zero_lt_succ last.val).trans_eq lastOriginal⟩).traversal.initial.direction)
    (terminals : ∀ index, CapCanonicalEndpoint (scans index).traversal.terminal.direction)
    (firstHead : {head : CoherentNamed // head = CoherentNamed.neg first.1.fold.1})
    (terminalHeads : {heads : VectorData CoherentNamed bank.entries.length //
      ∀ index, heads index = CoherentNamed.neg (terminals index).1.fold.1}) (index : Word.Path.Index bank) :
    capWordInitialHead step source last lastOriginal firstHead.val terminalHeads.val index =
      CoherentNamed.neg
        (capWordInitialEndpoint step source reading last lastOriginal physical scans first terminals index).1.fold.1 :=
    by
  have original (position : Fin (last.val + 1)) :
      capWordInitialHead step source last lastOriginal firstHead.val terminalHeads.val
          (Fin.cast lastOriginal position) =
        CoherentNamed.neg (capWordInitialEndpoint step source reading last lastOriginal physical scans first
          terminals (Fin.cast lastOriginal position)).1.fold.1 := by
    refine Fin.cases ?_ (fun previous => ?_) position
    · have selected := congrArg (fun endpoint => endpoint.1.fold.1)
        (capWordInitialEndpoint_zero step source reading last lastOriginal physical scans first terminals)
      exact firstHead.property.trans (congrArg CoherentNamed.neg selected.symm)
    · have selected := capWordInitialEndpoint_meeting step source reading last lastOriginal physical scans first
        terminals (Fin.cast lastOriginal previous.castSucc) (Fin.cast lastOriginal previous.succ) rfl
      exact (terminalHeads.property _).trans (congrArg CoherentNamed.neg (congrArg Prod.fst selected))
  exact original (Fin.cast lastOriginal.symm index)

/-- Chronological seams identify the same cached negative heads through the actual complete endpoint adoption. -/
private def capWordEndpointMeeting {quarter : Quadrant} (step : CapStep quarter 2)
    (source : CapWordSource step) {bank : CapWordBank step source} (reading : Word.Path bank)
    (last : Word.Path.Index bank) (lastOriginal : last.val + 1 = bank.entries.length)
    (physical : ∀ index, CapWordPhysical step source reading index)
    (scans : ∀ index, CapWordComparison step source reading index (physical index))
    (first : CapCanonicalEndpoint
      (scans ⟨0, (Nat.zero_lt_succ last.val).trans_eq lastOriginal⟩).traversal.initial.direction)
    (terminals : ∀ index, CapCanonicalEndpoint (scans index).traversal.terminal.direction)
    (firstHead : {head : CoherentNamed // head = CoherentNamed.neg first.1.fold.1})
    (terminalHeads : {heads : VectorData CoherentNamed bank.entries.length //
      ∀ index, heads index = CoherentNamed.neg (terminals index).1.fold.1})
    (before after : Word.Path.Index bank) (adjacent : before.val + 1 = after.val) :
    NamedEquivalent (terminalHeads.val before).name
      (capWordInitialHead step source last lastOriginal firstHead.val terminalHeads.val after).name := by
  have folds := capWordInitialEndpoint_meeting step source reading last lastOriginal physical scans first
    terminals before after adjacent
  have heads := (terminalHeads.property before).trans
    ((congrArg CoherentNamed.neg (congrArg Prod.fst folds)).trans
      (capWordInitialHead_original step source reading last lastOriginal physical scans first terminals
        firstHead terminalHeads after).symm)
  exact Eq.mp (congrArg (fun head : CoherentNamed => NamedEquivalent (terminalHeads.val before).name head.name) heads)
    (NamedEquivalent.refl _)

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Integration
open QuotientTrace.Sources.Radial.Realized.Canonical
open QuotientTrace.Sources.ChordPrograms.Weighted.Readings.Closed
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared (CoverSources)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- The original requested cap angular word has its canonical reading at both actual open outer anchors.

Every per-occurrence reading is constructed from the retained first-cap
source factories, genuine geometric/admission caches and fixed chronological
endpoint caches. Adjacent entries share the same complete endpoint and
negative primitive head. The original whole angular observation fold is
adopted; the period coefficient is minus the SAME independent physical
scan sum. No target reading, integer or vector closure is an input.
-/
private def firstCapWord_canonical_reading (saved : FirstCapWordBank) (current : Nat)
    (tolerance : Rational) (paid : FirstCapWordPaid saved current tolerance)
    (savedOriginal : saved =
      (Word.Bank.ofUnit (capWordValues firstCapTransport.chord firstCapWordSource)).advance current)
    (reading : Word.Path paid.bank) (angular : Word.Bank.AngularSources paid.bank)
    (physical : (selected : Word.Path.Index paid.bank) → CapWordPhysical firstCapTransport.chord firstCapWordSource
      reading
      selected)
    (scans : (selected : Word.Path.Index paid.bank) → CapWordComparison firstCapTransport.chord firstCapWordSource
      reading selected (physical selected))
    (rootPartials : (selected : Word.Path.Index paid.bank) → VectorData CoordinatePolynomial 2)
    (rootPartialsOriginal : (selected : Word.Path.Index paid.bank) → (rootPartials selected) = (physical
      selected).2.val.edge.derivatives)
    (raw : (selected : Word.Path.Index paid.bank) → RationalPolynomial)
    (rawOriginal : (selected : Word.Path.Index paid.bank) → (raw selected) = (physical
      selected).2.val.turningExpression (rootPartials selected) 1)
    (floor : (selected : Word.Path.Index paid.bank) → Rational)
    (upper : (selected : Word.Path.Index paid.bank) → Rational)
    (numeratorFactor : (selected : Word.Path.Index paid.bank) → Rational)
    (covered : (selected : Word.Path.Index paid.bank) → CapWordCover firstCapTransport.chord firstCapWordSource
      reading selected (physical selected) (scans selected) (raw selected) (floor selected) (upper selected)
      (numeratorFactor selected))
    (chords : (selected : Word.Path.Index paid.bank) → CoverSources.Chords (covered selected) 1)
    (expressions : (selected : Word.Path.Index paid.bank) → VectorData RationalPolynomial (scans
      selected).traversal.cover.leaves.length)
    (expressionsOriginal : (selected : Word.Path.Index paid.bank) → ∀ leaf, (expressions selected) leaf =
      Line.turningExpression
      ((chords selected).first leaf) ((chords selected).last leaf) 1 0 1)
    (ceilings : (selected : Word.Path.Index paid.bank) → VectorData Rational (scans
      selected).traversal.cover.leaves.length)
    (numerators : (selected : Word.Path.Index paid.bank) → VectorData Rational (scans
      selected).traversal.cover.leaves.length)
    (ceilingsOriginal : (selected : Word.Path.Index paid.bank) → ∀ leaf, (ceilings selected) leaf =
      (⟨((chords selected).first leaf).re, ((chords selected).first leaf).im⟩ : Pair Rational 1).norm +
        (⟨((chords selected).last leaf).re, ((chords selected).last leaf).im⟩ : Pair Rational 1).norm)
    (numeratorsOriginal : (selected : Word.Path.Index paid.bank) → ∀ leaf, (numerators selected) leaf = ((1 - 0) *
      (((chords selected).first leaf).re * ((chords selected).last leaf).im - ((chords selected).first leaf).im *
      ((chords selected).last leaf).re)) ^ 2)
    (targets : (selected : Word.Path.Index paid.bank) → DependentVector fun leaf => (chords
      selected).QuadraticSource leaf (by decide)
      (fun time _ => capWordPhysical_defined firstCapTransport.chord firstCapWordSource reading selected (physical
      selected) time)
      ((expressions selected) leaf) ((expressionsOriginal selected) leaf) ((ceilings selected) leaf)
      ((ceilingsOriginal selected) leaf)
      ((numerators selected) leaf) ((numeratorsOriginal selected) leaf))
    (partials : (selected : Word.Path.Index paid.bank) → Fin (scans selected).traversal.cover.leaves.length → Fin 2
      → VectorData CoordinatePolynomial 2)
    (partialsOriginal : (selected : Word.Path.Index paid.bank) → ∀ leaf side, (partials selected) leaf side =
      ((chords selected).pairedPreparations leaf side).edge.derivatives)
    (pivots : (selected : Word.Path.Index paid.bank) → Fin (scans selected).traversal.cover.leaves.length → Fin 2 →
      CoordinatePolynomial)
    (transverses : (selected : Word.Path.Index paid.bank) → Fin (scans selected).traversal.cover.leaves.length → Fin
      2 → CoordinatePolynomial)
    (pivotDerivatives : (selected : Word.Path.Index paid.bank) → Fin (scans selected).traversal.cover.leaves.length
      → Fin 2 → CoordinatePolynomial)
    (transverseDerivatives : (selected : Word.Path.Index paid.bank) → Fin (scans
      selected).traversal.cover.leaves.length → Fin 2 → CoordinatePolynomial)
    (pivotsOriginal : (selected : Word.Path.Index paid.bank) → ∀ leaf side, (pivots selected) leaf side = if
      ((chords selected).cell leaf).axis then
      ((chords selected).pairedPreparations leaf side).edge.imagPart else ((chords selected).pairedPreparations leaf
      side).edge.realPart)
    (transversesOriginal : (selected : Word.Path.Index paid.bank) → ∀ leaf side, (transverses selected) leaf side =
      if ((chords selected).cell leaf).axis then
      DensePolynomial.scale (-1 / (1 : Rational)) ((chords selected).pairedPreparations leaf side).edge.realPart else
        ((chords selected).pairedPreparations leaf side).edge.imagPart)
    (pivotDerivativesOriginal : (selected : Word.Path.Index paid.bank) → ∀ leaf side,
      (pivotDerivatives selected) leaf side = Dense.Derivative.derivative ((pivots selected) leaf side))
    (transverseDerivativesOriginal : (selected : Word.Path.Index paid.bank) → ∀ leaf side,
      (transverseDerivatives selected) leaf side = Dense.Derivative.derivative ((transverses selected) leaf side))
    (values : (selected : Word.Path.Index paid.bank) → ∀ leaf side, Quotient.Values ((transverses selected) leaf
      side) ((pivots selected) leaf side)
      ((transverseDerivatives selected) leaf side) ((pivotDerivatives selected) leaf side) ((chords
      selected).pairedIntervals leaf side))
    (radii : (selected : Word.Path.Index paid.bank) → VectorData Rational (scans
      selected).traversal.cover.leaves.length)
    (factors : (selected : Word.Path.Index paid.bank) → VectorData Rational (scans
      selected).traversal.cover.leaves.length)
    (radiiOriginal : (selected : Word.Path.Index paid.bank) → ∀ leaf, (radii selected) leaf =
      ((values selected) leaf 0).numeratorBounds.value / ((chords selected).cell leaf).pivotCertificate.squaredFloor
      + 1)
    (factorsOriginal : (selected : Word.Path.Index paid.bank) → ∀ leaf, (factors selected) leaf = 1 / (2 * (radii
      selected) leaf))
    (commons : (selected : Word.Path.Index paid.bank) → Fin (scans selected).traversal.cover.leaves.length →
      RefinementProgram)
    (commonAdmitted : (selected : Word.Path.Index paid.bank) → ∀ leaf, ((commons selected) leaf).Admits (fun time =>
      (⟨2 * (radii selected) leaf / (1 + (1 : Rational) * (-(radii selected) leaf + 2 * (radii selected) leaf *
      time) ^ 2), 0⟩ : Canonical)))
    (angularObservations : (selected : Word.Path.Index paid.bank) → (angular.get selected).program.Observation)
    (whole : (selected : Word.Path.Index paid.bank) → (covered selected).whole.program.Observation)
    (negativeProgram : (selected : Word.Path.Index paid.bank) → RefinementProgram)
    (negativeProgramOriginal : (selected : Word.Path.Index paid.bank) → (negativeProgram selected) = (covered
      selected).whole.program.scale (-1))
    (negativeObservation : (selected : Word.Path.Index paid.bank) → (negativeProgram selected).Observation)
    (negativeHead : (selected : Word.Path.Index paid.bank) → CoherentNamed)
    (negativeOriginal : (selected : Word.Path.Index paid.bank) → (negativeHead selected) = CoherentNamed.neg (whole
      selected).output)
    (minusOne : (selected : Word.Path.Index paid.bank) → NamedEquivalent (Arithmetic.Mul.scaleName (-1) (whole
      selected).output).name (negativeHead selected).name)
    (leafObservations : (selected : Word.Path.Index paid.bank) → ∀ leaf, ((covered selected).sources.get
      leaf).program.Observation)
    (targetObservations : (selected : Word.Path.Index paid.bank) → ∀ leaf, ((targets selected).get
      leaf).program.Observation)
    (positions : (selected : Word.Path.Index paid.bank) → List (Fin (scans selected).traversal.cover.leaves.length))
    (positionsOriginal : (selected : Word.Path.Index paid.bank) → (positions selected) = (chords selected).positions)
    (leafFolds : (selected : Word.Path.Index paid.bank) → Sum.ObservedFold (fun leaf => ((leafObservations selected)
      leaf).output)
      (fun leaf => ((leafObservations selected) leaf).geometric) (positions selected))
    (chordFolds : (selected : Word.Path.Index paid.bank) → Sum.ObservedFold (fun leaf => ((targetObservations
      selected) leaf).output)
      (fun leaf => ((targetObservations selected) leaf).geometric) (positions selected))
    (reciprocal : (selected : Word.Path.Index paid.bank) → Rational)
    (reciprocalOriginal : (selected : Word.Path.Index paid.bank) → (reciprocal selected) =
      ((reading.entry selected).interval.finish - (reading.entry selected).interval.start)⁻¹)
    (normalized : (selected : Word.Path.Index paid.bank) → List Partition.Interval)
    (occurrences : (selected : Word.Path.Index paid.bank) → Fin (normalized selected).length → Fin (scans
      selected).traversal.cover.leaves.length)
    (leafInventory : (selected : Word.Path.Index paid.bank) → (positions selected) = List.ofFn (occurrences selected))
    (normalizedOriginal : (selected : Word.Path.Index paid.bank) → ∀ leaf : Fin (normalized selected).length,
      (normalized selected)[leaf.val]'leaf.isLt =
      Partition.Affine.normalize (reading.entry selected).interval (reciprocal selected) (reciprocalOriginal selected)
        ((scans selected).traversal.cover.leaves[((occurrences selected) leaf).val]'((occurrences selected)
      leaf).isLt).interval)
    (leafWords : (selected : Word.Path.Index paid.bank) → List RefinementProgram)
    (leafWordsOriginal : (selected : Word.Path.Index paid.bank) → (leafWords selected) = (positions selected).map
      (fun leaf => ((covered selected).sources.get leaf).program))
    (parts : (selected : Word.Path.Index paid.bank) → DependentVector fun leaf : Fin (scans
      selected).traversal.cover.leaves.length =>
      AxisPartition 0 1 (cuts ((chords selected).first leaf) ((chords selected).last leaf)))
    (radial : (selected : Word.Path.Index paid.bank) → DependentVector fun leaf : Fin (scans
      selected).traversal.cover.leaves.length =>
      CellPrograms ((chords selected).curves leaf) ((chords selected).first leaf) ((chords selected).last leaf) 1
      ((parts selected).get leaf))
    (tables : (selected : Word.Path.Index paid.bank) → CellPrograms.Tables (radial selected))
    (cellPrograms : (selected : Word.Path.Index paid.bank) → DependentVector fun leaf : Fin (scans
      selected).traversal.cover.leaves.length =>
      VectorData RefinementProgram ((parts selected).get leaf).count)
    (programsOriginal : (selected : Word.Path.Index paid.bank) → ∀ leaf, (cellPrograms selected).get leaf =
      (CellPrograms.Tables.programs (radial selected) (tables selected)).get leaf)
    (cellObservations : (selected : Word.Path.Index paid.bank) → ∀ cell : Primitive.CellOccurrence
      (point := fun point : Canonical => point) (starts := (chords selected).first) (finishes := (chords
      selected).last) (parts selected),
        (((cellPrograms selected).get cell.1) cell.2).Observation)
    (rowWords : (selected : Word.Path.Index paid.bank) → VectorData (List RefinementProgram) (scans
      selected).traversal.cover.leaves.length)
    (rowWordsOriginal : (selected : Word.Path.Index paid.bank) → ∀ leaf, (rowWords selected) leaf = List.ofFn
      ((cellPrograms selected).get leaf))
    (rowFolds : (selected : Word.Path.Index paid.bank) → ∀ leaf, Sum.ObservedFold (fun cell => ((cellObservations
      selected) ⟨leaf, cell⟩).output)
      (fun cell => ((cellObservations selected) ⟨leaf, cell⟩).geometric)
        (List.ofFn fun cell : Fin ((parts selected).get leaf).count => cell))
    (cells : (selected : Word.Path.Index paid.bank) → List (Primitive.CellOccurrence (point := fun point : Canonical
      => point)
      (starts := (chords selected).first) (finishes := (chords selected).last) (parts selected)))
    (cellsOriginal : (selected : Word.Path.Index paid.bank) → (cells selected) = Primitive.wordCells (point := fun
      point : Canonical => point)
      (starts := (chords selected).first) (finishes := (chords selected).last) (parts selected) (chords
      selected).positions)
    (cellFolds : (selected : Word.Path.Index paid.bank) → Sum.ObservedFold (fun cell => ((cellObservations selected)
      cell).output)
      (fun cell => ((cellObservations selected) cell).geometric) (cells selected))
    (last : Word.Path.Index paid.bank) (lastOriginal : last.val + 1 = paid.bank.entries.length)
    (endpoints : CapWordEndpointCaches firstCapTransport.chord firstCapWordSource reading last lastOriginal
      physical scans)
    (firstHead : {head : CoherentNamed // head = CoherentNamed.neg endpoints.1.1.fold.1})
    (terminalHeads : {heads : VectorData CoherentNamed paid.bank.entries.length //
      ∀ index, heads index = CoherentNamed.neg (endpoints.2.get index).1.fold.1})
    (indices : List (Word.Path.Index paid.bank))
    (inventory : indices = List.ofFn (fun index : Word.Path.Index paid.bank => index))
    (fold : Sum.ObservedFold (fun index => (angularObservations index).output)
      (fun index => (angularObservations index).geometric) indices) :
    Endpoint.Reading fold.value firstHead.val (terminalHeads.val last) canonicalFolds.1
      (-((indices.map fun index => (scans index).traversal.crossings).foldl Int.add 0)) := by
  let first := endpoints.1
  let terminals := endpoints.2.get
  let initials := capWordInitialEndpoint firstCapTransport.chord firstCapWordSource reading last lastOriginal
    physical scans first terminals
  let initialHead := capWordInitialHead firstCapTransport.chord firstCapWordSource last lastOriginal
    firstHead.val terminalHeads.val
  let outputs := fun index => (angularObservations index).output
  let counts := fun index => -(scans index).traversal.crossings
  have localReadings (selected : Word.Path.Index paid.bank) :
      Endpoint.Reading (outputs selected) (initialHead selected) (terminalHeads.val selected)
        canonicalFolds.1 (counts selected) := by
    let actual := firstCapWordPhysical_canonical_reading
      saved current tolerance paid savedOriginal reading selected (physical selected) (scans selected) (rootPartials
      selected) (rootPartialsOriginal selected) (raw selected) (rawOriginal selected) (floor selected) (upper
      selected) (numeratorFactor selected) (covered selected) (chords selected) (expressions selected)
      (expressionsOriginal selected) (ceilings selected) (numerators selected) (ceilingsOriginal selected)
      (numeratorsOriginal selected) (targets selected) (partials selected) (partialsOriginal selected) (pivots
      selected) (transverses selected) (pivotDerivatives selected) (transverseDerivatives selected) (pivotsOriginal
      selected) (transversesOriginal selected) (pivotDerivativesOriginal selected) (transverseDerivativesOriginal
      selected) (values selected) (radii selected) (factors selected) (radiiOriginal selected) (factorsOriginal
      selected) (commons selected) (commonAdmitted selected) angular (angularObservations selected) (whole selected)
      (negativeProgram selected) (negativeProgramOriginal selected) (negativeObservation selected) (negativeHead
      selected) (negativeOriginal selected) (minusOne selected) (leafObservations selected) (targetObservations
      selected) (positions selected) (positionsOriginal selected) (leafFolds selected) (chordFolds selected)
      (reciprocal selected) (reciprocalOriginal selected) (normalized selected) (occurrences selected)
      (leafInventory selected) (normalizedOriginal selected) (leafWords selected) (leafWordsOriginal selected)
      (parts selected) (radial selected) (tables selected) (cellPrograms selected) (programsOriginal selected)
      (cellObservations selected) (rowWords selected) (rowWordsOriginal selected) (rowFolds selected) (cells
      selected) (cellsOriginal selected) (cellFolds selected) (initials selected) (terminals selected)
    have initialOriginal := capWordInitialHead_original firstCapTransport.chord firstCapWordSource reading last
      lastOriginal physical scans first terminals firstHead terminalHeads selected
    exact Eq.mpr (congrArg₂ (fun before after : CoherentNamed => Endpoint.Reading (outputs selected) before after
      canonicalFolds.1 (counts selected)) initialOriginal (terminalHeads.property selected)) actual
  have outputOriginal : fold.value = Sum.sumList (List.ofFn outputs) :=
    fold.value_eq.trans (congrArg Sum.sumList
      ((congrArg (List.map outputs) inventory).trans
        (map_ofFn (function := fun index : Word.Path.Index paid.bank => index) (transform := outputs))))
  have countWords : ((indices.map fun index => (scans index).traversal.crossings).map (fun value => -value)) =
      List.ofFn counts :=
    (Map.map_map (fun value : Int => -value) (fun index => (scans index).traversal.crossings) indices).trans
      ((congrArg (List.map counts) inventory).trans
        (map_ofFn (function := fun index : Word.Path.Index paid.bank => index) (transform := counts)))
  have countOriginal : (List.ofFn counts).foldr Int.add 0 =
      -(indices.map fun index => (scans index).traversal.crossings).foldl Int.add 0 :=
    (congrArg (fun values : List Int => values.foldr Int.add 0) countWords.symm).trans
      (Fold.foldr_neg_eq_neg_foldl (indices.map fun index => (scans index).traversal.crossings))
  let firstIndex : Word.Path.Index paid.bank := ⟨0, (Nat.zero_lt_succ last.val).trans_eq lastOriginal⟩
  let actual := Endpoint.Reading.ofFn outputs initialHead terminalHeads.val canonicalFolds.1 counts firstIndex last
    rfl lastOriginal localReadings
    (capWordEndpointMeeting firstCapTransport.chord firstCapWordSource reading last lastOriginal physical scans
      first terminals firstHead terminalHeads) fold.value outputOriginal
  have counted : Endpoint.Reading fold.value (initialHead firstIndex) (terminalHeads.val last) canonicalFolds.1
      (-((indices.map fun index => (scans index).traversal.crossings).foldl Int.add 0)) :=
    Eq.mp (congrArg (fun total => Endpoint.Reading fold.value (initialHead firstIndex) (terminalHeads.val last)
      canonicalFolds.1 total) countOriginal) actual
  exact Eq.mp (congrArg (fun head => Endpoint.Reading fold.value head (terminalHeads.val last) canonicalFolds.1
    (-((indices.map fun index => (scans index).traversal.crossings).foldl Int.add 0)))
      (capWordInitialHead_zero firstCapTransport.chord firstCapWordSource last lastOriginal firstHead.val
        terminalHeads.val)) counted

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources
