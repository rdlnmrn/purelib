module

import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source

import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.Polynomial.Dense.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.RationalFunctions.Multivariate.Basic

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source.Bank
import Purelib.Geometry.Plane.Point.RationalMap.ThirdDerivatives
import Purelib.Polynomial.Multivariate.Sparse.Ring
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.Geometry.Space.Face.Chart
import Purelib.Geometry.Plane.Metric.Positive
import Purelib.Topology.Surface.Triangulation.Link.Path
import Purelib.Topology.Surface.Triangulation.Corners
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Pullback
import Purelib.RationalFunctions.Path.Polynomial
import Purelib.RationalFunctions.Curve.Coordinates
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.RationalFunctions.Multivariate.Composition.Realization
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Data.Gaussian.Cast
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Sewing
import Purelib.Geometry.Plane.Point.RationalMap.OneForm
import Purelib.Geometry.Plane.RationalForm.Curve
import Purelib.Integration.Program.Gaussian.Scale
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Polynomial
import Purelib.Geometry.Rational.Box.Polynomial.Integral
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source

import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
import Purelib.Integration.Program.Comparison
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame.Source
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Data.List.Map
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Bounds.Horner
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source.Occurrences
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.Flatten
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Data.List.Path
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source.Path
import Purelib.Geometry.Plane.Point.Vector
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quarter
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Source
import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
import Purelib.Geometry.Space.Sphere.Stereographic.Sector
import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Contraction

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Geometry.Plane.RationalForm
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Differential
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Polynomial.Multivariate.Rational.Dense
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Path
import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing
import Purelib.Integration.Partition.Interval.Coverage
import Purelib.Geometry.Space.Sphere.Stereographic.Transition
import Purelib.Integration.Program.Gaussian.Arithmetic
import Purelib.RationalFunctions.Ascending.Rational.Evaluation

public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed

/-!
# Reference Seams CutMaps on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps

open Purelib.Data.Rat

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.Data.Vector (DependentVector)
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Path
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical

/-- Retain four rank-one map views of the same supplied original arc preparations. -/
@[expose] public def curveMaps := vectorOfFn fun quarter : Quadrant => (preparations.get quarter).rationalMap 0

/-- Retain only the actual four first partials of each original curve-map view. -/
@[expose] public def curvePartials := vectorOfFn fun quarter : Quadrant =>
  RationalMap.FirstDerivatives.ofMap (curveMaps quarter)

/-- Retain the parameter view's actual first-partial cache once. -/
@[expose] public def parameterPartials := RationalMap.FirstDerivatives.ofMap CommonTime.parameterMap

/-- Retain the shared original coordinate clearings of each supplied curve-map view. -/
@[expose] public def imageSources := DependentVector.ofFn fun quarter : Quadrant =>
  Composition.Source.ofCoordinates (Point.environment (curveMaps quarter))

/-- Retain the one shared clearing bank of the original nonlinear parameter-map view. -/
@[expose] public def parameterSource := Composition.Source.ofCoordinates (Point.environment CommonTime.parameterMap)

/-- Retain each actual first chart-coordinate guarded composition from the same original coordinate clearings. -/
@[expose] public def imageFirst := DependentVector.ofFn fun quarter : Quadrant =>
  Composition.Guarded.ofInput Transition.map.x (imageSources.get quarter)

/-- Retain each actual second chart-coordinate guarded composition with the same supplied clearing bank. -/
@[expose] public def imageSecond := DependentVector.ofFn fun quarter : Quadrant =>
  Composition.Guarded.ofInput Transition.map.y (imageSources.get quarter)

/-- Retain each first target-curve coordinate composed with the same original nonlinear parameter. -/
@[expose] public def targetFirst := DependentVector.ofFn fun quarter : Quadrant =>
  Composition.Guarded.ofInput (curveMaps (Quadrant.reflected quarter)).x parameterSource

/-- Retain each second target-curve coordinate composed with that same parameter and shared clearing. -/
public def targetSecond := DependentVector.ofFn fun quarter : Quadrant =>
  Composition.Guarded.ofInput (curveMaps (Quadrant.reflected quarter)).y parameterSource

/-- Retain the actual four original-chart image maps from their same guarded result coordinates. -/
@[expose] public def imageMaps := vectorOfFn fun quarter : Quadrant =>
  (⟨(imageFirst.get quarter).result, (imageSecond.get quarter).result⟩ : RationalMap)

/-- Retain the same four original target curves under their genuine guarded nonlinear parameter compositions. -/
@[expose] public def targetMaps := vectorOfFn fun quarter : Quadrant =>
  (⟨(targetFirst.get quarter).result, (targetSecond.get quarter).result⟩ : RationalMap)

/-- Retain only the genuine first partials of the four chart composites. -/
@[expose] public def imagePartials := vectorOfFn fun quarter : Quadrant =>
  RationalMap.FirstDerivatives.ofMap (imageMaps quarter)

/-- Retain only the genuine first partials of the four parameterized target composites. -/
@[expose] public def targetPartials := vectorOfFn fun quarter : Quadrant =>
  RationalMap.FirstDerivatives.ofMap (targetMaps quarter)

/-- Each supplied map view consumes precisely its same original preparation. -/
public theorem curve_original (quarter : Quadrant) : curveMaps quarter = (preparations.get quarter).rationalMap 0
      := by
  rewrite [curveMaps, vectorOfFn_apply]
  rfl

/-- Each saved chart image keeps the complete actual guarded coordinate results. -/
public theorem image_original (quarter : Quadrant) : imageMaps quarter =
    (⟨(imageFirst.get quarter).result, (imageSecond.get quarter).result⟩ : RationalMap) := by
  rewrite [imageMaps, vectorOfFn_apply]
  rfl

/-- Each saved target map retains both original guarded result owners. -/
public theorem target_original (quarter : Quadrant) : targetMaps quarter =
    (⟨(targetFirst.get quarter).result, (targetSecond.get quarter).result⟩ : RationalMap) := by
  rewrite [targetMaps, vectorOfFn_apply]
  rfl

/-- Both actual image coordinates retain their original guarded composition provenance. -/
@[expose] public def image_realization (quarter : Quadrant) (component : Fin 2) :
    Composition.Realization (Point.environment Transition.map component) (imageSources.get quarter)
      (Point.environment (imageMaps quarter) component) := by
  have components : component = 0 ∨ component = 1 :=
    (by decide : ∀ component : Fin 2, component = 0 ∨ component = 1) component
  by_cases first : component = 0
  · cases first
    rewrite [image_original]
    exact Composition.Realization.ofGuarded (imageFirst.get quarter)
  · have second : component = 1 := components.resolve_left first
    cases second
    rewrite [image_original]
    exact Composition.Realization.ofGuarded (imageSecond.get quarter)

/-- Both actual target coordinates retain the same original parameter clearing and guarded factory. -/
@[expose] public def target_realization (quarter : Quadrant) (component : Fin 2) :
    Composition.Realization (Point.environment (curveMaps (Quadrant.reflected quarter)) component) parameterSource
      (Point.environment (targetMaps quarter) component) := by
  have components : component = 0 ∨ component = 1 :=
    (by decide : ∀ component : Fin 2, component = 0 ∨ component = 1) component
  by_cases first : component = 0
  · cases first
    rewrite [target_original]
    exact Composition.Realization.ofGuarded (targetFirst.get quarter)
  · have second : component = 1 := components.resolve_left first
    cases second
    rewrite [target_original]
    exact Composition.Realization.ofGuarded (targetSecond.get quarter)

/-- The exact retained edge equation gives a coefficient-only readback without unfolding the preparation bank. -/
private theorem curve_readback (quarter : Quadrant) : curveMaps quarter =
    let curve := Circle.circle (Sector.base quarter)
    let edge := Polynomial.quotientEdge curve.numerator curve.denominator 0 1 0 1
    let denominator := Sparse.ofDense (0 : Fin 2) (Coordinates.denominatorNormSq curve)
    (⟨⟨Sparse.ofDense 0 edge.realPart, denominator⟩,
      ⟨Sparse.ofDense 0 edge.imagPart, denominator⟩⟩ : RationalMap) := by
  rewrite [curve_original]
  dsimp only [Prepared.rationalMap]
  rewrite [(preparations.get quarter).edge_eq, boundaries.arc_curve]
  rfl

/-- Equal retained term lists identify the same finite sparse coefficient owner. -/
public theorem polynomial_eq (left right : Sparse Rational 2) (same : left.terms = right.terms) : left = right := by
  cases left
  cases right
  cases same
  rfl

/-- The original quarter-0 map retains its exact denominator-cleared coefficient tables. -/
private theorem curve_tables_0 : curveMaps 0 =
    (⟨⟨Sparse.ofDense (0 : Fin 2) (⟨[-1, 0, 0, 0, 1]⟩ : DensePolynomial Rational),
      Sparse.ofDense 0 (⟨[1, 0, 2, 0, 1]⟩ : DensePolynomial Rational)⟩,
      ⟨Sparse.ofDense 0 (⟨[2, 0, 2, 0]⟩ : DensePolynomial Rational),
      Sparse.ofDense 0 (⟨[1, 0, 2, 0, 1]⟩ : DensePolynomial Rational)⟩⟩ : RationalMap) := by
  rewrite [curve_readback]
  apply Point.ext
  all_goals
    apply congrArg₂ (fun numerator denominator => (⟨numerator, denominator⟩ : RationalFunction 2))
    all_goals apply polynomial_eq; decide

/-- The original quarter-1 map retains its exact denominator-cleared coefficient tables. -/
private theorem curve_tables_1 : curveMaps 1 =
    (⟨⟨Sparse.ofDense (0 : Fin 2) (⟨[-2, 0, -2, 0]⟩ : DensePolynomial Rational),
      Sparse.ofDense 0 (⟨[1, 0, 2, 0, 1]⟩ : DensePolynomial Rational)⟩,
      ⟨Sparse.ofDense 0 (⟨[-1, 0, 0, 0, 1]⟩ : DensePolynomial Rational),
      Sparse.ofDense 0 (⟨[1, 0, 2, 0, 1]⟩ : DensePolynomial Rational)⟩⟩ : RationalMap) := by
  rewrite [curve_readback]
  apply Point.ext
  all_goals
    apply congrArg₂ (fun numerator denominator => (⟨numerator, denominator⟩ : RationalFunction 2))
    all_goals apply polynomial_eq; decide

/-- The original quarter-2 map retains its exact denominator-cleared coefficient tables. -/
private theorem curve_tables_2 : curveMaps 2 =
    (⟨⟨Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 0, 0, -1]⟩ : DensePolynomial Rational),
      Sparse.ofDense 0 (⟨[1, 0, 2, 0, 1]⟩ : DensePolynomial Rational)⟩,
      ⟨Sparse.ofDense 0 (⟨[-2, 0, -2, 0]⟩ : DensePolynomial Rational),
      Sparse.ofDense 0 (⟨[1, 0, 2, 0, 1]⟩ : DensePolynomial Rational)⟩⟩ : RationalMap) := by
  rewrite [curve_readback]
  apply Point.ext
  all_goals
    apply congrArg₂ (fun numerator denominator => (⟨numerator, denominator⟩ : RationalFunction 2))
    all_goals apply polynomial_eq; decide

/-- The original quarter-3 map retains its exact denominator-cleared coefficient tables. -/
private theorem curve_tables_3 : curveMaps 3 =
    (⟨⟨Sparse.ofDense (0 : Fin 2) (⟨[2, 0, 2, 0]⟩ : DensePolynomial Rational),
      Sparse.ofDense 0 (⟨[1, 0, 2, 0, 1]⟩ : DensePolynomial Rational)⟩,
      ⟨Sparse.ofDense 0 (⟨[1, 0, 0, 0, -1]⟩ : DensePolynomial Rational),
      Sparse.ofDense 0 (⟨[1, 0, 2, 0, 1]⟩ : DensePolynomial Rational)⟩⟩ : RationalMap) := by
  rewrite [curve_readback]
  apply Point.ext
  all_goals
    apply congrArg₂ (fun numerator denominator => (⟨numerator, denominator⟩ : RationalFunction 2))
    all_goals apply polynomial_eq; decide

/-- The original first clearing bank keeps its exact coefficient factory. -/
private theorem image_source_original (quarter : Quadrant) : imageSources.get quarter =
    Composition.Source.ofCoordinates (Point.environment (curveMaps quarter)) :=
  DependentVector.ofFn_get _ quarter

/-- The original first image bank keeps its same source-cache factory. -/
private theorem image_first_original (quarter : Quadrant) : imageFirst.get quarter =
    Composition.Guarded.ofInput Transition.map.x (imageSources.get quarter) :=
  DependentVector.ofFn_get _ quarter

/-- The original second image bank keeps its same source-cache factory. -/
private theorem image_second_original (quarter : Quadrant) : imageSecond.get quarter =
    Composition.Guarded.ofInput Transition.map.y (imageSources.get quarter) :=
  DependentVector.ofFn_get _ quarter

/-- The original first target bank keeps its same parameter-cache factory. -/
private theorem target_first_original (quarter : Quadrant) : targetFirst.get quarter =
    Composition.Guarded.ofInput (curveMaps (Quadrant.reflected quarter)).x parameterSource :=
  DependentVector.ofFn_get _ quarter

/-- The original second target bank keeps its same parameter-cache factory. -/
private theorem target_second_original (quarter : Quadrant) : targetSecond.get quarter =
    Composition.Guarded.ofInput (curveMaps (Quadrant.reflected quarter)).y parameterSource :=
  DependentVector.ofFn_get _ quarter

/-- Original overlap first coordinates retain their exact symbolic homogeneous cache expansion. -/
private theorem image_real_shape {coordinates : Fin 2 → RationalFunction 2}
    {source : Composition.Source coordinates} (bank : Composition.Guarded Transition.map.x source) :
    bank.result.numerator = source.denominator * source.first * source.denominator ∧
    bank.result.denominator = source.denominator * (source.first * source.first + source.second * source.second) := by
  constructor
  · rewrite [bank.result_numerator, bank.numerator_eq, bank.degree_eq]
    change source.denominator *
      (((1 : Sparse Rational 2) * source.first ^ 1 * source.second ^ 0 * source.denominator ^ 1) + 0) = _
    ring1
  · rewrite [bank.result_denominator, bank.denominator_eq, bank.degree_eq]
    change source.denominator *
      (((1 : Sparse Rational 2) * source.first ^ 0 * source.second ^ 2 * source.denominator ^ 0) +
        (((1 : Sparse Rational 2) * source.first ^ 2 * source.second ^ 0 * source.denominator ^ 0) + 0)) = _
    ring1

/-- Original overlap second coordinates retain their signed symbolic homogeneous cache expansion. -/
private theorem image_imag_shape {coordinates : Fin 2 → RationalFunction 2}
    {source : Composition.Source coordinates} (bank : Composition.Guarded Transition.map.y source) :
    bank.result.numerator = -(source.denominator * source.second * source.denominator) ∧
    bank.result.denominator = source.denominator * (source.first * source.first + source.second * source.second) := by
  constructor
  · rewrite [bank.result_numerator, bank.numerator_eq, bank.degree_eq]
    change source.denominator *
      (((-1 : Sparse Rational 2) * source.first ^ 0 * source.second ^ 1 * source.denominator ^ 1) + 0) = _
    ring1
  · rewrite [bank.result_denominator, bank.denominator_eq, bank.degree_eq]
    change source.denominator *
      (((1 : Sparse Rational 2) * source.first ^ 0 * source.second ^ 2 * source.denominator ^ 0) +
        (((1 : Sparse Rational 2) * source.first ^ 2 * source.second ^ 0 * source.denominator ^ 0) + 0)) = _
    ring1

/-- A retained denominator and signed circle coordinates give their own exact homogeneous cross products. -/
private theorem cross_products (p u v g : Sparse Rational 2) (norm : u * u + v * v = p * p) :
    (p ^ 4 * (u * p ^ 3) * p ^ 4) * (p * g) =
      (u * g) * (p ^ 4 * ((u * p ^ 3) * (u * p ^ 3) + (v * p ^ 3) * (v * p ^ 3))) ∧
    (-(p ^ 4 * (v * p ^ 3) * p ^ 4)) * (p * g) =
      ((-v) * g) * (p ^ 4 * ((u * p ^ 3) * (u * p ^ 3) + (v * p ^ 3) * (v * p ^ 3))) := by
  constructor
  · calc
      _ = u * g * p ^ 10 * (p * p) := by ring1
      _ = u * g * p ^ 10 * (u * u + v * v) := congrArg (fun value => u * g * p ^ 10 * value) norm.symm
      _ = _ := by ring1
  · calc
      _ = (-v) * g * p ^ 10 * (p * p) := by ring1
      _ = (-v) * g * p ^ 10 * (u * u + v * v) :=
        congrArg (fun value => (-v) * g * p ^ 10 * value) norm.symm
      _ = _ := by ring1

/-- The first original source clearing has its exact retained circle factorization. -/
private theorem source_shape_0 :
    let p := Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial Rational)
    let u := Sparse.ofDense (0 : Fin 2) (⟨[-1, 0, 1]⟩ : DensePolynomial Rational)
    let v := Sparse.ofDense (0 : Fin 2) (⟨[2, 0]⟩ : DensePolynomial Rational)
    (imageSources.get 0).denominator = p ^ 4 ∧
    (imageSources.get 0).first = u * p ^ 3 ∧ (imageSources.get 0).second = v * p ^ 3 := by
  rewrite [image_source_original, curve_tables_0]
  constructor
  · apply polynomial_eq; decide
  constructor
  · apply polynomial_eq; decide
  · apply polynomial_eq; decide

/-- Both original nonlinear target coordinates retain their exact finite coefficient tables. -/
private theorem target_tables_0 : targetMaps 0 =
    (⟨⟨(Sparse.ofDense (0 : Fin 2) (⟨[-1, 0, 1]⟩ : DensePolynomial Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4,
      4, 4, 4]⟩ : DensePolynomial Rational)),
       (Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4,
      4, 4, 4]⟩ : DensePolynomial Rational))⟩,
      ⟨(Sparse.ofDense (0 : Fin 2) (⟨[-2, 0]⟩ : DensePolynomial Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4,
      4, 4]⟩ : DensePolynomial Rational)),
       (Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4,
      4, 4, 4]⟩ : DensePolynomial Rational))⟩⟩ : RationalMap) := by
  rewrite [target_original]
  apply Point.ext
  · apply congrArg₂ (fun numerator denominator => (⟨numerator, denominator⟩ : RationalFunction 2))
    · change (targetFirst.get 0).result.numerator = (Sparse.ofDense (0 : Fin 2) (⟨[-1, 0, 1]⟩ : DensePolynomial
      Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational))
      rewrite [(Composition.Guarded.result_numerator (targetFirst.get 0)),
        (targetFirst.get 0).numerator_eq, (targetFirst.get 0).degree_eq]
      have reflected : Quadrant.reflected 0 = 3 := rfl
      rewrite [reflected, curve_tables_3]
      apply polynomial_eq
      decide
    · change (targetFirst.get 0).result.denominator = (Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial
      Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational))
      rewrite [(Composition.Guarded.result_denominator (targetFirst.get 0)),
        (targetFirst.get 0).denominator_eq, (targetFirst.get 0).degree_eq]
      have reflected : Quadrant.reflected 0 = 3 := rfl
      rewrite [reflected, curve_tables_3]
      apply polynomial_eq
      decide
  · apply congrArg₂ (fun numerator denominator => (⟨numerator, denominator⟩ : RationalFunction 2))
    · change (targetSecond.get 0).result.numerator = (Sparse.ofDense (0 : Fin 2) (⟨[-2, 0]⟩ : DensePolynomial
      Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational))
      rewrite [(Composition.Guarded.result_numerator (targetSecond.get 0)),
        (targetSecond.get 0).numerator_eq, (targetSecond.get 0).degree_eq]
      have reflected : Quadrant.reflected 0 = 3 := rfl
      rewrite [reflected, curve_tables_3]
      apply polynomial_eq
      decide
    · change (targetSecond.get 0).result.denominator = (Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial
      Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational))
      rewrite [(Composition.Guarded.result_denominator (targetSecond.get 0)),
        (targetSecond.get 0).denominator_eq, (targetSecond.get 0).degree_eq]
      have reflected : Quadrant.reflected 0 = 3 := rfl
      rewrite [reflected, curve_tables_3]
      apply polynomial_eq
      decide
/-- Both genuine nonlinear coordinate identities follow from the retained circle factorization. -/
private theorem identities_0 (component : Fin 2) :
    (Point.environment (imageMaps 0) component).Identity (Point.environment (targetMaps 0) component) := by
  let p := Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial Rational)
  let u := Sparse.ofDense (0 : Fin 2) (⟨[-1, 0, 1]⟩ : DensePolynomial Rational)
  let v := Sparse.ofDense (0 : Fin 2) (⟨[2, 0]⟩ : DensePolynomial Rational)
  let g := Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational)
  have norm : u * u + v * v = p * p := by apply polynomial_eq; decide
  have source : (imageSources.get 0).denominator = p ^ 4 ∧
      (imageSources.get 0).first = u * p ^ 3 ∧ (imageSources.get 0).second = v * p ^ 3 := source_shape_0
  have real := image_real_shape (imageFirst.get 0)
  have imag := image_imag_shape (imageSecond.get 0)
  rewrite [image_original, target_tables_0]
  have components : component = 0 ∨ component = 1 :=
    (by decide : ∀ component : Fin 2, component = 0 ∨ component = 1) component
  rcases components with rfl | rfl
  · change ((imageFirst.get 0).result.numerator * (p * g)).terms =
      ((u * g) * (imageFirst.get 0).result.denominator).terms
    rewrite [real.1, real.2, source.1, source.2.1, source.2.2]
    exact congrArg Sparse.terms (cross_products p u v g norm).1
  · change ((imageSecond.get 0).result.numerator * (p * g)).terms =
      ((-v * g) * (imageSecond.get 0).result.denominator).terms
    rewrite [imag.1, imag.2, source.1, source.2.1, source.2.2]
    exact congrArg Sparse.terms (cross_products p u v g norm).2

/-- The first original source clearing has its exact retained circle factorization. -/
private theorem source_shape_1 :
    let p := Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial Rational)
    let u := Sparse.ofDense (0 : Fin 2) (⟨[-2, 0]⟩ : DensePolynomial Rational)
    let v := Sparse.ofDense (0 : Fin 2) (⟨[-1, 0, 1]⟩ : DensePolynomial Rational)
    (imageSources.get 1).denominator = p ^ 4 ∧
    (imageSources.get 1).first = u * p ^ 3 ∧ (imageSources.get 1).second = v * p ^ 3 := by
  rewrite [image_source_original, curve_tables_1]
  constructor
  · apply polynomial_eq; decide
  constructor
  · apply polynomial_eq; decide
  · apply polynomial_eq; decide

/-- Both original nonlinear target coordinates retain their exact finite coefficient tables. -/
private theorem target_tables_1 : targetMaps 1 =
    (⟨⟨(Sparse.ofDense (0 : Fin 2) (⟨[-2, 0]⟩ : DensePolynomial Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4,
      4, 4, 4]⟩ : DensePolynomial Rational)),
       (Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4,
      4, 4, 4]⟩ : DensePolynomial Rational))⟩,
      ⟨(Sparse.ofDense (0 : Fin 2) (⟨[1, 0, -1]⟩ : DensePolynomial Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4,
      4, 4]⟩ : DensePolynomial Rational)),
       (Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4,
      4, 4, 4]⟩ : DensePolynomial Rational))⟩⟩ : RationalMap) := by
  rewrite [target_original]
  apply Point.ext
  · apply congrArg₂ (fun numerator denominator => (⟨numerator, denominator⟩ : RationalFunction 2))
    · change (targetFirst.get 1).result.numerator = (Sparse.ofDense (0 : Fin 2) (⟨[-2, 0]⟩ : DensePolynomial
      Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational))
      rewrite [(Composition.Guarded.result_numerator (targetFirst.get 1)),
        (targetFirst.get 1).numerator_eq, (targetFirst.get 1).degree_eq]
      have reflected : Quadrant.reflected 1 = 2 := rfl
      rewrite [reflected, curve_tables_2]
      apply polynomial_eq
      decide
    · change (targetFirst.get 1).result.denominator = (Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial
      Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational))
      rewrite [(Composition.Guarded.result_denominator (targetFirst.get 1)),
        (targetFirst.get 1).denominator_eq, (targetFirst.get 1).degree_eq]
      have reflected : Quadrant.reflected 1 = 2 := rfl
      rewrite [reflected, curve_tables_2]
      apply polynomial_eq
      decide
  · apply congrArg₂ (fun numerator denominator => (⟨numerator, denominator⟩ : RationalFunction 2))
    · change (targetSecond.get 1).result.numerator = (Sparse.ofDense (0 : Fin 2) (⟨[1, 0, -1]⟩ : DensePolynomial
      Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational))
      rewrite [(Composition.Guarded.result_numerator (targetSecond.get 1)),
        (targetSecond.get 1).numerator_eq, (targetSecond.get 1).degree_eq]
      have reflected : Quadrant.reflected 1 = 2 := rfl
      rewrite [reflected, curve_tables_2]
      apply polynomial_eq
      decide
    · change (targetSecond.get 1).result.denominator = (Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial
      Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational))
      rewrite [(Composition.Guarded.result_denominator (targetSecond.get 1)),
        (targetSecond.get 1).denominator_eq, (targetSecond.get 1).degree_eq]
      have reflected : Quadrant.reflected 1 = 2 := rfl
      rewrite [reflected, curve_tables_2]
      apply polynomial_eq
      decide
/-- Both genuine nonlinear coordinate identities follow from the retained circle factorization. -/
private theorem identities_1 (component : Fin 2) :
    (Point.environment (imageMaps 1) component).Identity (Point.environment (targetMaps 1) component) := by
  let p := Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial Rational)
  let u := Sparse.ofDense (0 : Fin 2) (⟨[-2, 0]⟩ : DensePolynomial Rational)
  let v := Sparse.ofDense (0 : Fin 2) (⟨[-1, 0, 1]⟩ : DensePolynomial Rational)
  let g := Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational)
  have norm : u * u + v * v = p * p := by apply polynomial_eq; decide
  have source : (imageSources.get 1).denominator = p ^ 4 ∧
      (imageSources.get 1).first = u * p ^ 3 ∧ (imageSources.get 1).second = v * p ^ 3 := source_shape_1
  have real := image_real_shape (imageFirst.get 1)
  have imag := image_imag_shape (imageSecond.get 1)
  rewrite [image_original, target_tables_1]
  have components : component = 0 ∨ component = 1 :=
    (by decide : ∀ component : Fin 2, component = 0 ∨ component = 1) component
  rcases components with rfl | rfl
  · change ((imageFirst.get 1).result.numerator * (p * g)).terms =
      ((u * g) * (imageFirst.get 1).result.denominator).terms
    rewrite [real.1, real.2, source.1, source.2.1, source.2.2]
    exact congrArg Sparse.terms (cross_products p u v g norm).1
  · change ((imageSecond.get 1).result.numerator * (p * g)).terms =
      ((-v * g) * (imageSecond.get 1).result.denominator).terms
    rewrite [imag.1, imag.2, source.1, source.2.1, source.2.2]
    exact congrArg Sparse.terms (cross_products p u v g norm).2

/-- The first original source clearing has its exact retained circle factorization. -/
private theorem source_shape_2 :
    let p := Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial Rational)
    let u := Sparse.ofDense (0 : Fin 2) (⟨[1, 0, -1]⟩ : DensePolynomial Rational)
    let v := Sparse.ofDense (0 : Fin 2) (⟨[-2, 0]⟩ : DensePolynomial Rational)
    (imageSources.get 2).denominator = p ^ 4 ∧
    (imageSources.get 2).first = u * p ^ 3 ∧ (imageSources.get 2).second = v * p ^ 3 := by
  rewrite [image_source_original, curve_tables_2]
  constructor
  · apply polynomial_eq; decide
  constructor
  · apply polynomial_eq; decide
  · apply polynomial_eq; decide

/-- Both original nonlinear target coordinates retain their exact finite coefficient tables. -/
private theorem target_tables_2 : targetMaps 2 =
    (⟨⟨(Sparse.ofDense (0 : Fin 2) (⟨[1, 0, -1]⟩ : DensePolynomial Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4,
      4, 4, 4]⟩ : DensePolynomial Rational)),
       (Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4,
      4, 4, 4]⟩ : DensePolynomial Rational))⟩,
      ⟨(Sparse.ofDense (0 : Fin 2) (⟨[2, 0]⟩ : DensePolynomial Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4,
      4, 4]⟩ : DensePolynomial Rational)),
       (Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4,
      4, 4, 4]⟩ : DensePolynomial Rational))⟩⟩ : RationalMap) := by
  rewrite [target_original]
  apply Point.ext
  · apply congrArg₂ (fun numerator denominator => (⟨numerator, denominator⟩ : RationalFunction 2))
    · change (targetFirst.get 2).result.numerator = (Sparse.ofDense (0 : Fin 2) (⟨[1, 0, -1]⟩ : DensePolynomial
      Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational))
      rewrite [(Composition.Guarded.result_numerator (targetFirst.get 2)),
        (targetFirst.get 2).numerator_eq, (targetFirst.get 2).degree_eq]
      have reflected : Quadrant.reflected 2 = 1 := rfl
      rewrite [reflected, curve_tables_1]
      apply polynomial_eq
      decide
    · change (targetFirst.get 2).result.denominator = (Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial
      Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational))
      rewrite [(Composition.Guarded.result_denominator (targetFirst.get 2)),
        (targetFirst.get 2).denominator_eq, (targetFirst.get 2).degree_eq]
      have reflected : Quadrant.reflected 2 = 1 := rfl
      rewrite [reflected, curve_tables_1]
      apply polynomial_eq
      decide
  · apply congrArg₂ (fun numerator denominator => (⟨numerator, denominator⟩ : RationalFunction 2))
    · change (targetSecond.get 2).result.numerator = (Sparse.ofDense (0 : Fin 2) (⟨[2, 0]⟩ : DensePolynomial
      Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational))
      rewrite [(Composition.Guarded.result_numerator (targetSecond.get 2)),
        (targetSecond.get 2).numerator_eq, (targetSecond.get 2).degree_eq]
      have reflected : Quadrant.reflected 2 = 1 := rfl
      rewrite [reflected, curve_tables_1]
      apply polynomial_eq
      decide
    · change (targetSecond.get 2).result.denominator = (Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial
      Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational))
      rewrite [(Composition.Guarded.result_denominator (targetSecond.get 2)),
        (targetSecond.get 2).denominator_eq, (targetSecond.get 2).degree_eq]
      have reflected : Quadrant.reflected 2 = 1 := rfl
      rewrite [reflected, curve_tables_1]
      apply polynomial_eq
      decide
/-- Both genuine nonlinear coordinate identities follow from the retained circle factorization. -/
private theorem identities_2 (component : Fin 2) :
    (Point.environment (imageMaps 2) component).Identity (Point.environment (targetMaps 2) component) := by
  let p := Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial Rational)
  let u := Sparse.ofDense (0 : Fin 2) (⟨[1, 0, -1]⟩ : DensePolynomial Rational)
  let v := Sparse.ofDense (0 : Fin 2) (⟨[-2, 0]⟩ : DensePolynomial Rational)
  let g := Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational)
  have norm : u * u + v * v = p * p := by apply polynomial_eq; decide
  have source : (imageSources.get 2).denominator = p ^ 4 ∧
      (imageSources.get 2).first = u * p ^ 3 ∧ (imageSources.get 2).second = v * p ^ 3 := source_shape_2
  have real := image_real_shape (imageFirst.get 2)
  have imag := image_imag_shape (imageSecond.get 2)
  rewrite [image_original, target_tables_2]
  have components : component = 0 ∨ component = 1 :=
    (by decide : ∀ component : Fin 2, component = 0 ∨ component = 1) component
  rcases components with rfl | rfl
  · change ((imageFirst.get 2).result.numerator * (p * g)).terms =
      ((u * g) * (imageFirst.get 2).result.denominator).terms
    rewrite [real.1, real.2, source.1, source.2.1, source.2.2]
    exact congrArg Sparse.terms (cross_products p u v g norm).1
  · change ((imageSecond.get 2).result.numerator * (p * g)).terms =
      ((-v * g) * (imageSecond.get 2).result.denominator).terms
    rewrite [imag.1, imag.2, source.1, source.2.1, source.2.2]
    exact congrArg Sparse.terms (cross_products p u v g norm).2

/-- The first original source clearing has its exact retained circle factorization. -/
private theorem source_shape_3 :
    let p := Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial Rational)
    let u := Sparse.ofDense (0 : Fin 2) (⟨[2, 0]⟩ : DensePolynomial Rational)
    let v := Sparse.ofDense (0 : Fin 2) (⟨[1, 0, -1]⟩ : DensePolynomial Rational)
    (imageSources.get 3).denominator = p ^ 4 ∧
    (imageSources.get 3).first = u * p ^ 3 ∧ (imageSources.get 3).second = v * p ^ 3 := by
  rewrite [image_source_original, curve_tables_3]
  constructor
  · apply polynomial_eq; decide
  constructor
  · apply polynomial_eq; decide
  · apply polynomial_eq; decide

/-- Both original nonlinear target coordinates retain their exact finite coefficient tables. -/
private theorem target_tables_3 : targetMaps 3 =
    (⟨⟨(Sparse.ofDense (0 : Fin 2) (⟨[2, 0]⟩ : DensePolynomial Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4,
      4, 4, 4]⟩ : DensePolynomial Rational)),
       (Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4,
      4, 4, 4]⟩ : DensePolynomial Rational))⟩,
      ⟨(Sparse.ofDense (0 : Fin 2) (⟨[-1, 0, 1]⟩ : DensePolynomial Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4,
      4, 4]⟩ : DensePolynomial Rational)),
       (Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4,
      4, 4, 4]⟩ : DensePolynomial Rational))⟩⟩ : RationalMap) := by
  rewrite [target_original]
  apply Point.ext
  · apply congrArg₂ (fun numerator denominator => (⟨numerator, denominator⟩ : RationalFunction 2))
    · change (targetFirst.get 3).result.numerator = (Sparse.ofDense (0 : Fin 2) (⟨[2, 0]⟩ : DensePolynomial
      Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational))
      rewrite [(Composition.Guarded.result_numerator (targetFirst.get 3)),
        (targetFirst.get 3).numerator_eq, (targetFirst.get 3).degree_eq]
      have reflected : Quadrant.reflected 3 = 0 := rfl
      rewrite [reflected, curve_tables_0]
      apply polynomial_eq
      decide
    · change (targetFirst.get 3).result.denominator = (Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial
      Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational))
      rewrite [(Composition.Guarded.result_denominator (targetFirst.get 3)),
        (targetFirst.get 3).denominator_eq, (targetFirst.get 3).degree_eq]
      have reflected : Quadrant.reflected 3 = 0 := rfl
      rewrite [reflected, curve_tables_0]
      apply polynomial_eq
      decide
  · apply congrArg₂ (fun numerator denominator => (⟨numerator, denominator⟩ : RationalFunction 2))
    · change (targetSecond.get 3).result.numerator = (Sparse.ofDense (0 : Fin 2) (⟨[-1, 0, 1]⟩ : DensePolynomial
      Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational))
      rewrite [(Composition.Guarded.result_numerator (targetSecond.get 3)),
        (targetSecond.get 3).numerator_eq, (targetSecond.get 3).degree_eq]
      have reflected : Quadrant.reflected 3 = 0 := rfl
      rewrite [reflected, curve_tables_0]
      apply polynomial_eq
      decide
    · change (targetSecond.get 3).result.denominator = (Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial
      Rational)) * (Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational))
      rewrite [(Composition.Guarded.result_denominator (targetSecond.get 3)),
        (targetSecond.get 3).denominator_eq, (targetSecond.get 3).degree_eq]
      have reflected : Quadrant.reflected 3 = 0 := rfl
      rewrite [reflected, curve_tables_0]
      apply polynomial_eq
      decide
/-- Both genuine nonlinear coordinate identities follow from the retained circle factorization. -/
private theorem identities_3 (component : Fin 2) :
    (Point.environment (imageMaps 3) component).Identity (Point.environment (targetMaps 3) component) := by
  let p := Sparse.ofDense (0 : Fin 2) (⟨[1, 0, 1]⟩ : DensePolynomial Rational)
  let u := Sparse.ofDense (0 : Fin 2) (⟨[2, 0]⟩ : DensePolynomial Rational)
  let v := Sparse.ofDense (0 : Fin 2) (⟨[1, 0, -1]⟩ : DensePolynomial Rational)
  let g := Sparse.ofDense (0 : Fin 2) (⟨[4, 4, 4, 4]⟩ : DensePolynomial Rational)
  have norm : u * u + v * v = p * p := by apply polynomial_eq; decide
  have source : (imageSources.get 3).denominator = p ^ 4 ∧
      (imageSources.get 3).first = u * p ^ 3 ∧ (imageSources.get 3).second = v * p ^ 3 := source_shape_3
  have real := image_real_shape (imageFirst.get 3)
  have imag := image_imag_shape (imageSecond.get 3)
  rewrite [image_original, target_tables_3]
  have components : component = 0 ∨ component = 1 :=
    (by decide : ∀ component : Fin 2, component = 0 ∨ component = 1) component
  rcases components with rfl | rfl
  · change ((imageFirst.get 3).result.numerator * (p * g)).terms =
      ((u * g) * (imageFirst.get 3).result.denominator).terms
    rewrite [real.1, real.2, source.1, source.2.1, source.2.2]
    exact congrArg Sparse.terms (cross_products p u v g norm).1
  · change ((imageSecond.get 3).result.numerator * (p * g)).terms =
      ((-v * g) * (imageSecond.get 3).result.denominator).terms
    rewrite [imag.1, imag.2, source.1, source.2.1, source.2.2]
    exact congrArg Sparse.terms (cross_products p u v g norm).2

/-- Every original quadrant retains the formal identities of its actual guarded composite coordinates. -/
public theorem identities (quarter : Quadrant) (component : Fin 2) :
    (Point.environment (imageMaps quarter) component).Identity (Point.environment (targetMaps quarter) component) := by
  have cases : quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3 :=
    (by decide : ∀ quarter : Quadrant, quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3) quarter
  rcases cases with rfl | rfl | rfl | rfl
  · exact identities_0 component
  · exact identities_1 component
  · exact identities_2 component
  · exact identities_3 component

/-- The original whole-arc preparation retains its actual denominator domain at every rational time. -/
public theorem curve_defined (quarter : Quadrant) (time : Rational) :
    (boundaries.curve quarter 1).denominatorAt time ≠ 0 := by
  rewrite [boundaries.arc_curve]
  exact Circle.circle_denominator_ne _ _

/-- The retained original nonlinear parameter first partial reads its genuine signed quarter-reversal derivative. -/
public theorem parameter_jet (time : Rational) :
    ((parameterPartials.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
      -2 / (1 + time) ^ 2 := by
  have original : (parameterPartials.get 0).get 0 =
      (⟨Sparse.ofDense (0 : Fin 2) (⟨[-2]⟩ : DensePolynomial Rational),
        Sparse.ofDense 0 (⟨[1, 2, 1]⟩ : DensePolynomial Rational)⟩ : RationalFunction 2) := rfl
  rewrite [original]
  change (Sparse.ofDense (0 : Fin 2) (⟨[-2]⟩ : DensePolynomial Rational)).eval _ /
    (Sparse.ofDense (0 : Fin 2) (⟨[1, 2, 1]⟩ : DensePolynomial Rational)).eval _ = _
  rewrite [Sparse.ofDense_eval, Sparse.ofDense_eval]
  change ((0 : Rational) * time + -2) / (((0 * time + 1) * time + 2) * time + 1) = _
  have numerator : (0 : Rational) * time + -2 = -2 := by ring1
  rewrite [numerator]
  exact congrArg (fun value : Rational => (-2 : Rational) / value) (by ring1)

/-- The retained curve first bank preserves its complete original differentiation factory. -/
public theorem curve_partial_equations (quarter : Quadrant) :
    RationalMap.FirstDerivatives.Equations (curveMaps quarter) (curvePartials quarter) := by
  rewrite [curvePartials, vectorOfFn_apply]
  exact RationalMap.FirstDerivatives.ofMap_equations _

/-- The retained image first bank preserves its complete original differentiation factory. -/
public theorem image_partial_equations (quarter : Quadrant) :
    RationalMap.FirstDerivatives.Equations (imageMaps quarter) (imagePartials quarter) := by
  rewrite [imagePartials, vectorOfFn_apply]
  exact RationalMap.FirstDerivatives.ofMap_equations _

/-- The retained target first bank preserves its complete original differentiation factory. -/
public theorem target_partial_equations (quarter : Quadrant) :
    RationalMap.FirstDerivatives.Equations (targetMaps quarter) (targetPartials quarter) := by
  rewrite [targetPartials, vectorOfFn_apply]
  exact RationalMap.FirstDerivatives.ofMap_equations _

/-- The retained source clearing preserves the actual unit-circle polynomial norm identity.

The original four coefficient rows and source-cache construction equations
prove this identity directly; no chart-domain or transition conclusion is
used to exclude the retained result denominator.
-/
private theorem image_source_norm (quarter : Quadrant) :
    (imageSources.get quarter).first * (imageSources.get quarter).first +
      (imageSources.get quarter).second * (imageSources.get quarter).second =
        (imageSources.get quarter).denominator * (imageSources.get quarter).denominator := by
  have cases : quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3 :=
    (by decide : ∀ quarter : Quadrant, quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3) quarter
  rcases cases with rfl | rfl | rfl | rfl
  · rewrite [image_source_original, curve_tables_0]
    apply polynomial_eq
    decide +kernel
  · rewrite [image_source_original, curve_tables_1]
    apply polynomial_eq
    decide +kernel
  · rewrite [image_source_original, curve_tables_2]
    apply polynomial_eq
    decide +kernel
  · rewrite [image_source_original, curve_tables_3]
    apply polynomial_eq
    decide +kernel

/-- Each actual image denominator is the cube of the same retained original source guard. -/
private theorem image_denominator (quarter : Quadrant) (component : Fin 2) :
    (Point.environment (imageMaps quarter) component).denominator =
      (imageSources.get quarter).denominator ^ 3 := by
  have first := (image_real_shape (imageFirst.get quarter)).2
  have second := (image_imag_shape (imageSecond.get quarter)).2
  have factor : (imageSources.get quarter).denominator *
      ((imageSources.get quarter).first * (imageSources.get quarter).first +
        (imageSources.get quarter).second * (imageSources.get quarter).second) =
          (imageSources.get quarter).denominator ^ 3 := by
    rewrite [image_source_norm quarter]
    ring1
  have cases : component = 0 ∨ component = 1 :=
    (by decide : ∀ component : Fin 2, component = 0 ∨ component = 1) component
  rewrite [image_original]
  rcases cases with rfl | rfl
  · exact first.trans factor
  · exact second.trans factor

/-- The actual result denominator is excluded by the original source-curve guard at every rational time. -/
public theorem image_defined (quarter : Quadrant) (time : Rational) :
    RationalMap.Defined (imageMaps quarter) (⟨time, 0⟩ : Point Rational) := by
  have inner : (curveMaps quarter).Defined (⟨time, 0⟩ : Point Rational) := by
    rewrite [curve_original]
    exact (preparations.get quarter).rationalMap_defined 0 _ (curve_defined quarter time)
  have sourceDomain : (imageSources.get quarter).Defined
      (Point.environment (⟨time, 0⟩ : Point Rational)) := inner
  have denominator := ((imageSources.get quarter).defined_iff _).mp sourceDomain
  have actual (component : Fin 2) : (Point.environment (imageMaps quarter) component).Defined
      (Point.environment (⟨time, 0⟩ : Point Rational)) := by
    change (Point.environment (imageMaps quarter) component).denominator.eval _ ≠ 0
    rewrite [image_denominator, Sparse.pow_eq, Sparse.eval_pow]
    exact Fraction.Field.pow_ne_zero_direct _ denominator 3
  exact ⟨actual 0, actual 1⟩

/-- The actual retained image certificate recovers the genuine chart overlap on the original source preparation.

The same guarded coordinate realizations and original source domain feed
the general inverse-domain law. No separate transition-domain or inverse
chart witness is supplied, and the original result/clearing caches remain
unchanged.
-/
public theorem chart_domain (quarter : Quadrant) (time : Rational) :
    Transition.map.Defined ((preparations.get quarter).chartPoint time) := by
  let point : Point Rational := ⟨time, 0⟩
  have inner : (curveMaps quarter).Defined point := by
    rewrite [curve_original]
    exact (preparations.get quarter).rationalMap_defined 0 point (curve_defined quarter time)
  have provenance := RationalMap.Composition.Realization.ofCaches Transition.map (curveMaps quarter)
    (imageSources.get quarter) (imageMaps quarter) (image_realization quarter 0) (image_realization quarter 1)
  have actual := (provenance.defined_iff point inner).mp (image_defined quarter time)
  have reading := (preparations.get quarter).rationalMap_eval 0 point (curve_defined quarter time)
  change ((preparations.get quarter).rationalMap 0).eval point =
    (preparations.get quarter).chartPoint time at reading
  rewrite [curve_original, reading] at actual
  exact actual

/-- Both original chart arcs satisfy the geometric image and signed tangent correspondence on every true source time.

The coefficient identities of the actual guarded compositions derive the
image and first-jet correspondence from the supplied original preparations.
The original nonlinear parameter map and original chart expression bank are
retained, including their real denominator domains and negative speed.
-/
public theorem point_tangent (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    Transition.map.eval ((preparations.get quarter).chartPoint time) =
      (preparations.get (Quadrant.reflected quarter)).chartPoint (Circle.reverseQuarter time) ∧
    Purelib.Geometry.Plane.Point.Vector.transform
      (Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions.eval
        (Point.environment ((preparations.get quarter).chartPoint time)) Transition.expressions.jacobian)
      ((preparations.get quarter).chartTangent time) =
        Purelib.Geometry.Plane.Point.Vector.scale (-2 / (1 + time) ^ 2)
          ((preparations.get (Quadrant.reflected quarter)).chartTangent (Circle.reverseQuarter time)) :=
  (preparations.get quarter).point_tangent_of_map_identities
    (preparations.get (Quadrant.reflected quarter)) Transition.map CommonTime.parameterMap
    (curveMaps quarter) (curveMaps (Quadrant.reflected quarter)) (imageMaps quarter) (targetMaps quarter)
    (curve_original quarter) (curve_original (Quadrant.reflected quarter))
    (imageSources.get quarter) parameterSource (image_realization quarter) (target_realization quarter)
    (curvePartials quarter) (curve_partial_equations quarter)
    (curvePartials (Quadrant.reflected quarter)) (curve_partial_equations (Quadrant.reflected quarter))
    Transition.expressions parameterPartials (RationalMap.FirstDerivatives.ofMap_equations _)
    (imagePartials quarter) (image_partial_equations quarter)
    (targetPartials quarter) (target_partial_equations quarter)
    (identities quarter) time (Circle.reverseQuarter time) (-2 / (1 + time) ^ 2)
    (curve_defined quarter time) (curve_defined _ _)
    (chart_domain quarter time)
    (CommonTime.parameter_defined time lower)
    (congrArg Point.x (CommonTime.parameter_value time)) (parameter_jet time)

section NativeCuts

open Purelib.Integration
open Purelib.Examples.Geometry.Sphere.QuotientTrace

/-- The earliest retained native window carries its original programme admission and genuine chart first jet.

The original closed-cut convention selects the occurrence. Its retained
inverse parameter, restoring map and twelve-programme getter remain
unchanged; the formal composite identities supply the image and signed
tangent on that same original occurrence.
-/
private theorem located_assignment (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let location := Partition.Interval.Chain.locate
      (fun slot : Fin 3 => (⟨Windows.map slot 0, Windows.map slot 1⟩ : Partition.Interval))
      time Windows.slots 0 1 Windows.chain (by decide) lower upper
    let slot := location.entry
    let parameter := ((time - (Windows.windows slot).1) / (1 + (Windows.windows slot).1 * time)) /
      (Windows.windows slot).2
    location.Earliest ∧ 0 ≤ parameter ∧ parameter ≤ 1 ∧ Windows.map slot parameter = time ∧
      Transition.Source.Occurrences.programAt programs Windows.original_length (Windows.index quarter slot) =
        Windows.original quarter slot ∧
      (Windows.target quarter slot).Admits (fun input =>
        Windows.coefficient quarter (Windows.map slot input) * (⟨Windows.tangent slot input, 0⟩ : Canonical)) ∧
      Transition.map.eval ((preparations.get quarter).chartPoint (Windows.map slot parameter)) =
        (preparations.get (Quadrant.reflected quarter)).chartPoint
          (Circle.reverseQuarter (Windows.map slot parameter)) ∧
      Purelib.Geometry.Plane.Point.Vector.transform
        (Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions.eval
          (Point.environment ((preparations.get quarter).chartPoint (Windows.map slot parameter)))
          Transition.expressions.jacobian)
        ((preparations.get quarter).chartTangent (Windows.map slot parameter)) =
          Purelib.Geometry.Plane.Point.Vector.scale (-2 / (1 + Windows.map slot parameter) ^ 2)
            ((preparations.get (Quadrant.reflected quarter)).chartTangent
              (Circle.reverseQuarter (Windows.map slot parameter))) := by
  let location := Partition.Interval.Chain.locate
    (fun slot : Fin 3 => (⟨Windows.map slot 0, Windows.map slot 1⟩ : Partition.Interval))
    time Windows.slots 0 1 Windows.chain (by decide) lower upper
  let slot := location.entry
  let parameter := ((time - (Windows.windows slot).1) / (1 + (Windows.windows slot).1 * time)) /
    (Windows.windows slot).2
  have readback := Windows.located_readback quarter time lower upper
  have admitted := Windows.located_admission quarter time lower upper
  have original : Windows.map slot parameter = time := readback.2.2.2.2.1
  have parameterLower : 0 ≤ parameter := readback.2.1
  have parameterUpper : parameter ≤ 1 := readback.2.2.1
  have geometry := point_tangent quarter (Windows.map slot parameter)
    (Windows.inside slot parameter parameterLower parameterUpper).1
  exact ⟨readback.1, parameterLower, parameterUpper, original, admitted.2.2.1, admitted.2.2.2.2,
    geometry.1, geometry.2⟩

end NativeCuts

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

open Purelib.Data.Rat

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Data.Vector (DependentVector)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed
open QuotientTrace

open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Data renaming Vector → VectorData

/-- Compose the supplied original form coefficients with their actual chart map. -/
@[expose] public def composed (map : RationalMap) (source : VectorData (RationalFunction 2) 2) :=
  RationalMap.composeForm map source

/-- The composition keeps its original chart map and form coefficients. -/
public theorem composed_original (map : RationalMap) (source : VectorData (RationalFunction 2) 2) :
    RationalMap.ComposedForm map source (composed map source) :=
  RationalMap.composeForm_original _ _

/-- Contract one retained composition with the actual chart Jacobian. -/
@[expose] public def forms {map : RationalMap} (expressions : RationalMap.Expressions map)
    (source : VectorData (RationalFunction 2) 2) :=
  let coefficients := composed map source
  RationalMap.pullbackForm expressions coefficients

/-- Read the original pulled form on the selected source arc and its formal tangent. -/
@[expose] public def coefficient (quarter : Quadrant) : Rational → Canonical :=
  let pulled := forms Transition.expressions scaled.forms
  fun time => ⟨RationalForm.value pulled ((preparations.get quarter).chartPoint time)
    ((preparations.get quarter).chartTangent time), 0⟩

/-- The original physical face coefficient reads the same original quadrant preparation and differential. -/
public theorem face_original (face : Fin 8) (time : Rational) :
    PhysicalSources.faceCoefficient face time =
      RationalForm.coefficient scaled.forms (boundaries.curve (Cells.quadrant face) 1)
        (preparations.get (Cells.quadrant face)).differential time := by
  dsimp only [PhysicalSources.faceCoefficient]
  rewrite [Faces.arc_differential]
  rfl

/-- The supplied original chart-form domains define each retained target form coefficient at the actual image. -/
public theorem forms_defined (quarter : Quadrant) (time : Rational) (component : Fin 2) :
    (scaled.forms.get component).Defined
      (Point.environment (Transition.map.eval ((preparations.get quarter).chartPoint time))) :=
  scaled.forms_defined _ (metric_admitted _) (densityFactor.density_defined _ (metric_admitted _)) component

/-- Actual formal chart assignment derives the original target coefficient with its true nonlinear signed speed.

The retained source and target preparations supply both formal first jets.
Their actual guarded composition identities identify the original chart
image, and the same target form domains justify the signed contraction.
-/
public theorem target_coefficient (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    coefficient quarter time =
      PhysicalSources.faceCoefficient (Cells.oppositeFace (Quadrant.reflected quarter)) (Circle.reverseQuarter time) *
        Reference.Reversal.parameterDerivative.eval (⟨time, 0⟩ : Canonical) := by
  have geometry := point_tangent quarter time lower
  have actual := RationalMap.pullbackForm_curveCoefficient_scaled Transition.expressions
    (composed_original Transition.map scaled.forms)
    (preparations.get (Quadrant.reflected quarter)).differential (Circle.reverseQuarter time) (-2 / (1 + time) ^ 2)
    ((preparations.get quarter).chartPoint time) ((preparations.get quarter).chartTangent time)
    (chart_domain quarter time) (forms_defined quarter time)
    geometry.1 geometry.2
  change coefficient quarter time = _ at actual
  have target : PhysicalSources.faceCoefficient (Cells.oppositeFace (Quadrant.reflected quarter))
      (Circle.reverseQuarter time) =
      RationalForm.coefficient scaled.forms (boundaries.curve (Quadrant.reflected quarter) 1)
        (preparations.get (Quadrant.reflected quarter)).differential (Circle.reverseQuarter time) := by
    rewrite [face_original, Cells.quadrant_opposite]
    rfl
  rewrite [← target] at actual
  exact actual.trans (congrArg (fun speed =>
    PhysicalSources.faceCoefficient (Cells.oppositeFace (Quadrant.reflected quarter)) (Circle.reverseQuarter time) *
      speed) (Reference.Reversal.tangent time lower).symm)

section NominalMetric

open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Geometry.Plane.Metric.Connection.Scaled (FrameChange)
open Purelib.Geometry.Space.Sphere.Stereographic.Transition

namespace Nominal

/-- The first arc endpoint witnesses the genuine overlap used by its coefficient factorization. -/
public theorem factor : Field.DeterminantFactor.Factorization Transition.pullback.source 1 Transition.sourceDensity :=
  Transition.source_factorization (boundaries.point 0 1 0) (boundaries.arc_overlap 0 0)

set_option genInjectivity false in
/-- Expression caches for one original metric and its actual determinant factor.

The connection consumes the retained metric partials, the curvature consumes
that connection, and the scaled form consumes that same curvature chain.
-/
public structure Bank (metric : Field)
    (factor : Field.DeterminantFactor.Factorization metric 1 Transition.sourceDensity) where
  /-- The original metric's formal partials. -/
  partials : Field.Expressions metric
  /-- The connection constructed from those partials. -/
  connection : Connection.Expressions metric partials
  /-- The curvature constructed from that connection. -/
  curvature : Curvature.Expressions connection
  /-- The scaled form constructed from that curvature and the original factor. -/
  scaled : Scaled curvature factor

/-- Construct the linked expression and scaled-form caches once for the supplied metric and factor. -/
@[expose] public def prepare (metric : Field)
    (factor : Field.DeterminantFactor.Factorization metric 1 Transition.sourceDensity) : Bank metric factor :=
  let partials := Field.Expressions.ofMetric metric
  let connection := Connection.Expressions.ofPartials partials
  let curvature := Curvature.Expressions.ofConnection connection
  let scaled := Scaled.ofCurvature curvature factor
  ⟨partials, connection, curvature, scaled⟩

/-- Evaluate that same saved pullback connection bank only at the original admitted arc occurrence. -/
private def pullbackValues (bank : Bank Transition.pullback.source factor) (quarter : Quadrant) (time : Rational) :=
  Curvature.Values.ofExpressions bank.connection ((preparations.get quarter).chartPoint time)
    (Transition.pullback.source_admitted (data quarter time) (metric_admitted (data quarter time).image))

/-- The original metric identities and local positive density derive the genuine nonlinear chart/gauge formula.

The constructed pullback, original nominal sphere and original target
scaled banks remain separate. The actual overlap map supplies its original
Jacobian and positive determinant, and the old frame remains the frame
used to read the retained nonconstant correction.
-/
private theorem chart_value (quarter : Quadrant) (time : Rational) :
    RationalForm.value scaled.forms
      ((preparations.get quarter).chartPoint time) ((preparations.get quarter).chartTangent time) =
      RationalForm.value scaled.forms (data quarter time).image
        (Point.Vector.transform (data quarter time).jacobian ((preparations.get quarter).chartTangent time)) +
        RationalForm.value change.forms ((preparations.get quarter).chartPoint time)
          ((preparations.get quarter).chartTangent time) := by
  let bank := prepare Transition.pullback.source factor
  have overlap := boundaries.arc_overlap quarter time
  have sourcePositive : 0 < Transition.sourceDensity.eval
      (Point.environment ((preparations.get quarter).chartPoint time)) := by
    have actual : Transition.sourceDensity.eval
        (Point.environment ((preparations.get quarter).chartPoint time)) =
        density.eval (Point.environment ((preparations.get quarter).chartPoint time)) :=
      Transition.sourceDensity_value (data quarter time) overlap
    rewrite [actual]
    exact density_positive _
  have orientation : 0 < (1 : Rational) * (data quarter time).factor := by
    rewrite [Fraction.Field.one_mul]
    exact Transition.factor_positive (data quarter time) overlap
  have actual := FrameChange.forms_pullback_value_of_source_identities
    (mapData := data quarter time) (pullback := Transition.pullback)
    (targetDifferential := (values (data quarter time).image).differential)
    (sourceDifferential := (pullbackValues bank quarter time).differential)
    (nominalDifferential := (values ((preparations.get quarter).chartPoint time)).differential)
    (densityFactor.parameterMap (metrics quarter time)) rfl (frames quarter time)
    scaled bank.scaled scaled change
    Transition.source_xx_identity.symm Transition.source_xy_identity.symm Transition.source_yy_identity.symm
    (density_defined (data quarter time).image) (Transition.sourceDensity_defined _ overlap) (density_defined _)
    (density_positive (data quarter time).image) sourcePositive (density_positive _)
    1 (by decide) orientation ((preparations.get quarter).chartTangent time)
  exact actual.trans (Fraction.Field.one_mul _)

/-- The original nominal sphere and its distinct constructed overlap metric retain the same curvature density.

The original two curvature chains are consumed at the same retained arc
coordinate. Actual transition coefficient identities identify their
second jets and Gaussian readings, while both original positive density
factorizations determine the scale. The varying frame source is unchanged.
-/
private theorem curvature_value (quarter : Quadrant) (time : Rational) :
    scaled.curvatureCoefficient.eval (Point.environment ((preparations.get quarter).chartPoint time)) =
      (prepare Transition.pullback.source factor).scaled.curvatureCoefficient.eval
        (Point.environment ((preparations.get quarter).chartPoint time)) := by
  let bank := prepare Transition.pullback.source factor
  have overlap := boundaries.arc_overlap quarter time
  have sourcePositive : 0 < Transition.sourceDensity.eval
      (Point.environment ((preparations.get quarter).chartPoint time)) := by
    have actual : Transition.sourceDensity.eval
        (Point.environment ((preparations.get quarter).chartPoint time)) =
        density.eval (Point.environment ((preparations.get quarter).chartPoint time)) :=
      Transition.sourceDensity_value (data quarter time) overlap
    rewrite [actual]
    exact density_positive _
  exact Scaled.curvature_eq_of_identities scaled bank.scaled
    (values ((preparations.get quarter).chartPoint time)).curvature (pullbackValues bank quarter time).curvature
    Transition.source_xx_identity.symm Transition.source_xy_identity.symm Transition.source_yy_identity.symm
    (density_defined _) (Transition.sourceDensity_defined _ overlap) (density_positive _) sourcePositive

/-- The same original pulled form reads the Jacobian contraction derived by the nominal chart law. -/
private theorem pulled_value (quarter : Quadrant) (time : Rational) :
    coefficient quarter time = (⟨RationalForm.value scaled.forms
      (data quarter time).image
      (Point.Vector.transform (data quarter time).jacobian ((preparations.get quarter).chartTangent time)), 0⟩ :
        Canonical) := by
  have actual := RationalMap.pullbackForm_value Transition.expressions (composed_original Transition.map scaled.forms)
    ((preparations.get quarter).chartPoint time) ((preparations.get quarter).chartTangent time)
    (Transition.map_defined _ (boundaries.arc_overlap quarter time)) (forms_defined quarter time)
  have image : (data quarter time).image =
      Transition.map.eval ((preparations.get quarter).chartPoint time) := (data quarter time).image_eq
  have jacobian : (data quarter time).jacobian =
      Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions.eval
        (Point.environment ((preparations.get quarter).chartPoint time)) Transition.expressions.jacobian :=
    (data quarter time).jacobian_eq
  rewrite [← image, ← jacobian] at actual
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) actual

/-- Actual frame-coordinate differentiation reads the same old whole-window gauge coefficient. -/
public theorem gauge_value (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨RationalForm.value change.forms ((preparations.get quarter).chartPoint time)
      ((preparations.get quarter).chartTangent time), 0⟩ : Canonical) = Windows.coefficient quarter time := by
  have actual := FramePath.frame_turning edges partials quarter time
    (data quarter time) (frames quarter time) (connections quarter time) change
  rewrite [FramePath.turning_kernel] at actual
  exact (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) actual).trans
    (Phase.Reversed.frame_coefficient quarter time lower upper).symm

end Nominal

end NominalMetric

/-- The genuine source-minus-pulled-target contraction retains the original nonzero frame-window correction. -/
public theorem residual (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    PhysicalSources.faceCoefficient (Cells.primaryFace quarter) time - coefficient quarter time =
      Windows.coefficient quarter time := by
  have actual := Nominal.chart_value quarter time
  rewrite [face_original, Cells.quadrant_primary, Nominal.pulled_value]
  apply (show (⟨_, 0⟩ : Canonical) - ⟨_, 0⟩ = ⟨_, 0⟩ from ?_).trans
    (Nominal.gauge_value quarter time lower upper)
  apply Basic.ext
  · change _ - _ = _
    exact (congrArg (fun source => source -
      RationalForm.value scaled.forms (data quarter time).image
        (Point.Vector.transform (data quarter time).jacobian ((preparations.get quarter).chartTangent time)))
      actual).trans (by ring1)
  · change (0 : Rational) - 0 = 0
    decide

/-- The original nonlinear jet identifies the pulled coefficient with the retained positive circle kernel.

The original quotient-rule generator is used on its true denominator
domain. The opposite native arc keeps its independently retained negative
source programme and original physical curve owner.
-/
public theorem kernel (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    coefficient quarter time = Circle.kernel.eval (Cast.Path.ofCoordinate time) := by
  rewrite [target_coefficient quarter time lower, PhysicalSources.faceCoefficient_original,
    Faces.arc_value, Reference.Reversal.tangent time lower, Circle.kernel_eval]
  change (⟨-(2 / (1 + (Circle.reverseQuarter time) ^ 2)), 0⟩ : Canonical) *
    ⟨-2 / (1 + time) ^ 2, 0⟩ = ⟨2 / (1 + time ^ 2), 0⟩
  have original := Reference.Reversal.generator time lower
  apply Basic.ext
  · change -(2 / (1 + (Circle.reverseQuarter time) ^ 2)) * (-2 / (1 + time) ^ 2) - 0 * 0 =
      2 / (1 + time ^ 2)
    exact (show _ = -((2 / (1 + (Circle.reverseQuarter time) ^ 2)) * (-2 / (1 + time) ^ 2)) by ring1).trans
      ((congrArg (fun value : Rational => -value) original).trans (by
        rewrite [Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct]
        ring1))
  · change -(2 / (1 + (Circle.reverseQuarter time) ^ 2)) * 0 +
      0 * (-2 / (1 + time) ^ 2) = (0 : Rational)
    ring1

/-- The original kernel programme admits the genuine target-chart coefficient with its retained negative jet.

The target arc is the same original preparation; the quotient generator
and its real denominator domain identify its signed pullback directly.
No source-chart contraction or chart-curve correspondence is assumed.
-/
public theorem target_admitted (quarter : Quadrant) : Circle.Source.program.Admits (fun time =>
    RationalForm.coefficient scaled.forms (boundaries.curve (Quadrant.reflected quarter) 1)
      (preparations.get (Quadrant.reflected quarter)).differential (Circle.reverseQuarter time) *
        (⟨-2 / (1 + time) ^ 2, 0⟩ : Canonical)) := by
  apply Circle.Source.admitted.congr
  intro time lower _
  symm
  have target := face_original (Cells.oppositeFace (Quadrant.reflected quarter)) (Circle.reverseQuarter time)
  rewrite [Cells.quadrant_opposite] at target
  rewrite [← target, PhysicalSources.faceCoefficient_original, Faces.arc_value, Circle.kernel_eval]
  change (⟨-(2 / (1 + (Circle.reverseQuarter time) ^ 2)), 0⟩ : Canonical) *
    ⟨-2 / (1 + time) ^ 2, 0⟩ = ⟨2 / (1 + time ^ 2), 0⟩
  have original := Reference.Reversal.generator time lower
  apply Basic.ext
  · change -(2 / (1 + (Circle.reverseQuarter time) ^ 2)) * (-2 / (1 + time) ^ 2) - 0 * 0 =
      2 / (1 + time ^ 2)
    exact (show _ = -((2 / (1 + (Circle.reverseQuarter time) ^ 2)) * (-2 / (1 + time) ^ 2)) by ring1).trans
      ((congrArg (fun value : Rational => -value) original).trans (by
        rewrite [Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct]
        ring1))
  · change -(2 / (1 + (Circle.reverseQuarter time) ^ 2)) * 0 +
      0 * (-2 / (1 + time) ^ 2) = (0 : Rational)
    ring1

/-- Every same retained equatorial preparation lies in the original primary chart's closed disk. -/
public theorem inside (quarter : Quadrant) (time : Rational) :
    InDisk ((preparations.get quarter).chartPoint time) := by
  have radius := boundaries.arc_radius quarter time
  change radiusSquared.eval (Point.environment ((preparations.get quarter).chartPoint time)) ≤ 1
  change radiusSquared.eval (Point.environment ((preparations.get quarter).chartPoint time)) = 1 at radius
  rewrite [radius]
  exact Fraction.Order.Basic.le_refl 1

/-- The same primary equator belongs to the opposite chart's genuine ambient region. -/
public theorem overlap (quarter : Quadrant) (time : Rational) :
    (position ((preparations.get quarter).chartPoint time)).quadrance = 1 ∧
      0 ≤ (position ((preparations.get quarter).chartPoint time)).s := by
  have radius := boundaries.arc_radius quarter time
  change radiusSquared.eval (Point.environment ((preparations.get quarter).chartPoint time)) = 1 at radius
  refine ⟨position_unit _, ?_⟩
  rewrite [(circle_iff_equator _).mp radius]
  exact Fraction.Order.Basic.le_refl 0

/-- The original atlas, formal cross identities and target admission derive this retained numeric target operand.

Both original chart preparations and the actual guarded composites remain
operands. The physical target point, original kernel admission and signed
numeric contraction use the same original transition data; no programme,
head, observation or orientation-scaled view is reconstructed.
-/
public theorem target_assignment (quarter : Quadrant) :
    (∀ (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      InDisk ((preparations.get (Quadrant.reflected quarter)).chartPoint (Circle.reverseQuarter time)) ∧
      Opposite.position ((preparations.get (Quadrant.reflected quarter)).chartPoint (Circle.reverseQuarter time)) =
        position ((preparations.get quarter).chartPoint time)) ∧
    Circle.Source.program.Admits (coefficient quarter) ∧
    Circle.Source.program.Admits (fun time =>
      (⟨RationalForm.value scaled.forms (data quarter time).image
        (Point.Vector.transform (data quarter time).jacobian ((preparations.get quarter).chartTangent time)), 0⟩ :
          Canonical)) ∧
    (∀ (orientation time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      RationalForm.coefficient scaled.forms (boundaries.curve (Quadrant.reflected quarter) 1)
        (preparations.get (Quadrant.reflected quarter)).differential (Circle.reverseQuarter time) *
          (⟨orientation * (-2 / (1 + time) ^ 2), 0⟩ : Canonical) =
      (⟨orientation * RationalForm.value scaled.forms (data quarter time).image
        (Point.Vector.transform (data quarter time).jacobian ((preparations.get quarter).chartTangent time)), 0⟩ :
          Canonical)) := by
  have actual := Metric.Connection.Scaled.FrameChange.Source.Bank.target_of_atlas_curves
    (preparations.get quarter) (preparations.get (Quadrant.reflected quarter))
    Transition.map CommonTime.parameterMap (curveMaps quarter) (curveMaps (Quadrant.reflected quarter))
    (imageMaps quarter) (targetMaps quarter) chart_transition Opposite.chart
    (fun time _ _ => inside quarter time) (fun time _ _ => overlap quarter time)
    (curve_original quarter) (curve_original (Quadrant.reflected quarter))
    (imageSources.get quarter) parameterSource (image_realization quarter) (target_realization quarter)
    (curvePartials quarter) (curve_partial_equations quarter)
    (curvePartials (Quadrant.reflected quarter)) (curve_partial_equations (Quadrant.reflected quarter))
    Transition.expressions parameterPartials (RationalMap.FirstDerivatives.ofMap_equations _)
    (imagePartials quarter) (image_partial_equations quarter)
    (targetPartials quarter) (target_partial_equations quarter) (identities quarter)
    scaled.forms (composed Transition.map scaled.forms) (composed_original Transition.map scaled.forms)
    Circle.reverseQuarter (fun time => -2 / (1 + time) ^ 2)
    (fun time _ _ => curve_defined quarter time) (fun _ _ _ => curve_defined _ _)
    (fun time _ _ => image_defined quarter time)
    (fun time lower _ => CommonTime.parameter_defined time lower)
    (fun time _ _ => congrArg Point.x (CommonTime.parameter_value time)) (fun time _ _ => parameter_jet time)
    (fun point _ component => scaled.forms_defined point (metric_admitted point)
      (densityFactor.density_defined point (metric_admitted point)) component)
    (fun time _ _ => Transition.admitted _ (boundaries.arc_overlap quarter time))
    (fun time _ _ => data quarter time) Circle.Source.program (target_admitted quarter)
  refine ⟨actual.1, actual.2.1, ?_, actual.2.2.2⟩
  apply actual.2.2.1.congr
  intro time _ _
  rewrite [(data quarter time).image_eq, (data quarter time).jacobian_eq]
  rfl

/-- The same original positive kernel programme admits the actual pulled chart contraction. -/
public theorem admitted (quarter : Quadrant) : Circle.Source.program.Admits (coefficient quarter) :=
  (target_assignment quarter).2.1

/-- The genuine frame residual derives local source addition on the same original programme coefficients. -/
public theorem addition (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    PhysicalSources.faceCoefficient (Cells.primaryFace quarter) time =
      coefficient quarter time + Windows.coefficient quarter time := by
  have actual := residual quarter time lower upper
  exact (show _ = coefficient quarter time +
    (PhysicalSources.faceCoefficient (Cells.primaryFace quarter) time - coefficient quarter time) by ring1).trans
      (congrArg (fun frame => coefficient quarter time + frame) actual)

/-- Compare the old arc, positive kernel and whole frame-source observations through their paid admissions.

All three complete output heads are the original cached fields. The
original admissions and the derived coefficient addition construct the
comparison with their retained error payments and stage choices.
-/
public def reading (quarter : Quadrant) : NamedEquivalent SideSources.arcHead.name
    (CoherentNamed.add Phase.Readings.kernelHead (QuotientTrace.Sources.banks.get quarter).output).name := by
  let bank := Nominal.prepare Transition.pullback.source Nominal.factor
  have sourceAdmission : SideSources.arcProgram.Admits (fun time =>
      (⟨RationalForm.value scaled.forms ((preparations.get quarter).chartPoint time)
        ((preparations.get quarter).chartTangent time), 0⟩ : Canonical)) := by
    apply (PhysicalSources.face_arc_admitted (Cells.primaryFace quarter)).congr
    intro time _ _
    rewrite [face_original, Cells.quadrant_primary]
    rfl
  have correctionAdmission : (QuotientTrace.Sources.banks.get quarter).whole.program.Admits (fun time =>
      (⟨1 * RationalForm.value change.forms ((preparations.get quarter).chartPoint time)
        ((preparations.get quarter).chartTangent time), 0⟩ : Canonical)) := by
    apply (QuotientTrace.Sources.whole_admitted quarter).congr
    intro time lower upper
    rewrite [Fraction.Field.one_mul]
    exact (Nominal.gauge_value quarter time lower upper).symm
  exact Metric.Connection.Scaled.FrameChange.Source.prepared_output_equivalent_of_source_identities
    (preparations.get quarter) Transition.pullback scaled bank.scaled change 1 (by decide)
    scaled Transition.source_xx_identity.symm Transition.source_xy_identity.symm Transition.source_yy_identity.symm
    (fun time _ _ => curve_defined quarter time)
    (fun time _ _ => Transition.admitted _ (boundaries.arc_overlap quarter time)) (fun time _ _ => data quarter time)
    (fun time _ _ => metric_admitted (data quarter time).image)
    (fun time _ _ => (values (data quarter time).image).data) (fun _ _ _ => rfl)
    (fun time _ _ => (values (data quarter time).image).connection)
    (fun time _ _ => (values (data quarter time).image).differential)
    (fun time _ _ => Transition.pullback.source_admitted (data quarter time) (metric_admitted _))
    (fun time _ _ => (Nominal.pullbackValues bank quarter time).data) (fun _ _ _ => rfl)
    (fun time _ _ => (Nominal.pullbackValues bank quarter time).connection)
    (fun time _ _ => (Nominal.pullbackValues bank quarter time).differential)
    (fun time _ _ => metric_admitted ((preparations.get quarter).chartPoint time))
    (fun time _ _ => (values ((preparations.get quarter).chartPoint time)).data) (fun _ _ _ => rfl)
    (fun time _ _ => (values ((preparations.get quarter).chartPoint time)).connection)
    (fun time _ _ => (values ((preparations.get quarter).chartPoint time)).differential)
    (fun time _ _ => densityFactor.parameterMap (metrics quarter time)) (fun _ _ _ => rfl)
    (fun time _ _ => frames quarter time)
    (fun time _ _ => density_defined (data quarter time).image)
    (fun time _ _ => Transition.sourceDensity_defined _ (boundaries.arc_overlap quarter time))
    (fun time _ _ => density_defined ((preparations.get quarter).chartPoint time))
    (fun time _ _ => density_positive (data quarter time).image)
    (fun time _ _ => by
      have actual : Transition.sourceDensity.eval
          (Point.environment ((preparations.get quarter).chartPoint time)) =
          density.eval (Point.environment ((preparations.get quarter).chartPoint time)) :=
        Transition.sourceDensity_value (data quarter time) (boundaries.arc_overlap quarter time)
      rewrite [actual]
      exact density_positive _)
    (fun time _ _ => density_positive ((preparations.get quarter).chartPoint time))
    (fun time _ _ => by
      rewrite [Fraction.Field.one_mul]
      exact Transition.factor_positive (data quarter time) (boundaries.arc_overlap quarter time))
    (coefficient quarter) (fun time _ _ => by
      rewrite [Fraction.Field.one_mul]
      exact Nominal.pulled_value quarter time)
    SideSources.arcProgram Circle.Source.program (QuotientTrace.Sources.banks.get quarter).whole.program
    sourceAdmission (admitted quarter) correctionAdmission
    SideSources.arcHead Phase.Readings.kernelHead (QuotientTrace.Sources.banks.get quarter).output
    rfl rfl (QuotientTrace.Sources.banks.get quarter).output_original

/-- Retain each derived comparison beside its same old complete kernel, arc and frame-window observations.

Each row composes the local physical comparison with its saved window
comparison. The four resulting controllers are cached before queries;
the original window heads and comparison factors remain operands.
-/
public def readings := DependentVector.ofFn fun quarter : Quadrant =>
  (reading quarter).trans
    (coherentAdd_respects Phase.Readings.kernelHead Phase.Readings.kernelHead
      (QuotientTrace.Sources.banks.get quarter).output (Windows.Observations.outputs.get quarter)
      (NamedEquivalent.refl _) (Windows.Observations.meanings.get quarter))

/-- Every original quarter keeps the exact composed comparison and original window controller. -/
private theorem readings_original (quarter : Quadrant) : readings.get quarter =
    (reading quarter).trans
      (coherentAdd_respects Phase.Readings.kernelHead Phase.Readings.kernelHead
        (QuotientTrace.Sources.banks.get quarter).output (Windows.Observations.outputs.get quarter)
        (NamedEquivalent.refl _) (Windows.Observations.meanings.get quarter)) :=
  DependentVector.ofFn_get _ quarter

/-- The actual retained comparison pays both original starts at each requested positive tolerance. -/
private theorem payment (quarter : Quadrant) (sourceStart targetStart : Nat) (tolerance : Rational)
    (positive : 0 < tolerance) :
    sourceStart ≤ ((readings.get quarter).compare sourceStart targetStart tolerance positive).leftIndex ∧
      targetStart ≤ ((readings.get quarter).compare sourceStart targetStart tolerance positive).rightIndex :=
  ⟨((readings.get quarter).compare sourceStart targetStart tolerance positive).left_ge,
    ((readings.get quarter).compare sourceStart targetStart tolerance positive).right_ge⟩

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source.Descending

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Projective.Homography
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Examples.Geometry.Sphere.QuotientTrace
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed

open Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source (paired_phase_ofAddition)

/-- Retain only the missing individual negative-arc geometric stream beside its original cached head. -/
@[expose] public def arcGeometric := SideSources.arcProgram.geometric

/-- Complete the missing original negative-arc head-to-geometry controller once. -/
@[expose] public def arcReading := Comparison.output_equivalent_geometric_ofObservations
  SideSources.arcProgram SideSources.arcHead arcGeometric rfl rfl

/-- Complete only the missing controller for the original saved positive-kernel head and geometric stream. -/
@[expose] public def kernelReading := Comparison.output_equivalent_geometric_ofObservations
  Phase.Readings.kernelProgram Phase.Readings.kernelHead Phase.Readings.kernelGeometry rfl rfl

/-- Adopt the original negative-arc head and its saved geometric controller without creating a programme or head. -/
@[expose] public def arcObservation : SideSources.arcProgram.Observation :=
  RefinementProgram.Observation.ofCaches SideSources.arcProgram SideSources.arcHead arcGeometric
    rfl rfl arcReading rfl

/-- Adopt the same original positive kernel head, geometry and completed controller. -/
@[expose] public def kernelObservation : Phase.Readings.kernelProgram.Observation :=
  RefinementProgram.Observation.ofCaches Phase.Readings.kernelProgram
    Phase.Readings.kernelHead Phase.Readings.kernelGeometry rfl rfl kernelReading rfl

/-- Both typed observations retain the complete original heads, geometric streams and completed controllers. -/
public theorem observations_original :
    arcObservation.output = SideSources.arcHead ∧ arcObservation.geometric = arcGeometric ∧
      HEq arcObservation.comparison arcReading ∧ kernelObservation.output = Phase.Readings.kernelHead ∧
        kernelObservation.geometric = Phase.Readings.kernelGeometry ∧
          HEq kernelObservation.comparison kernelReading := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact RefinementProgram.Observation.ofCaches_output _ _ _ _ _ _ _
  · exact RefinementProgram.Observation.ofCaches_geometric _ _ _ _ _ _ _
  · exact RefinementProgram.Observation.ofCaches_comparison _ _ _ _ _ _ _
  · exact RefinementProgram.Observation.ofCaches_output _ _ _ _ _ _ _
  · exact RefinementProgram.Observation.ofCaches_geometric _ _ _ _ _ _ _
  · exact RefinementProgram.Observation.ofCaches_comparison _ _ _ _ _ _ _

/-- Actual opposite-chart geometry and its saved formal jet derive descending two-programme source cancellation.

The source is the original negative physical arc and the target is the
same original positive kernel programme under the nonlinear quarter
reflection. Both closed endpoints and every coefficient admission are
retained; no affine interval programme or new source head is introduced.
-/
public def cancellation (quarter : Quadrant) :
    NamedEquivalent (CoherentNamed.add SideSources.arcHead Phase.Readings.kernelHead).name
      (CoherentNamed.Coherence.exact 0).name := by
  have actual := RefinementProgram.Admits.reversed_reparameterization_output_zero_ofObservations
    (source := SideSources.arcProgram) (target := Phase.Readings.kernelProgram)
    (first := PhysicalSources.faceCoefficient (Cells.oppositeFace (Quadrant.reflected quarter)))
    (second := coefficient quarter)
    (PhysicalSources.face_arc_admitted (Cells.oppositeFace (Quadrant.reflected quarter))) (admitted quarter)
    Circle.reverseQuarter (fun time => -2 / (1 + time) ^ 2)
    Circle.reverseQuarter_endpoints.1 Circle.reverseQuarter_endpoints.2
    (fun time lower upper => Circle.reverseQuarter_bounds time lower upper)
    4 4 4 (by decide) (by decide) Circle.reverseQuarter_tangent_bound
    Circle.reverseQuarter_displacement_bound Circle.reverseQuarter_remainder_bound
    (fun time lower _ => (target_coefficient quarter time lower).trans
      (congrArg (fun speed => PhysicalSources.faceCoefficient
        (Cells.oppositeFace (Quadrant.reflected quarter)) (Circle.reverseQuarter time) * speed)
        (Reference.Reversal.tangent time lower))) arcObservation kernelObservation
  rewrite [observations_original.1, observations_original.2.2.2.1] at actual
  exact actual

/-- The genuine nonlinear cancellation composes the same saved source/frame and window controllers.

The result retains both physical arc occurrences and the original
nonzero frame-window output. It does not use the independent numerical
whole-arc source comparison or a period/count identity.
-/
private def frame_reading (quarter : Quadrant) :
    NamedEquivalent (CoherentNamed.add SideSources.arcHead SideSources.arcHead).name
      (Windows.Observations.outputs.get quarter).name :=
  paired_phase_ofAddition SideSources.arcHead SideSources.arcHead
    Phase.Readings.kernelHead (Windows.Observations.outputs.get quarter) (readings.get quarter) (cancellation quarter)

section SourceWords

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

/-- Adopt the original two row heads and provenance with the independently derived geometric source comparison.

Only the comparison field is newly constructed. The original numerical
row certificate remains separate, and its completed comparison is not
used to derive the nonlinear chart-and-frame relation.
-/
private def rowComparison (quarter : Quadrant) : Sum.OutputComparison ((arcRows.get quarter).map sideHead)
    ((frameRows.get quarter).map Windows.Observations.outputs.get) := by
  let retained := arc_frame_rows.get quarter
  have geometry : NamedEquivalent (Sum.sumList ((arcRows.get quarter).map sideHead)).name
      (Sum.sumList ((frameRows.get quarter).map Windows.Observations.outputs.get)).name := by
    rewrite [show arcRows.get quarter =
      [arcOccurrence (Cells.primaryFace quarter), arcOccurrence (Cells.oppositeFace (Quadrant.reflected quarter))]
      from vectorOfFn_apply _ _, show frameRows.get quarter = [quarter] from vectorOfFn_apply _ _]
    change NamedEquivalent
      (CoherentNamed.add (sideHead (arcOccurrence (Cells.primaryFace quarter)))
        (CoherentNamed.add (sideHead (arcOccurrence (Cells.oppositeFace (Quadrant.reflected quarter))))
          (CoherentNamed.Coherence.exact 0))).name
      (CoherentNamed.add (Windows.Observations.outputs.get quarter) (CoherentNamed.Coherence.exact 0)).name
    rewrite [arc_head_original (Cells.primaryFace quarter),
      arc_head_original (Cells.oppositeFace (Quadrant.reflected quarter))]
    exact (coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _)
      (Arithmetic.Add.coherentAdd_zero_right _)).trans
      ((frame_reading quarter).trans (Arithmetic.Add.coherentAdd_zero_right _).symm)
  let first := Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent head.name
    (Sum.sumList ((frameRows.get quarter).map Windows.Observations.outputs.get)).name)
    geometry retained.2.2.property.1.symm
  let actual := Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent retained.1.name head.name)
    first retained.2.2.property.2.symm
  exact ⟨retained.1, retained.2.1, ⟨actual, retained.2.2.property⟩⟩

/-- The geometric row constructor retains both complete original head fields exactly. -/
private theorem rowComparison_heads (quarter : Quadrant) :
    (rowComparison quarter).1 = (arc_frame_rows.get quarter).1 ∧
      (rowComparison quarter).2.1 = (arc_frame_rows.get quarter).2.1 := ⟨rfl, rfl⟩

/-- Retain all four new geometric comparisons outside the ordered fold operation. -/
private def rowComparisons := DependentVector.ofFn rowComparison

/-- Each saved geometric row is the complete original factory result, with no old numeric-bank identification. -/
private theorem rowComparisons_original (quarter : Quadrant) :
    rowComparisons.get quarter = rowComparison quarter := DependentVector.ofFn_get _ quarter

/-- The existing ordered operation adopts the original paired arc and frame whole observations. -/
private def folded := Sum.flatMap_ofObservations arcRows frameRows sideHead
  Windows.Observations.outputs.get rowComparisons [0, 1, 2, 3] pairedArcs frameOutput rfl frameOutput_original

/-- Both original whole observations remain the complete supplied fields of the new geometric fold. -/
private theorem folded_original : folded.1 = pairedArcs ∧ folded.2.1 = frameOutput :=
  Sum.flatMap_ofObservations_original arcRows frameRows sideHead Windows.Observations.outputs.get
    rowComparisons [0, 1, 2, 3] pairedArcs frameOutput rfl frameOutput_original

/-- The genuine original side incidence and new geometric rows retain the whole nonzero frame observation. -/
public def side_rows : NamedEquivalent sideOutput.name frameOutput.name := by
  let first := Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent head.name folded.2.1.name)
    folded.2.2.val folded_original.1
  let actual := Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent pairedArcs.name head.name)
    first folded_original.2
  exact side_sewing.trans (arcs_pair_reading.trans actual)

/-- Adopt the same already completed frame-to-window controller without replaying its ordered operation. -/
public def window_reading : NamedEquivalent frameOutput.name quotientOutput.name := by
  have original := Sum.flatMap_ofObservations_original frameRows Windows.Observations.rows
    Windows.Observations.outputs.get Windows.Observations.heads.get frame_window_rows [0, 1, 2, 3]
    frameOutput quotientOutput frameOutput_original frame_whole_heads
  let first := Eq.ndrec (motive := fun head : CoherentNamed =>
    NamedEquivalent head.name frame_window_flattened.2.1.name) frame_window_flattened.2.2.val original.1
  exact Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent frameOutput.name head.name)
    first original.2

/-- Actual chart, signed nonlinear source and incidence readings derive the original sixty-four-side window fold.

All original internal chord/radial/collapsed cancellations and the same
paid frame-window controller remain operands. No numerical frame-row
certificate, period identity or curvature/source balance is supplied.
-/
private def side_windows : NamedEquivalent sideOutput.name quotientOutput.name :=
  side_rows.trans window_reading

/-- The retained sixteen-area curvature bank joins the same geometric boundary and original window word.

The independent local model-curve comparisons supply the original area
and side observations. Native and complementary multiplicities, the
nonzero chart/frame correction and all original requests remain retained.
-/
public def area_windows : NamedEquivalent output.name quotientOutput.name :=
  area_side_meaning.trans side_windows

/-- The whole area comparison retains the exact original local model-bank and geometric sewing factors. -/
public theorem area_windows_original : area_windows =
    area_side_meaning.trans (side_rows.trans window_reading) := by rfl

end SourceWords

section CurvatureResidual

open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam (Filling)
open Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Star.Whole.Actual.Matched
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial.Realized.Canonical

/-- Actual signed physical curvature replaces only the middle field of the original full filling residual.

The same boundary and canonical-minus-filled interior observations keep
their original signs and caches. The middle comparison is derived from
actual chart/reversal admissions and ordered area/side/window controllers,
without the independent numerical moment or frame-row interpretation.
-/
private def residual_to_filling : NamedEquivalent PhysicalSources.residual.name Fold.residual.name := by
  let tail := CoherentNamed.add (CoherentNamed.neg Fold.correctedInterior) (CoherentNamed.Coherence.exact 0)
  have middle := coherentAdd_respects PhysicalSources.output quotientOutput tail tail area_windows
    (NamedEquivalent.refl _)
  have actual := coherentAdd_respects Links.balance.1.1 Links.balance.1.1
    (CoherentNamed.add PhysicalSources.output tail) (CoherentNamed.add quotientOutput tail)
    (NamedEquivalent.refl _) middle
  change NamedEquivalent PhysicalSources.residual.name Fold.residual.name at actual
  exact actual

/-- The original retained geometric filling balance has the actual physical curvature-area residual reading. -/
private def source_filling : NamedEquivalent Links.balance.output.name PhysicalSources.residual.name :=
  Fold.source_balance.trans residual_to_filling.symm

/-- The actual curvature residual retains the same independently scanned signed coefficient and canonical period.

The whole residual may have its independently proved zero integer, while
its frame and interior terms remain nonzero original operands. No new
source, period, filling, count or residual owner is constructed.
-/
private def curvature_residual_reading : NamedEquivalent PhysicalSources.residual.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (Filling.physicalSourceResidual Links.cached Links.observed Links.components Links.componentObserved : Canonical))
      canonicalFolds.1).name :=
  residual_to_filling.trans Fold.residual_reading

/-- The curvature residual comparison retains the complete new geometric transport and original filling controller. -/
private theorem curvature_residual_reading_original : curvature_residual_reading =
    residual_to_filling.trans Fold.residual_reading := rfl

end CurvatureResidual

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source.Descending

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Readings.Cuts.Pieces

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon
open Purelib.Geometry.Rational.Polygon.Turning (Realization Segment)
open Purelib.Geometry.Rational.Polygon.Turning.Realization renaming Sources → OriginalSources
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → SignedSources
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial (CellPrograms)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Vector (DependentVector)
open Reference.Curved.Corners.Scans.Radial
open Reference.Curved.Corners.Scans.Radial.Readings
open Reference.Seams.Links.Rows
open Reference.Seams.Links.Rows.Weights
open Reference.Seams.Links
open ReferenceHalves.Incidence
open QuotientTrace.Sources.Radial
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Data.List
open Purelib.Data.Vector.Basic (vectorOfFn_apply)

open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Arithmetic
open Reference.Seams.Links.Based.Boundary

namespace PhysicalWord

/-- Read the same retained shifted corner occurrence list of the original closed star. -/
private def word (vertex : Fin 6) : List (Corner Octahedron.owner) :=
  (Selected.Weighted.entryLists.get vertex).2

/-- The word is exactly the original closed link's target sequence, including its final retained first corner. -/
private theorem word_original (vertex : Fin 6) :
    word vertex = ((Octahedron.surface.links vertex).closedPath (Links.closed vertex)).targets :=
  Selected.Weighted.corner_entries vertex

/-- The original realization's bounded positions recover its complete retained corner sequence. -/
private theorem positions_corners {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    (original : Realization common.positive common.corner base entries) :
    original.positions.map (fun row => entries[row.val]'row.isLt) = entries :=
  (congrArg (List.map (fun row : Fin entries.length => entries[row.val]'row.isLt)) original.positions_eq).trans
    (OfFn.Basic.map_ofFn.trans (OfFn.Basic.ofFn_getElem entries))

/-- The old native programme word has precisely its original bounded native-head fold in corner order. -/
private theorem native_head_word {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    (original : Realization common.positive common.corner base entries) :
    RefinementProgram.outputSum (original.positions.map (fun row =>
      referenceProgram (selectedQuarter row) (entries[row.val]'row.isLt).position)) =
        Sum.sumList (entries.map Euler.heads) := by
  let programmes := fun row : Fin entries.length =>
    referenceProgram (selectedQuarter row) (entries[row.val]'row.isLt).position
  let heads := fun row : Fin entries.length => Euler.heads (entries[row.val]'row.isLt)
  have provenance : original.positions.map heads =
      (original.positions.map programmes).map (fun programme => programme.output) :=
    (Map.map_congr_left (fun row _ => Euler.heads_original (entries[row.val]'row.isLt))).trans
      (Map.map_map (fun programme : RefinementProgram => programme.output) programmes original.positions).symm
  have order : original.positions.map heads = entries.map Euler.heads :=
    (Map.map_map Euler.heads (fun row : Fin entries.length => entries[row.val]'row.isLt)
      original.positions).symm.trans (congrArg (List.map Euler.heads) (positions_corners original))
  exact (RefinementProgram.outputSum_eq_sumList _).trans
    ((congrArg Sum.sumList provenance.symm).trans (congrArg Sum.sumList order))

/-- The complete saved native output retains its actual original star word and original native head owners. -/
private theorem native_original (vertex : Fin 6) :
    ((Selected.Weighted.completed.get vertex).2.2.2.1.val) =
      Sum.sumList ((word vertex).map Euler.heads) :=
  (NativeWord.native_output vertex).trans
    ((native_head_word (Selected.banks.get vertex).2.1.val).trans
      (congrArg (fun entries => Sum.sumList (entries.map Euler.heads)) (word_original vertex).symm))

/-- Construct only the missing physical and complementary whole arithmetic folds in the same retained star order. -/
private def fold (vertex : Fin 6) : CoherentNamed × CoherentNamed :=
  (Sum.sumList ((word vertex).map SourceWords.unitHead),
    Sum.sumList ((word vertex).map SourceWords.Native.phaseHead))

/-- Retain both missing whole folds once, outside all later source-comparison callbacks. -/
private def folds := DependentVector.ofFn fold

/-- The complete two-head cache is the exact original arithmetic fold factory on the same retained word. -/
private theorem folds_original (vertex : Fin 6) : folds.get vertex = fold vertex :=
  DependentVector.ofFn_get _ vertex

/-- The physical whole retains all original unit-source heads with their chronological star multiplicities. -/
private theorem physical_original (vertex : Fin 6) : (folds.get vertex).1 =
    Sum.sumList ((word vertex).map SourceWords.unitHead) := congrArg Prod.fst (folds_original vertex)

/-- The complementary whole retains its original phase-half heads and the actual zero pole occurrence. -/
private theorem phase_original (vertex : Fin 6) : (folds.get vertex).2 =
    Sum.sumList ((word vertex).map SourceWords.Native.phaseHead) := congrArg Prod.snd (folds_original vertex)

/-- Genuine cut-source comparisons derive the complementary difference in each original closed-star occurrence word. -/
private def difference (vertex : Fin 6) : NamedEquivalent (folds.get vertex).2.name
    (CoherentNamed.add (folds.get vertex).1
      (CoherentNamed.neg ((Selected.Weighted.completed.get vertex).2.2.2.1.val))).name :=
  Sum.difference_ofObservations SourceWords.unitHead Euler.heads SourceWords.Native.phaseHead
    (fun corner first last phase firstOriginal lastOriginal phaseOriginal => by
      cases firstOriginal
      cases lastOriginal
      cases phaseOriginal
      exact SourceWords.Native.localDifference corner)
    (word vertex) (folds.get vertex).1 ((Selected.Weighted.completed.get vertex).2.2.2.1.val)
    (folds.get vertex).2 (physical_original vertex) (native_original vertex) (phase_original vertex)

/-- Retain each newly derived cut-word comparison once before later per-star or global callbacks. -/
private def differences := DependentVector.ofFn difference

/-- Every cached cut-word controller is the complete same derived factory result. -/
private theorem differences_original (vertex : Fin 6) : differences.get vertex = difference vertex :=
  DependentVector.ofFn_get _ vertex

/-- A genuine physical-minus-native comparison retains its nonzero complementary correction under sign transport. -/
private def negativeNative (native physical phase : CoherentNamed)
    (compared : NamedEquivalent phase.name (CoherentNamed.add physical (CoherentNamed.neg native)).name) :
    NamedEquivalent (CoherentNamed.neg native).name
      (CoherentNamed.add (CoherentNamed.neg physical) phase).name := by
  have changed := coherentAdd_respects (CoherentNamed.neg physical) (CoherentNamed.neg physical)
    phase (CoherentNamed.add physical (CoherentNamed.neg native)) (NamedEquivalent.refl _) compared
  have cancelled := coherentAdd_respects
    (CoherentNamed.add (CoherentNamed.neg physical) physical) (CoherentNamed.Coherence.exact 0)
    (CoherentNamed.neg native) (CoherentNamed.neg native)
    (Neg.coherentAdd_neg_left physical) (NamedEquivalent.refl _)
  exact (changed.trans (((Add.coherentAdd_assoc _ _ _).symm).trans
    (cancelled.trans (Add.coherentAdd_zero_left _)))).symm

/-- The original negative physical-cell output reads the whole physical corner word with its complementary correction.

The complete reversed cell bank and both independent native/unit source
banks are retained. The actual signed derivative/common-refinement laws
supply the native interpretation before this original paid word transport.
-/
private def negative (vertex : Fin 6) :
    NamedEquivalent ((Selected.banks.get vertex).2.2).folds.1.name
      (CoherentNamed.add (CoherentNamed.neg (folds.get vertex).1) (folds.get vertex).2).name :=
  (NativeWord.meaning vertex).trans
    (negativeNative ((Selected.Weighted.completed.get vertex).2.2.2.1.val)
      (folds.get vertex).1 (folds.get vertex).2 (differences.get vertex))

open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam (Filling)
open Reference.Seams.Links.Based.Star.Whole.Actual
open Purelib.Examples.Geometry.Sphere.QuotientTrace

/-- The filling's native head retains its exact original programme/head word at the actual star corner indices. -/
private theorem filling_native_original (vertex : Fin 6) : Matched.Fold.lastHead vertex =
    Sum.sumList ((word vertex).map Euler.heads) :=
  (Matched.Fold.lastHead_original vertex).trans
    (((Matched.weightedBanks.get vertex).2.2.2.1.property.trans (referenceOutput_original (corners vertex))).trans
      ((native_head_word (corners vertex)).trans
        (congrArg (fun entries => Sum.sumList (entries.map Euler.heads)) (word_original vertex).symm)))

/-- Both genuine source-index views read the exact same complete original head word, without reducing either bank. -/
private theorem last_head (vertex : Fin 6) : Matched.Fold.lastHead vertex =
    ((Selected.Weighted.completed.get vertex).2.2.2.1.val) :=
  (filling_native_original vertex).trans (native_original vertex).symm

/-- The same per-star physical/complementary comparison adopts the filling's exact original native operand. -/
private def filling_difference (vertex : Fin 6) : NamedEquivalent (folds.get vertex).2.name
    (CoherentNamed.add (folds.get vertex).1 (CoherentNamed.neg (Matched.Fold.lastHead vertex))).name :=
  Eq.ndrec (motive := fun native : CoherentNamed => NamedEquivalent (folds.get vertex).2.name
    (CoherentNamed.add (folds.get vertex).1 (CoherentNamed.neg native)).name)
    (differences.get vertex) (last_head vertex).symm

/-- Construct only the missing complete physical and complementary folds in the original interior-vertex order. -/
private def whole : CoherentNamed × CoherentNamed :=
  (Sum.sumList (Octahedron.surface.interiorVertices.map (fun vertex => (folds.get vertex).1)),
    Sum.sumList (Octahedron.surface.interiorVertices.map (fun vertex => (folds.get vertex).2)))

/-- The complete two-head whole retains the exact original vertex-major arithmetic construction. -/
private theorem whole_original : whole =
    (Sum.sumList (Octahedron.surface.interiorVertices.map (fun vertex => (folds.get vertex).1)),
      Sum.sumList (Octahedron.surface.interiorVertices.map (fun vertex => (folds.get vertex).2))) := rfl

/-- Ordered local cut-source comparisons derive the physical-minus-native correction without a period premise. -/
private def whole_difference : NamedEquivalent whole.2.name
    (CoherentNamed.add whole.1 (CoherentNamed.neg Matched.Fold.lastWhole)).name :=
  Sum.difference_ofObservations (fun vertex => (folds.get vertex).1) Matched.Fold.lastHead
    (fun vertex => (folds.get vertex).2)
    (fun vertex first last phase firstOriginal lastOriginal phaseOriginal => by
      cases firstOriginal
      cases lastOriginal
      cases phaseOriginal
      exact filling_difference vertex)
    Octahedron.surface.interiorVertices whole.1 Matched.Fold.lastWhole whole.2 rfl rfl rfl

/-- Retain the original positive-period source and both independently derived physical/complementary whole words. -/
private def filled := CoherentNamed.add Matched.Fold.firstWhole
  (CoherentNamed.add (CoherentNamed.neg whole.1) whole.2)

/-- Retain the derived signed-target comparison once for both original filled and interior source readers. -/
private def filled_target_meaning :
    NamedEquivalent (CoherentNamed.add Matched.Fold.firstWhole
      (CoherentNamed.neg Matched.Fold.lastWhole)).name filled.name :=
  coherentAdd_respects Matched.Fold.firstWhole Matched.Fold.firstWhole
    (CoherentNamed.neg Matched.Fold.lastWhole) (CoherentNamed.add (CoherentNamed.neg whole.1) whole.2)
    (NamedEquivalent.refl _) (negativeNative Matched.Fold.lastWhole whole.1 whole.2 whole_difference)

/-- The actual filled source has its genuine physical corner and complementary-phase interpretation.

The original whole star controllers, positive-period word and signed
native source are retained. The new cut-source comparison changes only
the original negative native operand; no correction is assigned zero.
-/
private def filled_meaning : NamedEquivalent Matched.Fold.interiorFolds.2.val.name filled.name :=
  Matched.Fold.filled_meaning.trans filled_target_meaning

/-- Keep the same independently observed canonical whole beside the derived physical filled-source word. -/
private def correction := CoherentNamed.add Matched.Fold.interiorFolds.1 (CoherentNamed.neg filled)

/-- The complete old canonical-minus-filled correction transports through only the derived physical source operand. -/
private def correction_meaning : NamedEquivalent Matched.Fold.correctedInterior.name correction.name :=
  coherentAdd_respects Matched.Fold.interiorFolds.1 Matched.Fold.interiorFolds.1
    (CoherentNamed.neg (CoherentNamed.add Matched.Fold.firstWhole (CoherentNamed.neg Matched.Fold.lastWhole)))
    (CoherentNamed.neg filled) (NamedEquivalent.refl _) (coherentNeg_respects _ _ filled_target_meaning)

/-- Retain the complete original boundary and nonlinear frame/gauge source beside the physical interior correction. -/
private def residual := Sum.sumList [Links.balance.1.1, quotientOutput, CoherentNamed.neg correction]

/-- Only the interior source operand changes in the original three-field filling residual. -/
private def residual_meaning : NamedEquivalent Matched.Fold.residual.name residual.name :=
  Matched.Fold.atResidualHeads Links.balance.1.1 quotientOutput Matched.Fold.correctedInterior correction
    Matched.Fold.residual residual Matched.Fold.residual_original rfl correction_meaning

/-- The original filling source balance has the derived physical corner/phase words and its full retained frame term. -/
private def source_balance : NamedEquivalent Links.balance.output.name residual.name :=
  Matched.Fold.source_balance.trans residual_meaning

/-- The physical-word residual keeps the same independently scanned signed coefficient and original period owner.

Canonical, filled, native, complementary and frame/gauge words retain
their distinct original observations. The scalar coefficient is the
original physicalSourceResidual; no projected rotation, equal total or
individual correction-zero premise enters this source interpretation.
-/
private def residual_reading : NamedEquivalent residual.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (Filling.physicalSourceResidual Links.cached Links.observed Links.components Links.componentObserved : Canonical))
      Realized.Canonical.canonicalFolds.1).name :=
  residual_meaning.symm.trans Matched.Fold.residual_reading

end PhysicalWord

end Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Readings.Cuts.Pieces

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Readings.ManifoldTangents

open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Space
open Purelib.Geometry.Plane.Point.Vector (scale transform)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Algebra.Quadratic (Pair)
open Reference.Curved.Curvature
open QuotientTrace

/-- The two radial entries retain their original whole-parameter formal tangent readings. -/
private theorem radial_jets (face : Fin 8) (time : Rational) :
    (Faces.faceDifferential ⟨face, 0⟩).tangent time = Sector.base (Cells.quadrant face) ∧
      (Faces.faceDifferential ⟨face, 2⟩).tangent time =
        -Sector.base (Purelib.Geometry.Plane.Quadrant.next (Cells.quadrant face)) := by
  constructor
  · change ((Faces.boundaryDifferentials.get (Cells.quadrant face)).get 0).tangent time = _
    rewrite [Faces.boundaryDifferentials_original]
    exact boundaries.radial_out_tangent _ (Curved.Corners.radials.get (Cells.quadrant face)).1 time
  · change ((Faces.boundaryDifferentials.get (Cells.quadrant face)).get 2).tangent time = _
    rewrite [Faces.boundaryDifferentials_original]
    exact boundaries.radial_in_tangent _ (Curved.Corners.radials.get (Cells.quadrant face)).2 time

/-- Both arc endpoint readings retain the same supplied original preparation differential. -/
private theorem arc_jets (face : Fin 8) :
    (Faces.faceDifferential ⟨face, 1⟩).tangent 0 =
        Sector.base (Cells.quadrant face) * (⟨0, 2⟩ : Canonical) ∧
      (Faces.faceDifferential ⟨face, 1⟩).tangent 1 =
        Sector.base (Cells.quadrant face) * (⟨-1, 0⟩ : Canonical) := by
  rewrite [Faces.arc_differential]
  exact ⟨boundaries.arc_tangent_initial _ (preparations.get (Cells.quadrant face)).differential,
    boundaries.arc_tangent_terminal _ (preparations.get (Cells.quadrant face)).differential⟩

/-- Both corner rays are the actual adjacent original face differentials at their correct closed endpoints.

The incoming velocity is negated only after its original terminal readback.
The retained radial and arc derivative banks, face index and cyclic previous
occurrence are unchanged.
-/
private theorem endpoint_jets (corner : Corner Octahedron.owner) :
    (Curved.Corners.lefts (Cells.quadrant corner.face)) corner.position =
        (Faces.faceDifferential corner).tangent 0 ∧
      (Curved.Corners.rights (Cells.quadrant corner.face)) corner.position =
        -(Faces.faceDifferential corner.previous).tangent 1 := by
  have original := Curved.Corners.actual_pair (Cells.quadrant corner.face) corner.position
  rewrite [original.1, original.2]
  cases corner with
  | mk face position =>
    have positions : position = 0 ∨ position = 1 ∨ position = 2 :=
      (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position
    rcases positions with rfl | rfl | rfl
    · constructor
      · exact (by change Sector.base (Cells.quadrant face) * 1 = _
                  rewrite [Basic.mul_one]; exact (radial_jets face 0).1.symm)
      · change Sector.base (Cells.quadrant face) * (⟨0, 1⟩ : Canonical) =
          -(Faces.faceDifferential ⟨face, 2⟩).tangent 1
        rewrite [(radial_jets face 1).2, Curved.next_base]
        apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.neg_re, Basic.neg_im] <;> ring1
    · constructor
      · exact (arc_jets face).1.symm
      · change Sector.base (Cells.quadrant face) * (⟨-1, 0⟩ : Canonical) =
          -(Faces.faceDifferential ⟨face, 0⟩).tangent 1
        rewrite [(radial_jets face 1).1]
        apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im,
          Basic.neg_re, Basic.neg_im] <;> ring1
    · constructor
      · change Sector.base (Cells.quadrant face) * (⟨0, -1⟩ : Canonical) =
          (Faces.faceDifferential ⟨face, 2⟩).tangent 0
        rewrite [(radial_jets face 0).2, Curved.next_base]
        apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im,
          Basic.neg_re, Basic.neg_im] <;> ring1
      · change Sector.base (Cells.quadrant face) * (⟨1, 0⟩ : Canonical) =
          -(Faces.faceDifferential ⟨face, 1⟩).tangent 1
        rewrite [(arc_jets face).2]
        apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im,
          Basic.neg_re, Basic.neg_im] <;> ring1

/-- The affine physical corner endpoints are separately positive-cleared images of the true adjacent face jets.

Only the two endpoints are identified. The whole curved tangent path and
its retained acceleration remain distinct from this affine connector.
-/
private theorem physical_endpoint_jets (corner : Corner Octahedron.owner) :
    (⟨(physical corner).1.x, (physical corner).1.y⟩ : Pair Rational 1) =
      Pair.scale (initialWeight corner) (framePair corner.face *
        ⟨((Faces.faceDifferential corner).tangent 0).re,
          ((Faces.faceDifferential corner).tangent 0).im⟩) ∧
    (⟨(physical corner).2.x, (physical corner).2.y⟩ : Pair Rational 1) =
      Pair.scale (terminalWeight corner) (framePair corner.face *
        ⟨(-(Faces.faceDifferential corner.previous).tangent 1).re,
          (-(Faces.faceDifferential corner.previous).tangent 1).im⟩) := by
  have original := physical_pair_scales corner
  rewrite [(endpoint_jets corner).1, (endpoint_jets corner).2] at original
  exact original

/-- The saved unit source expression is built from the actual framed outgoing and negative incoming tangent jets.

Both independent positive endpoint weights remain in the original affine
expression. The original programme, head, observation and clearance are
not rebuilt or replaced by a curved-side source.
-/
private theorem unit_expression_jets (corner : Corner Octahedron.owner) :
    UnitSources.expression corner =
      Line.turningExpression
        ⟨(Pair.scale (initialWeight corner) (framePair corner.face *
          ⟨((Faces.faceDifferential corner).tangent 0).re,
            ((Faces.faceDifferential corner).tangent 0).im⟩)).re,
          (Pair.scale (initialWeight corner) (framePair corner.face *
            ⟨((Faces.faceDifferential corner).tangent 0).re,
              ((Faces.faceDifferential corner).tangent 0).im⟩)).im⟩
        ⟨(Pair.scale (terminalWeight corner) (framePair corner.face *
          ⟨(-(Faces.faceDifferential corner.previous).tangent 1).re,
            (-(Faces.faceDifferential corner.previous).tangent 1).im⟩)).re,
          (Pair.scale (terminalWeight corner) (framePair corner.face *
            ⟨(-(Faces.faceDifferential corner.previous).tangent 1).re,
              (-(Faces.faceDifferential corner.previous).tangent 1).im⟩)).im⟩ 1 0 1 := by
  exact (UnitSources.expression_original corner).trans
    (congrArg₂ (fun first last : Pair Rational 1 =>
      Line.turningExpression ⟨first.re, first.im⟩ ⟨last.re, last.im⟩ 1 0 1)
      (physical_endpoint_jets corner).1 (physical_endpoint_jets corner).2)

/-- The original ordinary velocity preparation reads the same actual manifold arc tangent at every parameter. -/
private theorem arc_point (face : Fin 8) (time : Rational) :
    (Ordinary.curves (Cells.quadrant face)).point time =
      (Faces.faceDifferential ⟨face, 1⟩).tangent time := by
  rewrite [Ordinary.point_original, Faces.arc_differential]
  rfl

/-- Every saved arc tangent curve is zero-free on its original whole rational domain. -/
private theorem arc_nonzero (face : Fin 8) (time : Rational) :
    (Faces.faceDifferential ⟨face, 1⟩).tangent time ≠ 0 := by
  rewrite [← arc_point]
  exact Ordinary.nonzero (Cells.quadrant face) time

/-- The genuine arc velocity has positive ambient quadrance in its original primary or opposite sphere chart.

The retained chart partials induce the same positive metric at the actual
boundary point. Thus the original zero-free formal velocity remains
zero-free after its actual manifold pushforward, without an affine
corner-path or chart-inverse identification.
-/
private theorem arc_ambient_positive (face : Fin 8) (time : Rational) :
    0 < (Face.Chart.coordinates
      (Cells.tangent face (Cells.boundaryPoint boundaries ⟨face, 1⟩ time) 0)
      (Cells.tangent face (Cells.boundaryPoint boundaries ⟨face, 1⟩ time) 1)
      (⟨((Faces.faceDifferential ⟨face, 1⟩).tangent time).re,
        ((Faces.faceDifferential ⟨face, 1⟩).tangent time).im⟩ : Point Rational)).quadrance := by
  let point := Cells.boundaryPoint boundaries ⟨face, 1⟩ time
  let velocity : Point Rational := ⟨((Faces.faceDifferential ⟨face, 1⟩).tangent time).re,
    ((Faces.faceDifferential ⟨face, 1⟩).tangent time).im⟩
  have nonzero : velocity ≠ ⟨0, 0⟩ := by
    intro zero
    have tangentZero := congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) zero
    exact arc_nonzero face time tangentZero
  have positive := (Cells.metric.formAt point).quadrance_pos
    (Purelib.Geometry.Space.Sphere.Stereographic.metric_admitted point).2 velocity nonzero
  rewrite [Faces.face_metric] at positive
  exact positive.trans_eq (Face.Chart.gram_quadrance _ _ velocity)

/-- The actual angular kernel is positive, while the saved physical connection retains its opposite sign. -/
private theorem arc_signs (face : Fin 8) (time : Rational) :
    0 < 2 / (1 + time ^ 2) ∧
      Faces.connectionValue ⟨face, 1⟩ time = -(2 / (1 + time ^ 2)) := by
  constructor
  · exact Fraction.Order.Field.div_pos_direct (by decide)
      (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
        (Arithmetic.sq_nonneg_direct time))
  · exact Faces.arc_value face time

/-- The true arc tangent and its saved acceleration cancel the original physical connection coefficient.

The positive angular kernel and negative connection kernel are separately
read from the saved acceleration preparation and original scaled form.
Their local cancellation does not erase a chart-transition or frame-gauge
source on an overlap.
-/
public theorem arc_geodesic_coefficient (face : Fin 8) (time : Rational) :
    Turn.Differential.eta
      (⟨((Faces.faceDifferential ⟨face, 1⟩).tangent time).re,
        ((Faces.faceDifferential ⟨face, 1⟩).tangent time).im⟩ : Pair Rational 1)
      ⟨((Ordinary.differentials.get (Cells.quadrant face)).tangent time).re,
        ((Ordinary.differentials.get (Cells.quadrant face)).tangent time).im⟩ +
      Faces.connectionValue ⟨face, 1⟩ time = 0 := by
  have angular := Ordinary.curve_eta (Sector.base (Cells.quadrant face))
    (Sector.Boundaries.base_nonzero (Cells.quadrant face))
    (boundaries.arc_curve (Cells.quadrant face)) (preparations.get (Cells.quadrant face)).differential
    (Ordinary.curves_original (Cells.quadrant face)) (Ordinary.differentials.get (Cells.quadrant face)) time
  rewrite [arc_point] at angular
  rewrite [angular, Faces.arc_value]
  ring1

/-- Every retained circle-window programme admits the negative true connection along its original nonlinear window.

The same twelve programmes, heads and observations remain unchanged. The
formal velocity coefficient, actual connection form and signed window
jet derive the admission; no source or period equality is an input.
-/
private theorem arc_connection_admitted (face : Fin 8) (slot : Fin 3) :
    (Surface.Programs.targetProgram (Cells.quadrant face, slot)).Admits (fun time =>
      (⟨-(Faces.connectionValue ⟨face, 1⟩ (Windows.map slot time)), 0⟩ : Canonical) *
        (⟨Windows.tangent slot time, 0⟩ : Canonical)) := by
  apply (Ordinary.admitted (Cells.quadrant face) slot).congr
  intro time lower upper
  rewrite [Ordinary.coefficient, Faces.arc_value]
  apply congrArg (fun value : Canonical => value * (⟨Windows.tangent slot time, 0⟩ : Canonical))
  apply Canonical.ext <;> simp only [-eq_self, -iff_self] <;> ring1

end Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Readings.ManifoldTangents

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Readings.ManifoldTangents

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Arithmetic
open Reference.Curved.Curvature
open QuotientTrace
open Ordinary.Incidence
open Cuts.Pieces
open Reference.Seams.Links.Rows.Weights

/-- The actual tangent row retains the same three original circle-window programme owners in their source order. -/
private theorem tangent_program_word (quarter : Quadrant) :
    Phase.Readings.words quarter =
      (Surface.Programs.targetRows quarter).map Surface.Programs.targetProgram := by
  have source := vectorOfFn_apply (fun quarter : Quadrant => List.ofFn (Phase.Source.program quarter)) quarter
  have slots := OfFn.Basic.ofFn_congr (Ordinary.Incidence.program_original quarter)
  apply source.trans (slots.trans ?_)
  dsimp only [Surface.Programs.targetRows]
  rewrite [vectorOfFn_apply]
  rfl

/-- The saved tangent output and the original curvature-boundary row have exactly the same programme-head word. -/
private theorem tangent_head_word (quarter : Quadrant) :
    Ordinary.Incidence.ordinary quarter =
      Sum.sumList ((Surface.Programs.targetRows quarter).map Surface.Programs.targetHead) :=
  (Ordinary.Incidence.ordinary_original quarter).trans
    ((congrArg RefinementProgram.outputSum (tangent_program_word quarter)).trans
      ((RefinementProgram.outputSum_eq_sumList _).trans
        (Surface.Programs.headWord Surface.Programs.targetProgram (fun program => program.output)
          Surface.Programs.targetHead Surface.Programs.targetHead_original
          (Surface.Programs.targetRows quarter)).symm))

/-- A retained singleton tangent row adopts that same original three-window head word through its true zero tail. -/
private def tangent_row (quarter : Quadrant) :
    Sum.OutputComparison ((Surface.Programs.groupRows quarter).map Ordinary.Incidence.ordinary)
      ((Surface.Programs.targetRows quarter).map Surface.Programs.targetHead) := by
  let original := Ordinary.Incidence.ordinary quarter
  let before := CoherentNamed.add original (CoherentNamed.Coherence.exact 0)
  refine ⟨before, original, ⟨Add.coherentAdd_zero_right original, ?_, tangent_head_word quarter⟩⟩
  dsimp only [Surface.Programs.groupRows]
  rewrite [vectorOfFn_apply]
  rfl

/-- Retain each four-quarter grouping controller once before the original eight-face callbacks. -/
private def tangent_rows := DependentVector.ofFn tangent_row

/-- Every cached tangent row retains its exact original head-word transport. -/
private theorem tangent_rows_original (quarter : Quadrant) : tangent_rows.get quarter = tangent_row quarter :=
  DependentVector.ofFn_get _ quarter

/-- The actual tangent whole keeps both original chart hemispheres and every chronological window multiplicity. -/
private theorem tangent_whole_word : Total.ordinaryWhole = Sum.sumList
    ((Surface.Programs.occurrences.flatMap (fun quarter => Surface.Programs.groupRows quarter)).map
      Ordinary.Incidence.ordinary) := by
  rfl

/-- The old doubled boundary whole retains the same twenty-four original programme occurrences. -/
private theorem boundary_whole_word : Surface.Programs.doubledCircle = Sum.sumList
    ((Surface.Programs.occurrences.flatMap (fun quarter => Surface.Programs.targetRows quarter)).map
      Surface.Programs.targetHead) := by
  have original := Surface.Programs.doubledCircle_original
  rewrite [Cells.Integral.Surface.cells_faces] at original
  exact original

/-- The original ordered engine joins the actual tangent rows to the same retained curvature-boundary word. -/
private def tangent_grouped := Sum.flatMap_ofObservations Surface.Programs.groupRows Surface.Programs.targetRows
  Ordinary.Incidence.ordinary Surface.Programs.targetHead tangent_rows Surface.Programs.occurrences
  Total.ordinaryWhole Surface.Programs.doubledCircle tangent_whole_word boundary_whole_word

/-- The actual tangent and boundary source operands retain their complete original whole owners. -/
private theorem tangent_grouped_original : tangent_grouped.1 = Total.ordinaryWhole ∧
    tangent_grouped.2.1 = Surface.Programs.doubledCircle :=
  Sum.flatMap_ofObservations_original Surface.Programs.groupRows Surface.Programs.targetRows
    Ordinary.Incidence.ordinary Surface.Programs.targetHead tangent_rows Surface.Programs.occurrences
    Total.ordinaryWhole Surface.Programs.doubledCircle tangent_whole_word boundary_whole_word

/-- True programme/head provenance gives the tangent whole its original paid boundary-source meaning. -/
private def tangent_boundary : NamedEquivalent Total.ordinaryWhole.name
    Surface.Programs.doubledCircle.name := by
  have original := tangent_grouped.2.2.val
  have first := tangent_grouped_original.1
  have last := tangent_grouped_original.2
  let before := Eq.ndrec (motive := fun value : CoherentNamed =>
    NamedEquivalent value.name tangent_grouped.2.1.name) original first
  exact Eq.ndrec (motive := fun value : CoherentNamed =>
    NamedEquivalent Total.ordinaryWhole.name value.name) before last

/-- The actual angular tangent source compares with the same physical curvature output through original local models.

The retained sixteen-area/twenty-four-window programme construction supplies
the comparison. No winding, endpoint integer, period or desired global
curvature relation is supplied to this attachment.
-/
private def tangent_curvature : NamedEquivalent Total.ordinaryWhole.name Surface.output.name :=
  tangent_boundary.trans (Surface.Programs.reading.symm.trans Surface.Programs.grouped_reading.symm)

/-- The varying quotient/frame source cancels the actual tangent word through their retained geometric controllers.

Both nonzero words remain operands. The local arc connection/acceleration
readings and identical chronological programme owners give their source
interpretation; no individual frame term or whole residual is set zero.
-/
private def gauge_tangent_cancel : NamedEquivalent
    (CoherentNamed.add quotientOutput Total.ordinaryWhole).name
      (CoherentNamed.Coherence.exact 0).name :=
  (coherentAdd_respects quotientOutput (CoherentNamed.neg Surface.output)
    Total.ordinaryWhole Surface.output Surface.quotient_meaning tangent_curvature).trans
      (Neg.coherentAdd_neg_left Surface.output)

/-- The source row keeps the original singleton bounded star index. -/
private def starRows : VectorData (List (Fin 6)) 6 := vectorOfFn fun vertex => [vertex]

/-- Every singleton-index table retains its complete original factory value. -/
private theorem starRows_original : starRows = vectorOfFn (fun vertex : Fin 6 => [vertex]) := rfl

/-- The target row reads the complete original unshifted checked corner order at the same star. -/
private def cornerRows : VectorData (List (Corner Octahedron.owner)) 6 :=
  vectorOfFn fun vertex => (Octahedron.orders vertex).corners

/-- The corner table projects the same complete original checked order at every star. -/
private theorem cornerRows_original : cornerRows =
    vectorOfFn (fun vertex : Fin 6 => (Octahedron.orders vertex).corners) := rfl

/-- Every original singleton star row preserves the occurrence word literally. -/
private theorem star_word : ∀ word : List (Fin 6), word.flatMap (fun vertex => starRows vertex) = word
  | [] => rfl
  | vertex :: remaining => by
      change starRows vertex ++ remaining.flatMap (fun vertex => starRows vertex) = _
      dsimp only [starRows]
      rewrite [vectorOfFn_apply]
      exact congrArg (List.cons vertex) (star_word remaining)

/-- The original sphere has exactly its six retained interior stars and no omitted vertex occurrence. -/
private theorem interior_word : Octahedron.surface.interiorVertices = List.ofFn (fun vertex : Fin 6 => vertex) := by
  decide

/-- The unshifted corner rows recover the original vertex enumeration in its exact retained order. -/
private theorem corner_word :
    Octahedron.surface.interiorVertices.flatMap (fun vertex => cornerRows vertex) = Reference.enumeration.vertices :=
  (Flatten.flatMap_congr_direct cornerRows (fun vertex => (Octahedron.orders vertex).corners)
    Octahedron.surface.interiorVertices (fun vertex _ => vectorOfFn_apply _ vertex)).trans
      ((congrArg (fun word : List (Fin 6) => word.flatMap fun vertex => (Octahedron.orders vertex).corners)
        interior_word).trans Reference.enumeration.vertices_eq.symm)

/-- A closed star's shifted source word differs only by its genuine cyclic first-corner transport.

Both retained source folds and their original corner occurrences remain
operands. The exact original closed-path and first-cons-tail equations
supply the transport; no period or source-balance comparison is assumed.
-/
private def cyclic_word (read : Corner Octahedron.owner → CoherentNamed) (vertex : Fin 6) :
    NamedEquivalent (Sum.sumList ((PhysicalWord.word vertex).map read)).name
      (Sum.sumList ((cornerRows vertex).map read)).name := by
  let first := (Octahedron.surface.links vertex).first
  let tail := (Octahedron.orders vertex).corners.tail
  let tailHead := Sum.sumList (tail.map read)
  let firstHead := CoherentNamed.add (read first) (CoherentNamed.Coherence.exact 0)
  have source := (PhysicalWord.word_original vertex).trans
    ((Octahedron.surface.links vertex).closedPath_targets (Links.closed vertex))
  have target : cornerRows vertex = [first] ++ tail := by
    dsimp only [cornerRows]
    rewrite [vectorOfFn_apply]
    exact (Octahedron.surface.links vertex).corners_eq_first_cons_tail
  exact Sum.cyclic_ofObservations read tail [first] tailHead firstHead
    (Sum.sumList ((PhysicalWord.word vertex).map read)) (Sum.sumList ((cornerRows vertex).map read)) rfl rfl
    (congrArg (fun word : List (Corner Octahedron.owner) => Sum.sumList (word.map read)) source)
    (congrArg (fun word : List (Corner Octahedron.owner) => Sum.sumList (word.map read)) target)

/-- The same retained complementary star head adopts its original unshifted corner word. -/
private def complementary_row (vertex : Fin 6) :
    Sum.OutputComparison ((starRows vertex).map (fun vertex => (PhysicalWord.folds.get vertex).2))
      ((cornerRows vertex).map SourceWords.Native.phaseHead) := by
  let original := (PhysicalWord.folds.get vertex).2
  let last := Sum.sumList ((cornerRows vertex).map SourceWords.Native.phaseHead)
  have shifted : NamedEquivalent original.name last.name :=
    Eq.ndrec (motive := fun first : CoherentNamed => NamedEquivalent first.name last.name)
      (cyclic_word SourceWords.Native.phaseHead vertex) (PhysicalWord.phase_original vertex).symm
  refine ⟨CoherentNamed.add original (CoherentNamed.Coherence.exact 0), last,
    ⟨(Add.coherentAdd_zero_right original).trans shifted, ?_, rfl⟩⟩
  dsimp only [starRows]
  rewrite [vectorOfFn_apply]
  rfl

/-- Retain the six derived cyclic controllers once before whole-word source callbacks. -/
private def complementary_rows := DependentVector.ofFn complementary_row

/-- Every cached cyclic comparison retains the same complete original factory result. -/
private theorem complementary_rows_original (vertex : Fin 6) :
    complementary_rows.get vertex = complementary_row vertex := DependentVector.ofFn_get _ vertex

/-- Retain only the missing unshifted arithmetic whole of the same original complementary source heads. -/
private def complementaryVertices := Sum.sumList (Reference.enumeration.vertices.map SourceWords.Native.phaseHead)

/-- The shifted whole preserves the same original retained star-head folds in the singleton source word. -/
private theorem complementary_whole_word : PhysicalWord.whole.2 = Sum.sumList
    ((Octahedron.surface.interiorVertices.flatMap (fun vertex => starRows vertex)).map
      (fun vertex => (PhysicalWord.folds.get vertex).2)) :=
  (congrArg Prod.snd PhysicalWord.whole_original).trans
    (congrArg (fun word => Sum.sumList (word.map (fun vertex => (PhysicalWord.folds.get vertex).2)))
      (star_word Octahedron.surface.interiorVertices).symm)

/-- The unshifted whole uses the exact same complete original corner enumeration. -/
private theorem complementary_vertices_word : complementaryVertices = Sum.sumList
    ((Octahedron.surface.interiorVertices.flatMap (fun vertex => cornerRows vertex)).map
      SourceWords.Native.phaseHead) :=
  congrArg (fun word : List (Corner Octahedron.owner) =>
    Sum.sumList (word.map SourceWords.Native.phaseHead)) corner_word.symm

/-- The original ordered source engine consumes the actual six cyclic source-word controllers. -/
private def complementary_grouped := Sum.flatMap_ofObservations starRows cornerRows
  (fun vertex => (PhysicalWord.folds.get vertex).2) SourceWords.Native.phaseHead complementary_rows
  Octahedron.surface.interiorVertices PhysicalWord.whole.2 complementaryVertices
  complementary_whole_word complementary_vertices_word

/-- Both complementary whole operands remain the supplied original shifted and unshifted source folds. -/
private theorem complementary_grouped_original : complementary_grouped.1 = PhysicalWord.whole.2 ∧
    complementary_grouped.2.1 = complementaryVertices :=
  Sum.flatMap_ofObservations_original starRows cornerRows
    (fun vertex => (PhysicalWord.folds.get vertex).2) SourceWords.Native.phaseHead complementary_rows
    Octahedron.surface.interiorVertices PhysicalWord.whole.2 complementaryVertices
    complementary_whole_word complementary_vertices_word

/-- The shifted filling source adopts its original unshifted complementary word through the paid cyclic controllers. -/
private def complementary_ordered : NamedEquivalent PhysicalWord.whole.2.name complementaryVertices.name := by
  have original := complementary_grouped.2.2.val
  let before := Eq.ndrec (motive := fun value : CoherentNamed =>
    NamedEquivalent value.name complementary_grouped.2.1.name) original complementary_grouped_original.1
  exact Eq.ndrec (motive := fun value : CoherentNamed =>
    NamedEquivalent PhysicalWord.whole.2.name value.name)
      before complementary_grouped_original.2

/-- Genuine per-corner admissions retain physical-minus-native in the original unshifted vertex word. -/
private def complementary_vertex_difference : NamedEquivalent complementaryVertices.name
    (CoherentNamed.add SourceWords.unitVertices (CoherentNamed.neg Euler.folds.1)).name :=
  Sum.difference_ofObservations SourceWords.unitHead Euler.heads SourceWords.Native.phaseHead
    (fun corner first last phase firstOriginal lastOriginal phaseOriginal => by
      cases firstOriginal
      cases lastOriginal
      cases phaseOriginal
      exact SourceWords.Native.localDifference corner)
    Reference.enumeration.vertices SourceWords.unitVertices Euler.folds.1 complementaryVertices rfl rfl rfl

/-- Existing genuine corner-source orderings carry the complementary correction into its same original face word. -/
private def complementary_faces : NamedEquivalent complementaryVertices.name SourceWords.Native.phaseFaces.name :=
  complementary_vertex_difference.trans
    ((coherentAdd_respects SourceWords.unitVertices SourceWords.unitFaces
      (CoherentNamed.neg Euler.folds.1) (CoherentNamed.neg SourceWords.Native.nativeFaces) SourceWords.ordered
      (coherentNeg_respects _ _ (Total.referenceReordered.trans
        SourceWords.Native.nativeReordered.symm))).trans SourceWords.Native.difference.symm)

/-- The true filling complementary word reads the actual retained tangent-window word without period calibration. -/
private def complementary_tangent : NamedEquivalent PhysicalWord.whole.2.name
    Total.ordinaryWhole.name :=
  complementary_ordered.trans (complementary_faces.trans SourceWords.Native.ordinaryMeaning)

/-- The original frame word cancels the true complementary filling word through its geometric tangent interpretation. -/
private def gauge_complementary_cancel : NamedEquivalent
    (CoherentNamed.add quotientOutput PhysicalWord.whole.2).name (CoherentNamed.Coherence.exact 0).name :=
  (coherentAdd_respects quotientOutput quotientOutput PhysicalWord.whole.2
    Total.ordinaryWhole (NamedEquivalent.refl _) complementary_tangent).trans gauge_tangent_cancel

open Reference.Seams.Links.Based.Star.Whole.Actual
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam (Filling)
open QuotientTrace.Sources.Radial.Realized.Canonical

/-- Retain the complete original source residual with its derived actual tangent-source interpretation.

The physical corner whole and original positive-period/canonical owners
remain distinct. The complementary word is replaced only through the
genuine shifted-word, native-cut and actual tangent-window controllers;
the varying quotient/frame word remains an explicit independent operand.
-/
private def tangentResidual := Sum.sumList [Links.balance.1.1, quotientOutput,
  CoherentNamed.neg (CoherentNamed.add Matched.Fold.interiorFolds.1
    (CoherentNamed.neg (CoherentNamed.add Matched.Fold.firstWhole
      (CoherentNamed.add (CoherentNamed.neg PhysicalWord.whole.1) Total.ordinaryWhole))))]

/-- The same original filling controller adopts the actual tangent word through its retained complementary source.

No closed winding, endpoint observation, period calibration or desired
curvature equality is used. The entire canonical-minus-filled correction
is transported, retaining its original boundary and frame/gauge operands.
-/
private def residual_tangent_meaning : NamedEquivalent Matched.Fold.residual.name tangentResidual.name := by
  let filled := CoherentNamed.add Matched.Fold.firstWhole
    (CoherentNamed.add (CoherentNamed.neg PhysicalWord.whole.1) Total.ordinaryWhole)
  let correction := CoherentNamed.add Matched.Fold.interiorFolds.1 (CoherentNamed.neg filled)
  have filledMeaning : NamedEquivalent PhysicalWord.filled.name filled.name :=
    coherentAdd_respects Matched.Fold.firstWhole Matched.Fold.firstWhole
      (CoherentNamed.add (CoherentNamed.neg PhysicalWord.whole.1) PhysicalWord.whole.2)
      (CoherentNamed.add (CoherentNamed.neg PhysicalWord.whole.1) Total.ordinaryWhole)
      (NamedEquivalent.refl _) (coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _) complementary_tangent)
  have correctionMeaning : NamedEquivalent Matched.Fold.correctedInterior.name correction.name :=
    PhysicalWord.correction_meaning.trans
      (coherentAdd_respects Matched.Fold.interiorFolds.1 Matched.Fold.interiorFolds.1
        (CoherentNamed.neg PhysicalWord.filled) (CoherentNamed.neg filled)
        (NamedEquivalent.refl _) (coherentNeg_respects _ _ filledMeaning))
  exact Matched.Fold.atResidualHeads Links.balance.1.1 quotientOutput Matched.Fold.correctedInterior correction
    Matched.Fold.residual tangentResidual Matched.Fold.residual_original rfl correctionMeaning

/-- The actual retained filling balance reads the complete tangent/physical-corner residual with its original signs. -/
private def tangent_source_balance : NamedEquivalent Links.balance.output.name tangentResidual.name :=
  Matched.Fold.source_balance.trans residual_tangent_meaning

/-- The tangent-source residual keeps the exact independently scanned full residual coefficient and canonical period.

Only genuine source-word controllers change the interpretation. Original
whole paths, crossings, endpoint anchors and every phase/frame correction
remain retained; no endpoint jet supplies a closed winding or a zero
residual coefficient.
-/
private def tangent_residual_reading : NamedEquivalent tangentResidual.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (Filling.physicalSourceResidual Links.cached Links.observed Links.components Links.componentObserved : Canonical))
      canonicalFolds.1).name := residual_tangent_meaning.symm.trans Matched.Fold.residual_reading

end Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Readings.ManifoldTangents

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Reference.Seams.CutMaps.Source

/-- Every original closed cap image lies in the true nonlinear chart overlap, including its collapsed sides. -/
private theorem cap_overlap (quarter : Quadrant) (point : Canonical) (inside : Box.unit.Contains point) :
    Transition.Overlap ((capMaps quarter).eval ⟨point.re, point.im⟩) := by
  have contained : Cap.Contains quarter ((capMaps quarter).eval ⟨point.re, point.im⟩) := by
    rewrite [cap_original]
    exact Cap.Map.contains (preparations.get quarter) ⟨point.re, point.im⟩
      inside.1 inside.2.1 inside.2.2.1 inside.2.2.2
  apply Transition.overlap_of_ne_zero
  intro zero
  have bound := contained.2
  rewrite [zero] at bound
  have origin : Quadrant.unrotate quarter (⟨0, 0⟩ : Point Rational) = ⟨0, 0⟩ :=
    (by decide : ∀ index : Quadrant, Quadrant.unrotate index (⟨0, 0⟩ : Point Rational) = ⟨0, 0⟩) quarter
  rewrite [origin] at bound
  exact (by decide : ¬ (1 : Rational) ≤ 0) bound

/-- Read the actual original transition jet at the same retained cap image and its genuine overlap. -/
private def capTransition (quarter : Quadrant) (point : Canonical) (inside : Box.unit.Contains point) :=
  Transition.differential ((capMaps quarter).eval ⟨point.re, point.im⟩) (cap_overlap quarter point inside)

/-- The retained constructed metric expressions supply their numeric chain at the same admitted cap image. -/
private def capNominalValues (quarter : Quadrant) (point : Canonical) (inside : Box.unit.Contains point) :=
  Curvature.Values.ofExpressions (Nominal.prepare Transition.pullback.source Nominal.factor).connection
    ((capMaps quarter).eval ⟨point.re, point.im⟩)
    (Transition.pullback.source_admitted (capTransition quarter point inside) (metric_admitted _))

/-- The original transition factor reads a positive density at every same original cap image. -/
private theorem cap_nominal_positive (quarter : Quadrant) (point : Canonical) (inside : Box.unit.Contains point) :
    0 < Transition.sourceDensity.eval (Point.environment ((capMaps quarter).eval ⟨point.re, point.im⟩)) := by
  have original : Transition.sourceDensity.eval (Point.environment ((capMaps quarter).eval ⟨point.re, point.im⟩)) =
      density.eval (Point.environment ((capMaps quarter).eval ⟨point.re, point.im⟩)) :=
    Transition.sourceDensity_value (capTransition quarter point inside) (cap_overlap quarter point inside)
  rewrite [original]
  exact density_positive _

/-- The distinct constructed overlap metric certifies the same cap bank and original observations.

Actual transition identities and both original curvature chains transport
only the curvature meaning. The original cap map, signed Jacobian,
programs, heads, residual scale and all completed comparisons stay fixed;
the nonzero chart/frame correction is a separate retained source word.
-/
private def capNominalSources := Scaled.Sources.of_metric_identities
    (fun _ : Quadrant => (Nominal.prepare Transition.pullback.source Nominal.factor).scaled)
    (fun _ => Transition.source_xx_identity.symm) (fun _ => Transition.source_xy_identity.symm)
    (fun _ => Transition.source_yy_identity.symm)
    (fun _ _ _ => metric_admitted _)
    (fun quarter point inside => Transition.pullback.source_admitted
      (capTransition quarter point inside) (metric_admitted _))
    (fun _ _ _ => values _) capNominalValues
    (fun _ _ _ => density_defined _)
    (fun quarter point inside => Transition.sourceDensity_defined _ (cap_overlap quarter point inside))
    (fun _ _ _ => density_positive _) cap_nominal_positive capSources

/-- Curvature reinterpretation retains the complete original cap comparison-bank pointer. -/
private theorem cap_nominal_bank : capNominalSources.bank = capSources.bank := by
  apply Scaled.Sources.of_metric_identities_bank

/-- Every original cap occurrence retains the same complete completed comparison controller at its original index. -/
private theorem cap_nominal_controller (quarter : Quadrant) :
    capNominalSources.bank.get quarter = capBank.get quarter :=
  congrArg (fun bank => bank.get quarter) (cap_nominal_bank.trans cap_bank_original)

/-- Every cap retains its same ordered area and physical-side observation heads. -/
private theorem cap_nominal_heads (quarter : Quadrant) :
    (capNominalSources.bank.get quarter).area = capAreaOutputs.get quarter ∧
      (capNominalSources.bank.get quarter).sides = capSideOutputs.get quarter := by
  rewrite [cap_nominal_controller]
  exact ⟨(Family.SourceComparison.area_eq _).trans (cap_area_original quarter).symm,
    (Family.SourceComparison.sides_eq _).trans (cap_sides_original quarter).symm⟩

/-- Each original signed cap program retains its actual nominal overlap-curvature samples and residual payment. -/
private theorem cap_nominal_integrates (quarter : Quadrant) : Family.Integrates capFamily
    (fun point => -(Nominal.prepare Transition.pullback.source Nominal.factor).scaled.curvatureCoefficient.eval
      (Point.environment ((capMaps quarter).eval ⟨point.re, point.im⟩)) *
        (capPartials.get quarter).determinant.eval
          (fun component => if component.val = 0 then point.re else point.im))
    64 (capAreas.get quarter) := capNominalSources.integrates quarter

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Plane.Point.RationalMap (ThirdDerivatives)

/-- Construct the opposite-chart view of the selected original cap map. -/
private def capChartMaps (quarter : Quadrant) := Transition.map.compose (capMaps quarter)

/-- Construct the formal jet of the selected original opposite-cap map. -/
private def capChartPartials (quarter : Quadrant) :=
  RationalMap.Expressions.ofMap (capChartMaps quarter)

/-- Construct third derivatives from the supplied original transition expressions. -/
private def capChartThird (expressions : RationalMap.Expressions Transition.map) :=
  ThirdDerivatives.ofExpressions expressions

/-- Every opposite-cap view retains its same original maps and complete genuine factory chain. -/
private theorem cap_chart_original (quarter : Quadrant) :
    capChartMaps quarter = Transition.map.compose (capMaps quarter) ∧
      capChartPartials quarter = RationalMap.Expressions.ofMap (capChartMaps quarter) ∧
        capChartThird Transition.expressions = ThirdDerivatives.ofExpressions Transition.expressions :=
  ⟨rfl, rfl, rfl⟩

/-- The retained opposite-chart map reads the true transition at the same original closed-cap image. -/
private theorem cap_chart_image (quarter : Quadrant) (point : Canonical) (inside : Box.unit.Contains point) :
    (capChartMaps quarter).eval ⟨point.re, point.im⟩ =
      Transition.map.eval ((capMaps quarter).eval ⟨point.re, point.im⟩) := by
  rewrite [(cap_chart_original quarter).1]
  exact RationalMap.compose_eval _ _ _ (FormSources.cap_defined quarter _)
    (Transition.map_defined _ (cap_overlap quarter point inside))

/-- The same retained opposite-cap composite is defined on the whole original closed unit box. -/
private theorem cap_chart_defined (quarter : Quadrant) (point : Canonical) (inside : Box.unit.Contains point) :
    (capChartMaps quarter).Defined ⟨point.re, point.im⟩ := by
  rewrite [(cap_chart_original quarter).1]
  exact RationalMap.compose_defined _ _ _ (FormSources.cap_defined quarter _)
    (Transition.map_defined _ (cap_overlap quarter point inside))

/-- The true whole composite image agrees with the same original chart differential's retained image. -/
private theorem cap_chart_data_image (quarter : Quadrant) (point : Canonical) (inside : Box.unit.Contains point) :
    (capChartMaps quarter).eval ⟨point.re, point.im⟩ = (capTransition quarter point inside).image :=
  (cap_chart_image quarter point inside).trans (capTransition quarter point inside).image_eq.symm

/-- Both retained formal jet banks read the genuine full Jacobian product above the possibly collapsed cap map. -/
private theorem cap_chart_jacobian (quarter : Quadrant) (point : Canonical) (inside : Box.unit.Contains point) :
    Matrix.RationalFunctions.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational))
      (capChartPartials quarter).jacobian =
    Matrix.mul (capTransition quarter point inside).jacobian
      (Matrix.RationalFunctions.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational))
        (capPartials.get quarter).jacobian) := by
  have readback {composite : RationalMap} (jets : RationalMap.Expressions composite)
      (original : composite = Transition.map.compose (capMaps quarter)) :
      Matrix.RationalFunctions.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) jets.jacobian =
        Matrix.mul (capTransition quarter point inside).jacobian
          (Matrix.RationalFunctions.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational))
            (capPartials.get quarter).jacobian) := by
    cases original
    have product := RationalMap.Expressions.jacobian_compose Transition.expressions (capPartials.get quarter)
      jets _ (FormSources.cap_defined quarter _) (Transition.map_defined _ (cap_overlap quarter point inside))
    rewrite [← (capTransition quarter point inside).jacobian_eq] at product
    exact product
  exact readback _ (cap_chart_original quarter).1

/-- The same signed cap program has its true opposite-chart curvature meaning without a nonzero region Jacobian. -/
private theorem cap_chart_integrates (quarter : Quadrant) : Family.Integrates capFamily
    (fun point => -scaled.curvatureCoefficient.eval
      (Point.environment ((capChartMaps quarter).eval ⟨point.re, point.im⟩)) *
        (capChartPartials quarter).determinant.eval
          (fun component => if component.val = 0 then point.re else point.im))
    64 (capAreas.get quarter) := by
  have original := Scaled.Sources.integrates_chart
    (physicalScaled := fun _ : Quadrant => scaled) (chartPartials := fun _ => Transition.expressions)
    (pullbacks := fun _ => Transition.pullback)
    (localScaled := fun _ => (Nominal.prepare Transition.pullback.source Nominal.factor).scaled)
    (regionPartials := fun index => capPartials.get index)
    (compositePartials := capChartPartials)
    (compositeDefined := cap_chart_defined) (compositeImage := cap_chart_data_image)
    (compositeJacobian := cap_chart_jacobian)
    (regionDefined := fun index _ _ => FormSources.cap_defined index _)
    (chartAdmitted := fun index point inside => Transition.admitted _ (cap_overlap index point inside))
    (chartData := capTransition) (third := fun _ => capChartThird Transition.expressions)
    (thirdValues := fun index point inside => ThirdDerivatives.Values.ofPoint (capChartThird Transition.expressions)
      (capTransition index point inside))
    (physicalAdmitted := fun _ _ _ => metric_admitted _)
    (physicalValues := fun _ _ _ => values _) (localValues := capNominalValues)
    (physicalDefined := fun _ _ _ => density_defined _)
    (localDefined := fun index point inside => Transition.sourceDensity_defined _ (cap_overlap index point inside))
    (physicalPositive := fun _ _ _ => density_positive _) (localPositive := cap_nominal_positive)
    (orientation := fun _ => 1) (orientationSquare := fun _ => by decide)
    (orientationPositive := fun index point inside => by
      rewrite [Purelib.Data.Rat.Fraction.Field.one_mul]
      exact Transition.factor_positive (capTransition index point inside) (cap_overlap index point inside))
    capNominalSources quarter
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro stage point inside
  have paid := original.residual stage point inside
  have units (value jacobian : Rational) : -(1 : Rational) * value * jacobian = -value * jacobian := by ring1
  rewrite [units] at paid
  exact paid

/-- The opposite-chart curvature view retains the exact original cap comparison bank and all its supplied side owners.

Only the area meaning is transported through the genuine nonlinear chart.
The original physical-side programs remain the original source-chart
programs; their varying frame/gauge correction is still a separate operand.
No target-side admission, zero correction or period balance is inferred.
-/
private def capChartSources : Scaled.Sources (fun _ : Quadrant => scaled) (fun _ => Box.unit)
    _ _
    capChartMaps capChartPartials (fun _ => capFamily) (fun _ => 64)
    capAreas capRows := ⟨capBank, cap_chart_integrates⟩

/-- The actual opposite-chart view returns the same whole original cap bank pointer. -/
private theorem cap_chart_bank : capChartSources.bank = capBank := rfl

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Readings.UnitSources

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Polynomial.Ascending.Rational
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.Canonical

/-- The actual chord norm is positive on the complete real parameter line. -/
private theorem chord_norm_positive (time : Rational) : 0 < (1 - time) ^ 2 + time ^ 2 := by
  have lower : (1 / 2 : Rational) ≤ (1 - time) ^ 2 + time ^ 2 := by
    apply (Fraction.Order.Field.div_le_iff_pos (by decide : (0 : Rational) < 2)).mpr
    apply Arithmetic.le_of_sub_nonneg_direct
    exact (Arithmetic.sq_nonneg_direct (2 * time - 1)).trans_eq (by ring1)
  have positive := Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Arithmetic.sub_nonneg_direct lower) (by decide : (0 : Rational) < 1 / 2)
  exact positive.trans_eq (by ring1)

/-- The saved pole source expression has its true positive coefficient on the same whole chord parameter.

This is a readback of its original endpoint and polynomial caches. It
identifies an integrand for programme reuse, without identifying the
original affine tangent-ray curve with a manifold chord or its observation.
-/
private theorem pole_value (time : Rational) :
    (expression (Fillings.corners 0)).eval ⟨time, 0⟩ =
      (⟨1 / ((1 - time) ^ 2 + time ^ 2), 0⟩ : Canonical) := by
  have endpoints : physical (Fillings.corners 0) =
      ((⟨-1, -1⟩ : Point Rational), (⟨1, -1⟩ : Point Rational)) := by
    exact (physical_value (Fillings.corners 0)).trans rfl
  have original := expression_original (Fillings.corners 0)
  rewrite [endpoints] at original
  have numerator : Evaluation.scalarEval time (expression (Fillings.corners 0)).numerator = 2 := by
    rewrite [original, Line.turningExpression_numerator, Evaluation.scalarEval_constant]
    decide
  have denominator : Evaluation.scalarEval time (expression (Fillings.corners 0)).denominator =
      2 * ((1 - time) ^ 2 + time ^ 2) := by
    rewrite [original, Line.turningExpression_denominator, Evaluation.scalarEval_add,
      Evaluation.scalarEval_pow, Evaluation.scalarEval_scale, Evaluation.scalarEval_pow,
      Evaluation.scalarEval_linear, Evaluation.scalarEval_linear]
    ring1
  have positive := chord_norm_positive time
  have nonzero := Fraction.Field.mul_ne_zero_direct (by decide : (2 : Rational) ≠ 0) positive.ne'
  have actual := RationalPolynomial.eval_scalar (expression (Fillings.corners 0)) time
    (denominator.trans_ne nonzero)
  rewrite [numerator, denominator] at actual
  have ratio (value : Rational) (nonzero : value ≠ 0) : 2 / (2 * value) = 1 / value := by
    apply Fraction.Field.mul_right_cancel_of_ne
      (Fraction.Field.mul_ne_zero_direct (by decide : (2 : Rational) ≠ 0) nonzero)
    rewrite [Fraction.Field.div_mul_cancel_of_ne _ _
      (Fraction.Field.mul_ne_zero_direct (by decide : (2 : Rational) ≠ 0) nonzero)]
    calc
      (2 : Rational) = 2 * ((1 / value) * value) := by
        rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
        decide
      _ = _ := by ring1
  exact actual.trans (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) (ratio _ positive.ne'))

end Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Readings.UnitSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.Canonical
open Reference.Seams.CutMaps
open Reference.Seams.ReferenceFrames.Chords.CornerInputs
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Riemann.Periods
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Reference.Seams.RadialStrips.Chords.Pairs
open Reference.Seams
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)

/-- The original pulled form contracts its actual overlap map and formal Jacobian. -/
private theorem target_value (point velocity : Point Rational) (overlap : Transition.Overlap point) :
    RationalForm.value (Source.forms Transition.expressions scaled.forms) point velocity =
      -(RationalForm.value scaled.forms point velocity) /
        radiusSquared.eval (Point.environment point) := by
  have actual := RationalMap.pullbackForm_value Transition.expressions
    (Source.composed_original Transition.map scaled.forms) point velocity
    (Transition.map_defined point overlap) (FormSources.form_defined (Transition.map.eval point))
  change RationalForm.value (Source.forms Transition.expressions scaled.forms) point velocity = _ at actual
  rewrite [connection_primitive, Transition.primitive_pullback point velocity overlap] at actual
  apply actual.trans
  rewrite [connection_primitive, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The same reversed chord position has its true squared-radius denominator in every quadrant. -/
public theorem reversed_radius (quarter : Quadrant) (time : Rational) :
    radiusSquared.eval (Point.environment
      (⟨((SideSources.reversedChords quarter).point time).re,
        ((SideSources.reversedChords quarter).point time).im⟩ : Point Rational)) =
      (1 - time) ^ 2 + time ^ 2 := by
  have point := chord_point quarter (1 - time)
  rewrite [Sector.Triangle.parameterize_readback] at point
  rewrite [SideSources.reversed_point, radiusSquared_eval, point, Quadrant.rotate_radius]
  ring1

/-- The original reversed chord remains inside the genuine nonlinear overlap for the whole parameter line. -/
public theorem reversed_overlap (quarter : Quadrant) (time : Rational) :
    Transition.Overlap
      (⟨((SideSources.reversedChords quarter).point time).re,
        ((SideSources.reversedChords quarter).point time).im⟩ : Point Rational) := by
  change 0 < radiusSquared.eval _
  rewrite [reversed_radius]
  exact Readings.UnitSources.chord_norm_positive time

/-- The original pulled target form on the genuine reversed manifold chord has its independent rational coefficient.

The coefficient is derived from the same chart transition, original
reversed curve and formal differential. The affine pole programme will
be reused only through its separately proved scalar integrand readback.
-/
private theorem target_coefficient (quarter : Quadrant) (time : Rational) :
    RationalForm.coefficient (Source.forms Transition.expressions scaled.forms) (SideSources.reversedChords quarter)
      (SideSources.reversedDifferentials.get quarter) time =
      (⟨-(1 / (1 - time + time * time)) / ((1 - time) ^ 2 + time ^ 2), 0⟩ : Canonical) := by
  have source := congrArg Canonical.re (SideSources.reversed_coefficient quarter time)
  change RationalForm.value scaled.forms _ _ = _ at source
  change (⟨RationalForm.value (Source.forms Transition.expressions scaled.forms) _ _, 0⟩ : Canonical) = _
  rewrite [target_value _ _ (reversed_overlap quarter time), reversed_radius, source]
  rfl

/-- The true metric identities derive the original chart correction on every genuine overlap point.

Both retained nominal and constructed connection banks remain distinct.
The chart has its actual positive determinant and density, and the
correction is the original varying frame form rather than a zero witness.
-/
private theorem chart_value (point velocity : Point Rational) (overlap : Transition.Overlap point) :
    RationalForm.value scaled.forms point velocity =
      RationalForm.value (Source.forms Transition.expressions scaled.forms) point velocity +
        RationalForm.value change.forms point velocity := by
  let bank := Source.Nominal.prepare Transition.pullback.source Source.Nominal.factor
  let retained := Transition.differential point overlap
  let target := Metric.Field.Differential.ofPoint metricPartials retained.image (metric_admitted retained.image)
  let source := Metric.Curvature.Values.ofExpressions bank.connection point
    (Transition.pullback.source_admitted retained (metric_admitted retained.image))
  have sourcePositive : 0 < Transition.sourceDensity.eval (Point.environment point) := by
    rewrite [Transition.sourceDensity_value retained overlap]
    exact density_positive point
  have orientation : 0 < (1 : Rational) * retained.factor := by
    rewrite [Fraction.Field.one_mul]
    exact Transition.factor_positive retained overlap
  have actual := Metric.Connection.Scaled.FrameChange.forms_pullback_value_of_source_identities
    (mapData := retained) (pullback := Transition.pullback)
    (targetDifferential := (values retained.image).differential) (sourceDifferential := source.differential)
    (nominalDifferential := (values point).differential)
    (densityFactor.parameterMap target) rfl (densityFactor.frame target)
    scaled bank.scaled scaled change
    Transition.source_xx_identity.symm Transition.source_xy_identity.symm Transition.source_yy_identity.symm
    (density_defined retained.image) (Transition.sourceDensity_defined point overlap) (density_defined point)
    (density_positive retained.image) sourcePositive (density_positive point)
    1 (by decide) orientation velocity
  rewrite [Fraction.Field.one_mul] at actual
  have pulled := RationalMap.pullbackForm_value Transition.expressions
    (Source.composed_original Transition.map scaled.forms) point velocity
    (Transition.map_defined point overlap) (FormSources.form_defined (Transition.map.eval point))
  change RationalForm.value (Source.forms Transition.expressions scaled.forms) point velocity = _ at pulled
  rewrite [← retained.image_eq, ← retained.jacobian_eq] at pulled
  exact actual.trans (congrArg (fun value => value + RationalForm.value change.forms point velocity) pulled.symm)

/-- The original reversed chord's frame correction has its independent nonzero pole coefficient. -/
public theorem gauge_coefficient (quarter : Quadrant) (time : Rational) :
    RationalForm.coefficient change.forms (SideSources.reversedChords quarter)
      (SideSources.reversedDifferentials.get quarter) time =
      (⟨2 / ((1 - time) ^ 2 + time ^ 2), 0⟩ : Canonical) := by
  have actual := chart_value
    (⟨((SideSources.reversedChords quarter).point time).re,
      ((SideSources.reversedChords quarter).point time).im⟩ : Point Rational)
    ⟨((SideSources.reversedDifferentials.get quarter).tangent time).re,
      ((SideSources.reversedDifferentials.get quarter).tangent time).im⟩ (reversed_overlap quarter time)
  have first := congrArg Canonical.re (SideSources.reversed_coefficient quarter time)
  have last := congrArg Canonical.re (target_coefficient quarter time)
  change RationalForm.value scaled.forms _ _ = _ at first
  change RationalForm.value (Source.forms Transition.expressions scaled.forms) _ _ = _ at last
  rewrite [first, last] at actual
  have positive := Readings.UnitSources.chord_norm_positive time
  have positiveP : 0 < 1 - time + time * time := by
    have twice := Arithmetic.add_pos_of_nonneg_of_pos_direct (by decide : (0 : Rational) ≤ 1) positive
    exact (Fraction.Order.Field.div_pos_direct twice (by decide : (0 : Rational) < 2)).trans_eq (by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      calc
        _ = (1 - time + time * time) * ((2 : Rational) * 2⁻¹) := by ring1
        _ = _ := by
          rewrite [show (2 : Rational) * 2⁻¹ = 1 from by decide]
          ring1)
  have balance : 1 / (1 - time + time * time) -
      (-(1 / (1 - time + time * time)) / ((1 - time) ^ 2 + time ^ 2)) =
        2 / ((1 - time) ^ 2 + time ^ 2) := by
    apply Fraction.Field.mul_right_cancel_of_ne
      (Fraction.Field.mul_ne_zero_direct positiveP.ne' positive.ne')
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    have firstCancel := Fraction.Field.mul_inv_cancel _ positiveP.ne'
    have lastCancel := Fraction.Field.mul_inv_cancel _ positive.ne'
    calc
      _ = (((1 - time) ^ 2 + time ^ 2) +
          (((1 - time) ^ 2 + time ^ 2) * ((1 - time) ^ 2 + time ^ 2)⁻¹)) *
          ((1 - time + time * time) * (1 - time + time * time)⁻¹) := by ring1
      _ = 2 * (1 - time + time * time) := by
        rewrite [firstCancel, lastCancel]
        ring1
      _ = 2 * (1 - time + time * time) *
          (((1 - time) ^ 2 + time ^ 2) * ((1 - time) ^ 2 + time ^ 2)⁻¹) := by
        rewrite [lastCancel]
        ring1
      _ = _ := by ring1
  change (⟨RationalForm.value change.forms _ _, 0⟩ : Canonical) = _
  apply Canonical.ext
  · change RationalForm.value change.forms _ _ = _
    calc
      _ = 1 / (1 - time + time * time) -
        (-(1 / (1 - time + time * time)) / ((1 - time) ^ 2 + time ^ 2)) := by
          have moved := congrArg (fun value : Rational => value -
            (-(1 / (1 - time + time * time)) / ((1 - time) ^ 2 + time ^ 2))) actual
          exact (show _ = _ from by ring1).trans moved.symm
      _ = _ := balance
  · rfl

/-- Retain the necessary scaled view of the saved pole programme for the actual chart correction. -/
@[expose] public def gaugeProgram :=
  (Readings.UnitSources.program
    (Fillings.corners 0)).scale 2

/-- The saved pole integrand supplies the actual varying correction on every original reversed chord. -/
public theorem gauge_admitted (quarter : Quadrant) : gaugeProgram.Admits
    (RationalForm.coefficient change.forms (SideSources.reversedChords quarter)
      (SideSources.reversedDifferentials.get quarter)) := by
  apply ((Readings.UnitSources.admitted
    (Fillings.corners 0)).scale 2).congr
  intro time _ _
  rewrite [Readings.UnitSources.pole_value,
    gauge_coefficient]
  apply Canonical.ext
  all_goals simp only [-eq_self, -iff_self, Basic.mul_re,
    Basic.mul_im]
  · change 2 * (1 / ((1 - time) ^ 2 + time ^ 2)) - 0 * 0 = 2 / ((1 - time) ^ 2 + time ^ 2)
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · change 2 * 0 + 0 * _ = 0
    ring1

/-- Retain the signed correction view needed to construct the independently computed target integrand. -/
public def negativeGaugeProgram := gaugeProgram.scale (-1)

/-- The source-stage cells are selected from the same original whole-chord programme models. -/
public def sourceCells (stage : Nat) :=
  (SideSources.reversed_admitted 0).cellOfModel stage (SideSources.chordProgram.model stage) rfl

/-- The signed correction-stage cells are selected from their same retained scaled programme models. -/
public def negativeGaugeCells (stage : Nat) :=
  ((gauge_admitted 0).scale (-1)).cellOfModel stage (negativeGaugeProgram.model stage) rfl

/-- Every original source-stage model is exactly the retained selected singleton. -/
public theorem sourceCells_original (stage : Nat) :
    (SideSources.chordProgram.model stage).cells = [sourceCells stage] :=
  (SideSources.reversed_admitted 0).cellOfModel_original stage _ rfl

/-- Every signed correction model is exactly its retained selected singleton. -/
public theorem negativeGaugeCells_original (stage : Nat) :
    (negativeGaugeProgram.model stage).cells = [negativeGaugeCells stage] :=
  ((gauge_admitted 0).scale (-1)).cellOfModel_original stage _ rfl

/-- Cache the new singleton sum models from the two original retained cell sequences. -/
public def targetModels := RefinementProgram.SumModels.ofCells SideSources.chordProgram negativeGaugeProgram
  sourceCells negativeGaugeCells sourceCells_original negativeGaugeCells_original

/-- Construct only the missing pulled-target programme from the independently derived chord-minus-pole integrand. -/
public def targetProgram := RefinementProgram.add SideSources.chordProgram negativeGaugeProgram targetModels

/-- The new target stage is the exact singleton sum of the two original selected cells. -/
private theorem target_model_original (stage : Nat) : targetProgram.model stage =
    ⟨[CellModel.add (sourceCells stage) (negativeGaugeCells stage)]⟩ := by
  change targetModels.model stage = _
  exact RefinementProgram.SumModels.ofCells_model _ _ _ _ _ _ stage

/-- All three programmes and the new model cells retain their complete original construction equations. -/
public theorem programs_original :
    gaugeProgram =
      (Readings.UnitSources.program
        (Fillings.corners 0)).scale 2 ∧
    negativeGaugeProgram = gaugeProgram.scale (-1) ∧
    targetModels = RefinementProgram.SumModels.ofCells SideSources.chordProgram negativeGaugeProgram
      sourceCells negativeGaugeCells sourceCells_original negativeGaugeCells_original ∧
    targetProgram = RefinementProgram.add SideSources.chordProgram negativeGaugeProgram targetModels :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The new target programme admits the genuine pulled connection on the same original reversed chord.

Admission is derived from the original source and pole admissions and
actual chart first-jet identities. It does not identify either old
programme, curve or observation with the new target programme.
-/
private theorem target_admitted (quarter : Quadrant) : targetProgram.Admits
    (RationalForm.coefficient (Source.forms Transition.expressions scaled.forms) (SideSources.reversedChords quarter)
      (SideSources.reversedDifferentials.get quarter)) := by
  apply ((SideSources.reversed_admitted quarter).add ((gauge_admitted quarter).scale (-1))
    sourceCells negativeGaugeCells sourceCells_original negativeGaugeCells_original).congr
  intro time _ _
  have actual := chart_value
    (⟨((SideSources.reversedChords quarter).point time).re,
      ((SideSources.reversedChords quarter).point time).im⟩ : Point Rational)
    ⟨((SideSources.reversedDifferentials.get quarter).tangent time).re,
      ((SideSources.reversedDifferentials.get quarter).tangent time).im⟩ (reversed_overlap quarter time)
  change (⟨RationalForm.value scaled.forms _ _, 0⟩ : Canonical) +
    (-1 : Canonical) * ⟨RationalForm.value change.forms _ _, 0⟩ =
      ⟨RationalForm.value (Source.forms Transition.expressions scaled.forms) _ _, 0⟩
  rewrite [actual]
  apply Canonical.ext
  all_goals simp only [-eq_self, -iff_self, Basic.add_re,
    Basic.add_im, Basic.mul_re,
    Basic.mul_im, Basic.neg_re,
    Basic.neg_im, Basic.one_re,
    Basic.one_im]; ring1

/-- Reuse the complete saved pole observation, including its original paid controller. -/
public def poleObservation := Readings.UnitSources.observation (Fillings.corners 0)

/-- Retain the missing standalone geometric stream of the already completed original chord head. -/
@[expose] public def chordGeometric := SideSources.chordProgram.geometric

/-- Complete only the missing standalone controller for the same original chord head and geometric cache. -/
@[expose] public def sourceCompared := Comparison.output_equivalent_geometric_ofObservations SideSources.chordProgram
  SideSources.chordHead chordGeometric rfl rfl

/-- Adopt the same old chord head without replaying its output construction. -/
@[expose] public def sourceObservation := RefinementProgram.Observation.ofCaches SideSources.chordProgram
  SideSources.chordHead chordGeometric rfl rfl sourceCompared rfl

/-- Complete the genuinely missing scaled correction observation once. -/
@[expose] public def gaugeObservation := RefinementProgram.Observation.prepare gaugeProgram

/-- Complete the genuinely missing target observation once. -/
public def targetObservation := RefinementProgram.Observation.prepare targetProgram

/-- The saved pole and chord observations and both missing observations retain their complete cache equations. -/
public theorem observations_original :
    poleObservation = Readings.UnitSources.observation (Fillings.corners 0) ∧
    sourceObservation = RefinementProgram.Observation.ofCaches SideSources.chordProgram
      SideSources.chordHead chordGeometric rfl rfl sourceCompared rfl ∧
    sourceObservation.output = SideSources.chordHead ∧
    HEq sourceObservation.comparison sourceCompared ∧
    gaugeObservation = RefinementProgram.Observation.prepare gaugeProgram ∧
    targetObservation = RefinementProgram.Observation.prepare targetProgram :=
  ⟨rfl, rfl, RefinementProgram.Observation.ofCaches_output _ _ _ _ _ _ _,
    RefinementProgram.Observation.ofCaches_comparison _ _ _ _ _ _ _, rfl, rfl⟩

/-- The scaled correction reads the same saved pole head through its original paid controller.

The two observations remain separate. Original programme scaling gives
same-stage sample equality; the comparison consumes the already retained
pole controller and the newly completed correction controller.
-/
private def gauge_meaning : NamedEquivalent
    (Mul.scaleName 2 poleObservation.output).name gaugeObservation.output.name := by
  have samples : NamedEquivalent
      (PeriodMatrix.geometricNamed ((GeometricApproximation.exact 2).mul poleObservation.geometric)).name
      (PeriodMatrix.geometricNamed gaugeObservation.geometric).name := by
    apply PeriodMatrix.ScaledInverseCertificate.geometricNamed_equivalent_of_samples
    intro stage
    change (2 : Canonical) * poleObservation.geometric.sample stage = gaugeObservation.geometric.sample stage
    rewrite [poleObservation.geometric_original, gaugeObservation.geometric_original,
      RefinementProgram.geometric_sample, RefinementProgram.geometric_sample]
    change _ = (((Readings.UnitSources.program (Fillings.corners 0)).scale 2).model stage).integralSample
    rewrite [RefinementProgram.scale_integralSample]
    rfl
  have scaled := PeriodMatrix.ScaledInverseCertificate.coherentMul_equivalent_geometricMul
    (CoherentNamed.Coherence.exact 2) poleObservation.output (GeometricApproximation.exact 2)
    poleObservation.geometric (Geometric.Coherent.Comparison.geometricExact_equivalent_exact 2).symm
    poleObservation.comparison
  exact scaled.trans (samples.trans gaugeObservation.comparison.symm)

/-- The actual chart coefficient law pays source equals pulled target plus the nonzero frame correction.

All three exact programme observations are supplied to the original
addition operation. The statement assigns no period, Stokes balance,
closed winding or vanishing frame correction.
-/
private def boundary_meaning (quarter : Quadrant) : NamedEquivalent sourceObservation.output.name
    (CoherentNamed.add targetObservation.output gaugeObservation.output).name :=
  (SideSources.reversed_admitted quarter).add_output_equivalent_ofObservations
    (target_admitted quarter) (gauge_admitted quarter)
    (fun time _ _ => by
      apply Canonical.ext
      · exact chart_value
          (⟨((SideSources.reversedChords quarter).point time).re,
            ((SideSources.reversedChords quarter).point time).im⟩ : Point Rational)
          ⟨((SideSources.reversedDifferentials.get quarter).tangent time).re,
            ((SideSources.reversedDifferentials.get quarter).tangent time).im⟩
          (reversed_overlap quarter time)
      · change (0 : Rational) = 0 + 0
        decide)
    sourceObservation targetObservation gaugeObservation

/-- The local boundary controller is the exact original three-observation addition operation. -/
private theorem boundary_meaning_original (quarter : Quadrant) : boundary_meaning quarter =
    (SideSources.reversed_admitted quarter).add_output_equivalent_ofObservations
      (target_admitted quarter) (gauge_admitted quarter)
      (fun time _ _ => by
        apply Canonical.ext
        · exact chart_value
            (⟨((SideSources.reversedChords quarter).point time).re,
              ((SideSources.reversedChords quarter).point time).im⟩ : Point Rational)
            ⟨((SideSources.reversedDifferentials.get quarter).tangent time).re,
              ((SideSources.reversedDifferentials.get quarter).tangent time).im⟩
            (reversed_overlap quarter time)
        · change (0 : Rational) = 0 + 0
          decide)
      sourceObservation targetObservation gaugeObservation := rfl

/-- All four original closed cap paths stay in the genuine chart overlap, including both endpoints. -/
private theorem cap_boundary_overlap (quarter : Quadrant) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : Transition.Overlap
      (⟨(((SideSources.capCurves quarter).get side).point time).re,
        (((SideSources.capCurves quarter).get side).point time).im⟩ : Point Rational) := by
  rewrite [SideSources.cap_positions]
  exact cap_overlap quarter
    ⟨(SideSources.parameters.get side time).x, (SideSources.parameters.get side time).y⟩
    (SideSources.parameters_inside side time lower upper)

/-- Actual chart first jets give coefficient addition on every original cap path and its retained differential. -/
private theorem cap_boundary_addition (quarter : Quadrant) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    RationalForm.coefficient scaled.forms ((SideSources.capCurves quarter).get side)
      ((SideSources.capDifferentials quarter).get side) time =
    RationalForm.coefficient (Source.forms Transition.expressions scaled.forms)
      ((SideSources.capCurves quarter).get side)
      ((SideSources.capDifferentials quarter).get side) time +
    RationalForm.coefficient change.forms ((SideSources.capCurves quarter).get side)
      ((SideSources.capDifferentials quarter).get side) time := by
  apply Canonical.ext
  · exact chart_value _ _ (cap_boundary_overlap quarter side time lower upper)
  · change (0 : Rational) = 0 + 0
    decide

/-- Every retained collapsed curve has zero coefficient for any supplied rational form bank. -/
private theorem collapsed_coefficient (forms : VectorData (RationalFunction 2) 2)
    {curve : RationalCurve} (point : Canonical) (same : curve = Line.segment point point)
    (differential : Differential curve) (time : Rational) :
    RationalForm.coefficient forms curve differential time = 0 := by
  cases same
  dsimp only [RationalForm.coefficient]
  rewrite [Line.segment_tangent]
  apply Canonical.ext
  · dsimp only [RationalForm.value]
    simp only [-eq_self, -iff_self, Basic.sub_re,
      Basic.sub_im, Basic.zero_re]
    ring1
  · rfl

/-- The four target programmes keep the original zero and arc owners and only the missing chord programme. -/
public def capTargetPrograms : VectorData RefinementProgram 4 :=
  .cons Phases.Source.program (.cons Circle.Source.program (.cons targetProgram
    (.cons Phases.Source.program .nil)))

/-- The correction row retains the original whole arc programme and the missing signed chord view. -/
@[expose] public def capGaugePrograms (quarter : Quadrant) : VectorData RefinementProgram 4 :=
  .cons Phases.Source.program (.cons (QuotientTrace.Sources.banks.get quarter).whole.program
    (.cons gaugeProgram (.cons Phases.Source.program .nil)))

/-- The target row reads the same completed zero, positive kernel and chord observations. -/
public def capTargetHeads : VectorData CoherentNamed 4 :=
  .cons Phases.Source.output (.cons Phase.Readings.kernelHead (.cons targetObservation.output
    (.cons Phases.Source.output .nil)))

/-- The correction row reads the original whole arc head and the completed signed chord observation. -/
@[expose] public def capGaugeHeads (quarter : Quadrant) : VectorData CoherentNamed 4 :=
  .cons Phases.Source.output (.cons (QuotientTrace.Sources.banks.get quarter).output
    (.cons gaugeObservation.output (.cons Phases.Source.output .nil)))

/-- Every target head belongs to its exact retained programme occurrence. -/
public theorem cap_target_heads_original (side : Fin 4) :
    capTargetHeads.get side = (capTargetPrograms.get side).output := by
  have cases : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by decide
  rcases cases side with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact targetObservation.output_original
  · rfl

/-- Every correction head belongs to its same original whole or scaled programme occurrence. -/
public theorem cap_gauge_heads_original (quarter : Quadrant) (side : Fin 4) :
    (capGaugeHeads quarter).get side = ((capGaugePrograms quarter).get side).output := by
  have cases : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by decide
  rcases cases side with rfl | rfl | rfl | rfl
  · rfl
  · exact (QuotientTrace.Sources.banks.get quarter).output_original
  · exact gaugeObservation.output_original
  · rfl

/-- The same exact zero programme admits either collapsed cap side in the pulled target chart. -/
private theorem axis_target_admitted (quarter : Quadrant) : Phases.Source.program.Admits
    (RationalForm.coefficient (Source.forms Transition.expressions scaled.forms) (SideSources.axes quarter)
      (SideSources.axisDifferentials.get quarter)) :=
  Phases.Source.zero_admitted.congr fun time _ _ =>
    (collapsed_coefficient (Source.forms Transition.expressions scaled.forms)
      (Sector.base quarter) (vectorOfFn_apply _ quarter)
      (SideSources.axisDifferentials.get quarter) time).symm

/-- The original exact zero programme also admits the genuine frame correction on each collapsed side. -/
private theorem axis_gauge_admitted (quarter : Quadrant) : Phases.Source.program.Admits
    (RationalForm.coefficient change.forms (SideSources.axes quarter)
      (SideSources.axisDifferentials.get quarter)) :=
  Phases.Source.zero_admitted.congr fun time _ _ =>
    (collapsed_coefficient change.forms (Sector.base quarter) (vectorOfFn_apply _ quarter)
      (SideSources.axisDifferentials.get quarter) time).symm

/-- The target row admits the pulled connection on all four original cap curves and their saved differentials. -/
private theorem cap_target_admitted (quarter : Quadrant) (side : Fin 4) :
    (capTargetPrograms.get side).Admits
      (RationalForm.coefficient (Source.forms Transition.expressions scaled.forms)
        ((SideSources.capCurves quarter).get side)
        ((SideSources.capDifferentials quarter).get side)) := by
  have cases : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by decide
  rcases cases side with rfl | rfl | rfl | rfl
  · exact axis_target_admitted quarter
  · apply (Source.admitted quarter).congr
    intro time _ _
    change Source.coefficient quarter time = RationalForm.coefficient (Source.forms Transition.expressions scaled.forms)
      (Cells.boundaryCurve boundaries ⟨Cells.primaryFace quarter, 1⟩)
      (Faces.faceDifferential ⟨Cells.primaryFace quarter, 1⟩) time
    dsimp only [RationalForm.coefficient]
    rewrite [Faces.arc_differential]
    change Source.coefficient quarter time =
      (⟨RationalForm.value (Source.forms Transition.expressions scaled.forms)
        ((preparations.get (Cells.quadrant (Cells.primaryFace quarter))).chartPoint time)
        ((preparations.get (Cells.quadrant (Cells.primaryFace quarter))).chartTangent time), 0⟩ : Canonical)
    rewrite [Cells.quadrant_primary]
    rfl
  · exact target_admitted quarter
  · exact axis_target_admitted quarter

/-- The correction row admits the actual varying frame form on the same four original cap occurrences. -/
private theorem cap_gauge_admitted (quarter : Quadrant) (side : Fin 4) :
    ((capGaugePrograms quarter).get side).Admits
      (RationalForm.coefficient change.forms ((SideSources.capCurves quarter).get side)
        ((SideSources.capDifferentials quarter).get side)) := by
  have cases : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by decide
  rcases cases side with rfl | rfl | rfl | rfl
  · exact axis_gauge_admitted quarter
  · apply (QuotientTrace.Sources.whole_admitted quarter).congr
    intro time lower upper
    have actual := Source.Nominal.gauge_value quarter time lower upper
    change _ = RationalForm.coefficient change.forms
      (Cells.boundaryCurve boundaries ⟨Cells.primaryFace quarter, 1⟩)
      (Faces.faceDifferential ⟨Cells.primaryFace quarter, 1⟩) time
    dsimp only [RationalForm.coefficient]
    rewrite [Faces.arc_differential]
    change _ = (⟨RationalForm.value change.forms
      ((preparations.get (Cells.quadrant (Cells.primaryFace quarter))).chartPoint time)
      ((preparations.get (Cells.quadrant (Cells.primaryFace quarter))).chartTangent time), 0⟩ : Canonical)
    rewrite [Cells.quadrant_primary]
    exact actual.symm
  · exact gauge_admitted quarter
  · exact axis_gauge_admitted quarter

/-- The old zero observation compares with its own two retained zero occurrences. -/
private def collapsed_meaning : NamedEquivalent Phases.Source.output.name
    (CoherentNamed.add Phases.Source.output Phases.Source.output).name :=
  ((coherentAdd_respects Phases.Source.output (CoherentNamed.Coherence.exact 0)
    Phases.Source.output Phases.Source.output Phases.Source.output_reading (NamedEquivalent.refl _)).trans
      (Add.coherentAdd_zero_left Phases.Source.output)).symm

/-- The original cached arc comparison returns to its whole-frame observation through the saved window controller. -/
private def arc_boundary_meaning (quarter : Quadrant) : NamedEquivalent SideSources.arcHead.name
    (CoherentNamed.add Phase.Readings.kernelHead (QuotientTrace.Sources.banks.get quarter).output).name :=
  (Source.readings.get quarter).trans
    (coherentAdd_respects Phase.Readings.kernelHead Phase.Readings.kernelHead
      (QuotientTrace.Windows.Observations.outputs.get quarter) (QuotientTrace.Sources.banks.get quarter).output
      (NamedEquivalent.refl _) (QuotientTrace.Windows.Observations.meanings.get quarter).symm)

/-- Derive each actual cap-side comparison from the supplied original complete observation controllers. -/
public def capBoundaryComparison (quarter : Quadrant) (side : Fin 4) : NamedEquivalent
    ((capHeadRows.get quarter).get side).name
    (CoherentNamed.add (capTargetHeads.get side) ((capGaugeHeads quarter).get side)).name := by
  rewrite [show capHeadRows.get quarter = SideSources.capHeads from vectorOfFn_apply _ quarter]
  refine Fin.cases ?_ (fun second => Fin.cases ?_
    (fun third => Fin.cases ?_ (fun fourth => Fin.cases ?_ (fun empty => Fin.elim0 empty) fourth) third) second) side
  · exact collapsed_meaning
  · exact arc_boundary_meaning quarter
  · have actual := boundary_meaning quarter
    rewrite [observations_original.2.2.1] at actual
    exact actual
  · exact collapsed_meaning

/-- Cache all sixteen local boundary controllers before constructing any proper-tail comparison. -/
public def capBoundaryComparisons := DependentVector.ofFn fun quarter : Quadrant =>
  DependentVector.ofFn (capBoundaryComparison quarter)

/-- Each local cache is the exact controller derived from its same original side observations. -/
private theorem cap_boundary_comparison_original (quarter : Quadrant) (side : Fin 4) :
    (capBoundaryComparisons.get quarter).get side = capBoundaryComparison quarter side := by
  dsimp only [capBoundaryComparisons]
  rewrite [DependentVector.ofFn_get]
  exact DependentVector.ofFn_get _ side

/-- Fold only the proper three-occurrence tail, reading the original source and supplied target/correction heads. -/
public def capBoundaryTail (quarter : Quadrant) :=
  RefinementProgram.outputSum_add_ofObservations
    (fun side => (capRows.get quarter).get side)
    (fun side => capTargetPrograms.get side)
    (fun side => (capGaugePrograms quarter).get side)
    (fun side => (capHeadRows.get quarter).get side)
    (fun side => capTargetHeads.get side) (fun side => (capGaugeHeads quarter).get side)
    (cap_heads_original quarter) cap_target_heads_original (cap_gauge_heads_original quarter)
    ([1, 2, 3] : List (Fin 4)) (fun side _ => (capBoundaryComparisons.get quarter).get side)

/-- Retain the four completed proper tails once, outside all whole-boundary readers. -/
public def capBoundaryTails := DependentVector.ofFn capBoundaryTail

/-- Every stored proper tail is the exact original observation-based fold on its three remaining occurrences. -/
private theorem cap_boundary_tail_original (quarter : Quadrant) :
    capBoundaryTails.get quarter = capBoundaryTail quarter := DependentVector.ofFn_get _ quarter

/-- Complete only the missing target boundary by adjoining its first retained head to the supplied proper tail. -/
public def capTargetOutputs := vectorOfFn fun quarter : Quadrant =>
  CoherentNamed.add (capTargetHeads.get 0) (capBoundaryTails.get quarter).second

/-- Complete only the missing frame-correction boundary from the same cached proper tail. -/
@[expose] public def capGaugeOutputs := vectorOfFn fun quarter : Quadrant =>
  CoherentNamed.add ((capGaugeHeads quarter).get 0) (capBoundaryTails.get quarter).third

/-- The saved whole source boundary is its original first head followed by the retained proper source tail. -/
private theorem cap_source_boundary_original (quarter : Quadrant) : (capBank.get quarter).sides =
    CoherentNamed.add ((capHeadRows.get quarter).get 0) (capBoundaryTails.get quarter).first := by
  rewrite [Family.SourceComparison.sides_eq, cap_heads_original,
    (capBoundaryTails.get quarter).first_eq]
  rfl

/-- The missing whole target and correction boundaries retain their actual ordered programme folds. -/
public theorem cap_boundary_outputs_original (quarter : Quadrant) :
    capTargetOutputs quarter = RefinementProgram.outputSum (Family.sidePrograms capTargetPrograms) ∧
    capGaugeOutputs quarter = RefinementProgram.outputSum (Family.sidePrograms (capGaugePrograms quarter)) := by
  constructor
  · rewrite [show capTargetOutputs quarter = _ from vectorOfFn_apply _ quarter,
      cap_target_heads_original 0, (capBoundaryTails.get quarter).second_eq]
    rfl
  · rewrite [show capGaugeOutputs quarter = _ from vectorOfFn_apply _ quarter,
      cap_gauge_heads_original quarter 0, (capBoundaryTails.get quarter).third_eq]
    rfl

/-- The original whole cap boundary has the derived pulled-target reading plus its retained varying correction. -/
private def cap_boundary_meaning (quarter : Quadrant) : NamedEquivalent (capBank.get quarter).sides.name
    (CoherentNamed.add (capTargetOutputs quarter) (capGaugeOutputs quarter)).name := by
  rewrite [cap_source_boundary_original,
    show capTargetOutputs quarter = _ from vectorOfFn_apply _ quarter,
    show capGaugeOutputs quarter = _ from vectorOfFn_apply _ quarter]
  exact (coherentAdd_respects _ _ _ _ ((capBoundaryComparisons.get quarter).get 0)
    (capBoundaryTails.get quarter).equivalent).trans
      (Coherent.Additive.coherentAdd_interchange (capTargetHeads.get 0) ((capGaugeHeads quarter).get 0)
        (capBoundaryTails.get quarter).second (capBoundaryTails.get quarter).third)

/-- The original signed cap area compares with the genuine target boundary and the complete frame correction.

The area operand and completed area-to-source controller are the original
cap-bank fields. Target and correction admissions use the same actual
four curves, formal differentials and closed parameter intervals. The
separate correction remains in the conclusion without a vanishing claim.
-/
public def cap_area_boundary_meaning (quarter : Quadrant) : NamedEquivalent (capBank.get quarter).area.name
    (CoherentNamed.add (capTargetOutputs quarter) (capGaugeOutputs quarter)).name :=
  (Family.SourceComparison.comparison (capBank.get quarter)).trans (cap_boundary_meaning quarter)

/-- Cache the four completed area comparisons before any request for their independent starting stages. -/
public def capAreaBoundaryComparisons := DependentVector.ofFn cap_area_boundary_meaning

/-- Every saved area comparison retains the original cap-bank comparison and the same boundary controller. -/
private theorem cap_area_boundary_comparison_original (quarter : Quadrant) :
    capAreaBoundaryComparisons.get quarter = cap_area_boundary_meaning quarter :=
  DependentVector.ofFn_get _ quarter

/-- The area comparison starts at the exact original completed cap-area observation. -/
private theorem cap_area_boundary_head_original (quarter : Quadrant) :
    (capBank.get quarter).area = capAreaOutputs.get quarter :=
  (Family.SourceComparison.area_eq (capBank.get quarter)).trans (cap_area_original quarter).symm

/-- The opposite-chart curvature view retains the same complete original cap-bank controller. -/
private theorem cap_chart_boundary_controller_original (quarter : Quadrant) :
    capChartSources.bank.get quarter = capBank.get quarter :=
  congrArg (fun bank => bank.get quarter) cap_chart_bank

/-- The retained area comparison pays the independent source and target starts at every positive tolerance. -/
private theorem cap_area_boundary_payment (quarter : Quadrant) (sourceStart targetStart : Nat)
    (tolerance : Rational) (positive : 0 < tolerance) :
    sourceStart ≤ ((capAreaBoundaryComparisons.get quarter).compare
      sourceStart targetStart tolerance positive).leftIndex ∧
    targetStart ≤ ((capAreaBoundaryComparisons.get quarter).compare
      sourceStart targetStart tolerance positive).rightIndex :=
  ⟨((capAreaBoundaryComparisons.get quarter).compare sourceStart targetStart tolerance positive).left_ge,
    ((capAreaBoundaryComparisons.get quarter).compare sourceStart targetStart tolerance positive).right_ge⟩

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources
