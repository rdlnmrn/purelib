module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Geometry.Rational.Box.Polynomial.Green
import Purelib.Geometry.Surfaces.Triangulation.Face.Radial

public import Purelib.Approximation.Gaussian.Coherent.Additive
public import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Field.Constant
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
public import Purelib.Geometry.Rational.Box.Polynomial.Integral
public import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.Polynomial.Multivariate.Rational.Partial
public import Purelib.Integration.Program.Gaussian.Cached.Basic
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Geometry.Triangles.Containment
public import Purelib.Geometry.Triangles.Radial

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

section

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.SurfaceReference.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric

namespace CurvatureArea

open Purelib.Data.Rat

/-- The same original flat curvature bank vanishes at every supplied admitted point through its genuine metric jets. -/
private theorem coefficient_zero (point : Point Rational) (admitted : flatMetric.Admitted point)
    (values : Curvature.Values flatConnection point admitted) :
    flatScaled.curvatureCoefficient.eval (Point.environment point) = 0 := by
  have first (direction : Fin 2) : values.data.first.get direction = ⟨0, 0, 0, 0⟩ :=
    (values.data.first_original direction).trans (Field.constant_derivative _ _ direction)
  have second (outer inner : Fin 2) : (values.data.second.get outer).get inner = ⟨0, 0, 0, 0⟩ :=
    (values.data.second_original outer inner).trans (Field.constant_secondDerivative _ _ outer inner)
  have gaussian := values.curvature.gaussian_zero_of_first_second first second
  have actual := flatScaled.curvature_eval values.curvature
  rewrite [gaussian] at actual
  exact actual.trans (by ring1)

open Purelib.Geometry
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Surfaces.Triangulation (FaceData)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Approximation.Rational
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)

/-- The area parameterization retains the same original source face input, with all of its ordered points. -/
public abbrev input : FaceData := reference.inputs 1

/-- The same original face supplies its genuine nonzero coordinate area. -/
private theorem area_nonzero : input.area ≠ 0 := (reference.realization.face 1).oriented.ne'

/-- Construct only the missing retained affine column matrix of that same original triangle. -/
private def radialMatrix := FaceData.Radial.matrix input area_nonzero

/-- Construct only the missing affine map at the original first vertex and saved matrix. -/
public def radialLinear := RationalMap.Affine.ofMatrix radialMatrix.matrix (input.points 0)

/-- Retain the original inverse of the same missing affine triangle matrix once. -/
private def inverseMatrix := radialMatrix.inverse

/-- Retain the missing affine inverse map of the same original triangle coordinates. -/
private def radialInverse := RationalMap.Affine.ofMatrix inverseMatrix.matrix
  (Point.Vector.transform inverseMatrix.matrix (Point.Vector.opposite (input.points 0)))

/-- The actual original radial operation parameterizes this same triangle, retaining its collapsed edge. -/
@[expose] public def region := Triangles.Radial.ofAffine radialLinear

/-- Retain the genuine first and second banks of the saved affine triangle map once. -/
private def linearExpressions := RationalMap.Expressions.ofMap radialLinear

/-- Retain the actual original radial-map expression banks once. -/
private def radialExpressions := RationalMap.Expressions.ofMap Triangles.Radial.map

/-- Retain the actual composed region first and second banks once. -/
@[expose] public def regionExpressions := RationalMap.Expressions.ofMap region

/-- The affine matrix retains the exact original face input and original nonzero-area witness. -/
private theorem radial_matrix_original : radialMatrix = FaceData.Radial.matrix input area_nonzero := by rfl

/-- The affine map retains the same saved matrix and original first point. -/
private theorem radial_linear_original : radialLinear =
    RationalMap.Affine.ofMatrix radialMatrix.matrix (input.points 0) := by rfl

/-- The cached inverse map keeps the exact inverse of that same original affine matrix and first point. -/
private theorem radial_inverse_original : radialInverse = RationalMap.Affine.ofMatrix radialMatrix.inverse.matrix
    (Point.Vector.transform radialMatrix.inverse.matrix (Point.Vector.opposite (input.points 0))) := by rfl

/-- The whole triangle region retains its exact original radial-over-affine construction. -/
private theorem region_original : region = Triangles.Radial.ofAffine radialLinear := by rfl

/-- The same retained radial triangle is defined on the whole source plane, including its collapsed edge. -/
private theorem region_defined (point : Point Rational) : region.Defined point :=
  FaceData.Radial.defined input radial_linear_original region_original point

/-- The original region derivative is scale times this same source face's coordinate area. -/
private theorem region_determinant (point : Point Rational) :
    regionExpressions.determinant.eval (Point.environment point) = point.x * input.area :=
  FaceData.Radial.determinant input radial_matrix_original radial_linear_original region_original
    linearExpressions radialExpressions regionExpressions point

/-- The actual left source edge stays collapsed rather than receiving an artificial positive Jacobian floor. -/
private theorem collapsed_determinant (time : Rational) :
    regionExpressions.determinant.eval (Point.environment (⟨0, time⟩ : Point Rational)) = 0 :=
  (region_determinant ⟨0, time⟩).trans (Fraction.Field.zero_mul_direct _)

/-- One actual zero polynomial boundary cache is shared by every requested area stage. -/
public def zeroBoundary := PolynomialBoundary.ofPolynomials Box.unit
  (Sparse.constant (0 : Rational)) (Sparse.constant 0)

/-- The area models retain that same complete original four-side boundary cache at every stage. -/
@[expose] public def family : Family (box := Box.unit) (fun _ => Sparse.constant 0) (fun _ => Sparse.constant 0) :=
  fun _ => zeroBoundary

/-- Each model entry is the complete same saved zero boundary, with no source-cache constructor in the reader. -/
private theorem family_original (depth : Nat) : family depth = zeroBoundary := by rfl

/-- The actual zero coefficient model has zero residual everywhere on its original source box. -/
private theorem residual (depth : Nat) (point : Canonical) (_inside : Box.unit.Contains point) :
    ((0 : Rational) -
      (Sparse.sub (Sparse.derivative 0 (Sparse.constant (0 : Rational)))
        (Sparse.derivative 1 (Sparse.constant 0))).eval
          (fun component : Fin 2 => if component.val = 0 then point.re else point.im)) ^ 2 ≤
        quarterRadius 0 depth := by
  rewrite [Sparse.eval_sub, Sparse.eval_partial_constant, Sparse.eval_partial_constant]
  change (0 : Rational) ≤ quarterRadius 0 depth
  exact quarterRadius_nonneg (by decide) depth

/-- The same original area models have zero coherence allowance from their actual pointwise residuals. -/
public theorem coherent : Family.Coherent family 0 := by
  have original : Family.Coherent family
      (16 * 0 * ((Box.unit.xUpper - Box.unit.xLower) * (Box.unit.yUpper - Box.unit.yLower)) ^ 2) :=
    Family.coherent_of_residual family (fun _ => 0) 0 (by decide) residual
  intro earlier later ordered
  have paid := original (earlier := earlier) (later := later) ordered
  change _ ≤ quarterRadius (0 : Rational) earlier at paid
  exact paid

/-- Construct the one missing exact-zero area programme on this triangle's actual radial parameter box. -/
@[expose] public def program : CachedProgram := Family.program family 0 (by decide) coherent

/-- The area programme retains its same saved family, exact error allowance and original programme constructor. -/
private theorem program_original : program = Family.program family 0 (by decide) coherent := by rfl

/-- The same retained programme integrates the actual zero coefficient model on its original parameter box. -/
public theorem integrates_zero : Family.Integrates family (fun _ => 0) 0 program :=
  Family.Integrates.ofProgram family (fun _ => 0) 0 (by decide) 0 (by decide) coherent (by decide)
    program program_original residual

open Purelib.Geometry.Plane.Point.RationalMap.Composition renaming Realization → MapRealization
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)

/-- Retain the missing original point-clearing bank of the actual saved triangle region. -/
private def regionSource := Source.ofCoordinates (Point.environment region)

/-- Compose the original nonlinear chart with this same triangle region, retaining the complete guarded realization. -/
private def mappedRegion := MapRealization.ofMaps slopeMap region regionSource

/-- Retain the genuine derivative banks of that same physical region once. -/
private def mappedExpressions := RationalMap.Expressions.ofMap mappedRegion.1

/-- The physical region keeps the original chart, same radial source and exact supplied clearing bank. -/
private theorem mapped_region_original : mappedRegion = MapRealization.ofMaps slopeMap region regionSource := by rfl

/-- Both genuine original denominator domains define this same guarded physical region on the whole box. -/
private theorem mapped_defined (point : Point Rational) : mappedRegion.1.Defined point :=
  mappedRegion.2.defined point (region_defined point)
    (slope_defined ⟨(region.eval point).x, (region.eval point).y⟩)

/-- The physical area determinant retains both original Jacobians and the radial scale, including scale zero. -/
private theorem mapped_determinant (point : Point Rational) :
    mappedExpressions.determinant.eval (Point.environment point) =
      slopeExpressions.determinant.eval (Point.environment (region.eval point)) * (point.x * input.area) := by
  have actual := mappedRegion.2.determinant_compose slopeExpressions regionExpressions mappedExpressions
    point (region_defined point) (slope_defined ⟨(region.eval point).x, (region.eval point).y⟩)
  exact actual.trans (congrArg (fun value : Rational =>
    slopeExpressions.determinant.eval (Point.environment (region.eval point)) * value)
      (region_determinant point))

/-- The actual square parameters remain points of the same original closed source triangle. -/
public theorem region_contains (point : Point Rational) (inside : Box.unit.Contains ⟨point.x, point.y⟩) :
    Triangles.LiesOnTriangle (region.eval point) (input.points 0) (input.points 1) (input.points 2) :=
  FaceData.Radial.contains input radial_matrix_original radial_linear_original region_original
    point inside.1 inside.2.1 inside.2.2.1 inside.2.2.2

/-- The original finite radial coordinate law covers every point of the same actual source triangle. -/
private theorem region_covers (point : Point Rational)
    (inside : Triangles.LiesOnTriangle point (input.points 0) (input.points 1) (input.points 2)) :
    let parameter := Triangles.Radial.affineCoordinates radialInverse point
    0 ≤ parameter.x ∧ parameter.x ≤ 1 ∧ 0 ≤ parameter.y ∧ parameter.y ≤ 1 ∧ region.eval parameter = point :=
  FaceData.Radial.covers input radial_matrix_original radial_linear_original radial_inverse_original region_original
    point inside

/-- The new area programme integrates the genuine mapped curvature of the same original flat metric and physical region.

The old curvature expression and its actual first/second metric jets
identify the integrand at each original point. The signed Jacobian and
collapsed source edge stay explicit; no inverse or nonsingular pullback
metric is asserted at radial scale zero.
-/
private theorem integrates : Family.Integrates family
    (fun point => -flatScaled.curvatureCoefficient.eval
      (Point.environment (mappedRegion.1.eval ⟨point.re, point.im⟩)) *
        mappedExpressions.determinant.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)))
    0 program := by
  refine ⟨integrates_zero.nonnegative, integrates_zero.scale_le, integrates_zero.sample, ?_⟩
  intro depth point inside
  let image := mappedRegion.1.eval (⟨point.re, point.im⟩ : Point Rational)
  have admitted : flatMetric.Admitted image := Field.constant_admitted _ Gram.euclidean_positive image
  have zero := coefficient_zero image admitted (Curvature.Values.ofExpressions flatConnection image admitted)
  have integral : -flatScaled.curvatureCoefficient.eval
      (Point.environment (mappedRegion.1.eval ⟨point.re, point.im⟩)) *
        mappedExpressions.determinant.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) = 0 := by
    rewrite [zero]
    ring1
  change (-flatScaled.curvatureCoefficient.eval
    (Point.environment (mappedRegion.1.eval ⟨point.re, point.im⟩)) *
      mappedExpressions.determinant.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) - _) ^ 2 ≤ _
  rewrite [integral]
  exact integrates_zero.residual depth point inside

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic

/-- Cache both original programme observations once, sharing the same saved area programme and stage sampler. -/
public def observation := (program.output, program.geometric)

/-- The area observation retains the complete original head and geometric cache constructors. -/
private theorem observation_original : observation = (program.output, program.geometric) := by rfl

/-- Read the same retained signed area head without running an output constructor. -/
public abbrev output := observation.1

/-- The saved signed area head is exactly the original programme output. -/
private theorem output_original : output = program.output := by rfl

/-- Read the same retained geometric sampler without constructing another view. -/
private abbrev geometric := observation.2

/-- The saved sampler retains the same original area programme and all of its stage certificates. -/
private theorem geometric_original : geometric = program.geometric := by rfl

/-- The genuine zero-integrand moment bound pays the same saved area output and geometric observation. -/
public def zero : NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name :=
  integrates_zero.zero_output_equivalent_ofObservations output geometric output_original geometric_original

/-- The area-zero payment retains its actual original integrand certificate and both saved observations. -/
private theorem zero_original : zero =
    integrates_zero.zero_output_equivalent_ofObservations output geometric output_original geometric_original := by rfl

/-- The positive Gaussian-curvature area retains the negative of that same signed Green-area observation. -/
@[expose] public def positive := CoherentNamed.neg output

/-- The same independent zero-area payment also pays the positive curvature reading with its genuine sign. -/
@[expose] public def positiveZero : NamedEquivalent positive.name (CoherentNamed.Coherence.exact 0).name :=
  (coherentNeg_respects output (CoherentNamed.Coherence.exact 0) zero).trans (Neg.exactNeg 0)

/-- The saved inverse matrix is the inverse of the same original affine column cache. -/
private theorem inverse_matrix_original : inverseMatrix = radialMatrix.inverse := by rfl

/-- The saved linear jet bank retains the original factory at that same affine map. -/
private theorem linear_expressions_original : linearExpressions = RationalMap.Expressions.ofMap radialLinear := by rfl

/-- The saved radial jet bank retains the original factory at that same standard radial map. -/
private theorem radial_expressions_original : radialExpressions =
    RationalMap.Expressions.ofMap Triangles.Radial.map := by rfl

/-- The saved source-region jets retain the original factory at that same actual triangle parameterization. -/
private theorem region_expressions_original : regionExpressions = RationalMap.Expressions.ofMap region := by rfl

/-- The retained clearing bank is constructed once at the same original radial-region coordinate owners. -/
private theorem region_source_original : regionSource = Source.ofCoordinates (Point.environment region) := by rfl

/-- The physical-region jets retain the same complete original guarded map as their owner. -/
private theorem mapped_expressions_original : mappedExpressions =
    RationalMap.Expressions.ofMap mappedRegion.1 := by rfl

/-- The area source cache has the exact original polynomial-boundary constructor on its actual parameter box. -/
private theorem zero_boundary_original : zeroBoundary = PolynomialBoundary.ofPolynomials Box.unit
    (Sparse.constant (0 : Rational)) (Sparse.constant 0) := by rfl

/-- The positive-area reader retains the same original signed area observation and its actual negation. -/
private theorem positive_original : positive = CoherentNamed.neg output := by rfl

/-- The positive-area payment keeps the independently paid signed area factor and exact sign conversion in order. -/
private theorem positive_zero_original : positiveZero =
    (coherentNeg_respects output (CoherentNamed.Coherence.exact 0) zero).trans (Neg.exactNeg 0) := by rfl

end CurvatureArea

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

end
