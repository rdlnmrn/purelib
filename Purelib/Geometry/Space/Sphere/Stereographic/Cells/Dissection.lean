module

public import Purelib.Geometry.Surfaces.Atlas.Coverage

public import Purelib.Geometry.Space.Sphere.Stereographic.Cells
public import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
public import Purelib.Geometry.Plane.Metric.Curvature.Values
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Topology.Surface.Triangulation.Octahedron
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection.Polynomial
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Original curved-face coverage by the retained triangle and cap maps

The supplied original hemisphere coverage keeps its inverse-coordinate
cache. Its original curved-face certificate supplies the actual quadrant
and region evidence for a triangle/cap inverse. The complete constructor
retains both original coverage owners beside the bounded inverse parameters.
-/

open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection renaming Parameters → SectorParameters

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector (Boundaries)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.RationalCurve

/-- Retain the original curved-face certificate and its actual inverse parameters on the supplied chart coverage. -/
abbrev Parameters (boundaries : Boundaries) {ambient : Vector3 Rational}
    (chart : Stereographic.Coverage ambient) :=
  (covered : Cells.Coverage chart) ×
    SectorParameters boundaries (quadrant covered.val) chart.coordinates

namespace Parameters

variable {boundaries : Boundaries} {ambient : Vector3 Rational} {chart : Stereographic.Coverage ambient}

/-- Adopt the supplied original curved face and compute its triangle/cap inverse once from the stored chart point. -/
@[expose] def ofCoverage (boundaries : Boundaries) {ambient : Vector3 Rational}
    {chart : Stereographic.Coverage ambient} (covered : Cells.Coverage chart) : Parameters boundaries chart :=
  let parameters := SectorParameters.ofPoint boundaries (quadrant covered.val)
    chart.coordinates covered.contains
  ⟨covered, parameters⟩

/-- The constructor retains the complete original supplied curved-face certificate. -/
theorem ofCoverage_original (boundaries : Boundaries) (covered : Cells.Coverage chart) :
    (ofCoverage boundaries covered).1 = covered := rfl

/-- Construct original face coverage once before adopting its same actual triangle/cap inverse. -/
@[expose] def ofChart (boundaries : Boundaries) {ambient : Vector3 Rational}
    (chart : Stereographic.Coverage ambient) : Parameters boundaries chart :=
  let covered := Cells.Coverage.ofChart chart
  ofCoverage boundaries covered

/-- Read the original bounded curved-face occurrence from its same retained certificate. -/
@[expose] def face (parameters : Parameters boundaries chart) : Fin 8 := parameters.1.val

/-- The same original inverse-coordinate point belongs to its actual retained original curved face. -/
theorem contains (parameters : Parameters boundaries chart) : Contains parameters.face chart.coordinates :=
  parameters.1.contains

/-- Read the stored unit-square point from the original selected triangle or cap inverse. -/
@[expose] def squarePoint (parameters : Parameters boundaries chart) : Point Rational :=
  SectorParameters.point parameters.2

/-- The original selected inverse retains all four bounds of its original closed unit square. -/
theorem squarePoint_bounds (parameters : Parameters boundaries chart) :
    0 ≤ parameters.squarePoint.x ∧ parameters.squarePoint.x ≤ 1 ∧
      0 ≤ parameters.squarePoint.y ∧ parameters.squarePoint.y ≤ 1 :=
  SectorParameters.bounds parameters.2

/-- The actual original retained face position of the same chart cache recovers the original ambient vector. -/
theorem position_eq (parameters : Parameters boundaries chart) :
    position parameters.face chart.coordinates = ambient := parameters.1.position_eq

/-- The supplied original triangle/cap map recovers the ambient vector in the same retained original curved face. -/
theorem map_position {triangleMap capMap : RationalMap} (parameters : Parameters boundaries chart)
    (prepared : Turning.Prepared (boundaries.curve (quadrant parameters.face) 1) 0 1)
    (triangle_eq : triangleMap = Sector.Triangle.Radial.Map.ofQuadrant (quadrant parameters.face))
    (cap_eq : capMap = Sector.Cap.Map.ofPrepared prepared) :
    position parameters.face
      (SectorParameters.mapPoint parameters.2 triangleMap capMap) = ambient :=
  (congrArg (position parameters.face)
    (SectorParameters.mapPoint_eq prepared triangle_eq cap_eq parameters.2)).trans
      parameters.position_eq

end Parameters

/-- Retain the original hemisphere chart, original curved-face certificate and actual bounded inverse parameters. -/
abbrev Cover (boundaries : Boundaries) (ambient : Vector3 Rational) :=
  (chart : Stereographic.Coverage ambient) × Parameters boundaries chart

namespace Cover

/-- Cover an original rational unit sphere point by its original chart/face caches and bounded triangle/cap map. -/
@[expose] def ofAmbient (boundaries : Boundaries) (ambient : Vector3 Rational) (unit : ambient.quadrance = 1) :
    Cover boundaries ambient :=
  let chart := Stereographic.cover ambient unit
  ⟨chart, Parameters.ofChart boundaries chart⟩

end Cover

/-- The eight original curved chart faces retain a finite density-to-kernel moment test in their actual order.

Each face keeps its own supplied map, formal determinant bank, prepared
arc, coefficient vectors and four-side caches, including shared values
where those were genuinely retained. The original finite-sum inequality
aggregates the derived triangle/cap dissection tests in face-index order.
The auxiliary finite remainder is displayed separately. No curvature sum,
Euler charge, period value or desired integral balance is supplied.
-/
theorem moments_kernel_error_le {boundaries : Boundaries}
    (triangleMaps capMaps : Fin 8 → RationalMap)
    (preparations : ∀ face : Fin 8, Turning.Prepared (boundaries.curve (quadrant face) 1) 0 1)
    (triangleOriginal : ∀ face, triangleMaps face = Map.ofQuadrant (quadrant face))
    (capOriginal : ∀ face, capMaps face = Sector.Cap.Map.ofPrepared (preparations face))
    (triangleExpressions : ∀ face, RationalMap.Expressions (triangleMaps face))
    (capExpressions : ∀ face, RationalMap.Expressions (capMaps face)) (stage : Nat)
    (triangle cap : Fin 8 → VectorData (Sparse Rational 2) 2)
    (triangleCoefficients : ∀ face, triangle face = PolynomialForm.Pullback.coefficients
      (triangleExpressions face) (Stereographic.Primitive.Polynomial.coefficients (2 * stage)))
    (capCoefficients : ∀ face, cap face = Sector.Cap.Polynomial.coefficients (2 * stage))
    (triangleBoundary : ∀ face, PolynomialBoundary Box.unit (triangle face 0) (triangle face 1))
    (capBoundary : ∀ face, PolynomialBoundary Box.unit (cap face 0) (cap face 1))
    (triangleTarget capTarget : Fin 8 → Sparse Rational 2) (outer : Fin 8 → CoefficientPolynomial)
    (triangleError capError outerError : Fin 8 → Rational)
    (triangleResidual : ∀ face scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      (density.eval (Point.environment ((triangleMaps face).eval ⟨scale, time⟩)) *
          (triangleExpressions face).determinant.eval (Point.environment ⟨scale, time⟩) -
        (triangleTarget face).eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ triangleError face)
    (capResidual : ∀ face scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      (density.eval (Point.environment ((capMaps face).eval ⟨scale, time⟩)) *
          (capExpressions face).determinant.eval (Point.environment ⟨scale, time⟩) -
        (capTarget face).eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ capError face)
    (outerResidual : ∀ face time, 0 ≤ time → time ≤ 1 →
      ((Circle.kernel.eval (Cast.Path.ofCoordinate time)).re -
        Evaluation.scalarEval time (outer face)) ^ 2 ≤ outerError face) :
    (sumFin (fun face => Sparse.rectangleIntegral Box.unit (triangleTarget face) +
        Sparse.rectangleIntegral Box.unit (capTarget face)) -
      sumFin (fun face => (Integral.definiteIntegral (outer face) ⟨0, 0⟩ ⟨1, 0⟩).re)) ^ 2 ≤
        8 * sumFin (fun face => 32 * (triangleError face + capError face) + 8 * outerError face) +
          64 * quarterRadius 4104 stage := by
  let moment (face : Fin 8) := Sparse.rectangleIntegral Box.unit (triangleTarget face) +
    Sparse.rectangleIntegral Box.unit (capTarget face)
  let kernel (face : Fin 8) := (Integral.definiteIntegral (outer face) ⟨0, 0⟩ ⟨1, 0⟩).re
  let cost (face : Fin 8) := 32 * (triangleError face + capError face) + 8 * outerError face
  let difference (face : Fin 8) := moment face - kernel face
  have aggregate (radius : Rational) (each : ∀ face : Fin 8, difference face ^ 2 ≤ cost face + radius) :
      (sumFin moment - sumFin kernel) ^ 2 ≤ 8 * sumFin cost + 64 * radius := by
    have center := sumFin_congr (fun face : Fin 8 => Fraction.Field.one_mul (difference face))
    have energy := sumFin_congr (fun face : Fin 8 => Fraction.Field.one_mul (difference face ^ 2))
    have eight : sumFin (fun _ : Fin 8 => (1 : Rational)) = 8 := by
      change ((((((((0 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 : Rational) = 8
      decide
    have radiusSum : sumFin (fun _ : Fin 8 => radius) =
        8 * radius := by
      change ((((((((0 + _) + _) + _) + _) + _) + _) + _) + _ : Rational) = _
      ring1
    have square := Squares.weighted_sum_sq_le (fun _ : Fin 8 => (1 : Rational)) difference
      (fun _ => by decide)
    rewrite [center, energy, eight] at square
    have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.IndexedBudget.sumFin_le each)
      (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 8) (Nat.zero_le 8))
    rewrite [sumFin_add, radiusSum] at bound
    have paid := square.trans bound
    have actual : sumFin moment - sumFin kernel = sumFin difference := (sumFin_sub moment kernel).symm
    exact (congrArg (fun value : Rational => value ^ 2) actual).trans_le (paid.trans_eq (by ring1))
  have localBound (face : Fin 8) : difference face ^ 2 ≤
      cost face + quarterRadius 4104 stage :=
    Sector.Dissection.Polynomial.moments_kernel_error_le (triangleOriginal face) (triangleExpressions face)
      (preparations face) (capOriginal face) (capExpressions face) stage (triangle face) (cap face)
      (triangleCoefficients face) (capCoefficients face) (triangleBoundary face) (capBoundary face)
      (triangleTarget face) (capTarget face) (outer face) (triangleError face) (capError face) (outerError face)
      (triangleResidual face) (capResidual face) (outerResidual face)
  exact aggregate (quarterRadius 4104 stage) localBound

/-- The original eight-face family derives a remainder-free finite density-to-kernel polynomial test.

The retained per-face maps, preparations, formal determinants, coefficient
families and four-side caches supply the same actual finite model at a
gap-selected depth. The original quarter-radius proof removes only that
auxiliary allowance. Every independent target density/kernel error and
all eight ordered chart-face occurrences remain in the resulting bound.
-/
theorem moments_kernel_bound {boundaries : Boundaries}
    (triangleMaps capMaps : Fin 8 → RationalMap)
    (preparations : ∀ face : Fin 8, Turning.Prepared (boundaries.curve (quadrant face) 1) 0 1)
    (triangleOriginal : ∀ face, triangleMaps face = Map.ofQuadrant (quadrant face))
    (capOriginal : ∀ face, capMaps face = Sector.Cap.Map.ofPrepared (preparations face))
    (triangleExpressions : ∀ face, RationalMap.Expressions (triangleMaps face))
    (capExpressions : ∀ face, RationalMap.Expressions (capMaps face))
    (triangle cap : Nat → Fin 8 → VectorData (Sparse Rational 2) 2)
    (triangleCoefficients : ∀ stage face, triangle stage face = PolynomialForm.Pullback.coefficients
      (triangleExpressions face) (Stereographic.Primitive.Polynomial.coefficients (2 * stage)))
    (capCoefficients : ∀ stage face, cap stage face = Sector.Cap.Polynomial.coefficients (2 * stage))
    (triangleBoundary : ∀ stage face, PolynomialBoundary Box.unit (triangle stage face 0) (triangle stage face 1))
    (capBoundary : ∀ stage face, PolynomialBoundary Box.unit (cap stage face 0) (cap stage face 1))
    (triangleTarget capTarget : Fin 8 → Sparse Rational 2) (outer : Fin 8 → CoefficientPolynomial)
    (triangleError capError outerError : Fin 8 → Rational)
    (triangleResidual : ∀ face scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      (density.eval (Point.environment ((triangleMaps face).eval ⟨scale, time⟩)) *
          (triangleExpressions face).determinant.eval (Point.environment ⟨scale, time⟩) -
        (triangleTarget face).eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ triangleError face)
    (capResidual : ∀ face scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      (density.eval (Point.environment ((capMaps face).eval ⟨scale, time⟩)) *
          (capExpressions face).determinant.eval (Point.environment ⟨scale, time⟩) -
        (capTarget face).eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ capError face)
    (outerResidual : ∀ face time, 0 ≤ time → time ≤ 1 →
      ((Circle.kernel.eval (Cast.Path.ofCoordinate time)).re -
        Evaluation.scalarEval time (outer face)) ^ 2 ≤ outerError face) :
    (sumFin (fun face => Sparse.rectangleIntegral Box.unit (triangleTarget face) +
        Sparse.rectangleIntegral Box.unit (capTarget face)) -
      sumFin (fun face => (Integral.definiteIntegral (outer face) ⟨0, 0⟩ ⟨1, 0⟩).re)) ^ 2 ≤
        8 * sumFin (fun face => 32 * (triangleError face + capError face) + 8 * outerError face) := by
  have remainderNonnegative : (0 : Rational) ≤ 64 * 4104 :=
    Arithmetic.mul_nonneg_direct
      (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 64) (Nat.zero_le 64))
      (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 4104) (Nat.zero_le 4104))
  apply le_of_le_add_quarterRadius _ _ (64 * 4104) remainderNonnegative
  intro stage
  have estimate := moments_kernel_error_le triangleMaps capMaps preparations triangleOriginal capOriginal
    triangleExpressions capExpressions stage (triangle stage) (cap stage)
    (triangleCoefficients stage) (capCoefficients stage) (triangleBoundary stage) (capBoundary stage)
    triangleTarget capTarget outer triangleError capError outerError
    triangleResidual capResidual outerResidual
  exact estimate.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    ring1)

/-- Actual metric curvature tests on the original eight curved faces reduce to the same canonical kernel word.

The supplied numeric curvature chains consume the original sphere metric
and its true connection derivatives. Their genuine Gaussian readback is
one for both original chart realizations, so the actual curvature-density
residuals pay the retained dissection theorem. Exact coefficient FTC and
finite model-remainder removal determine the displayed polynomial moment
bound; no curvature integral, period value or Euler balance is an input.
-/
theorem curvature_kernel_bound {boundaries : Boundaries}
    {partials : Metric.Field.Expressions metric}
    {expressions : Metric.Connection.Expressions metric partials}
    (values : ∀ point, Metric.Curvature.Values expressions point (metric_admitted point))
    (triangleMaps capMaps : Fin 8 → RationalMap)
    (preparations : ∀ face : Fin 8, Turning.Prepared (boundaries.curve (quadrant face) 1) 0 1)
    (triangleOriginal : ∀ face, triangleMaps face = Map.ofQuadrant (quadrant face))
    (capOriginal : ∀ face, capMaps face = Sector.Cap.Map.ofPrepared (preparations face))
    (triangleExpressions : ∀ face, RationalMap.Expressions (triangleMaps face))
    (capExpressions : ∀ face, RationalMap.Expressions (capMaps face))
    (triangle cap : Nat → Fin 8 → VectorData (Sparse Rational 2) 2)
    (triangleCoefficients : ∀ stage face, triangle stage face = PolynomialForm.Pullback.coefficients
      (triangleExpressions face) (Stereographic.Primitive.Polynomial.coefficients (2 * stage)))
    (capCoefficients : ∀ stage face, cap stage face = Sector.Cap.Polynomial.coefficients (2 * stage))
    (triangleBoundary : ∀ stage face, PolynomialBoundary Box.unit (triangle stage face 0) (triangle stage face 1))
    (capBoundary : ∀ stage face, PolynomialBoundary Box.unit (cap stage face 0) (cap stage face 1))
    (triangleTarget capTarget : Fin 8 → Sparse Rational 2) (outer : Fin 8 → CoefficientPolynomial)
    (triangleError capError outerError : Fin 8 → Rational)
    (triangleResidual : ∀ face scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      ((values ((triangleMaps face).eval ⟨scale, time⟩)).curvature.gaussian *
        density.eval (Point.environment ((triangleMaps face).eval ⟨scale, time⟩)) *
          (triangleExpressions face).determinant.eval (Point.environment ⟨scale, time⟩) -
        (triangleTarget face).eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ triangleError face)
    (capResidual : ∀ face scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      ((values ((capMaps face).eval ⟨scale, time⟩)).curvature.gaussian *
        density.eval (Point.environment ((capMaps face).eval ⟨scale, time⟩)) *
          (capExpressions face).determinant.eval (Point.environment ⟨scale, time⟩) -
        (capTarget face).eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ capError face)
    (outerResidual : ∀ face time, 0 ≤ time → time ≤ 1 →
      ((Circle.kernel.eval (Cast.Path.ofCoordinate time)).re -
        Evaluation.scalarEval time (outer face)) ^ 2 ≤ outerError face) :
    (sumFin (fun face => Sparse.rectangleIntegral Box.unit (triangleTarget face) +
        Sparse.rectangleIntegral Box.unit (capTarget face)) -
      sumFin (fun face => (Integral.definiteIntegral (outer face) ⟨0, 0⟩ ⟨1, 0⟩).re)) ^ 2 ≤
        8 * sumFin (fun face => 32 * (triangleError face + capError face) + 8 * outerError face) := by
  apply moments_kernel_bound triangleMaps capMaps preparations triangleOriginal capOriginal
    triangleExpressions capExpressions triangle cap triangleCoefficients capCoefficients
    triangleBoundary capBoundary triangleTarget capTarget outer triangleError capError outerError
  · intro face scale time scaleLower scaleUpper timeLower timeUpper
    have paid := triangleResidual face scale time scaleLower scaleUpper timeLower timeUpper
    rewrite [gaussian_one (values ((triangleMaps face).eval ⟨scale, time⟩)).curvature,
      Fraction.Field.one_mul] at paid
    exact paid
  · intro face scale time scaleLower scaleUpper timeLower timeUpper
    have paid := capResidual face scale time scaleLower scaleUpper timeLower timeUpper
    rewrite [gaussian_one (values ((capMaps face).eval ⟨scale, time⟩)).curvature,
      Fraction.Field.one_mul] at paid
    exact paid
  · exact outerResidual

/-- Discharged canonical-primitive version of `moments_kernel_bound` constructing the auxiliary
primitive coefficient and boundary families internally. -/
theorem moments_kernel_bound_canonical {boundaries : Boundaries}
    (triangleMaps capMaps : Fin 8 → RationalMap)
    (preparations : ∀ face : Fin 8, Turning.Prepared (boundaries.curve (quadrant face) 1) 0 1)
    (triangleOriginal : ∀ face, triangleMaps face = Map.ofQuadrant (quadrant face))
    (capOriginal : ∀ face, capMaps face = Sector.Cap.Map.ofPrepared (preparations face))
    (triangleExpressions : ∀ face, RationalMap.Expressions (triangleMaps face))
    (capExpressions : ∀ face, RationalMap.Expressions (capMaps face))
    (triangleTarget capTarget : Fin 8 → Sparse Rational 2) (outer : Fin 8 → CoefficientPolynomial)
    (triangleError capError outerError : Fin 8 → Rational)
    (triangleResidual : ∀ face scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      (density.eval (Point.environment ((triangleMaps face).eval ⟨scale, time⟩)) *
          (triangleExpressions face).determinant.eval (Point.environment ⟨scale, time⟩) -
        (triangleTarget face).eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ triangleError face)
    (capResidual : ∀ face scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      (density.eval (Point.environment ((capMaps face).eval ⟨scale, time⟩)) *
          (capExpressions face).determinant.eval (Point.environment ⟨scale, time⟩) -
        (capTarget face).eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ capError face)
    (outerResidual : ∀ face time, 0 ≤ time → time ≤ 1 →
      ((Circle.kernel.eval (Cast.Path.ofCoordinate time)).re -
        Evaluation.scalarEval time (outer face)) ^ 2 ≤ outerError face) :
    (sumFin (fun face => Sparse.rectangleIntegral Box.unit (triangleTarget face) +
        Sparse.rectangleIntegral Box.unit (capTarget face)) -
      sumFin (fun face => (Integral.definiteIntegral (outer face) ⟨0, 0⟩ ⟨1, 0⟩).re)) ^ 2 ≤
        8 * sumFin (fun face => 32 * (triangleError face + capError face) + 8 * outerError face) := by
  open Stereographic.Primitive in
  exact moments_kernel_bound triangleMaps capMaps preparations triangleOriginal capOriginal
    triangleExpressions capExpressions
    (fun stage face => PolynomialForm.Pullback.coefficients (triangleExpressions face)
      (Polynomial.coefficients (2 * stage)))
    (fun stage _ => Sector.Cap.Polynomial.coefficients (2 * stage))
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun stage face => Polynomial.boundary Box.unit
      (PolynomialForm.Pullback.coefficients (triangleExpressions face) (Polynomial.coefficients (2 * stage))))
    (fun stage _ => Polynomial.boundary Box.unit (Sector.Cap.Polynomial.coefficients (2 * stage)))
    triangleTarget capTarget outer triangleError capError outerError
    triangleResidual capResidual outerResidual

/-- Discharged canonical-primitive version of `curvature_kernel_bound` requiring no caller-supplied
auxiliary primitive families. -/
theorem curvature_kernel_bound_canonical {boundaries : Boundaries}
    {partials : Metric.Field.Expressions metric}
    {expressions : Metric.Connection.Expressions metric partials}
    (values : ∀ point, Metric.Curvature.Values expressions point (metric_admitted point))
    (triangleMaps capMaps : Fin 8 → RationalMap)
    (preparations : ∀ face : Fin 8, Turning.Prepared (boundaries.curve (quadrant face) 1) 0 1)
    (triangleOriginal : ∀ face, triangleMaps face = Map.ofQuadrant (quadrant face))
    (capOriginal : ∀ face, capMaps face = Sector.Cap.Map.ofPrepared (preparations face))
    (triangleExpressions : ∀ face, RationalMap.Expressions (triangleMaps face))
    (capExpressions : ∀ face, RationalMap.Expressions (capMaps face))
    (triangleTarget capTarget : Fin 8 → Sparse Rational 2) (outer : Fin 8 → CoefficientPolynomial)
    (triangleError capError outerError : Fin 8 → Rational)
    (triangleResidual : ∀ face scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      ((values ((triangleMaps face).eval ⟨scale, time⟩)).curvature.gaussian *
        density.eval (Point.environment ((triangleMaps face).eval ⟨scale, time⟩)) *
          (triangleExpressions face).determinant.eval (Point.environment ⟨scale, time⟩) -
        (triangleTarget face).eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ triangleError face)
    (capResidual : ∀ face scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      ((values ((capMaps face).eval ⟨scale, time⟩)).curvature.gaussian *
        density.eval (Point.environment ((capMaps face).eval ⟨scale, time⟩)) *
          (capExpressions face).determinant.eval (Point.environment ⟨scale, time⟩) -
        (capTarget face).eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ capError face)
    (outerResidual : ∀ face time, 0 ≤ time → time ≤ 1 →
      ((Circle.kernel.eval (Cast.Path.ofCoordinate time)).re -
        Evaluation.scalarEval time (outer face)) ^ 2 ≤ outerError face) :
    (sumFin (fun face => Sparse.rectangleIntegral Box.unit (triangleTarget face) +
        Sparse.rectangleIntegral Box.unit (capTarget face)) -
      sumFin (fun face => (Integral.definiteIntegral (outer face) ⟨0, 0⟩ ⟨1, 0⟩).re)) ^ 2 ≤
        8 * sumFin (fun face => 32 * (triangleError face + capError face) + 8 * outerError face) := by
  open Stereographic.Primitive in
  exact curvature_kernel_bound values triangleMaps capMaps preparations triangleOriginal capOriginal
    triangleExpressions capExpressions
    (fun stage face => PolynomialForm.Pullback.coefficients (triangleExpressions face)
      (Polynomial.coefficients (2 * stage)))
    (fun stage _ => Sector.Cap.Polynomial.coefficients (2 * stage))
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun stage face => Polynomial.boundary Box.unit
      (PolynomialForm.Pullback.coefficients (triangleExpressions face) (Polynomial.coefficients (2 * stage))))
    (fun stage _ => Polynomial.boundary Box.unit (Sector.Cap.Polynomial.coefficients (2 * stage)))
    triangleTarget capTarget outer triangleError capError outerError
    triangleResidual capResidual outerResidual

section KernelWord

open Purelib.Geometry.Rational.Plane
open Purelib.Topology.Surface.Triangulation

/-- The actual original face-indexed quarter arcs meet in order and close on their same coordinate axis.

The retained boundary endpoint laws supply both endpoints. The original
finite face/quadrant table gives the true successor incidence, including
the hemisphere transition and final return; no scan or source reading is
inferred from these endpoint equations.
-/
theorem kernel_arcs_joined (boundaries : Boundaries) :
    (∀ face : Fin 7, boundaries.point (quadrant face.castSucc) 1 1 =
      boundaries.point (quadrant face.succ) 1 0) ∧
    boundaries.point (quadrant (7 : Fin 8)) 1 1 = boundaries.point (quadrant (0 : Fin 8)) 1 0 := by
  have order : ∀ face : Fin 7,
      Quadrant.next (quadrant face.castSucc) = quadrant face.succ := by decide
  constructor
  · intro face
    exact (boundaries.arc_endpoints (quadrant face.castSucc)).2.trans
      ((congrArg Quadrant.axis (order face)).trans (boundaries.arc_endpoints (quadrant face.succ)).1.symm)
  · have last := (boundaries.arc_endpoints (quadrant (7 : Fin 8))).2
    have first := (boundaries.arc_endpoints (quadrant (0 : Fin 8))).1
    exact last.trans first.symm

/-- The original eight chart-face arc scans give two positive full turns in their actual face order.

Every entry is read from the supplied original preparation/comparison bank
at that face's actual quadrant. Whole-interval circle geometry derives
each quarter lift with its original endpoints and cut convention. Only
then does the closed eight-quarter carry calculation give the two turns;
no period integral, Euler charge or winding equality is an input.
-/
theorem kernel_word_turn {boundaries : Boundaries}
    (preparations : ∀ face : Fin 8, Turning.Prepared (boundaries.curve (quadrant face) 1) 0 1)
    (comparisons : ∀ face, Turn.Path.Winding.Comparison (preparations face).edge 1) :
    Turn.Lifted.sum (by decide : (0 : Rational) < 1)
      (fun face : Fin 8 => (comparisons face).traversal.turn)
      [0, 1, 2, 3, 4, 5, 6, 7] =
        Turn.Lifted.integerTurns (by decide : (0 : Rational) < 1) 2 := by
  let positive : (0 : Rational) < 1 := by decide
  let quarter := Turn.Lifted.positiveTurn positive (Turn.Direction.imaginary : Turn.Direction (1 : Rational))
  let values : Fin 8 → Turn.Lifted (1 : Rational) := fun _ => quarter
  have quarters := Turn.Lifted.sum_congr positive ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8))
    (fun face => (comparisons face).traversal.turn)
    values
    (fun face _ => boundaries.arc_turn (quadrant face) (preparations face)
      (comparisons face))
  have quarterPair : Turn.Lifted.compose quarter quarter = Turn.Lifted.halfTurn positive := by
    apply Turn.Lifted.ext
    · exact Turn.Direction.imaginary_multiply positive
    · change 0 + 0 + Turn.Direction.branchCarry Turn.Direction.imaginary
        (Turn.Direction.multiply positive Turn.Direction.imaginary Turn.Direction.imaginary) = (0 : Int)
      rewrite [Turn.Direction.imaginary_multiply]
      decide
  have two (first last : Fin 8) :
      Turn.Lifted.sum positive values [first, last] = Turn.Lifted.halfTurn positive := by
    change Turn.Lifted.compose quarter (Turn.Lifted.compose quarter (Turn.Lifted.zero positive)) = _
    rewrite [Turn.Lifted.compose_zero]
    exact quarterPair
  have four (a b c d : Fin 8) :
      Turn.Lifted.sum positive values [a, b, c, d] = Turn.Lifted.fullTurn positive := by
    change Turn.Lifted.sum positive values ([a, b] ++ [c, d]) = _
    rewrite [Turn.Lifted.sum_append, two, two]
    exact Turn.Lifted.halfTurn_compose positive
  have order : ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)) = [0, 1, 2, 3] ++ [4, 5, 6, 7] := rfl
  have split := (congrArg (Turn.Lifted.sum positive values) order).trans
    (Turn.Lifted.sum_append positive values [0, 1, 2, 3] [4, 5, 6, 7])
  have halves := congrArg₂ Turn.Lifted.compose (four 0 1 2 3) (four 4 5 6 7)
  exact quarters.trans (split.trans (halves.trans (Turn.Lifted.integerTurns_compose positive 1 1)))

/-- The same original independently scanned kernel word reads the original finite octahedral Euler characteristic.

The whole-interval scan/carry theorem first derives two full turns. The
separately checked original face/edge/vertex enumeration then identifies
that integer with its own Euler characteristic. Neither equality defines
an integral or assumes a source/curvature balance.
-/
theorem kernel_word_euler {boundaries : Boundaries}
    (preparations : ∀ face : Fin 8, Turning.Prepared (boundaries.curve (quadrant face) 1) 0 1)
    (comparisons : ∀ face, Turn.Path.Winding.Comparison (preparations face).edge 1) :
    Turn.Lifted.sum (by decide : (0 : Rational) < 1)
      (fun face : Fin 8 => (comparisons face).traversal.turn)
      [0, 1, 2, 3, 4, 5, 6, 7] =
        Turn.Lifted.integerTurns (by decide : (0 : Rational) < 1) Octahedron.owner.eulerCharacteristic := by
  rewrite [Octahedron.euler]
  exact kernel_word_turn preparations comparisons

end KernelWord

section PeriodTests

open Purelib.Geometry.Rational.Plane

/-- Actual eight-face curvature tests reduce to two copies of the same retained four-quarter period tests.

The outer residuals concern the genuine position/tangent forms of the four
supplied original reductions. Their checked expression pullbacks, original
unit intervals and actual face-to-quarter occurrence map derive the common
kernel tests. The original finite dissection bound then gives this two-copy
comparison, without a desired integral, period value or winding premise.
-/
theorem curvature_period_bound {boundaries : Boundaries}
    {partials : Metric.Field.Expressions metric}
    {expressions : Metric.Connection.Expressions metric partials}
    (values : ∀ point, Metric.Curvature.Values expressions point (metric_admitted point))
    (preparations : Boundaries.Preparations boundaries) (reductions : Boundaries.Reductions preparations)
    (triangleMaps capMaps : Fin 8 → RationalMap)
    (triangleOriginal : ∀ face, triangleMaps face = Map.ofQuadrant (quadrant face))
    (capOriginal : ∀ face, capMaps face = Sector.Cap.Map.ofPrepared (preparations.get (quadrant face)))
    (triangleExpressions : ∀ face, RationalMap.Expressions (triangleMaps face))
    (capExpressions : ∀ face, RationalMap.Expressions (capMaps face))
    (triangle cap : Nat → Fin 8 → VectorData (Sparse Rational 2) 2)
    (triangleCoefficients : ∀ stage face, triangle stage face = PolynomialForm.Pullback.coefficients
      (triangleExpressions face) (Stereographic.Primitive.Polynomial.coefficients (2 * stage)))
    (capCoefficients : ∀ stage face, cap stage face = Sector.Cap.Polynomial.coefficients (2 * stage))
    (triangleBoundary : ∀ stage face, PolynomialBoundary Box.unit (triangle stage face 0) (triangle stage face 1))
    (capBoundary : ∀ stage face, PolynomialBoundary Box.unit (cap stage face 0) (cap stage face 1))
    (triangleTarget capTarget : Fin 8 → Sparse Rational 2) (outer : Quadrant → CoefficientPolynomial)
    (triangleError capError : Fin 8 → Rational) (outerError : Quadrant → Rational)
    (triangleResidual : ∀ face scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      ((values ((triangleMaps face).eval ⟨scale, time⟩)).curvature.gaussian *
        density.eval (Point.environment ((triangleMaps face).eval ⟨scale, time⟩)) *
          (triangleExpressions face).determinant.eval (Point.environment ⟨scale, time⟩) -
        (triangleTarget face).eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ triangleError face)
    (capResidual : ∀ face scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      ((values ((capMaps face).eval ⟨scale, time⟩)).curvature.gaussian *
        density.eval (Point.environment ((capMaps face).eval ⟨scale, time⟩)) *
          (capExpressions face).determinant.eval (Point.environment ⟨scale, time⟩) -
        (capTarget face).eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ capError face)
    (outerResidual : ∀ index time, 0 ≤ time → time ≤ 1 →
      (Turn.Differential.eta ((preparations.get index).position 1 time)
          ((preparations.get index).tangent 1 time) -
        Evaluation.scalarEval time (outer index)) ^ 2 ≤ outerError index) :
    (sumFin (fun face => Sparse.rectangleIntegral Box.unit (triangleTarget face) +
        Sparse.rectangleIntegral Box.unit (capTarget face)) -
      2 * sumFin (fun index : Quadrant => (Integral.definiteIntegral (outer index) ⟨0, 0⟩ ⟨1, 0⟩).re)) ^ 2 ≤
        8 * sumFin (fun face => 32 * (triangleError face + capError face) + 8 * outerError (quadrant face)) := by
  have estimate := curvature_kernel_bound values triangleMaps capMaps
    (fun face => preparations.get (quadrant face)) triangleOriginal capOriginal
    triangleExpressions capExpressions triangle cap triangleCoefficients capCoefficients
    triangleBoundary capBoundary triangleTarget capTarget (fun face => outer (quadrant face))
    triangleError capError (fun face => outerError (quadrant face)) triangleResidual capResidual
    (fun face time lower upper => reductions.kernel_residual outer outerError outerResidual
      (quadrant face) time lower upper)
  have order := sum_quadrants
    (fun index : Quadrant => (Integral.definiteIntegral (outer index) ⟨0, 0⟩ ⟨1, 0⟩).re)
  rewrite [order] at estimate
  exact estimate

/-- Discharged canonical-primitive version of `curvature_period_bound` requiring no caller-supplied
auxiliary primitive families. -/
theorem curvature_period_bound_canonical {boundaries : Boundaries}
    {partials : Metric.Field.Expressions metric}
    {expressions : Metric.Connection.Expressions metric partials}
    (values : ∀ point, Metric.Curvature.Values expressions point (metric_admitted point))
    (preparations : Boundaries.Preparations boundaries) (reductions : Boundaries.Reductions preparations)
    (triangleMaps capMaps : Fin 8 → RationalMap)
    (triangleOriginal : ∀ face, triangleMaps face = Map.ofQuadrant (quadrant face))
    (capOriginal : ∀ face, capMaps face = Sector.Cap.Map.ofPrepared (preparations.get (quadrant face)))
    (triangleExpressions : ∀ face, RationalMap.Expressions (triangleMaps face))
    (capExpressions : ∀ face, RationalMap.Expressions (capMaps face))
    (triangleTarget capTarget : Fin 8 → Sparse Rational 2) (outer : Quadrant → CoefficientPolynomial)
    (triangleError capError : Fin 8 → Rational) (outerError : Quadrant → Rational)
    (triangleResidual : ∀ face scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      ((values ((triangleMaps face).eval ⟨scale, time⟩)).curvature.gaussian *
        density.eval (Point.environment ((triangleMaps face).eval ⟨scale, time⟩)) *
          (triangleExpressions face).determinant.eval (Point.environment ⟨scale, time⟩) -
        (triangleTarget face).eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ triangleError face)
    (capResidual : ∀ face scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      ((values ((capMaps face).eval ⟨scale, time⟩)).curvature.gaussian *
        density.eval (Point.environment ((capMaps face).eval ⟨scale, time⟩)) *
          (capExpressions face).determinant.eval (Point.environment ⟨scale, time⟩) -
        (capTarget face).eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ capError face)
    (outerResidual : ∀ index time, 0 ≤ time → time ≤ 1 →
      (Turn.Differential.eta ((preparations.get index).position 1 time)
          ((preparations.get index).tangent 1 time) -
        Evaluation.scalarEval time (outer index)) ^ 2 ≤ outerError index) :
    (sumFin (fun face => Sparse.rectangleIntegral Box.unit (triangleTarget face) +
        Sparse.rectangleIntegral Box.unit (capTarget face)) -
      2 * sumFin (fun index : Quadrant => (Integral.definiteIntegral (outer index) ⟨0, 0⟩ ⟨1, 0⟩).re)) ^ 2 ≤
        8 * sumFin (fun face => 32 * (triangleError face + capError face) + 8 * outerError (quadrant face)) := by
  open Stereographic.Primitive in
  exact curvature_period_bound values preparations reductions triangleMaps capMaps triangleOriginal capOriginal
    triangleExpressions capExpressions
    (fun stage face => PolynomialForm.Pullback.coefficients (triangleExpressions face)
      (Polynomial.coefficients (2 * stage)))
    (fun stage _ => Sector.Cap.Polynomial.coefficients (2 * stage))
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun stage face => Polynomial.boundary Box.unit
      (PolynomialForm.Pullback.coefficients (triangleExpressions face) (Polynomial.coefficients (2 * stage))))
    (fun stage _ => Polynomial.boundary Box.unit (Sector.Cap.Polynomial.coefficients (2 * stage)))
    triangleTarget capTarget outer triangleError capError outerError
    triangleResidual capResidual outerResidual

/-- The actual eight-face period word is two ordered copies of those same four original reductions.

This is the literal retained occurrence map, prior to any lifted integer
reading. It keeps every original comparison, both endpoint samples and its
actual differential pullback; no equality of integral values or counts is
used to identify separate words.
-/
theorem period_word_twice {boundaries : Boundaries} {preparations : Boundaries.Preparations boundaries}
    (reductions : Boundaries.Reductions preparations) :
    Turn.Lifted.sum (by decide : (0 : Rational) < 1)
      (fun face : Fin 8 => (reductions.get (quadrant face)).turn) [0, 1, 2, 3, 4, 5, 6, 7] =
    Turn.Lifted.compose
      (Turn.Lifted.sum (by decide : (0 : Rational) < 1)
        (fun index : Quadrant => (reductions.get index).turn) [0, 1, 2, 3])
      (Turn.Lifted.sum (by decide : (0 : Rational) < 1)
        (fun index : Quadrant => (reductions.get index).turn) [0, 1, 2, 3]) := by
  let positive : (0 : Rational) < 1 := by decide
  let turns (index : Quadrant) := (reductions.get index).turn
  have mapped := (Turn.Lifted.sum_map positive turns quadrant ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8))).symm
  have order : ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).map quadrant =
      ([0, 1, 2, 3] : List Quadrant) ++ [0, 1, 2, 3] := rfl
  exact mapped.trans ((congrArg (Turn.Lifted.sum positive turns) order).trans
    (Turn.Lifted.sum_append positive turns [0, 1, 2, 3] [0, 1, 2, 3]))

end PeriodTests

end Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas (CellPreimage CellCoverage CellImages)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector (Boundaries)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.RationalCurve

universe v

variable {Cell : Type v} (boundaries : Boundaries)
  (triangleCell capCell : Fin 8 → Cell) (cellFace : Cell → Fin 8)
  (boxes : Cell → Box) (maps : Cell → RationalMap) (word : List Cell)
  (triangleFace : ∀ face, cellFace (triangleCell face) = face)
  (capFace : ∀ face, cellFace (capCell face) = face)
  (triangleActive : ∀ face, triangleCell face ∈ word) (capActive : ∀ face, capCell face ∈ word)
  (triangleBox : ∀ face, boxes (triangleCell face) = Box.unit)
  (capBox : ∀ face, boxes (capCell face) = Box.unit)
  (prepared : ∀ face, Turning.Prepared (boundaries.curve (quadrant face) 1) 0 1)
  (triangleOriginal : ∀ face, maps (triangleCell face) = Radial.Map.ofQuadrant (quadrant face))
  (capOriginal : ∀ face, maps (capCell face) = Sector.Cap.Map.ofPrepared (prepared face))

/-- Adopt the original triangle-or-cap inverse at a specified physical face's actual inverse coordinate.

The saved branch chooses its same original cell occurrence and bounded
parameter. Both original map factories and the original face chart derive
the physical image, including the primary and complementary face owners.
-/
def cellPreimage (face : Fin 8) (ambient : Vector3 Rational) (inside : Region face ambient)
    (saved : SectorParameters boundaries (quadrant face) (coordinates face ambient)) :
    CellPreimage position cellFace boxes maps word face ambient := by
  apply Surfaces.Atlas.Chart.cellPreimage chart face ambient inside
  cases saved with
  | inl triangle =>
      refine ⟨triangleCell face, triangle.val, triangleActive face, triangleFace face, ?_, ?_, ?_⟩
      · rewrite [triangleBox face]
        exact ⟨triangle.property.2.1, triangle.property.2.2.1,
          triangle.property.2.2.2.1, triangle.property.2.2.2.2.1⟩
      · rewrite [triangleOriginal face]
        exact Radial.Map.defined _ _
      · rewrite [triangleOriginal face, Radial.Map.eval]
        exact triangle.property.2.2.2.2.2
  | inr cap =>
      refine ⟨capCell face, cap.val, capActive face, capFace face, ?_, ?_, ?_⟩
      · rewrite [capBox face]
        exact ⟨cap.property.2.1, cap.property.2.2.1, cap.property.2.2.2.1, cap.property.2.2.2.2.1⟩
      · rewrite [capOriginal face]
        exact Sector.Cap.Map.defined _ _
      · rewrite [capOriginal face, Sector.Cap.Map.eval]
        exact cap.property.2.2.2.2.2

/-- Physical adoption preserves the original triangle/cap branch and its exact stored square point. -/
theorem cellPreimage_original (face : Fin 8) (ambient : Vector3 Rational) (inside : Region face ambient)
    (saved : SectorParameters boundaries (quadrant face) (coordinates face ambient)) :
    (cellPreimage boundaries triangleCell capCell cellFace boxes maps word
      triangleFace capFace triangleActive capActive triangleBox capBox prepared triangleOriginal capOriginal
      face ambient inside saved).1 = (match saved with
        | .inl _ => triangleCell face
        | .inr _ => capCell face) ∧
      (cellPreimage boundaries triangleCell capCell cellFace boxes maps word
        triangleFace capFace triangleActive capActive triangleBox capBox prepared triangleOriginal capOriginal
        face ambient inside saved).2.val = saved.point := by
  cases saved <;>
    dsimp only [cellPreimage, SectorParameters.point] <;>
    exact Surfaces.Atlas.Chart.cellPreimage_original _ _ _ _ _

/-- Every point of each original physical face has a bounded preimage in its original two-cell word.

The producer is the existing triangle-first dissection at the original
inverse coordinate, not a supplied preimage or a newly defined physical
region. Its two map occurrences, parameter boxes and branch are preserved.
-/
def cellCoverage : CellCoverage position Region cellFace boxes maps word :=
  fun face ambient inside => cellPreimage boundaries triangleCell capCell cellFace boxes maps word
    triangleFace capFace triangleActive capActive triangleBox capBox prepared triangleOriginal capOriginal
    face ambient inside (SectorParameters.ofPoint boundaries (quadrant face)
      (coordinates face ambient) ((chart face).coordinates_mem ambient inside))

include triangleBox capBox prepared triangleOriginal capOriginal in
/-- The two original dissection maps stay inside their assigned physical faces on their complete closed boxes.

The finite word classification retains the supplied cell labels and their
face assignment. Original triangle and cap containment, followed by each
original chart's image law, proves containment without an area comparison.
-/
theorem cellImages
    (classified : ∀ cell, cell ∈ word → cell = triangleCell (cellFace cell) ∨ cell = capCell (cellFace cell)) :
    CellImages position Region cellFace boxes maps word := by
  apply Surfaces.Atlas.Chart.cellImages chart
  intro cell member parameter inside
  rcases classified cell member with triangle | cap
  · have box := triangleBox (cellFace cell)
    have original := triangleOriginal (cellFace cell)
    rewrite [← triangle] at box original
    rewrite [box] at inside
    rewrite [original]
    exact ⟨Radial.Map.defined _ _,
      (Radial.Map.contains _ parameter inside.1 inside.2.1 inside.2.2.1 inside.2.2.2).1⟩
  · have box := capBox (cellFace cell)
    have original := capOriginal (cellFace cell)
    rewrite [← cap] at box original
    rewrite [box] at inside
    rewrite [original]
    exact ⟨Sector.Cap.Map.defined _ _,
      (Sector.Cap.Map.contains (prepared (cellFace cell)) parameter
        inside.1 inside.2.1 inside.2.2.1 inside.2.2.2).1⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection

end
