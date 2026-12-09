module

public import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
public import Purelib.Geometry.Plane.Metric.Curvature.Values

import Purelib.Geometry.Plane.PolynomialForm.Pullback
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Map
public import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial.Pullback.Bounds
public import Purelib.Geometry.Rational.Box.Polynomial.Integral
import Purelib.Geometry.Rational.Box.Polynomial.Program
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.RationalMap.Polynomial
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Multivariate.Rational.Geometric
import Purelib.Polynomial.Multivariate.Rational.Integral
import Purelib.Polynomial.Multivariate.Rational.Integral.Bounds
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Vector.Basic
import Purelib.Integration.Program.Gaussian.Cached.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Actual finite density integral models on original axis triangles

The original triangle map covers its original region from the actual unit
parameter box. Each stage pulls the genuine differentiated sphere model
through the supplied original map bank and adopts its same Green boundary
into the original finite source compiler. Whole-box coefficient bounds pay
the genuine iterated interior moments; no curvature value is assigned from
Euler data or winding.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Integral

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration
open Purelib.Approximation.Rational

variable {map : RationalMap} {index : Quadrant}

/-- The same original map sends each retained parameter-box point into its original triangle. -/
theorem contains (same : map = Radial.Map.ofQuadrant index) (point : Point Rational)
    (inside : Box.unit.Contains ⟨point.x, point.y⟩) : Triangle.Contains index (map.eval point) := by
  cases same
  exact Radial.Map.contains index point inside.1 inside.2.1 inside.2.2.1 inside.2.2.2

/-- Every original triangle point has its actual computed inverse in the retained parameter box and original map. -/
theorem covers (same : map = Radial.Map.ofQuadrant index) (original : Point Rational)
    (inside : Triangle.Contains index original) :
    Box.unit.Contains ⟨(Radial.coordinates index original).x, (Radial.coordinates index original).y⟩ ∧
      map.eval (Radial.coordinates index original) = original := by
  have bounds := Radial.covers index original inside
  refine ⟨⟨bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2.1⟩, ?_⟩
  cases same
  exact Radial.Map.covers index original inside

/-- Pull the same original doubled-depth model bank through the supplied original first-partial bank. -/
@[expose] def coefficients (expressions : RationalMap.Expressions map) (stage : Nat) :
    VectorData (Sparse Rational 2) 2 :=
  let original := Primitive.Polynomial.coefficients (2 * stage)
  PolynomialForm.Pullback.coefficients expressions original

/-- Retain the original actual four-side Green cache of that same pulled coefficient bank. -/
@[expose] def boundary (expressions : RationalMap.Expressions map) (stage : Nat) :=
  let original := coefficients expressions stage
  Primitive.Polynomial.boundary Box.unit original

/-- Composing the parameter before its finite recurrence gives the same canonical polynomial. -/
private theorem composeGeometric (parameter : Sparse Rational 2) (coordinates : Fin 2 → Sparse Rational 2)
    (depth : Nat) : (Sparse.Geometric.sum parameter depth).compose coordinates =
      Sparse.Geometric.sum (parameter.compose coordinates) depth := by
  induction depth with
  | zero => exact Sparse.compose_constant _ _
  | succ depth earlier =>
      rw [Sparse.Geometric.sum_succ, Sparse.compose_add, Sparse.compose_constant, Sparse.compose_mul, earlier,
        Sparse.Geometric.sum_succ]

/-- The contracted coordinate products share a common polynomial factor. -/
private theorem contractFactor (a b c d factor : Sparse Rational 2) :
    Sparse.mul (Sparse.sub (Sparse.mul a b) (Sparse.mul c d)) factor =
      Sparse.add (Sparse.mul (Sparse.neg (Sparse.mul c factor)) d) (Sparse.mul (Sparse.mul a factor) b) := by
  change (a * b - c * d) * factor = -(c * factor) * d + (a * factor) * b
  ring1

/-- Pull back the two original coefficients with one shared finite geometric recurrence.

Compose the small parameter once and apply its geometric factor after
contracting each pair of coordinate numerator and first-partial entries.
-/
private def factoredCoefficients (expressions : RationalMap.Expressions map) (stage : Nat) :
    VectorData (Sparse Rational 2) 2 :=
  let coordinates := fun component => (Point.environment map component).numerator
  let parameter := Primitive.Polynomial.parameter.compose coordinates
  let factor := Sparse.Geometric.sum parameter (2 * stage)
  let first := ((RationalFunction.coordinate (arity := 2) 0).numerator).compose coordinates
  let second := ((RationalFunction.coordinate (arity := 2) 1).numerator).compose coordinates
  vectorOfFn (fun direction => Sparse.mul
    (Sparse.sub
      (Sparse.mul first ((expressions.first.get direction).get 1).numerator)
      (Sparse.mul second ((expressions.first.get direction).get 0).numerator)) factor)

/-- The shared recurrence produces the entire original canonical coefficient bank. -/
private theorem factoredCoefficients_eq (expressions : RationalMap.Expressions map) (stage : Nat) :
    factoredCoefficients expressions stage = coefficients expressions stage := by
  apply vector_ext
  intro direction
  rw [coefficients, PolynomialForm.Pullback.coefficients_get]
  simp only [factoredCoefficients, vectorOfFn_apply, Primitive.Polynomial.coefficients_first,
    Primitive.Polynomial.coefficients_second, Sparse.compose_neg, Sparse.compose_mul, composeGeometric]
  exact contractFactor _ _ _ _ _

/-- Retain the original triangle boundary using a shared pulled-back geometric recurrence.

The same ordered side cache is built on the computed coefficient bank;
its exact bank equality supplies the original dependent coefficient indices.
-/
def factoredBoundary (expressions : RationalMap.Expressions map) (stage : Nat) :
    PolynomialBoundary Box.unit (coefficients expressions stage 0) (coefficients expressions stage 1) :=
  factoredCoefficients_eq expressions stage ▸
    Primitive.Polynomial.boundary Box.unit (factoredCoefficients expressions stage)

/-- The factored construction retains exactly the same whole four-side boundary. -/
theorem factoredBoundary_eq (expressions : RationalMap.Expressions map) (stage : Nat) :
    factoredBoundary expressions stage = boundary expressions stage := by
  have transport (first last : VectorData (Sparse Rational 2) 2) (same : first = last) :
      (same ▸ Primitive.Polynomial.boundary Box.unit first : PolynomialBoundary Box.unit (last 0) (last 1)) =
        Primitive.Polynomial.boundary Box.unit last := by
    cases same
    rfl
  exact transport _ _ (factoredCoefficients_eq expressions stage)

/-- The actual original finite rectangle moment of the same pulled differentiated density model. -/
@[expose] def moment (expressions : RationalMap.Expressions map) (stage : Nat) : Rational :=
  Sparse.rectangleIntegral Box.unit (PolynomialForm.exterior (coefficients expressions stage))

/-- The same original triangle-map witness supplies its actual literal unit-denominator certificates. -/
private theorem map_unit (same : map = Radial.Map.ofQuadrant index) : map.UnitDenominators := by
  cases same
  exact Radial.Map.unit_denominators index

/-- Actual unit parameters lie in the original disk through the same original triangle map and region evidence. -/
private theorem image_disk (same : map = Radial.Map.ofQuadrant index) (point : Point Rational)
    (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1) (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    InDisk (map.eval point) := by
  cases same
  exact (Radial.Map.contains index point scaleLower scaleUpper timeLower timeUpper).1.1

/-- The same supplied original determinant cache reads its actual original scale coordinate. -/
private theorem map_determinant (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (point : Point Rational) :
    expressions.determinant.eval (Point.environment point) = point.x := by
  cases same
  exact Radial.Map.determinant_eval index expressions point

/-- The same genuine pulled sphere density pays the original scale-sixty-four whole-box model request. -/
theorem density_error_quarter (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (stage : Nat) (point : Point Rational)
    (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1) (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    (density.eval (Point.environment (map.eval point)) * expressions.determinant.eval (Point.environment point) -
      (PolynomialForm.exterior (coefficients expressions stage)).eval (Point.environment point)) ^ 2 ≤
        quarterRadius 64 stage := by
  have paid := Primitive.Polynomial.Pullback.density_error_quarter (map_unit same) expressions stage point
    (image_disk same point scaleLower scaleUpper timeLower timeUpper)
  rewrite [map_determinant same] at paid
  rewrite [map_determinant same]
  have scaleBound := Arithmetic.pow_le_pow_direct scaleLower scaleUpper 2
  rewrite [one_pow] at scaleBound
  have nonnegative : (0 : Rational) ≤ 64 :=
    Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 64) (Nat.zero_le 64)
  have bounded := Arithmetic.mul_le_mul_of_nonneg_left_direct scaleBound
    (quarterRadius_nonneg nonnegative stage)
  exact paid.trans (bounded.trans_eq (Fraction.Field.mul_one_direct _))

/-- Actual whole-box differentiated model differences pay the original earlier scale-two-hundred-fifty-six request. -/
theorem coefficient_difference (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) {earlier later : Nat} (ordered : earlier ≤ later)
    (point : Point Rational) (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1)
    (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    ((PolynomialForm.exterior (coefficients expressions later)).eval (Point.environment point) -
      (PolynomialForm.exterior (coefficients expressions earlier)).eval (Point.environment point)) ^ 2 ≤
      quarterRadius 256 earlier := by
  have paid := Primitive.Polynomial.Pullback.difference_later (map_unit same) expressions ordered point
    (image_disk same point scaleLower scaleUpper timeLower timeUpper)
  rewrite [map_determinant same] at paid
  have scaleBound := Arithmetic.pow_le_pow_direct scaleLower scaleUpper 2
  rewrite [one_pow] at scaleBound
  have nonnegative : (0 : Rational) ≤ 256 :=
    Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 256) (Nat.zero_le 256)
  have bounded := Arithmetic.mul_le_mul_of_nonneg_left_direct scaleBound
    (quarterRadius_nonneg nonnegative earlier)
  exact paid.trans (bounded.trans_eq (Fraction.Field.mul_one_direct _))

/-- Genuine original interior moments obey a geometric request derived from their actual whole-box density residuals. -/
theorem moment_later (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) {earlier later : Nat} (ordered : earlier ≤ later) :
    (moment expressions later - moment expressions earlier) ^ 2 ≤ quarterRadius 1024 earlier := by
  have paid := Sparse.rectangleIntegral_sq_le_four Box.unit
    (Sparse.sub (PolynomialForm.exterior (coefficients expressions later))
      (PolynomialForm.exterior (coefficients expressions earlier)))
    (quarterRadius 256 earlier) (by
      intro abscissa ordinate scaleLower scaleUpper timeLower timeUpper
      rewrite [Sparse.eval_sub]
      exact coefficient_difference same expressions ordered ⟨abscissa, ordinate⟩
        scaleLower scaleUpper timeLower timeUpper)
  rewrite [Sparse.rectangleIntegral_sub] at paid
  change (moment expressions later - moment expressions earlier) ^ 2 ≤
    4 * quarterRadius 256 earlier * ((1 - 0 : Rational) * (1 - 0)) ^ 2 at paid
  calc
    _ ≤ _ := paid
    _ = _ := by simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow]; ring1

/-- The original whole-region squared-error scale derived from both actual interval estimates. -/
@[expose] def errorScale : Rational := 1024

/-- The actual original squared-error scale is nonnegative by its finite natural numerator. -/
theorem errorScale_nonnegative : (0 : Rational) ≤ errorScale :=
  Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 1024) (Nat.zero_le 1024)

/-- The exact dependent family of original boundary caches indexed by the same triangle coefficient occurrences. -/
abbrev ModelFamily (expressions : RationalMap.Expressions map) :=
  PolynomialBoundary.Family (box := Box.unit)
    (fun depth => coefficients expressions depth 0) (fun depth => coefficients expressions depth 1)

/-- Actual original boundary integral samples inherit the proved whole-triangle moment coherence. -/
theorem boundary_coherent (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (family : ModelFamily expressions) :
    PolynomialBoundary.Family.Coherent family errorScale := by
  intro earlier later ordered
  have derived := @PolynomialBoundary.Family.coherent_of_residual Box.unit
    (fun depth => coefficients expressions depth 0) (fun depth => coefficients expressions depth 1) family
    (fun point => density.eval (Point.environment (map.eval ⟨point.re, point.im⟩)) *
      expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩)) 64
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 64) (Nat.zero_le 64))
    (fun stage point inside => density_error_quarter same expressions stage ⟨point.re, point.im⟩
      inside.1 inside.2.1 inside.2.2.1 inside.2.2.2)
  have scale : 16 * (64 : Rational) *
      ((Box.unit.xUpper - Box.unit.xLower) * (Box.unit.yUpper - Box.unit.yLower)) ^ 2 = errorScale := by
    change ((16 : Nat) : Rational) * ((64 : Nat) : Rational) * ((1 - 0) * (1 - 0)) ^ 2 = ((1024 : Nat) : Rational)
    rewrite [Fraction.Cast.natCast_eq_fromInt, Fraction.Cast.natCast_eq_fromInt, Fraction.Cast.natCast_eq_fromInt]
    decide
  have paid := @derived earlier later ordered
  rewrite [scale] at paid
  exact paid

/-- Adopt a supplied original triangle boundary-cache family through the shared original source builder.

The actual map and retained derivative bank prove coherence for those same
supplied coefficient-indexed caches. The constructor passes that original
family directly to the common program builder; it never substitutes a
reconstructed boundary family.
-/
@[expose] def programOfFamily (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (family : ModelFamily expressions) : CachedProgram :=
  PolynomialBoundary.Family.program family errorScale errorScale_nonnegative
    (boundary_coherent same expressions family)

/-- Every adopted triangle program sample reads the same supplied original boundary-cache integral occurrence. -/
theorem programOfFamily_sample (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (family : ModelFamily expressions) (depth : Nat) :
    (programOfFamily same expressions family).approximation.sample depth = (family depth).integral :=
  PolynomialBoundary.Family.program_sample family errorScale errorScale_nonnegative
    (boundary_coherent same expressions family) depth

/-- The supplied original program integrates genuine sphere density through its same triangle map and family.

The original map witness, first/second expression banks and supplied
boundary family prove the whole-box density residual. The erased program
construction equality identifies its actual source samples with the same
family's Green moments; no replacement program or model family is built.
-/
theorem integrates (same : map = Radial.Map.ofQuadrant index) (expressions : RationalMap.Expressions map)
    (family : ModelFamily expressions) (program : CachedProgram)
    (program_eq : program = programOfFamily same expressions family) :
    PolynomialBoundary.Family.Integrates family
      (fun point => density.eval (Point.environment (map.eval ⟨point.re, point.im⟩)) *
        expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩)) 64 program := by
  apply PolynomialBoundary.Family.Integrates.ofProgram family _ 64
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 64) (Nat.zero_le 64))
    errorScale errorScale_nonnegative (boundary_coherent same expressions family)
    (Fraction.Cast.Order.natCast_le_direct (m := 64) (n := 1024) (by decide)) program program_eq
  intro stage point inside
  exact density_error_quarter same expressions stage ⟨point.re, point.im⟩
    inside.1 inside.2.1 inside.2.2.1 inside.2.2.2

/-- Every original triangle point has its genuine density residual at its actual rational inverse coordinate. -/
theorem region_residual (same : map = Radial.Map.ofQuadrant index) (expressions : RationalMap.Expressions map)
    (stage : Nat) (original : Point Rational) (inside : Triangle.Contains index original) :
    (density.eval (Point.environment original) *
        expressions.determinant.eval (Point.environment (Radial.coordinates index original)) -
      (PolynomialForm.exterior (coefficients expressions stage)).eval
        (Point.environment (Radial.coordinates index original))) ^ 2 ≤ quarterRadius 64 stage := by
  have inverse := covers same original inside
  have paid := density_error_quarter same expressions stage (Radial.coordinates index original)
    inverse.1.1 inverse.1.2.1 inverse.1.2.2.1 inverse.1.2.2.2
  rewrite [inverse.2] at paid
  exact paid

/-- The same supplied prepared triangle-program cache pays genuine density residuals on every original region point.

The original inverse supplies the actual unit-box coordinate, including the
collapsed center convention. The same retained map and original region
coverage law identify its image; the selected index remains that of the
supplied original program preparation.
-/
theorem prepared_region_residual (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (family : ModelFamily expressions) (program : CachedProgram)
    (program_eq : program = programOfFamily same expressions family) {request : CertifiedProgram.Request}
    (prepared : CertifiedProgram.Program.Prepared program request)
    (original : Point Rational) (inside : Triangle.Contains index original) :
    (density.eval (Point.environment original) *
        expressions.determinant.eval (Point.environment (Radial.coordinates index original)) -
      (PolynomialForm.exterior (coefficients expressions prepared.index)).eval
        (Point.environment (Radial.coordinates index original))) ^ 2 < request.target := by
  have inverse := covers same original inside
  have paid := (integrates same expressions family program program_eq).prepared_residual prepared
    ⟨(Radial.coordinates index original).x, (Radial.coordinates index original).y⟩ inverse.1
  change (density.eval (Point.environment (map.eval (Radial.coordinates index original))) * _ - _) ^ 2 < _ at paid
  rewrite [inverse.2] at paid
  exact paid

/-- Construct the actual triangle density program from its original boundary factory and geometric evidence. -/
@[expose] def program (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) : CachedProgram :=
  programOfFamily same expressions (boundary expressions)

/-- Each original triangle program sample reads its actual differentiated interior model moment. -/
theorem program_sample (same : map = Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (depth : Nat) :
    (program same expressions).approximation.sample depth = (⟨moment expressions depth, 0⟩ : Canonical) :=
  (programOfFamily_sample same expressions (boundary expressions) depth).trans (boundary expressions depth).green

/-- The supplied original triangle area program integrates the actual sphere curvature on its genuine forward map.

The original polynomial models already bound the pulled sphere density.
The supplied retained metric/connection/curvature family derives the true
coefficient reading at each image, preserving the same program, boundary
family, residual scale, selected stages and request payment. No inverse of
the collapsed radial boundary is required.
-/
theorem curvature_integrates
    {metricPartials : Field.Expressions Stereographic.metric}
    {connection : Connection.Expressions Stereographic.metric metricPartials}
    {curvature : Curvature.Expressions connection}
    (scaled : Connection.Scaled curvature densityFactor.factorization)
    (values : ∀ point : Point Rational, Curvature.Values connection point (metric_admitted point))
    (same : map = Radial.Map.ofQuadrant index) (expressions : RationalMap.Expressions map)
    (family : ModelFamily expressions) (program : CachedProgram)
    (programOriginal : program = programOfFamily same expressions family) :
    PolynomialBoundary.Family.Integrates family
      (fun point => scaled.curvatureCoefficient.eval (Point.environment (map.eval ⟨point.re, point.im⟩)) *
        expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩)) 64 program := by
  have original := integrates same expressions family program programOriginal
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro stage point inside
  rewrite [scaled_curvature_density scaled (values (map.eval ⟨point.re, point.im⟩)).curvature]
  exact original.residual stage point inside

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Integral
