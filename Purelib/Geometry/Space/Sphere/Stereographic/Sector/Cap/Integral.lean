module

public import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
public import Purelib.Geometry.Plane.Metric.Curvature.Values

import Purelib.Geometry.Plane.PolynomialForm
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Polynomial.Differential
public import Purelib.Geometry.Rational.Box.Polynomial.Integral
import Purelib.Geometry.Rational.Box.Polynomial.Program
import Purelib.Polynomial.Multivariate.Rational.Integral.Bounds
import Purelib.Integration.Program.Gaussian.Cached.Basic
import Purelib.Data.Rat.Bounds.Square
-- The exposed program retains the original finite numerator certificate for its actual error scale.
public import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Actual density source programs on the original chord caps

The unchanged original rational cap map covers its original region from
the same original unit box. Genuine differentiated coefficient models
supply actual polynomial boundary caches. Their whole-box density errors
pay the original interior moments and shared boundary-family program
coherence. No cap integral is assigned from an outer period or Euler data.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Integral

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration
open Purelib.Approximation.Rational
open Purelib.RationalFunctions.Curve.RationalCurve

variable {map : RationalMap} {boundaries : Boundaries} {index : Quadrant}

/-- The original cap map sends each point of the same retained unit box into its actual original cap. -/
theorem contains (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (point : Point Rational)
    (inside : Box.unit.Contains ⟨point.x, point.y⟩) : Contains index (map.eval point) := by
  cases same
  exact Map.contains prepared point inside.1 inside.2.1 inside.2.2.1 inside.2.2.2

/-- Every original cap point has its actual rational preimage in the same original unit box and original map. -/
theorem covers (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (original : Point Rational) (inside : Contains index original) :
    Box.unit.Contains ⟨(coordinates index original).x, (coordinates index original).y⟩ ∧
      map.eval (coordinates index original) = original := by
  have bounds := Cap.covers boundaries index original inside
  refine ⟨⟨bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2.1⟩, ?_⟩
  cases same
  exact Map.covers prepared original inside

/-- Retain the original four-side cache of the same actual doubled-depth cap coefficient bank. -/
@[expose] def boundary (stage : Nat) :=
  let original := Polynomial.coefficients (2 * stage)
  Primitive.Polynomial.boundary Box.unit original

/-- The actual original rectangle moment of the same genuinely differentiated cap model. -/
@[expose] def moment (stage : Nat) : Rational :=
  Sparse.rectangleIntegral Box.unit (PolynomialForm.exterior (Polynomial.coefficients (2 * stage)))

/-- The actual differentiated cap density model pays the original scale-sixty-four geometric request. -/
theorem density_error_quarter (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map)
    (stage : Nat) (point : Point Rational)
    (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1) (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    (density.eval (Point.environment (map.eval point)) * expressions.determinant.eval (Point.environment point) -
      (PolynomialForm.exterior (Polynomial.coefficients (2 * stage))).eval (Point.environment point)) ^ 2 ≤
        quarterRadius 64 stage := by
  have paid := Polynomial.density_error_rate prepared same expressions stage point
    scaleLower scaleUpper timeLower timeUpper
  apply paid.trans_eq
  have power : ((1 / 2 : Rational) ^ stage) ^ 2 = ((1 / 2 : Rational) ^ 2) ^ stage := by
    rewrite [← pow_mul, Nat.mul_comm stage 2, pow_mul]
    rfl
  rewrite [quarterRadius_eq_mul_pow]
  calc
    _ = 64 * ((1 / 2 : Rational) ^ stage) ^ 2 := by ring1
    _ = _ := by rewrite [power, show (1 / 2 : Rational) ^ 2 = 1 / 4 by decide]; rfl

/-- Actual later differentiated cap models have a whole-box difference paid by the original earlier request. -/
theorem coefficient_difference (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map)
    {earlier later : Nat} (ordered : earlier ≤ later) (point : Point Rational)
    (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1) (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    ((PolynomialForm.exterior (Polynomial.coefficients (2 * later))).eval (Point.environment point) -
      (PolynomialForm.exterior (Polynomial.coefficients (2 * earlier))).eval (Point.environment point)) ^ 2 ≤
        quarterRadius 256 earlier := by
  let center := density.eval (Point.environment (map.eval point)) *
    expressions.determinant.eval (Point.environment point)
  let first := (PolynomialForm.exterior (Polynomial.coefficients (2 * earlier))).eval (Point.environment point)
  let second := (PolynomialForm.exterior (Polynomial.coefficients (2 * later))).eval (Point.environment point)
  have firstPaid := density_error_quarter prepared same expressions earlier point
    scaleLower scaleUpper timeLower timeUpper
  have secondPaid := density_error_quarter prepared same expressions later point
    scaleLower scaleUpper timeLower timeUpper
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct firstPaid secondPaid) (by decide : (0 : Rational) ≤ 2)
  have scaleNonnegative : (0 : Rational) ≤ 64 :=
    Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 64) (Nat.zero_le 64)
  have order := quarterRadius_antitone scaleNonnegative ordered
  have laterPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (quarterRadius 64 earlier)) order)
    (by decide : (0 : Rational) ≤ 2)
  change (second - first) ^ 2 ≤ _
  calc
    _ = ((center - first) + (second - center)) ^ 2 := by ring1
    _ ≤ 2 * ((center - first) ^ 2 + (second - center) ^ 2) :=
      Bounds.Square.add_sq_le_two _ _
    _ = 2 * ((center - first) ^ 2 + (center - second) ^ 2) := by ring1
    _ ≤ 2 * (quarterRadius 64 earlier + quarterRadius 64 later) := paid
    _ ≤ 2 * (quarterRadius 64 earlier + quarterRadius 64 earlier) := laterPaid
    _ = _ := by simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow]; ring1

/-- Actual original cap moments inherit their finite request from genuine whole-box coefficient differences. -/
theorem moment_later (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map)
    {earlier later : Nat} (ordered : earlier ≤ later) :
    (moment later - moment earlier) ^ 2 ≤ quarterRadius 1024 earlier := by
  have paid := Sparse.rectangleIntegral_sq_le_four Box.unit
    (Sparse.sub (PolynomialForm.exterior (Polynomial.coefficients (2 * later)))
      (PolynomialForm.exterior (Polynomial.coefficients (2 * earlier))))
    (quarterRadius 256 earlier) (by
      intro abscissa ordinate scaleLower scaleUpper timeLower timeUpper
      rewrite [Sparse.eval_sub]
      exact coefficient_difference prepared same expressions ordered ⟨abscissa, ordinate⟩
        scaleLower scaleUpper timeLower timeUpper)
  rewrite [Sparse.rectangleIntegral_sub] at paid
  change (moment later - moment earlier) ^ 2 ≤
    4 * quarterRadius 256 earlier * ((1 - 0 : Rational) * (1 - 0)) ^ 2 at paid
  calc
    _ ≤ _ := paid
    _ = _ := by simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow]; ring1

/-- The exact dependent family of original boundary caches indexed by the same doubled-depth cap coefficient bank. -/
abbrev ModelFamily := PolynomialBoundary.Family (box := Box.unit)
  (fun depth => Polynomial.coefficients (2 * depth) 0) (fun depth => Polynomial.coefficients (2 * depth) 1)

/-- The original cap boundary integral family has the actual coherence derived from its same interior moments. -/
theorem boundary_coherent (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map) (family : ModelFamily) :
    PolynomialBoundary.Family.Coherent family 1024 := by
  intro earlier later ordered
  have derived := @PolynomialBoundary.Family.coherent_of_residual Box.unit
    (fun depth => Polynomial.coefficients (2 * depth) 0) (fun depth => Polynomial.coefficients (2 * depth) 1) family
    (fun point => density.eval (Point.environment (map.eval ⟨point.re, point.im⟩)) *
      expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩)) 64
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 64) (Nat.zero_le 64))
    (fun stage point inside => density_error_quarter prepared same expressions stage ⟨point.re, point.im⟩
      inside.1 inside.2.1 inside.2.2.1 inside.2.2.2)
  have scale : 16 * (64 : Rational) *
      ((Box.unit.xUpper - Box.unit.xLower) * (Box.unit.yUpper - Box.unit.yLower)) ^ 2 = 1024 := by
    change ((16 : Nat) : Rational) * ((64 : Nat) : Rational) * ((1 - 0) * (1 - 0)) ^ 2 = ((1024 : Nat) : Rational)
    rewrite [Fraction.Cast.natCast_eq_fromInt, Fraction.Cast.natCast_eq_fromInt, Fraction.Cast.natCast_eq_fromInt]
    decide
  have paid := @derived earlier later ordered
  rewrite [scale] at paid
  exact paid

/-- Adopt a supplied original cap boundary-cache family through the same original source-program builder.

The unchanged original map and derivative bank prove coherence for the
actual supplied coefficient-indexed caches. Their family is passed directly
to the shared constructor, without rebuilding a boundary factory or
assuming a boundary-period value.
-/
@[expose] def programOfFamily (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map)
    (family : ModelFamily) : CachedProgram :=
  PolynomialBoundary.Family.program family 1024
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 1024) (Nat.zero_le 1024))
    (boundary_coherent prepared same expressions family)

/-- Each adopted cap program sample reads its same actual supplied original boundary-cache integral. -/
theorem programOfFamily_sample (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map)
    (family : ModelFamily) (depth : Nat) :
    (programOfFamily prepared same expressions family).approximation.sample depth = (family depth).integral :=
  PolynomialBoundary.Family.program_sample family 1024
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 1024) (Nat.zero_le 1024))
    (boundary_coherent prepared same expressions family) depth

/-- The supplied original cap program integrates sphere density through its same map, derivative bank and family.

The unchanged rational map and original differentiated coefficient models
prove the whole-box residual. Its actual program is adopted by the erased
construction equality and retains the same supplied boundary caches. The
integral certificate concerns this original pulled density independently
of an outer period, winding or Euler value.
-/
theorem integrates (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map)
    (family : ModelFamily) (program : CachedProgram)
    (program_eq : program = programOfFamily prepared same expressions family) :
    PolynomialBoundary.Family.Integrates family
      (fun point => density.eval (Point.environment (map.eval ⟨point.re, point.im⟩)) *
        expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩)) 64 program := by
  apply PolynomialBoundary.Family.Integrates.ofProgram family _ 64
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 64) (Nat.zero_le 64))
    1024 (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 1024) (Nat.zero_le 1024))
    (boundary_coherent prepared same expressions family)
    (Fraction.Cast.Order.natCast_le_direct (m := 64) (n := 1024) (by decide)) program program_eq
  intro stage point inside
  exact density_error_quarter prepared same expressions stage ⟨point.re, point.im⟩
    inside.1 inside.2.1 inside.2.2.1 inside.2.2.2

/-- Every original cap point has its genuine density residual at its actual rational inverse coordinate. -/
theorem region_residual (arc : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared arc) (expressions : RationalMap.Expressions map)
    (stage : Nat) (original : Point Rational) (inside : Contains index original) :
    (density.eval (Point.environment original) *
        expressions.determinant.eval (Point.environment (coordinates index original)) -
      (PolynomialForm.exterior (Polynomial.coefficients (2 * stage))).eval
        (Point.environment (coordinates index original))) ^ 2 ≤ quarterRadius 64 stage := by
  have inverse := covers arc same original inside
  have paid := density_error_quarter arc same expressions stage (coordinates index original)
    inverse.1.1 inverse.1.2.1 inverse.1.2.2.1 inverse.1.2.2.2
  rewrite [inverse.2] at paid
  exact paid

/-- The original prepared cap-program cache pays the genuine density residual at every original cap point.

The actual rational inverse and whole-cap coverage law supply the same
original box coordinate. Its source sample and residual use the retained
program's original selected index, with the same map and differential bank;
no radial inverse assumption or replacement source stage is used.
-/
theorem prepared_region_residual (arc : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared arc) (expressions : RationalMap.Expressions map)
    (family : ModelFamily) (program : CachedProgram)
    (program_eq : program = programOfFamily arc same expressions family) {request : CertifiedProgram.Request}
    (prepared : CertifiedProgram.Program.Prepared program request)
    (original : Point Rational) (inside : Contains index original) :
    (density.eval (Point.environment original) *
        expressions.determinant.eval (Point.environment (coordinates index original)) -
      (PolynomialForm.exterior (Polynomial.coefficients (2 * prepared.index))).eval
        (Point.environment (coordinates index original))) ^ 2 < request.target := by
  have inverse := covers arc same original inside
  have paid := (integrates arc same expressions family program program_eq).prepared_residual prepared
    ⟨(coordinates index original).x, (coordinates index original).y⟩ inverse.1
  change (density.eval (Point.environment (map.eval (coordinates index original))) * _ - _) ^ 2 < _ at paid
  rewrite [inverse.2] at paid
  exact paid

/-- Construct the actual cap density program from its original canonical boundary factory and geometric evidence. -/
@[expose] def program (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map) : CachedProgram :=
  programOfFamily prepared same expressions boundary

/-- Each actual original cap program sample reads the same genuinely differentiated interior model moment. -/
theorem program_sample (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map) (depth : Nat) :
    (program prepared same expressions).approximation.sample depth = (⟨moment depth, 0⟩ : Canonical) :=
  (programOfFamily_sample prepared same expressions boundary depth).trans (boundary depth).green

/-- The supplied original cap area program integrates genuine sphere curvature on its same retained curved-region map.

The original differentiated models and actual cap inverse already prove
the density residual. The supplied original curvature family derives its
metric meaning at each true image. The independent program, family, model
depths, signed Jacobian and all request payments remain unchanged, including
the forward readings of collapsed parameter edges.
-/
theorem curvature_integrates
    {metricPartials : Field.Expressions Stereographic.metric}
    {connection : Connection.Expressions Stereographic.metric metricPartials}
    {curvature : Curvature.Expressions connection}
    (scaled : Connection.Scaled curvature densityFactor.factorization)
    (values : ∀ point : Point Rational, Curvature.Values connection point (metric_admitted point))
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (same : map = Map.ofPrepared prepared) (expressions : RationalMap.Expressions map)
    (family : ModelFamily) (program : CachedProgram)
    (programOriginal : program = programOfFamily prepared same expressions family) :
    PolynomialBoundary.Family.Integrates family
      (fun point => scaled.curvatureCoefficient.eval (Point.environment (map.eval ⟨point.re, point.im⟩)) *
        expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩)) 64 program := by
  have original := integrates prepared same expressions family program programOriginal
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro stage point inside
  rewrite [scaled_curvature_density scaled (values (map.eval ⟨point.re, point.im⟩)).curvature]
  exact original.residual stage point inside

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Integral
