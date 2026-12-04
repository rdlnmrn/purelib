module

public import Purelib.Data.Vector.Dependent
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Geometry.Plane.PolynomialForm.Pullback
public import Purelib.Geometry.Plane.RationalForm.Curve
public import Purelib.Geometry.Rational.Affine
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source.Curve
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
public import Purelib.Polynomial.Clearance.Pair.Basic
public import Purelib.Polynomial.Clearance.Pair.Cover.Leaves
public import Purelib.Polynomial.Clearance.Pair.Cover.Retained
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation
public import Purelib.Integration.Program.Gaussian.Basic
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.RationalFunctions.Multivariate.Basic
public import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Geometry.Plane.Point.Affine
public import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Polynomial.Multivariate.Composition
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Tactic.Ring

/-! # Original directed boundary rays and physical sources of graph strips -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip

open Purelib.Data
open Purelib.Data renaming Vector → VectorData
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Clearance
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Rat.Interval (Bounds)

namespace Boundary

/-- The four original directed box edges use the counterclockwise order bottom, right, top, left. -/
public abbrev Index := Fin 4

/-- The four original directed side codes exhaust the bounded index. -/
private theorem index_cases (index : Index) : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide +revert

/-- Adopt the same rational point as its Gaussian coordinate pair. -/
public abbrev point (value : Canonical) : Point Rational := ⟨value.re, value.im⟩

/-- The original signed displacement between the two endpoints of a directed box side. -/
@[expose] public def displacement (strip : GraphStrip) (side : Index) : Canonical :=
  Corners.sideFinish strip.box side - Corners.sideStart strip.box side

/-- The affine clock sends the first coordinate to the original signed segment of this box side. -/
@[expose] public def clock (strip : GraphStrip) (side : Index) : RationalMap :=
  let direction := displacement strip side
  RationalMap.Affine.ofMatrix ⟨direction.re, 0, direction.im, 0⟩ (point (Corners.sideStart strip.box side))

/-- The exact original affine parameter point on the directed side. -/
public def parameter (strip : GraphStrip) (side : Index) (time : Rational) : Point Rational :=
  (clock strip side).eval ⟨time, 0⟩

/-- The original side parameter evaluates the affine clock at that first coordinate. -/
public theorem parameter_eq_clock (strip : GraphStrip) (side : Index) (time : Rational) :
    parameter strip side time = (clock strip side).eval ⟨time, 0⟩ := by rfl

/-- The original signed coordinate displacement is the affine clock velocity. -/
public def velocity (strip : GraphStrip) (side : Index) : Point Rational :=
  point (displacement strip side)

/-- The affine clock velocity is the plane vector of the signed side displacement. -/
public theorem velocity_eq_point (strip : GraphStrip) (side : Index) :
    velocity strip side = point (Corners.sideFinish strip.box side - Corners.sideStart strip.box side) := by rfl

/-- The actual affine clock is defined on the original axis. -/
private theorem clock_defined (strip : GraphStrip) (side : Index) (time : Rational) :
    (clock strip side).Defined ⟨time, 0⟩ :=
  RationalMap.Affine.defined _ _ _

/-- The same exact clock reads the existing signed affine box segment. -/
public theorem parameter_eq (strip : GraphStrip) (side : Index) (time : Rational) :
    let position := parameter strip side time
    (⟨position.x, position.y⟩ : Canonical) =
      Affine.line (Corners.sideStart strip.box side)
        (Corners.sideFinish strip.box side - Corners.sideStart strip.box side) time := by
  dsimp only [parameter, clock]
  rw [RationalMap.Affine.eval]
  apply Gaussian.Basic.ext
  all_goals
    dsimp only [Point.Affine.translationPoint, transform, point, displacement, Affine.line,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
    rw [Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1

/-- The actual affine clock derivative uses the signed displacement from the same original box face. -/
public theorem velocity_eq (strip : GraphStrip) (side : Index) :
    let direction := velocity strip side
    (⟨direction.x, direction.y⟩ : Canonical) =
      Corners.sideFinish strip.box side - Corners.sideStart strip.box side := by
  unfold velocity displacement
  exact Gaussian.Basic.ext rfl rfl

/-- The original affine side remains in the same closed source box throughout its unit clock. -/
public theorem parameter_mem (strip : GraphStrip) (side : Index) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let source := parameter strip side time
    strip.box.Contains ⟨source.x, source.y⟩ := by
  dsimp only
  rw [parameter_eq]
  let start := Corners.sideStart strip.box side
  let finish := Corners.sideFinish strip.box side
  have first := Corners.sideStart_inside strip.box side
  have last := Corners.sideFinish_inside strip.box side
  have real : (Affine.line start (finish - start) time).re = start.re + time * (finish.re - start.re) := by
    dsimp only [Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.mul_re, Gaussian.Basic.sub_re]
    rw [Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1
  have imag : (Affine.line start (finish - start) time).im = start.im + time * (finish.im - start.im) := by
    dsimp only [Affine.line, Gaussian.Basic.add_im, Gaussian.Basic.mul_im, Gaussian.Basic.sub_im]
    rw [Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1
  change strip.box.xLower ≤ (Affine.line start (finish - start) time).re ∧
    (Affine.line start (finish - start) time).re ≤ strip.box.xUpper ∧
      strip.box.yLower ≤ (Affine.line start (finish - start) time).im ∧
      (Affine.line start (finish - start) time).im ≤ strip.box.yUpper
  rw [real, imag]
  have horizontal := Box.coordinate_between ⟨first.1, first.2.1⟩ ⟨last.1, last.2.1⟩ ⟨lower, upper⟩
  exact ⟨horizontal.1, horizontal.2, Box.coordinate_between first.2.2 last.2.2 ⟨lower, upper⟩⟩

/-- The physical side map is the actual chart composed with the signed original box clock. -/
@[expose] public def image (strip : GraphStrip) (side : Index) : RationalMap :=
  strip.forward.compose (clock strip side)

/-- The original affine side clock preserves the chart coordinate denominator at its actual image. -/
public theorem image_denominator (strip : GraphStrip) (side : Index) (time : Rational) (component : Fin 2) :
    (environment (image strip side) component).denominator.eval (environment (⟨time, 0⟩ : Point Rational)) =
      (environment strip.forward component).denominator.eval (environment (parameter strip side time)) := by
  let coordinates := environment (clock strip side)
  let native : Point Rational := ⟨time, 0⟩
  have unit (index : Fin 2) : (coordinates index).denominator = Sparse.constant 1 :=
    RationalMap.Affine.coordinate_denominator _ _ index
  have read (index : Fin 2) : (coordinates index).numerator.eval (environment native) =
      environment (parameter strip side time) index := by
    have defined := (clock strip side).coordinate_defined native (clock_defined strip side time) index
    have value := (coordinates index).numerator_eval (environment native) defined
    rw [unit index, Sparse.eval_constant, Rat.Fraction.Field.mul_one_direct] at value
    exact value.trans ((clock strip side).coordinate_eval native index).symm
  unfold image
  rw [RationalMap.coordinate_compose, RationalFunction.compose_of_unit_coordinates _ _ unit]
  change ((environment strip.forward component).denominator.compose
    (fun index => (coordinates index).numerator)).eval (environment native) = _
  rw [Sparse.eval_compose]
  exact Sparse.eval_congr _ _ _ read

attribute [local irreducible] image in
set_option genInjectivity false in
/-- The actual restricted side curve and its saved formal differential of the same original image map. -/
public structure Side (strip : GraphStrip) (side : Index) where
  /-- The common-denominator restriction of the original image map. -/
  line : RationalMap.Horizontal (image strip side) 0
  /-- The original quotient's saved derivative tables. -/
  differential : line.curve.Differential

namespace Side

variable {strip : GraphStrip} {side : Index}

/-- Restrict the original image side and prepare its own differential once. -/
@[expose] public def ofStrip (strip : GraphStrip) (side : Index) : Side strip side :=
  let line := RationalMap.Horizontal.ofMap (image strip side) 0
  ⟨line, .ofCurve line.curve⟩

/-- Read the same original image curve without preparing any new coefficient data. -/
public abbrev curve (saved : Side strip side) : RationalCurve := saved.line.curve

/-- The actual graph chart is defined at the same retained original side parameter. -/
public theorem map_defined (regular : strip.Regular) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    strip.forward.Defined (parameter strip side time) :=
  let inside := parameter_mem strip side time lower upper
  GraphStrip.forward_defined regular _ ⟨inside.1, inside.2.1⟩

/-- The actual position map for the original side is defined on its whole unit clock. -/
public theorem image_defined (regular : strip.Regular) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (image strip side).Defined ⟨time, 0⟩ :=
  RationalMap.compose_defined strip.forward (clock strip side) _ (clock_defined strip side time)
    (map_defined (side := side) regular time lower upper)

/-- The actual image position map reads the chart at the same retained boundary parameter. -/
public theorem image_eval (regular : strip.Regular) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (image strip side).eval ⟨time, 0⟩ = strip.forward.eval (parameter strip side time) :=
  RationalMap.compose_eval strip.forward (clock strip side) ⟨time, 0⟩ (clock_defined strip side time)
    (map_defined (side := side) regular time lower upper)

/-- The exact physical position map for a side remains in its original strip. -/
public theorem image_mem (regular : strip.Regular) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    strip.Contains ((image strip side).eval ⟨time, 0⟩) := by
  rw [image_eval regular time lower upper]
  exact (GraphStrip.chart regular).image_mem _ (parameter_mem strip side time lower upper)

/-- The physical quotient side has both original coordinate denominators at every original clock time. -/
public theorem defined (saved : Side strip side) (regular : strip.Regular) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : saved.curve.denominatorAt time ≠ 0 :=
  saved.line.defined time (image_defined (side := side) regular time lower upper)

/-- The physical side reads the actual chart at the same signed point of the original parameter box. -/
public theorem eval (saved : Side strip side) (regular : strip.Regular) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let position := strip.forward.eval (parameter strip side time)
    saved.curve.point time = ⟨position.x, position.y⟩ := by
  have read := saved.line.point time (image_defined (side := side) regular time lower upper)
  have source := image_eval (side := side) regular time lower upper
  exact read.trans (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Canonical)) source)

/-- The same saved quotient tangent reads the actual chart Jacobian on the signed original side displacement. -/
public theorem tangent (saved : Side strip side) (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let action := transform (Matrix.RationalFunctions.eval (environment (parameter strip side time))
      expressions.jacobian) (velocity strip side)
    saved.differential.tangent time = ⟨action.x, action.y⟩ := by
  let inner := clock strip side
  let original := RationalMap.Horizontal.ofMap inner 0
  let differential := RationalCurve.Differential.ofCurve original.curve
  let innerExpressions := RationalMap.Expressions.ofMap inner
  have innerDefined := clock_defined strip side time
  have read := RationalMap.Horizontal.tangent_compose (outer := strip.forward) (inner := inner)
    (composite := image strip side) rfl original saved.line differential saved.differential expressions innerExpressions
    (RationalMap.Expressions.ofMap (image strip side)) time innerDefined
    (map_defined (side := side) regular time lower upper)
  have originalTangent := original.tangent differential innerExpressions time innerDefined
  have affine := RationalMap.Affine.jacobian _ _ (map := inner) rfl innerExpressions ⟨time, 0⟩
  rw [innerExpressions.jacobian_eq] at affine
  have real := congrArg Matrix.a affine
  have imag := congrArg Matrix.c affine
  have originalVelocity : differential.tangent time = displacement strip side := by
    rw [originalTangent]
    exact Gaussian.Basic.ext real imag
  rw [originalVelocity] at read
  exact Gaussian.Basic.ext (congrArg Point.x read) (congrArg Point.y read)

/-- The signed horizontal and vertical components of the four original directed sides.

The lower and upper sides have the signed original horizontal width.
The right and left sides are vertical and have the signed height at their
retained physical abscissa.
-/
public theorem tangent_components (saved : Side strip side) (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let tangent := saved.differential.tangent time
    let position := parameter strip side time
    let height := strip.upperAt position.x - strip.lowerAt position.x
    if side = 0 then tangent.re = strip.horizontal.upper - strip.horizontal.lower
    else if side = 1 then tangent.re = 0 ∧ tangent.im = height
    else if side = 2 then tangent.re = strip.horizontal.lower - strip.horizontal.upper
    else tangent.re = 0 ∧ tangent.im = -height := by
  let position := parameter strip side time
  have inside := parameter_mem strip side time lower upper
  have entries := GraphStrip.jacobian_entries regular expressions position ⟨inside.1, inside.2.1⟩
  have read := saved.tangent regular expressions time lower upper
  let jacobian := Matrix.RationalFunctions.eval (environment position) expressions.jacobian
  change jacobian.a = 1 ∧ jacobian.b = 0 ∧
    jacobian.d = strip.upperAt position.x - strip.lowerAt position.x at entries
  have real := congrArg Canonical.re read
  have imag := congrArg Canonical.im read
  change (saved.differential.tangent time).re =
    jacobian.a * (velocity strip side).x + jacobian.b * (velocity strip side).y at real
  change (saved.differential.tangent time).im =
    jacobian.c * (velocity strip side).x + jacobian.d * (velocity strip side).y at imag
  rw [entries.1, entries.2.1, one_mul, zero_mul, add_zero] at real
  rcases index_cases side with rfl | rfl | rfl | rfl
  · exact real
  · have xZero : (velocity strip 1).x = 0 := by
      change strip.horizontal.upper - strip.horizontal.upper = 0
      ring1
    have yOne : (velocity strip 1).y = 1 := by
      change (1 : Rational) - 0 = 1
      decide +kernel
    refine ⟨real.trans xZero, ?_⟩
    rw [imag, xZero, yOne, mul_zero, mul_one, zero_add]
    exact entries.2.2
  · exact real
  · have xZero : (velocity strip 3).x = 0 := by
      change strip.horizontal.lower - strip.horizontal.lower = 0
      ring1
    have yNeg : (velocity strip 3).y = -1 := by
      change (0 : Rational) - 1 = -1
      decide +kernel
    refine ⟨real.trans xZero, ?_⟩
    rw [imag, xZero, yNeg, mul_zero, zero_add, entries.2.2]
    ring1

/-- The original strip height is positive on every retained side clock. -/
public theorem height_pos (regular : strip.Regular) (side : Index) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let x := (parameter strip side time).x
    0 < strip.upperAt x - strip.lowerAt x := by
  have inside := parameter_mem strip side time lower upper
  exact Arithmetic.sub_pos_direct (regular.ordered _ ⟨inside.1, inside.2.1⟩)

/-- Every original directed image side has a nonzero true tangent throughout its original clock. -/
public theorem tangent_ne_zero (saved : Side strip side) (regular : strip.Regular)
    (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : saved.differential.tangent time ≠ 0 := by
  have components := saved.tangent_components regular expressions time lower upper
  have height := height_pos regular side time lower upper
  intro zero
  rcases index_cases side with rfl | rfl | rfl | rfl
  · exact (Arithmetic.sub_pos_direct proper).ne' (components.symm.trans (congrArg Canonical.re zero))
  · exact height.ne' (components.2.symm.trans (congrArg Canonical.im zero))
  · exact (Arithmetic.sub_neg_direct proper).ne (components.symm.trans (congrArg Canonical.re zero))
  · have negative := Arithmetic.neg_lt_neg_direct height
    rw [neg_zero] at negative
    exact negative.ne (components.2.symm.trans (congrArg Canonical.im zero))

/-- A signed source-box programme admits the true physical-side form on this original directed boundary curve. -/
public theorem admits (saved : Side strip side) (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward)
    (forms composed pulled : VectorData (RationalFunction 2) 2)
    (composedOriginal : RationalMap.ComposedForm strip.forward forms composed)
    (pulledOriginal : pulled = RationalMap.pullbackForm expressions composed)
    (formDefined : ∀ physical, strip.Contains physical →
      ∀ component, (forms.get component).Defined (environment physical))
    (programme : RefinementProgram)
    (source : programme.Admits (Box.sideCoefficient strip.box pulled side)) :
    programme.Admits (RationalForm.coefficient forms saved.curve saved.differential) := by
  apply source.congr
  intro time lower upper
  let native := parameter strip side time
  have nativeInside := parameter_mem strip side time lower upper
  have inside := (GraphStrip.chart regular).image_mem native nativeInside
  exact (Box.sideCoefficient_pullback strip.box side expressions forms composed pulled composedOriginal
    pulledOriginal saved.curve saved.differential time native (velocity strip side)
    (map_defined (side := side) regular time lower upper) (formDefined _ inside)
    (parameter_eq strip side time) (velocity_eq strip side) (saved.eval regular time lower upper)
    (saved.tangent regular expressions time lower upper)).symm

/-- The native polynomial pullback coefficient reads the true physical form on this original side.

The original polynomial identities are evaluated at the actual physical
point. Each pulled coefficient uses the same retained chart expressions
as the signed Jacobian-velocity computation for the original side.
-/
public theorem polynomialCoefficient (saved : Side strip side) (regular : strip.Regular)
    (unit : strip.forward.UnitDenominators) (expressions : RationalMap.Expressions strip.forward)
    (original : VectorData (Sparse Rational 2) 2) (forms pulled : VectorData (RationalFunction 2) 2)
    (identity : ∀ direction, (RationalFunction.ofPolynomial (original direction)).Identity (forms.get direction))
    (pullback : ∀ direction, pulled.get direction =
      RationalFunction.ofPolynomial (PolynomialForm.Pullback.coefficients expressions original direction))
    (formDefined : ∀ physical, strip.Contains physical →
      ∀ direction, (forms.get direction).Defined (environment physical))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Box.sideCoefficient strip.box pulled side time =
      RationalForm.coefficient forms saved.curve saved.differential time := by
  let native := parameter strip side time
  let speed := velocity strip side
  let image := strip.forward.eval native
  have nativeInside := parameter_mem strip side time lower upper
  have inside := (GraphStrip.chart regular).image_mem native nativeInside
  let atSource := Affine.line (Corners.sideStart strip.box side)
    (Corners.sideFinish strip.box side - Corners.sideStart strip.box side) time
  let displacement := Corners.sideFinish strip.box side - Corners.sideStart strip.box side
  have nativeOriginal : native = ⟨atSource.re, atSource.im⟩ := by
    have read := parameter_eq strip side time
    exact Point.ext (congrArg Canonical.re read) (congrArg Canonical.im read)
  have speedOriginal : speed = ⟨displacement.re, displacement.im⟩ := by
    have read := velocity_eq strip side
    exact Point.ext (congrArg Canonical.re read) (congrArg Canonical.im read)
  have physical (direction : Fin 2) :
      (original direction).eval (environment image) = (forms.get direction).eval (environment image) := by
    have read := (identity direction).eval (environment image) (RationalFunction.defined_ofPolynomial _ _)
      (formDefined image inside direction)
    exact (RationalFunction.eval_ofPolynomial _ _).symm.trans read
  have pulledEval (direction : Fin 2) :
      (pulled.get direction).eval (environment native) =
        (original 0).eval (environment image) * ((expressions.first.get direction).get 0).eval (environment native) +
        (original 1).eval (environment image) *
          ((expressions.first.get direction).get 1).eval (environment native) := by
    rw [pullback direction, RationalFunction.eval_ofPolynomial]
    exact PolynomialForm.Pullback.coefficients_eval unit expressions original native direction
  rw [Box.sideCoefficient_value]
  change (⟨RationalForm.value pulled ⟨atSource.re, atSource.im⟩ ⟨displacement.re, displacement.im⟩, 0⟩ : Canonical) = _
  rw [← nativeOriginal, ← speedOriginal]
  dsimp only [RationalForm.coefficient]
  rw [saved.eval regular time lower upper, saved.tangent regular expressions time lower upper]
  apply Gaussian.Basic.ext
  · change RationalForm.value pulled native speed =
      RationalForm.value forms image (transform (Matrix.RationalFunctions.eval (environment native)
        expressions.jacobian) speed)
    dsimp only [RationalForm.value]
    rw [pulledEval 0, pulledEval 1, physical 0, physical 1, expressions.jacobian_eq]
    dsimp only [Matrix.RationalFunctions.eval, Matrix.map, transform]
    ring1
  · rfl

/-- Adopt an exact signed polynomial side program as the same original physical form program.

The map identity allows the retained parent expression bank to belong
to the same child chart without rebuilding its polynomial pullback.
-/
public theorem admitsPolynomial (saved : Side strip side) (regular : strip.Regular)
    {map : RationalMap} (mapOriginal : map = strip.forward) (unit : map.UnitDenominators)
    (expressions : RationalMap.Expressions map)
    (original : VectorData (Sparse Rational 2) 2) (forms pulled : VectorData (RationalFunction 2) 2)
    (identity : ∀ direction, (RationalFunction.ofPolynomial (original direction)).Identity (forms.get direction))
    (pullback : ∀ direction, pulled.get direction =
      RationalFunction.ofPolynomial (PolynomialForm.Pullback.coefficients expressions original direction))
    (formDefined : ∀ physical, strip.Contains physical →
      ∀ direction, (forms.get direction).Defined (environment physical))
    (program : RefinementProgram) (admitted : program.Admits (Box.sideCoefficient strip.box pulled side)) :
    program.Admits (RationalForm.coefficient forms saved.curve saved.differential) := by
  cases mapOriginal
  exact admitted.congr
    (saved.polynomialCoefficient regular unit expressions original forms pulled identity pullback formDefined)

end Side

/-- The saved four original directed sides of the same strip. -/
public abbrev Bank (strip : GraphStrip) := VectorData.DependentVector fun side : Index => Side strip side

/-- Materialize all four original sides, retaining the same cut box and curve derivative data. -/
@[expose] public def ofStrip (strip : GraphStrip) : Bank strip :=
  VectorData.DependentVector.ofFn (Side.ofStrip strip)

/-- The checked geometry yields all physical directed sides at its original slab index. -/
public def ofSlab {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
    (prepared : Slabs.Prepared strip cuts depth) (cell : prepared.slabs.Cell) :
    Bank (prepared.slabs.stripAt cell) :=
  ofStrip (prepared.slabs.stripAt cell)

/-- The adjacent side in the original cyclic boundary order. -/
public def next (side : Index) : Index := ⟨(side.val + 1) % 4, Nat.mod_lt _ (by decide)⟩

/-- The original right side follows the bottom side. -/
public theorem next_zero : next 0 = 1 := by
  unfold next
  decide +kernel

/-- The original top side follows the right side. -/
public theorem next_one : next 1 = 2 := by
  unfold next
  decide +kernel

/-- The original left side follows the top side. -/
public theorem next_two : next 2 = 3 := by
  unfold next
  decide +kernel

/-- The original bottom side follows the left side. -/
public theorem next_three : next 3 = 0 := by
  unfold next
  decide +kernel

/-- The adjacent original directed affine side parameters meet at their shared box corner. -/
private theorem parameter_join (strip : GraphStrip) (side : Index) :
    parameter strip side 1 = parameter strip (next side) 0 := by
  have last := (parameter_eq strip side 1).trans (Affine.line_one _ _)
  have first := (parameter_eq strip (next side) 0).trans (Affine.line_zero _ _)
  have corner : Corners.sideFinish strip.box side = Corners.sideStart strip.box (next side) := by
    rcases index_cases side with rfl | rfl | rfl | rfl <;> rfl
  have original := last.trans (corner.trans first.symm)
  exact Point.ext (congrArg Canonical.re original) (congrArg Canonical.im original)

/-- The joined original physical side endpoints read the same actual chart point. -/
public theorem join {strip : GraphStrip} (bank : Bank strip) (regular : strip.Regular) (side : Index) :
    (bank.get side).curve.point 1 = (bank.get (next side)).curve.point 0 := by
  have zero : (0 : Rational) ≤ 1 := by decide +kernel
  have finish := (bank.get side).eval regular 1 zero (le_refl _)
  have start := (bank.get (next side)).eval regular 0 (le_refl _) zero
  rewrite [parameter_join strip side] at finish
  exact finish.trans start.symm

/-- Prepare the original rational tangent direction curve from this already saved physical side. -/
public def Side.direction {strip : GraphStrip} {side : Index} (saved : Side strip side) :
    Prepared saved.differential.tangentCurve 0 1 :=
  Prepared.ofCurve saved.differential.tangentCurve 0 1

/-- Every original side's tangent direction curve reads a defined nonzero quotient. -/
public theorem Side.direction_valid {strip : GraphStrip} {side : Index} (saved : Side strip side)
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    saved.differential.tangentCurve.denominatorAt time ≠ 0 ∧
      saved.differential.tangentCurve.point time ≠ 0 := by
  refine ⟨saved.differential.tangentCurve_defined time (saved.defined regular time lower upper), ?_⟩
  rw [saved.differential.tangentCurve_point]
  exact saved.tangent_ne_zero regular proper expressions time lower upper

/-- The original interval used by each prepared direction path. -/
public abbrev directionInterval (edge : PolynomialEdge) (proper : edge.start < edge.stop) : Bounds :=
  ⟨edge.start, edge.stop, proper.le⟩

/-- The actual side direction uses the same original proper unit interval. -/
public theorem Side.direction_proper {strip : GraphStrip} {side : Index} {saved : Side strip side}
    (prepared : Prepared saved.differential.tangentCurve 0 1) : prepared.edge.start < prepared.edge.stop := by
  rw [prepared.edge_start, prepared.edge_stop]
  decide +kernel

/-- The positive floor of an actual bounded clearance attempt certifies its original polynomial pair. -/
public def directionClearance {edge : PolynomialEdge} {interval : Bounds}
    (attempt : Pair.Cover.Retained edge.realPart edge.imagPart interval)
    (paid : 0 < attempt.result.normFloor) : Pair.Basic.Certificate edge.realPart edge.imagPart interval :=
  ⟨attempt.result.normFloor, paid, fun _ inside => attempt.result.cover.norm_le inside⟩

set_option genInjectivity false in
/-- The original curved-side direction check either saves its full scan or retains every unresolved leaf. -/
public inductive Side.Scan {strip : GraphStrip} {side : Index} {saved : Side strip side}
    (prepared : Prepared saved.differential.tangentCurve 0 1) {parameter : Rational} (positive : 0 < parameter)
    (attempt : Pair.Cover.Retained prepared.edge.realPart prepared.edge.imagPart
      (directionInterval prepared.edge (direction_proper prepared))) where
  /-- The finite floor certifies the exact original direction path and its scanner result. -/
  | ready (paid : 0 < attempt.result.normFloor) (comparison : Comparison prepared.edge parameter)
      (original : comparison = Comparison.scan prepared.edge positive (direction_proper prepared)
        (directionClearance attempt paid))
  /-- Exhaustion retains exactly the original unresolved terminal leaves in their traversal order. -/
  | inconclusive (blocked : ¬ 0 < attempt.result.normFloor)
      (unresolved : List (Pair.Cover.UnresolvedLeaf attempt.source))
      (original : unresolved = attempt.result.cover.unresolved)
      (nonempty : unresolved ≠ [])

/-- Attempt the full original curved-side lift using a bounded retained polynomial clearance tree.

The counterclockwise geometry fixes the original tangent quotient and its
unit clock. A positive checked floor scans that same exact cleared edge;
otherwise the result retains the original failed leaves at the proposed depth.
-/
public def Side.scan {strip : GraphStrip} {side : Index} {saved : Side strip side}
    (prepared : Prepared saved.differential.tangentCurve 0 1) {parameter : Rational}
    (positive : 0 < parameter) (depth : Nat) :
    (attempt : Pair.Cover.Retained prepared.edge.realPart prepared.edge.imagPart
      (directionInterval prepared.edge (direction_proper prepared))) × Scan prepared positive attempt :=
  let attempt := Pair.Cover.Retained.prepare prepared.edge.realPart prepared.edge.imagPart
    (directionInterval prepared.edge (direction_proper prepared)) depth
  if paid : 0 < attempt.result.normFloor then
    ⟨attempt, .ready paid
      (Comparison.scan prepared.edge positive (direction_proper prepared) (directionClearance attempt paid)) rfl⟩
  else
    ⟨attempt, .inconclusive paid attempt.result.cover.unresolved rfl
      (attempt.result.cover.unresolved_ne_nil paid)⟩

/-- The original retained clearance attempt uses the exact proposed depth, including after early success. -/
public theorem Side.scan_budget {strip : GraphStrip} {side : Index} {saved : Side strip side}
    (prepared : Prepared saved.differential.tangentCurve 0 1) {parameter : Rational}
    (positive : 0 < parameter) (depth : Nat) : (Side.scan prepared positive depth).1.budget = depth := by
  dsimp only [Side.scan]
  split <;> rfl

/-- The exact corner direction curve is the affine join of the two actual one-sided tangents. -/
@[expose] public def cornerCurve {strip : GraphStrip} (bank : Bank strip) (side : Index) : RationalCurve :=
  Line.segment ((bank.get side).differential.tangent 1) ((bank.get (next side)).differential.tangent 0)

/-- The exact affine corner direction retains its unit denominator throughout the clock. -/
public theorem cornerCurve_denominator {strip : GraphStrip} (bank : Bank strip) (side : Index) (time : Rational) :
    (cornerCurve bank side).denominatorAt time = 1 :=
  Line.segment_denominator _ _ _

/-- The actual affine corner reads the coordinate interpolation of its original one-sided tangents. -/
public theorem corner_point {strip : GraphStrip} (bank : Bank strip) (side : Index) (time : Rational) :
    let first := (bank.get side).differential.tangent 1
    let last := (bank.get (next side)).differential.tangent 0
    (cornerCurve bank side).point time =
      ⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩ := by
  unfold cornerCurve
  exact Line.segment_point _ _ _

/-- Every retained differential on the original corner reads its exact endpoint displacement. -/
public theorem corner_tangent {strip : GraphStrip} (bank : Bank strip) (side : Index)
    (differential : (cornerCurve bank side).Differential) (time : Rational) :
    differential.tangent time = (bank.get (next side)).differential.tangent 0 -
      (bank.get side).differential.tangent 1 := by
  unfold cornerCurve at differential
  exact Line.segment_tangent _ _ differential time

/-- Read the original previous tangent and the original next tangent at the corner's endpoints. -/
public theorem corner_endpoints {strip : GraphStrip} (bank : Bank strip) (side : Index) :
    (cornerCurve bank side).point 0 = (bank.get side).differential.tangent 1 ∧
    (cornerCurve bank side).point 1 = (bank.get (next side)).differential.tangent 0 := by
  unfold cornerCurve
  exact Line.segment_endpoints _ _

/-- The original side direction quotient and its corner connector join at their actual endpoints. -/
public theorem corner_joins {strip : GraphStrip} (bank : Bank strip) (side : Index) :
    (bank.get side).differential.tangentCurve.point 1 = (cornerCurve bank side).point 0 ∧
    (cornerCurve bank side).point 1 = (bank.get (next side)).differential.tangentCurve.point 0 := by
  have ends := corner_endpoints bank side
  exact ⟨((bank.get side).differential.tangentCurve_point 1).trans ends.1.symm,
    ends.2.trans ((bank.get (next side)).differential.tangentCurve_point 0).symm⟩

/-- Each pair of adjacent original physical tangents has strictly positive signed determinant. -/
public theorem corner_det_pos {strip : GraphStrip} (bank : Bank strip) (regular : strip.Regular)
    (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward) (side : Index) :
    let first := (bank.get side).differential.tangent 1
    let last := (bank.get (next side)).differential.tangent 0
    0 < first.re * last.im - last.re * first.im := by
  have zero : (0 : Rational) ≤ 1 := by decide +kernel
  have first := (bank.get side).tangent_components regular expressions 1 zero (le_refl _)
  have last := (bank.get (next side)).tangent_components regular expressions 0 (le_refl _) zero
  have firstHeight := Side.height_pos regular side 1 zero (le_refl _)
  have lastHeight := Side.height_pos regular (next side) 0 (le_refl _) zero
  have positive := Arithmetic.sub_pos_direct proper
  have negative := Arithmetic.sub_neg_direct proper
  dsimp only
  rcases index_cases side with rfl | rfl | rfl | rfl
  · have lastReal := last.1
    have lastImag := last.2
    rw [first, lastReal, lastImag]
    exact (Arithmetic.mul_pos_direct positive lastHeight).trans_eq (by ring1)
  · have firstReal := first.1
    have firstImag := first.2
    rw [firstReal, firstImag, last]
    have product := Arithmetic.mul_neg_of_neg_of_pos_direct negative firstHeight
    have result := Arithmetic.neg_lt_neg_direct product
    rw [neg_zero] at result
    exact result.trans_eq (by ring1)
  · have lastReal := last.1
    have lastImag := last.2
    rw [first, lastReal, lastImag]
    exact (Arithmetic.mul_pos_direct positive lastHeight).trans_eq (by ring1)
  · have firstReal := first.1
    have firstImag := first.2
    rw [firstReal, firstImag, last]
    exact (Arithmetic.mul_pos_direct positive firstHeight).trans_eq (by ring1)

/-- Every actual affine corner direction is a defined nonzero quotient at each rational parameter. -/
public theorem corner_valid {strip : GraphStrip} (bank : Bank strip) (regular : strip.Regular)
    (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward) (side : Index) (time : Rational) :
    (cornerCurve bank side).denominatorAt time ≠ 0 ∧ (cornerCurve bank side).point time ≠ 0 := by
  let first := (bank.get side).differential.tangent 1
  let last := (bank.get (next side)).differential.tangent 0
  refine ⟨Line.segment_defined first last time, ?_⟩
  intro atZero
  have timeZero : time = 0 := by
    have reads := corner_point bank side time
    rw [atZero] at reads
    have real := (congrArg Canonical.re reads).symm
    have imag := (congrArg Canonical.im reads).symm
    change first.re + time * (last.re - first.re) = 0 at real
    change first.im + time * (last.im - first.im) = 0 at imag
    have product : time * (first.re * last.im - last.re * first.im) = 0 := calc
      _ = first.re * (first.im + time * (last.im - first.im)) -
          (first.re + time * (last.re - first.re)) * first.im := by ring1
      _ = 0 := by
        rw [real, imag]
        ring1
    have detNonzero := (corner_det_pos bank regular proper expressions side).ne'
    exact Rat.Fraction.Field.mul_right_cancel_of_ne detNonzero (product.trans (zero_mul _).symm)
  have zero : (0 : Rational) ≤ 1 := by decide +kernel
  have firstAtZero := (corner_endpoints bank side).1
  rw [timeZero, firstAtZero] at atZero
  exact (bank.get side).tangent_ne_zero regular proper expressions 1 zero (le_refl _) atZero

/-- Prepare that actual adjacent tangent connector with the shared rational turning owner. -/
public def cornerDirection {strip : GraphStrip} (bank : Bank strip) (side : Index) :
    Prepared (cornerCurve bank side) 0 1 := Prepared.ofCurve (cornerCurve bank side) 0 1

/-- Scan the exact prepared affine corner with the original quantitative segment clearance.

The saved curve's actual edge, endpoint tangents and positive determinant
supply the existing affine scanner. The scanner computes both its signed
count and full lift from that clearance.
-/
public def cornerComparison {strip : GraphStrip} {bank : Bank strip} {side : Index} {parameter : Rational}
    (prepared : Prepared (cornerCurve bank side) 0 1) (positive : 0 < parameter)
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward) : Comparison prepared.edge parameter :=
  let first := (bank.get side).differential.tangent 1
  let last := (bank.get (next side)).differential.tangent 0
  Comparison.ofAffine prepared.edge positive first last (Line.segment_edge_real first last prepared)
    (Line.segment_edge_imaginary first last prepared) prepared.edge_start prepared.edge_stop
    (by
      have determinant := corner_det_pos bank regular proper expressions side
      rw [mul_comm first.im last.re]
      exact determinant.ne')

/-- Every complete scan of the actual affine corner reads the canonical positive endpoint turn. -/
public theorem corner_turn {strip : GraphStrip} {bank : Bank strip} {side : Index} {parameter : Rational}
    (prepared : Prepared (cornerCurve bank side) 0 1) (regular : strip.Regular)
    (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward) (comparison : Comparison prepared.edge parameter) :
    comparison.traversal.turn = Lifted.positiveTurn comparison.traversal.positive
      (Direction.multiply comparison.traversal.positive comparison.traversal.initial.direction.conjugate
        comparison.traversal.terminal.direction) := by
  let first := (bank.get side).differential.tangent 1
  let last := (bank.get (next side)).differential.tangent 0
  apply Comparison.turn_of_affine prepared.edge first last (Line.segment_edge_real first last prepared)
    (Line.segment_edge_imaginary first last prepared) prepared.edge_start prepared.edge_stop
  rw [mul_comm first.im last.re]
  exact corner_det_pos bank regular proper expressions side

end Boundary
end Purelib.Geometry.Surfaces.Atlas.GraphStrip
