module

import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Sign.Pair.Cut
import Purelib.RationalFunctions.Multivariate.Basic

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.Topology.Surface.Triangulation.Corners
import Purelib.Geometry.Plane.Point.RationalMap

import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
import Purelib.Data.Rat.Sign.Jump
import Purelib.Data.Int.Arithmetic
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Polynomial.Clearance.Pair.Operations
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quarter
import Purelib.RationalFunctions.Ascending.Rational.Derivative
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Field
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.RationalFunctions.Curve.Turning.Clearance
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Space.Sphere.Stereographic.Transition
import Purelib.RationalFunctions.Ascending.Rational.Evaluation

public import Purelib.Examples.Geometry.Sphere.Ordinary
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Sector

/-!
# Reference Seams Meridians on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CommonTime

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere renaming preparations → arcPreparations
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison Reflected quarterPhase)

/-- The original nonlinear quarter reversal is represented as a rational plane map on its true source coordinate. -/
@[expose] public def parameterMap : RationalMap :=
  ⟨⟨Sparse.sub (Sparse.constant 1) (Sparse.atom 0), Sparse.add (Sparse.constant 1) (Sparse.atom 0)⟩,
    RationalFunction.constant 0⟩

/-- The genuine quarter-reversal denominator is positive throughout the original source interval. -/
public theorem parameter_defined (time : Rational) (lower : 0 ≤ time) :
    parameterMap.Defined (⟨time, 0⟩ : Point Rational) := by
  constructor
  · change (Sparse.add (Sparse.constant 1) (Sparse.atom 0)).eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) ≠ 0
    rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom, Point.environment_zero]
    exact (Circle.reverseQuarter_denominator time lower).ne'
  · exact RationalFunction.defined_constant _ _

/-- The same retained parameter map reads the actual Möbius incidence without replacing it by affine reversal. -/
public theorem parameter_value (time : Rational) :
    parameterMap.eval (⟨time, 0⟩ : Point Rational) = ⟨Circle.reverseQuarter time, 0⟩ := by
  apply Point.ext
  · change (Sparse.sub (Sparse.constant 1) (Sparse.atom 0)).eval _ /
      (Sparse.add (Sparse.constant 1) (Sparse.atom 0)).eval _ = _
    rewrite [Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_atom, Point.environment_zero,
      Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom, Point.environment_zero]
    rfl
  · exact RationalFunction.eval_constant _ _

/-- Each original reflected velocity preparation supplies its own rational coordinate conversion once. -/
@[expose] public def velocityMaps := vectorOfFn fun quarter : Quadrant =>
  (Ordinary.velocityPreparations.get (Quadrant.reflected quarter)).rationalMap 0

/-- The four genuinely missing common-time maps compose the saved velocity coordinates with actual Möbius incidence. -/
public def composedMaps := vectorOfFn fun quarter : Quadrant => (velocityMaps quarter).compose parameterMap

/-- Each missing horizontal realization retains the actual composed map and its common denominator tables. -/
@[expose] public def horizontals := DependentVector.ofFn fun quarter : Quadrant =>
  RationalMap.Horizontal.ofMap (composedMaps quarter) 0

/-- The four actual common-time curves receive their genuinely missing formal differential banks once. -/
public def differentials := DependentVector.ofFn fun quarter : Quadrant =>
  Differential.ofCurve (horizontals.get quarter).curve

/-- The original preparation constructor adopts those same supplied differential banks. -/
@[expose] public def preparations := DependentVector.ofFn fun quarter : Quadrant =>
  Prepared.ofDifferential (differentials.get quarter) 0 1

/-- Each original velocity map remains its same supplied preparation's exact coordinate conversion. -/
public theorem velocityMap_original (quarter : Quadrant) : velocityMaps quarter =
    (Ordinary.velocityPreparations.get (Quadrant.reflected quarter)).rationalMap 0 := vectorOfFn_apply _ _

/-- Each composed map retains the genuine original composition of the saved velocity and parameter maps. -/
private theorem composedMap_original (quarter : Quadrant) :
    composedMaps quarter = (velocityMaps quarter).compose parameterMap := vectorOfFn_apply _ _

/-- The true reflected velocity domain supplies both original outer-coordinate denominator witnesses. -/
private theorem velocityMap_defined (quarter : Quadrant) (time : Rational) :
    (velocityMaps quarter).Defined (⟨Circle.reverseQuarter time, 0⟩ : Point Rational) := by
  rewrite [velocityMap_original]
  exact (Ordinary.velocityPreparations.get _).rationalMap_defined 0 _ (Ordinary.defined _ _)

/-- The actual composed map is defined on the original nonnegative source interval. -/
private theorem composedMap_defined (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    (composedMaps quarter).Defined (⟨time, 0⟩ : Point Rational) := by
  rewrite [composedMap_original]
  apply RationalMap.compose_defined _ _ _ (parameter_defined time lower)
  rewrite [parameter_value]
  exact velocityMap_defined quarter time

/-- The same horizontal quotient curve has its true original nonzero denominator throughout the retained interval. -/
public theorem defined (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    (horizontals.get quarter).curve.denominatorAt time ≠ 0 :=
  (horizontals.get quarter).defined time (composedMap_defined quarter time lower)

/-- The missing common-time curve reads the exact original reflected physical velocity at its genuine Möbius time. -/
public theorem position (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    (horizontals.get quarter).curve.point time =
      (arcPreparations.get (Quadrant.reflected quarter)).differential.tangent
        (Circle.reverseQuarter time) := by
  rewrite [(horizontals.get quarter).point time (composedMap_defined quarter time lower),
    composedMap_original, RationalMap.compose_eval _ _ _ (parameter_defined time lower) (by
      rewrite [parameter_value]; exact velocityMap_defined quarter time), parameter_value,
    velocityMap_original, (Ordinary.velocityPreparations.get _).rationalMap_eval 0 _ (Ordinary.defined _ _)]
  change (Ordinary.curves (Quadrant.reflected quarter)).point (Circle.reverseQuarter time) = _
  exact Ordinary.point_original _ _

/-- Original whole-path velocity exclusion is preserved at the actual nonlinear source incidence. -/
public theorem nonzero (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    (horizontals.get quarter).curve.point time ≠ 0 := by
  have original := Ordinary.nonzero (Quadrant.reflected quarter) (Circle.reverseQuarter time)
  rewrite [Ordinary.point_original] at original
  exact (position quarter time lower).trans_ne original

/-- Every original velocity denominator retains its actual circle denominator square. -/
public theorem velocity_denominator_lower (quarter : Quadrant) (time : Rational) :
    1 ≤ ((Ordinary.curves quarter).denominatorAt time).normSq := by
  rewrite [Ordinary.curves_original, Differential.tangentCurve_denominatorAt,
    boundaries.arc_curve, Circle.circle_denominatorAt]
  have lower : (1 : Rational) ≤ time ^ 2 + 1 := by
    exact (Arithmetic.add_le_add_right_direct (Arithmetic.sq_nonneg_direct time) 1).trans_eq (by ring1)
  have paid := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) lower 4
  change (1 : Rational) ≤ (time ^ 2 + 1) ^ 4 at paid
  exact paid.trans_eq (by
    dsimp only [Canonical.normSq]
    simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re,
      Gaussian.Basic.mul_im]
    ring1)

/-- Both original parameter-coordinate denominators have their true unit lower bound. -/
private theorem parameter_denominator_lower (time : Rational) (lower : 0 ≤ time) (axis : Fin 2) :
    1 ≤ (Point.environment parameterMap axis).denominator.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) := by
  have choices : axis = 0 ∨ axis = 1 := (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) axis
  rcases choices with rfl | rfl
  · change 1 ≤ (Sparse.add (Sparse.constant 1) (Sparse.atom 0)).eval _
    rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom, Point.environment_zero]
    exact (Arithmetic.add_le_add_right_direct lower 1).trans_eq (by ring1)
  · rewrite [Point.environment_one]
    change (1 : Rational) ≤ (Sparse.constant (1 : Rational)).eval _
    rewrite [Sparse.eval_constant]
    exact Fraction.Order.Basic.le_refl _

/-- Each saved velocity coordinate denominator reads the same original curve quadrance above one. -/
private theorem velocityMap_denominator_lower (quarter : Quadrant) (time : Rational) (axis : Fin 2) :
    1 ≤ (Point.environment (velocityMaps quarter) axis).denominator.eval
      (Point.environment (⟨Circle.reverseQuarter time, 0⟩ : Point Rational)) := by
  rewrite [velocityMap_original, Prepared.rationalMap_denominator]
  exact velocity_denominator_lower _ _

/-- Literal rational composition retains its actual denominator factors and their derived positive lower bound. -/
private theorem composedMap_denominator_lower (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time)
    (axis : Fin 2) : 1 ≤ (Point.environment (composedMaps quarter) axis).denominator.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) := by
  let environment := Point.environment (⟨time, 0⟩ : Point Rational)
  have original := velocityMap_denominator_lower quarter time axis
  have read := Sparse.eval_congr (Point.environment (velocityMaps quarter) axis).denominator
    (Point.environment (parameterMap.eval (⟨time, 0⟩ : Point Rational)))
    (fun index => (Point.environment parameterMap index).eval environment)
    (parameterMap.coordinate_eval (⟨time, 0⟩ : Point Rational))
  rewrite [parameter_value] at read
  have actual : 1 ≤ (Point.environment (velocityMaps quarter) axis).denominator.eval
      (fun index => (Point.environment parameterMap index).eval environment) := original.trans_eq read
  have paid := RationalFunction.compose_denominator_lower (Point.environment (velocityMaps quarter) axis)
    (Point.environment parameterMap) environment (parameter_denominator_lower time lower)
    ((by decide : (0 : Rational) ≤ 1).trans actual)
  rewrite [composedMap_original, RationalMap.coordinate_compose]
  exact actual.trans paid

/-- The same common-denominator horizontal constructor retains denominator quadrance at least one. -/
public theorem denominator_lower (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    1 ≤ ((horizontals.get quarter).curve.denominatorAt time).normSq := by
  rewrite [(horizontals.get quarter).denominator_coordinates]
  have first := composedMap_denominator_lower quarter time lower 0
  have second := composedMap_denominator_lower quarter time lower 1
  change 1 ≤ (composedMaps quarter).x.denominator.eval _ at first
  change 1 ≤ (composedMaps quarter).y.denominator.eval _ at second
  have product := Arithmetic.mul_le_mul_direct first second
    (by decide : (0 : Rational) ≤ 1) ((by decide : (0 : Rational) ≤ 1).trans first)
  change 1 ≤ (composedMaps quarter).x.denominator.eval _ *
    (composedMaps quarter).y.denominator.eval _ at product
  have paid := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) product 2
  exact paid.trans_eq (by dsimp only [Canonical.normSq]; ring1)

/-- The original circle tangent has its genuine squared speed on the same supplied differential cache. -/
private theorem velocity_norm (quarter : Quadrant) (time : Rational) :
    ((Ordinary.curves quarter).point time).normSq = (2 / (1 + time ^ 2)) ^ 2 := by
  rewrite [Ordinary.point_original]
  change (velocity quarter time).normSq = _
  rewrite [generator, Canonical.normSq_mul]
  have unit : (point quarter time).normSq = 1 := by
    have original := boundaries.arc_radius quarter time
    rewrite [radiusSquared_eval] at original
    exact original
  rewrite [unit]
  dsimp only [Canonical.normSq]
  ring1

/-- Original unit-interval velocity has an actual positive squared-speed floor, including both endpoints. -/
private theorem velocity_lower (quarter : Quadrant) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    1 ≤ ((Ordinary.curves quarter).point time).normSq := by
  rewrite [velocity_norm]
  have upper := Arithmetic.pow_le_pow_direct inside.1 inside.2 2
  change time ^ 2 ≤ 1 at upper
  have ceiling : 1 + time ^ 2 ≤ (2 : Rational) := by
    calc
      _ = time ^ 2 + 1 := by ring1
      _ ≤ 1 + 1 := Arithmetic.add_le_add_right_direct upper 1
      _ = 2 := by decide
  have positive := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
    (Arithmetic.sq_nonneg_direct time)
  have rate : 1 ≤ 2 / (1 + time ^ 2) := by
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := 1 + time ^ 2) _ positive
    rewrite [Fraction.Field.one_mul, Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
    exact ceiling
  exact Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) rate 2

/-- The actual Möbius range transfers the original positive squared-speed floor to each new common-time curve. -/
public theorem point_lower (quarter : Quadrant) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    1 ≤ ((horizontals.get quarter).curve.point time).normSq := by
  rewrite [position quarter time inside.1]
  have original := velocity_lower (Quadrant.reflected quarter) (Circle.reverseQuarter time)
    (Circle.reverseQuarter_bounds time inside.1 inside.2)
  rewrite [Ordinary.point_original] at original
  exact original

/-- The new preparation retains exactly the supplied complete common-time differential bank. -/
private theorem preparation_differential (quarter : Quadrant) :
    (preparations.get quarter).differential = differentials.get quarter := by
  rewrite [preparations, DependentVector.ofFn_get]
  rfl

/-- The missing independent scan uses the same original unit parameter endpoints. -/
public theorem proper (quarter : Quadrant) :
    (preparations.get quarter).edge.start < (preparations.get quarter).edge.stop := by
  rewrite [(preparations.get quarter).edge_start, (preparations.get quarter).edge_stop]
  decide

/-- Derive clearance for each actual new cleared edge from its genuine denominator and physical speed floors. -/
public def clearances := DependentVector.ofFn fun quarter : Quadrant =>
  (preparations.get quarter).clearance
    ⟨(preparations.get quarter).edge.start, (preparations.get quarter).edge.stop, (proper quarter).le⟩
    1 1 (by decide) (by decide)
    (fun time inside => defined quarter time (by
      have actual := inside.1
      change (preparations.get quarter).edge.start ≤ time at actual
      rewrite [(preparations.get quarter).edge_start] at actual
      exact actual))
    (fun time inside => denominator_lower quarter time (by
      have actual := inside.1
      change (preparations.get quarter).edge.start ≤ time at actual
      rewrite [(preparations.get quarter).edge_start] at actual
      exact actual))
    (fun time inside => point_lower quarter time (by
      have first := inside.1
      have last := inside.2
      change (preparations.get quarter).edge.start ≤ time at first
      change time ≤ (preparations.get quarter).edge.stop at last
      rewrite [(preparations.get quarter).edge_start] at first
      rewrite [(preparations.get quarter).edge_stop] at last
      exact ⟨first, last⟩))

/-- The original nonlinear Jacobian transports the actual retained target velocity to the conjugate source velocity. -/
private theorem velocity_product (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    (horizontals.get quarter).curve.point time * Reference.Reversal.parameterDerivative.eval ⟨time, 0⟩ =
      ((Ordinary.curves quarter).point time).conj := by
  rewrite [position quarter time lower, Ordinary.point_original]
  exact reversed_tangent quarter time lower

/-- The genuine inverse parameter speed remains a strictly positive scalar throughout the original interval. -/
@[expose] public def speed (time : Rational) : Rational := (1 + time) ^ 2 / 2

/-- The same true inverse speed is positive, including both original closed endpoints. -/
public theorem speed_positive (time : Rational) (lower : 0 ≤ time) : 0 < speed time :=
  Fraction.Order.Field.div_pos_direct (Reference.Reversal.square_positive time lower) (by decide)

/-- The actual quarter-reversal derivative has the negative reciprocal of its retained positive inverse speed. -/
private theorem inverse_derivative (time : Rational) (lower : 0 ≤ time) :
    Reference.Reversal.parameterDerivative.eval ⟨time, 0⟩ * (⟨-speed time, 0⟩ : Canonical) = 1 := by
  rewrite [Reference.Reversal.tangent time lower]
  have cancel := Fraction.Field.div_mul_cancel_of_ne (-2) ((1 + time) ^ 2)
    (Reference.Reversal.square_positive time lower).ne'
  have real : (-2 / (1 + time) ^ 2) * (-speed time) = 1 := by
    calc
      _ = ((-2 / (1 + time) ^ 2) * (1 + time) ^ 2) * (-1 / 2) := by
        dsimp only [speed]
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = 1 := by rewrite [cancel]; decide
  apply Canonical.ext
  · change (-2 / (1 + time) ^ 2) * (-speed time) - 0 * 0 = 1
    calc
      _ = (-2 / (1 + time) ^ 2) * (-speed time) := by ring1
      _ = 1 := real
  · change (-2 / (1 + time) ^ 2) * 0 + 0 * (-speed time) = 0
    ring1

/-- Whole-time formal derivative incidence yields the true negative conjugate similarity of the original velocities. -/
public theorem position_conjugate (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    (horizontals.get quarter).curve.point time =
      ((Ordinary.curves quarter).point time).conj * (⟨-speed time, 0⟩ : Canonical) := by
  have original := congrArg (fun value : Canonical => value * (⟨-speed time, 0⟩ : Canonical))
    (velocity_product quarter time lower)
  rewrite [Gaussian.Basic.mul_assoc, inverse_derivative time lower,
    Gaussian.Basic.mul_one] at original
  exact original

/-- The parameter map's original horizontal restriction is the same saved rational reversal expression. -/
private theorem parameter_restriction : parameterMap.x.horizontal 0 = Reference.Reversal.parameter := by
  exact congrArg₂ Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial.mk
    (by decide) (by decide)

/-- Actual rational quotient differentiation reads the old once-retained nonlinear parameter derivative. -/
public theorem parameter_partial (time : Rational) (lower : 0 ≤ time) :
    (parameterMap.x.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
      (Reference.Reversal.parameterDerivative.eval (⟨time, 0⟩ : Canonical)).re := by
  have original := parameterMap.x.horizontal_derivative_eval 0 time (parameter_defined time lower).1
  rewrite [parameter_restriction] at original
  have retained := Reference.Reversal.parameter.derivative_eval (⟨time, 0⟩ : Canonical)
  exact (congrArg Canonical.re original).symm.trans (congrArg Canonical.re retained).symm

/-- The actual composed-coordinate partial is the old velocity partial times the genuine nonlinear parameter speed. -/
private theorem composed_partial (quarter : Quadrant) (component : Fin 2) (time : Rational) (lower : 0 ≤ time) :
    ((Point.environment (composedMaps quarter) component).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) =
      ((Point.environment (velocityMaps quarter) component).derivative 0).eval
          (Point.environment (⟨Circle.reverseQuarter time, 0⟩ : Point Rational)) *
        (Reference.Reversal.parameterDerivative.eval (⟨time, 0⟩ : Canonical)).re := by
  let input := Point.environment (velocityMaps quarter) component
  let environment := Point.environment (⟨time, 0⟩ : Point Rational)
  let mapped := Point.environment (parameterMap.eval (⟨time, 0⟩ : Point Rational))
  let coordinates := Point.environment parameterMap
  have outerDefined := (velocityMaps quarter).coordinate_defined
    (parameterMap.eval (⟨time, 0⟩ : Point Rational)) (by
    rewrite [parameter_value]
    exact velocityMap_defined quarter time) component
  have domain := RationalFunction.defined_congr input mapped
    (fun index => (coordinates index).eval environment)
    (parameterMap.coordinate_eval (⟨time, 0⟩ : Point Rational)) outerDefined
  have first := RationalFunction.eval_congr (input.derivative 0) mapped
    (fun index => (coordinates index).eval environment)
    (parameterMap.coordinate_eval (⟨time, 0⟩ : Point Rational))
  have second := RationalFunction.eval_congr (input.derivative 1) mapped
    (fun index => (coordinates index).eval environment)
    (parameterMap.coordinate_eval (⟨time, 0⟩ : Point Rational))
  have actual := RationalFunction.derivative_eval_compose input coordinates environment
    (parameterMap.coordinate_defined _ (parameter_defined time lower)) domain 0
  rewrite [← first, ← second] at actual
  have zero : ((coordinates 1).derivative 0).eval environment = 0 := by
    change (RationalFunction.derivative 0 (RationalFunction.constant 0)).eval environment = 0
    rewrite [RationalFunction.eval_derivative]
    dsimp only [RationalFunction.constant, RationalFunction.ofPolynomial]
    rewrite [Sparse.eval_partial_constant, Sparse.eval_partial_constant,
      Sparse.eval_constant, Sparse.eval_constant, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have slope : ((coordinates 0).derivative 0).eval environment =
      (Reference.Reversal.parameterDerivative.eval (⟨time, 0⟩ : Canonical)).re := parameter_partial time lower
  rewrite [slope, zero, Fraction.Field.mul_zero_direct,
    Fraction.Field.add_comm _ 0, Fraction.Field.zero_add] at actual
  change ((input.compose coordinates).derivative 0).eval environment =
    (input.derivative 0).eval mapped * _ at actual
  dsimp only [mapped] at actual
  rewrite [parameter_value] at actual
  rewrite [composedMap_original, RationalMap.coordinate_compose]
  exact actual

/-- The supplied new acceleration is the original reflected acceleration times the actual negative Möbius derivative.

The actual original curve quotient tables and both supplied differential
banks determine this chain rule. No derivative is inferred from the
position equation, and neither old preparation nor programme is rebuilt.
-/
public theorem tangent (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    (preparations.get quarter).differential.tangent time =
      (Ordinary.velocityPreparations.get (Quadrant.reflected quarter)).differential.tangent
          (Circle.reverseQuarter time) * Reference.Reversal.parameterDerivative.eval (⟨time, 0⟩ : Canonical) := by
  rewrite [preparation_differential]
  have original := (horizontals.get quarter).tangent_of_partials (differentials.get quarter)
    (RationalMap.FirstDerivatives.ofMap (composedMaps quarter))
    (RationalMap.FirstDerivatives.ofMap_equations _) time (composedMap_defined quarter time lower)
  rewrite [RationalMap.FirstDerivatives.ofMap_get, RationalMap.FirstDerivatives.ofMap_get,
    composed_partial quarter 0 time lower, composed_partial quarter 1 time lower,
    velocityMap_original, Point.environment_zero, Point.environment_one,
    Prepared.rationalMap_partial_x, Prepared.rationalMap_partial_y, Point.environment_zero] at original
  · simp only [-eq_self, -iff_self, ite_eq_left rfl] at original
    rewrite [Reference.Reversal.tangent time lower] at original
    exact original.trans (by
      rewrite [Reference.Reversal.tangent time lower]
      apply Canonical.ext
      all_goals simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re,
        Gaussian.Basic.mul_im]
      all_goals ring1)
  · exact Ordinary.defined _ _
  · exact Ordinary.defined _ _

/-- The original source comparison retains its exact common-time unit interval. -/
public theorem interval (quarter : Quadrant) :
    (Ordinary.Scans.comparisons.get quarter).interval = Transition.FramePath.parameterBounds :=
  Ordinary.Scans.interval quarter

/-- The original source velocity's actual clearing scale is retained as its same denominator quadrance. -/
@[expose] public def sourceScale (quarter : Quadrant) (time : Rational) :=
  ((Ordinary.curves quarter).denominatorAt time).normSq

/-- The new target scan retains its own actual common-denominator clearing scale. -/
@[expose] public def imageScale (quarter : Quadrant) (time : Rational) :=
  ((horizontals.get quarter).curve.denominatorAt time).normSq

/-- The actual original and new clearings derive the positive scalar needed by their independent scan comparison. -/
@[expose] public def clearing (quarter : Quadrant) (time : Rational) :=
  imageScale quarter time * speed time / sourceScale quarter time

/-- The old actual source-curve denominator gives its retained clearing a strict positive floor. -/
public theorem sourceScale_positive (quarter : Quadrant) (time : Rational) : 0 < sourceScale quarter time :=
  (by decide : (0 : Rational) < 1).trans_le (velocity_denominator_lower quarter time)

/-- The genuinely new target denominator gives the retained comparison clearing its actual positive value. -/
public theorem clearing_positive (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    0 < clearing quarter time := Fraction.Order.Field.div_pos_direct
  (Arithmetic.mul_pos_direct ((by decide : (0 : Rational) < 1).trans_le (denominator_lower quarter time lower))
    (speed_positive time lower)) (sourceScale_positive quarter time)

/-- The original source clearing is at most sixteen on its unit parameter interval. -/
public theorem sourceScale_upper (quarter : Quadrant) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    sourceScale quarter time ≤ 16 := by
  have square := Arithmetic.pow_le_pow_direct inside.1 inside.2 2
  change time ^ 2 ≤ 1 at square
  have upper : time ^ 2 + 1 ≤ (2 : Rational) := by
    exact (Arithmetic.add_le_add_right_direct square 1).trans_eq (by decide)
  have nonnegative : 0 ≤ time ^ 2 + 1 :=
    (by decide : (0 : Rational) ≤ 1).trans (by
      exact (Arithmetic.add_le_add_right_direct (Arithmetic.sq_nonneg_direct time) 1).trans_eq (by ring1))
  have paid := Arithmetic.pow_le_pow_direct nonnegative upper 4
  change (time ^ 2 + 1) ^ 4 ≤ (16 : Rational) at paid
  rewrite [sourceScale, Ordinary.curves_original, Differential.tangentCurve_denominatorAt,
    boundaries.arc_curve, Circle.circle_denominatorAt]
  calc
    _ = (time ^ 2 + 1) ^ 4 := by
      dsimp only [Canonical.normSq]
      simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
      ring1
    _ ≤ 16 := paid

/-- The actual positive clearing has a uniform rational floor on the original unit interval. -/
public theorem clearing_floor (quarter : Quadrant) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    ((1 : Rational) / 2) / 16 ≤ clearing quarter time := by
  have speedFloor : (1 : Rational) / 2 ≤ speed time := by
    have lower : (1 : Rational) ≤ 1 + time := by
      exact (Arithmetic.add_le_add_right_direct inside.1 1).trans_eq (by ring1)
    have square := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) lower 2
    change (1 : Rational) ≤ (1 + time) ^ 2 at square
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := 2) _ (by decide)
    dsimp only [speed]
    have cancel := Fraction.Field.div_mul_cancel_of_ne ((1 + time) ^ 2) 2 (by decide)
    rw [cancel]
    exact (by decide : ((1 : Rational) / 2) * 2 = 1) ▸ square
  have numeratorFloor : (1 : Rational) / 2 ≤ imageScale quarter time * speed time := by
    have image := denominator_lower quarter time inside.1
    change (1 : Rational) ≤ imageScale quarter time at image
    have paid := Arithmetic.mul_le_mul_direct image speedFloor
      (by decide : (0 : Rational) ≤ 1) ((by decide : (0 : Rational) ≤ 1).trans image)
    exact (by simpa only [Fraction.Field.one_mul] using paid)
  have paid : ((1 : Rational) / 2) / 16 * sourceScale quarter time ≤ 1 / 2 := by
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct (sourceScale_upper quarter time inside)
      (Fraction.Order.Field.div_pos_direct
        (Fraction.Order.Field.div_pos_direct (by decide) (by decide) : (0 : Rational) < 1 / 2)
        (by decide : (0 : Rational) < 16)).le
    exact scaled.trans_eq (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := sourceScale quarter time) _
    (sourceScale_positive quarter time)
  change ((1 : Rational) / 2) / 16 * sourceScale quarter time ≤
    (imageScale quarter time * speed time / sourceScale quarter time) * sourceScale quarter time
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ (sourceScale_positive quarter time).ne']
  exact paid.trans numeratorFloor

/-- Each old source scanner still reads its own retained curve and original denominator clearing. -/
public theorem source_value (quarter : Quadrant) (time : Rational) :
    Path.value (Ordinary.Scans.views quarter).edge 1 time = Pair.scale (sourceScale quarter time)
      (⟨((Ordinary.curves quarter).point time).re, ((Ordinary.curves quarter).point time).im⟩ : Pair Rational 1) := by
  dsimp only [sourceScale]
  rewrite [Ordinary.curves_original]
  exact (Ordinary.Scans.views quarter).value_eq 1 time
    ((arcPreparations.get quarter).differential.tangentCurve_defined time
      (boundaries.defined quarter 1 time))

/-- The new actual scanner reads the same supplied common-time curve with its own retained clearing scale. -/
public theorem image_value (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    Path.value (preparations.get quarter).edge 1 time = Pair.scale (imageScale quarter time)
      (⟨((horizontals.get quarter).curve.point time).re,
        ((horizontals.get quarter).curve.point time).im⟩ : Pair Rational 1) :=
  (preparations.get quarter).value_eq 1 time (defined quarter time lower)

/-- Both genuine original clearing factors transport the actual nonlinear physical incidence on the whole interval. -/
public theorem cleared_values (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    Path.value (preparations.get quarter).edge 1 time = Pair.scale (clearing quarter time)
      ((⟨-1, 0⟩ : Pair Rational 1) * (Path.value (Ordinary.Scans.views quarter).edge 1 time).conjugate) := by
  have cancel : clearing quarter time * sourceScale quarter time = imageScale quarter time * speed time :=
    Fraction.Field.div_mul_cancel_of_ne _ _ (sourceScale_positive quarter time).ne'
  rewrite [image_value quarter time lower, source_value quarter time, position_conjugate quarter time lower]
  apply Pair.ext
  · change imageScale quarter time *
      (((Ordinary.curves quarter).point time).conj * (⟨-speed time, 0⟩ : Canonical)).re = _
    calc
      _ = -(imageScale quarter time * speed time) * ((Ordinary.curves quarter).point time).re := by
        dsimp only [Canonical.conj]
        simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re]
        ring1
      _ = -(clearing quarter time * sourceScale quarter time) * ((Ordinary.curves quarter).point time).re :=
        congrArg (fun factor : Rational => -factor * ((Ordinary.curves quarter).point time).re) cancel.symm
      _ = _ := by dsimp only [Pair.scale, Pair.mul_re, Pair.conjugate]; ring1
  · change imageScale quarter time *
      (((Ordinary.curves quarter).point time).conj * (⟨-speed time, 0⟩ : Canonical)).im = _
    calc
      _ = (imageScale quarter time * speed time) * ((Ordinary.curves quarter).point time).im := by
        dsimp only [Canonical.conj]
        simp only [-eq_self, -iff_self, Gaussian.Basic.mul_im]
        ring1
      _ = (clearing quarter time * sourceScale quarter time) * ((Ordinary.curves quarter).point time).im :=
        congrArg (fun factor : Rational => factor * ((Ordinary.curves quarter).point time).im) cancel.symm
      _ = _ := by dsimp only [Pair.scale, Pair.mul_im, Pair.conjugate]; ring1

/-- Compute the actual common-time edge's cut crossings on the original source cover. -/
@[expose] public def reflectedCrossings (quarter : Quadrant) : Int :=
  (Ordinary.Scans.comparisons.get quarter).traversal.cover.reflectedCrossings
    (preparations.get quarter).edge

/-- The common-time crossing fold has the original source's reflected endpoint correction.

The original source cover supplies its actual cells and cuts. The target
signs are read from the actual common-time prepared edge and the nonlinear
positive clearing, without constructing a second scanner resolution.
-/
public theorem reflectedCrossings_add (quarter : Quadrant) :
    reflectedCrossings quarter + (Ordinary.Scans.comparisons.get quarter).traversal.cover.crossings =
      Purelib.Data.Sign.Pair.Cut.lowerIndicator (Purelib.Data.Sign.ofCoordinate
        ((Ordinary.Scans.views quarter).edge.imagPart.eval
          (Ordinary.Scans.comparisons.get quarter).interval.lower)) -
      Purelib.Data.Sign.Pair.Cut.lowerIndicator (Purelib.Data.Sign.ofCoordinate
        ((Ordinary.Scans.views quarter).edge.imagPart.eval
          (Ordinary.Scans.comparisons.get quarter).interval.upper)) := by
  apply Path.Cover.reflectedCrossings_add
  · intro time inside
    have bounds : Transition.FramePath.parameterBounds.Contains time :=
      (Ordinary.Scans.interval quarter) ▸ inside
    have actual := congrArg (fun pair : Pair Rational 1 => pair.re) (cleared_values quarter time bounds.1)
    change (preparations.get quarter).edge.realPart.eval time = _ at actual
    have real : (preparations.get quarter).edge.realPart.eval time =
        -(clearing quarter time * (Ordinary.Scans.views quarter).edge.realPart.eval time) :=
      actual.trans (by dsimp only [Pair.scale, Pair.mul_re, Pair.conjugate, Path.value]; ring1)
    rewrite [real, Purelib.Data.Sign.ofCoordinate_neg,
      Purelib.Data.Rat.Sign.Typed.Compatibility.ofCoordinate_mul_pos_left _ _
        (clearing_positive quarter time bounds.1)]
    rfl
  · intro time inside
    have bounds : Transition.FramePath.parameterBounds.Contains time :=
      (Ordinary.Scans.interval quarter) ▸ inside
    have actual := congrArg (fun pair : Pair Rational 1 => pair.im) (cleared_values quarter time bounds.1)
    change (preparations.get quarter).edge.imagPart.eval time = _ at actual
    have imaginary : (preparations.get quarter).edge.imagPart.eval time =
        clearing quarter time * (Ordinary.Scans.views quarter).edge.imagPart.eval time :=
      actual.trans (by dsimp only [Pair.scale, Pair.mul_im, Pair.conjugate, Path.value]; ring1)
    rewrite [imaginary, Purelib.Data.Rat.Sign.Typed.Compatibility.ofCoordinate_mul_pos_left _ _
      (clearing_positive quarter time bounds.1)]
    rfl

/-- Compare the actual common-time raw index with the reflected original velocity index.

Both positive clearances belong to the original prepared polynomial edges.
The nonlinear incidence and its positive clearing give the comparison on
the whole unit interval, without constructing a common-time traversal.
-/
public theorem raw_index_from_clearances (quarter : Quadrant) :
    CauchyIndex.Basic.Sturm.cauchyIndex2
        (preparations.get quarter).edge.realPart (preparations.get quarter).edge.imagPart 0 1 =
      CauchyIndex.Basic.Sturm.cauchyIndex2
        (-(Ordinary.Scans.views quarter).edge.realPart) (Ordinary.Scans.views quarter).edge.imagPart 0 1 := by
  let bounds := Transition.FramePath.parameterBounds
  have same_bounds (interval : Interval.Bounds) (first : interval.lower = 0) (last : interval.upper = 1) :
      interval = bounds := by
    cases interval
    cases first
    cases last
    rfl
  have source : Purelib.Polynomial.Clearance.Pair.Basic.Certificate
      (-(Ordinary.Scans.views quarter).edge.realPart) (Ordinary.Scans.views quarter).edge.imagPart bounds := by
    let edge := (Ordinary.Scans.views quarter).edge
    let interval : Interval.Bounds := ⟨edge.start, edge.stop, (Ordinary.Scans.proper quarter).le⟩
    have saved : Purelib.Polynomial.Clearance.Pair.Basic.Certificate (-edge.realPart) edge.imagPart interval :=
      (Ordinary.Scans.clearances.get quarter).swap.negSecond.swap
    have same := same_bounds interval (Ordinary.Scans.views quarter).edge_start
      (Ordinary.Scans.views quarter).edge_stop
    exact same ▸ saved
  have target : Purelib.Polynomial.Clearance.Pair.Basic.Certificate
      (preparations.get quarter).edge.realPart (preparations.get quarter).edge.imagPart bounds := by
    let edge := (preparations.get quarter).edge
    let interval : Interval.Bounds := ⟨edge.start, edge.stop, (proper quarter).le⟩
    have saved : Purelib.Polynomial.Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart interval :=
      clearances.get quarter
    have same := same_bounds interval (preparations.get quarter).edge_start (preparations.get quarter).edge_stop
    exact same ▸ saved
  apply Comparison.raw_positive_scale source target (by decide) (clearing quarter)
    (fun time inside => clearing_positive quarter time inside.1)
    (by
      intro time inside
      have actual := congrArg (fun pair : Pair Rational 1 => pair.re) (cleared_values quarter time inside.1)
      change (preparations.get quarter).edge.realPart.eval time = _ at actual
      rw [Dense.Basic.DensePolynomial.eval_neg]
      exact actual.trans (by dsimp only [Pair.scale, Pair.mul_re, Pair.conjugate, Path.value]; ring1))
    (by
      intro time inside
      have actual := congrArg (fun pair : Pair Rational 1 => pair.im) (cleared_values quarter time inside.1)
      change (preparations.get quarter).edge.imagPart.eval time = _ at actual
      exact actual.trans (by dsimp only [Pair.scale, Pair.mul_im, Pair.conjugate, Path.value]; ring1))

/-- The original common-time edge has the opposite independently computed source index.

The proof uses the two original clearance banks and the signed-remainder
programs at both original endpoints. It does not construct the target scan.
-/
public theorem reflected_raw (quarter : Quadrant) :
    (preparations.get quarter).edge.doubledWinding =
      -(Ordinary.Scans.views quarter).edge.doubledWinding := by
  let source := (Ordinary.Scans.views quarter).edge
  have first := (Ordinary.Scans.clearances.get quarter).eval_ne_zero
    (x := source.start) ⟨Basic.le_refl _, (Ordinary.Scans.proper quarter).le⟩
  have last := (Ordinary.Scans.clearances.get quarter).eval_ne_zero
    (x := source.stop) ⟨(Ordinary.Scans.proper quarter).le, Basic.le_refl _⟩
  have firstActual : source.realPart.eval 0 ≠ 0 ∨ source.imagPart.eval 0 ≠ 0 := by
    change source.realPart.eval source.start ≠ 0 ∨ source.imagPart.eval source.start ≠ 0 at first
    rewrite [(Ordinary.Scans.views quarter).edge_start] at first
    exact first
  have lastActual : source.realPart.eval 1 ≠ 0 ∨ source.imagPart.eval 1 ≠ 0 := by
    change source.realPart.eval source.stop ≠ 0 ∨ source.imagPart.eval source.stop ≠ 0 at last
    rewrite [(Ordinary.Scans.views quarter).edge_stop] at last
    exact last
  let index := CauchyIndex.Basic.Sturm.cauchyIndex2
  have both : index (-source.realPart) source.imagPart 0 1 =
      index source.realPart (-source.imagPart) 0 1 := by
    dsimp only [index]
    rewrite [← CauchyIndex.Basic.cauchyIndex2_normalize
        (-source.realPart) source.imagPart 0 1,
      ← CauchyIndex.Basic.cauchyIndex2_normalize
        source.realPart (-source.imagPart) 0 1,
      Dense.Basic.DensePolynomial.normalize_neg,
      Dense.Basic.DensePolynomial.normalize_neg]
    dsimp only [CauchyIndex.Basic.Sturm.cauchyIndex2]
    have atFirst :=
      SignedRemainder.Variation.endpointVariation2_signedRemainderChain_neg
        (-source.imagPart.normalize) source.realPart.normalize 0
    have atLast :=
      SignedRemainder.Variation.endpointVariation2_signedRemainderChain_neg
        (-source.imagPart.normalize) source.realPart.normalize 1
    simp only [Dense.Basic.DensePolynomial.neg_neg,
      Dense.Basic.DensePolynomial.neg_normalize] at atFirst atLast
    rewrite [atFirst, atLast]
    rfl
  have negate := CauchyIndex.Basic.cauchyIndex2_neg_denominator
    firstActual lastActual
  have targetIndex := raw_index_from_clearances quarter
  change index (preparations.get quarter).edge.realPart (preparations.get quarter).edge.imagPart 0 1 =
    index (-source.realPart) source.imagPart 0 1 at targetIndex
  dsimp only [Dense.Rational.Pair.Path.Basic.PolynomialEdge.doubledWinding]
  rewrite [(preparations.get quarter).edge_start, (preparations.get quarter).edge_stop,
    (Ordinary.Scans.views quarter).edge_start, (Ordinary.Scans.views quarter).edge_stop]
  exact targetIndex.trans (both.trans negate)

/-- Reflecting one nonzero finite sign pair retains its exact cut-phase correction. -/
private theorem reflected_phase_table (real imaginary : Sign)
    (nonzero : real ≠ .zero ∨ imaginary ≠ .zero) :
    Sign.Pair.Cut.quarterPhase (Sign.neg real) imaginary + Sign.Pair.Cut.quarterPhase real imaginary =
      2 + 4 * Sign.Pair.Cut.lowerIndicator imaginary := by
  cases real with
  | negative => cases imaginary <;> decide
  | positive => cases imaginary <;> decide
  | zero =>
      cases imaginary with
      | negative => decide
      | positive => decide
      | zero =>
          rcases nonzero with impossible | impossible
          · exact (impossible rfl).elim
          · exact (impossible rfl).elim

/-- The actual reflected target and source phases use the same original parameter. -/
private theorem reflected_phase (quarter : Quadrant) (time : Rational)
    (inside : (Ordinary.Scans.comparisons.get quarter).interval.Contains time) :
    quarterPhase (preparations.get quarter).edge time + quarterPhase (Ordinary.Scans.views quarter).edge time =
      2 + 4 * Sign.Pair.Cut.lowerIndicator
        (Sign.ofCoordinate ((Ordinary.Scans.views quarter).edge.imagPart.eval time)) := by
  have bounds : Transition.FramePath.parameterBounds.Contains time :=
    (Ordinary.Scans.interval quarter) ▸ inside
  have actual := cleared_values quarter time bounds.1
  have real := congrArg (fun pair : Pair Rational 1 => pair.re) actual
  have imaginary := congrArg (fun pair : Pair Rational 1 => pair.im) actual
  change (preparations.get quarter).edge.realPart.eval time = _ at real
  change (preparations.get quarter).edge.imagPart.eval time = _ at imaginary
  have realEq : (preparations.get quarter).edge.realPart.eval time =
      -(clearing quarter time * (Ordinary.Scans.views quarter).edge.realPart.eval time) :=
    real.trans (by dsimp only [Pair.scale, Pair.mul_re, Pair.conjugate, Path.value]; ring1)
  have imagEq : (preparations.get quarter).edge.imagPart.eval time =
      clearing quarter time * (Ordinary.Scans.views quarter).edge.imagPart.eval time :=
    imaginary.trans (by dsimp only [Pair.scale, Pair.mul_im, Pair.conjugate, Path.value]; ring1)
  have sourceNonzero := (Ordinary.Scans.comparisons.get quarter).traversal.cover.eval_ne_zero inside
  have signs : Sign.ofCoordinate ((Ordinary.Scans.views quarter).edge.realPart.eval time) ≠ .zero ∨
      Sign.ofCoordinate ((Ordinary.Scans.views quarter).edge.imagPart.eval time) ≠ .zero :=
    sourceNonzero.elim (fun proof => .inl (Sign.ofCoordinate_ne_zero_iff.mpr proof))
      (fun proof => .inr (Sign.ofCoordinate_ne_zero_iff.mpr proof))
  dsimp only [quarterPhase]
  rewrite [realEq, imagEq, Sign.ofCoordinate_neg,
    Purelib.Data.Rat.Sign.Typed.Compatibility.ofCoordinate_mul_pos_left _ _ (clearing_positive quarter time bounds.1),
    Purelib.Data.Rat.Sign.Typed.Compatibility.ofCoordinate_mul_pos_left _ _ (clearing_positive quarter time bounds.1)]
  exact reflected_phase_table _ _ signs

/-- The target raw index equals its actual endpoint phases and reflected source-cover crossings.

The independent signed-remainder reading and the geometric crossing fold
retain the original target edge and source cover. The endpoint correction
includes axes and the half-open positive-real cut.
-/
public theorem reflected_raw_normalization (quarter : Quadrant) :
    (preparations.get quarter).edge.doubledWinding =
      quarterPhase (preparations.get quarter).edge (Ordinary.Scans.comparisons.get quarter).interval.upper -
      quarterPhase (preparations.get quarter).edge (Ordinary.Scans.comparisons.get quarter).interval.lower +
        4 * reflectedCrossings quarter := by
  let comparison := Ordinary.Scans.comparisons.get quarter
  have first := reflected_phase quarter comparison.interval.lower ⟨Basic.le_refl _, comparison.interval.valid⟩
  have last := reflected_phase quarter comparison.interval.upper ⟨comparison.interval.valid, Basic.le_refl _⟩
  have source := comparison.raw_eq
  rewrite [← comparison.start_eq, ← comparison.stop_eq, comparison.traversal.crossings_eq] at source
  have crossing := reflectedCrossings_add quarter
  change reflectedCrossings quarter + comparison.traversal.cover.crossings =
    Sign.Pair.Cut.lowerIndicator (Sign.ofCoordinate ((Ordinary.Scans.views quarter).edge.imagPart.eval
      comparison.interval.lower)) -
    Sign.Pair.Cut.lowerIndicator (Sign.ofCoordinate ((Ordinary.Scans.views quarter).edge.imagPart.eval
      comparison.interval.upper)) at crossing
  have raw := reflected_raw quarter
  change _ = quarterPhase (preparations.get quarter).edge comparison.interval.upper -
    quarterPhase (preparations.get quarter).edge comparison.interval.lower + _
  omega0

/-- Normalize the actual target edge at a parameter of its original source cover.

The supplied target clearance proves nonvanishing at the same time. The
sample retains the target polynomial evaluation and its own L1 normalization.
-/
@[expose] public def reflectedSample (quarter : Quadrant) (time : Rational)
    (inside : (Ordinary.Scans.comparisons.get quarter).interval.Contains time) :
    Sample (preparations.get quarter).edge 1 time :=
  Sample.ofNonzero (preparations.get quarter).edge 1 time (by
    have bounds : Transition.FramePath.parameterBounds.Contains time :=
      (Ordinary.Scans.interval quarter) ▸ inside
    have targetInside :
        (⟨(preparations.get quarter).edge.start, (preparations.get quarter).edge.stop,
          (proper quarter).le⟩ : Interval.Bounds).Contains time := by
      change (preparations.get quarter).edge.start ≤ time ∧ time ≤ (preparations.get quarter).edge.stop
      rewrite [(preparations.get quarter).edge_start, (preparations.get quarter).edge_stop]
      exact bounds
    have nonzero := (clearances.get quarter).eval_ne_zero targetInside
    intro zero
    rcases nonzero with real | imaginary
    · exact real (congrArg Pair.re zero)
    · exact imaginary (congrArg Pair.im zero))

/-- Retain the actual common-time target as a reflected original-source comparison.

The original source comparison supplies its cover and cuts. The target's
own clearance and normalized endpoints are adopted with the actual positive
nonlinear relation and the separately proved target raw-index law.
-/
@[expose] public def reflectedComparison (quarter : Quadrant) :
    Reflected (Ordinary.Scans.views quarter).edge (preparations.get quarter).edge 1 := by
  let source := Ordinary.Scans.comparisons.get quarter
  have first : source.interval.lower = (preparations.get quarter).edge.start := by
    have actual := congrArg Interval.Bounds.lower (Ordinary.Scans.interval quarter)
    exact actual.trans (preparations.get quarter).edge_start.symm
  have last : source.interval.upper = (preparations.get quarter).edge.stop := by
    have actual := congrArg Interval.Bounds.upper (Ordinary.Scans.interval quarter)
    exact actual.trans (preparations.get quarter).edge_stop.symm
  let targetBounds : Interval.Bounds :=
    ⟨(preparations.get quarter).edge.start, (preparations.get quarter).edge.stop, (proper quarter).le⟩
  have sameBounds : targetBounds = source.interval := by
    have equality (left right : Interval.Bounds) (lower : left.lower = right.lower)
        (upper : left.upper = right.upper) : left = right := by
      cases left
      cases right
      cases lower
      cases upper
      rfl
    exact equality _ _ first.symm last.symm
  have targetClearance : Purelib.Polynomial.Clearance.Pair.Basic.Certificate
      (preparations.get quarter).edge.realPart (preparations.get quarter).edge.imagPart source.interval :=
    sameBounds ▸ (clearances.get quarter)
  refine ⟨source, first, last, targetClearance, clearing quarter, ?_, ?_,
    reflectedSample quarter source.interval.lower ⟨Basic.le_refl _, source.interval.valid⟩,
    reflectedSample quarter source.interval.upper ⟨source.interval.valid, Basic.le_refl _⟩, ?_⟩
  · intro time inside
    have bounds : Transition.FramePath.parameterBounds.Contains time := (Ordinary.Scans.interval quarter) ▸ inside
    exact clearing_positive quarter time bounds.1
  · intro time inside
    have bounds : Transition.FramePath.parameterBounds.Contains time := (Ordinary.Scans.interval quarter) ▸ inside
    exact cleared_values quarter time bounds.1
  · have original := reflected_raw_normalization quarter
    change (preparations.get quarter).edge.doubledWinding =
      quarterPhase (preparations.get quarter).edge source.interval.upper -
      quarterPhase (preparations.get quarter).edge source.interval.lower +
        4 * source.traversal.cover.reflectedCrossings (preparations.get quarter).edge at original
    rewrite [first, last] at original
    exact original

/-- Retain each target's reflected comparison and its original source cover. -/
@[expose] public def comparisons := DependentVector.ofFn reflectedComparison

/-- Compute the target displacement from the same retained reflected comparison. -/
@[expose] public def reflectedTurn (quarter : Quadrant) : Lifted 1 :=
  (comparisons.get quarter).turn

/-- The original velocity paths have their full inverse lift, signed cut counts and raw correction.

Their actual all-time conjugate similarity follows from the original
nonlinear parameter derivative and both retained denominator clearings.
The original two-scan law retains each endpoint carry before simplifying
only the zero imaginary coordinate of the constant negative multiplier.
-/
private theorem scan_readings (quarter : Quadrant) :
    (comparisons.get quarter).turn = (Ordinary.Scans.comparisons.get quarter).traversal.turn.inverse ∧
      (comparisons.get quarter).crossings + (Ordinary.Scans.comparisons.get quarter).traversal.crossings =
        Direction.branchCarry (comparisons.get quarter).initial.direction
            (comparisons.get quarter).terminal.direction +
          Direction.branchCarry (Ordinary.Scans.comparisons.get quarter).traversal.initial.direction
            (Ordinary.Scans.comparisons.get quarter).traversal.terminal.direction -
          Direction.branchCarry (Ordinary.Scans.comparisons.get quarter).traversal.turn.direction Direction.one ∧
      (preparations.get quarter).edge.doubledWinding = -(Ordinary.Scans.views quarter).edge.doubledWinding := by
  have retained := Comparison.conjugate_reflected_readings (Ordinary.Scans.comparisons.get quarter)
    (comparisons.get quarter) (by
      rewrite [comparisons, DependentVector.ofFn_get, reflectedComparison]
      rfl)
    (by
      rewrite [Ordinary.Scans.interval]
      decide) (⟨-1, 0⟩ : Pair Rational 1) (by decide) (clearing quarter)
    (fun time inside => clearing_positive quarter time (by
      have actual : Transition.FramePath.parameterBounds.Contains time := (Ordinary.Scans.interval quarter) ▸ inside
      exact actual.1))
    (fun time inside => cleared_values quarter time (by
      have actual : Transition.FramePath.parameterBounds.Contains time := (Ordinary.Scans.interval quarter) ▸ inside
      exact actual.1))
  refine ⟨retained.1, retained.2.1, ?_⟩
  have actual := retained.2.2
  change (preparations.get quarter).edge.doubledWinding =
    -(Ordinary.Scans.views quarter).edge.doubledWinding +
      (Purelib.Data.Rat.Sign.Jump.signJump 1 (0 * _) : Int) -
        Purelib.Data.Rat.Sign.Jump.signJump 1 (0 * _) at actual
  rewrite [Fraction.Field.zero_mul_direct, Fraction.Field.zero_mul_direct] at actual
  exact actual.trans (by ring1)

/-- Each actual Möbius velocity retains its derived clockwise quarter lift rather than an endpoint-only phase. -/
private theorem turn (quarter : Quadrant) :
    (comparisons.get quarter).turn =
      (Lifted.positiveTurn (by decide : (0 : Rational) < 1) (Direction.imaginary : Direction 1)).inverse :=
  (scan_readings quarter).1.trans (congrArg Lifted.inverse (Ordinary.Scans.turn quarter))

/-- The new common-time velocity has its actual two distinct original target endpoints in reversed order. -/
private theorem endpoints (quarter : Quadrant) :
    (horizontals.get quarter).curve.point 0 = (Ordinary.curves (Quadrant.reflected quarter)).point 1 ∧
      (horizontals.get quarter).curve.point 1 = (Ordinary.curves (Quadrant.reflected quarter)).point 0 := by
  constructor
  · rewrite [position quarter 0 (by decide), Circle.reverseQuarter_endpoints.1, Ordinary.point_original]
    rfl
  · rewrite [position quarter 1 (by decide), Circle.reverseQuarter_endpoints.2, Ordinary.point_original]
    rfl

/-- The original chart Jacobian acts through the Möbius velocity and its signed parameter derivative.

The original overlap differential and both physical velocities express
the same signed nonlinear incidence at every admitted time.
-/
private theorem jacobian_velocity (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    Phase.coordinate (transform (QuotientTrace.data quarter time).jacobian
      (⟨((Ordinary.curves quarter).point time).re, ((Ordinary.curves quarter).point time).im⟩ : Point Rational)) =
      (horizontals.get quarter).curve.point time * Reference.Reversal.parameterDerivative.eval ⟨time, 0⟩ := by
  let action (input : Canonical) : Canonical :=
    Phase.coordinate (transform (QuotientTrace.data quarter time).jacobian ⟨input.re, input.im⟩)
  let derivative := Reference.Reversal.parameterDerivative.eval ⟨time, 0⟩
  have coordinate_eq (point : Point Rational) (value : Canonical)
      (original : point = ⟨value.re, value.im⟩) : Phase.coordinate point = value := by
    cases value
    exact congrArg Phase.coordinate original
  let initial := velocity quarter time
  let terminal := velocity (Quadrant.reflected quarter) (Circle.reverseQuarter time)
  have mapped := coordinate_eq (transform (QuotientTrace.data quarter time).jacobian ⟨initial.re, initial.im⟩)
    (terminal * derivative) (tangent_map quarter time lower)
  have source := congrArg action (Ordinary.point_original quarter time)
  have target := congrArg (fun value : Canonical => value * derivative) (position quarter time lower)
  exact source.trans (mapped.trans target.symm)

/-- Horizontal realization adoption retains the complete original constructor value at every actual occurrence. -/
private theorem horizontals_original (quarter : Quadrant) :
    horizontals.get quarter = RationalMap.Horizontal.ofMap (composedMaps quarter) 0 :=
  DependentVector.ofFn_get _ quarter

/-- Each new differential is the complete original derivative construction on the same retained horizontal curve. -/
private theorem differentials_original (quarter : Quadrant) :
    differentials.get quarter = Differential.ofCurve (horizontals.get quarter).curve :=
  DependentVector.ofFn_get _ quarter

/-- Each new preparation is exactly the original construction from its same saved complete differential. -/
private theorem preparations_original (quarter : Quadrant) :
    preparations.get quarter = Prepared.ofDifferential (differentials.get quarter) 0 1 :=
  DependentVector.ofFn_get _ quarter

/-- Each stored comparison is the reflected construction on its original source and target. -/
private theorem comparisons_original (quarter : Quadrant) :
    comparisons.get quarter = reflectedComparison quarter :=
  DependentVector.ofFn_get _ quarter

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CommonTime

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Native

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)

/-- An original face-corner occurrence projects the same saved affine comparison.

Only the two original hemispheres share its retained quadrant comparison.
-/
@[expose] public def comparison (corner : Corner Octahedron.owner) :
    Comparison (Scans.view (Cells.quadrant corner.face) corner.position).edge 1 :=
  (Scans.comparisons.get (Cells.quadrant corner.face)).get corner.position

/-- The occurrence getter retains the complete original comparison without a scan, cast or preparation. -/
private theorem comparison_original (corner : Corner Octahedron.owner) : comparison corner =
    (Scans.comparisons.get (Cells.quadrant corner.face)).get corner.position := rfl

/-- The actual native dissection product retains its original right-angle or half-right-angle scalar pair. -/
private theorem reference_product (corner : Corner Octahedron.owner) :
    Basic.conj (Corners.referenceLeft corner) * Corners.referenceRight corner =
      if corner.position.val = 0 then (⟨0, 1⟩ : Canonical) else ⟨1, 1⟩ := by
  have original := Corners.reference_pair corner
  rewrite [original.1, original.2]
  have values : ∀ (quarter : Quadrant) (position : Fin 3),
      Basic.conj (Sector.base quarter *
        (if position.val = 0 then (⟨1, 0⟩ : Canonical)
          else if position.val = 1 then ⟨-1, 1⟩ else ⟨0, -1⟩)) *
        (Sector.base quarter * (if position.val = 0 then (⟨0, 1⟩ : Canonical)
          else if position.val = 1 then ⟨-1, 0⟩ else ⟨1, -1⟩)) =
      if position.val = 0 then (⟨0, 1⟩ : Canonical) else ⟨1, 1⟩ := by decide
  exact values (Cells.quadrant corner.face) corner.position

/-- Every original endpoint phase correction has its own nonzero scalar coefficient pair. -/
public theorem correction_nonzero (position : Fin 3) :
    (⟨(Corners.phaseFactor position).re, (Corners.phaseFactor position).im⟩ : Pair Rational 1) ≠ 0 := by
  have values : ∀ position : Fin 3,
      (⟨(Corners.phaseFactor position).re, (Corners.phaseFactor position).im⟩ : Pair Rational 1) ≠ 0 := by decide
  exact values position

/-- The original endpoint factors normalize to their actual identity or positive diagonal directions. -/
private theorem correction_direction (position : Fin 3) :
    Direction.ofPair ⟨(Corners.phaseFactor position).re, (Corners.phaseFactor position).im⟩
      (correction_nonzero position) =
      if position.val = 0 then Direction.one else Direction.ofPair (⟨1, 1⟩ : Pair Rational 1) (by decide) := by
  have values : ∀ position : Fin 3,
      Direction.ofPair ⟨(Corners.phaseFactor position).re, (Corners.phaseFactor position).im⟩
        (correction_nonzero position) =
        if position.val = 0 then Direction.one else Direction.ofPair (⟨1, 1⟩ : Pair Rational 1) (by decide) := by
    decide
  exact values position

/-- The actual two formal endpoint rays derive the native corner's genuine phase-corrected projected direction. -/
private theorem projected (corner : Corner Octahedron.owner) :
    Direction.multiply Reference.common.positive (Reference.common.corner corner).direction
      (Direction.ofPair ⟨(Corners.phaseFactor corner.position).re, (Corners.phaseFactor corner.position).im⟩
        (correction_nonzero corner.position)) = Direction.imaginary := by
  have geometry := congrArg (fun value : Canonical =>
    Direction.normalizedPair (⟨value.re, value.im⟩ : Pair Rational 1)) (Corners.pair_phase corner)
  have actual : Direction.normalizedPair
      (⟨(Basic.conj ((Corners.lefts (Cells.quadrant corner.face)) corner.position) *
          ((Corners.rights (Cells.quadrant corner.face)) corner.position)).re,
        (Basic.conj ((Corners.lefts (Cells.quadrant corner.face)) corner.position) *
          ((Corners.rights (Cells.quadrant corner.face)) corner.position)).im⟩ : Pair Rational 1) =
      (Direction.imaginary : Direction 1).value := by
    have pair := Corners.actual_pair (Cells.quadrant corner.face) corner.position
    rewrite [pair.1, pair.2]
    have values : ∀ (quarter : Quadrant) (position : Fin 3),
        Direction.normalizedPair
          (⟨(Basic.conj (Sector.base quarter *
              (if position.val = 0 then (⟨1, 0⟩ : Canonical)
                else if position.val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩)) *
            (Sector.base quarter * (if position.val = 0 then (⟨0, 1⟩ : Canonical)
              else if position.val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩))).re,
            (Basic.conj (Sector.base quarter *
              (if position.val = 0 then (⟨1, 0⟩ : Canonical)
                else if position.val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩)) *
            (Sector.base quarter * (if position.val = 0 then (⟨0, 1⟩ : Canonical)
              else if position.val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩))).im⟩ : Pair Rational 1) =
        (Direction.imaginary : Direction 1).value := by decide
    exact values (Cells.quadrant corner.face) corner.position
  apply Direction.ext
  apply Eq.trans _ (geometry.symm.trans actual)
  rewrite [Seams.Links.Integers.corner_turn, reference_product, correction_direction]
  have values : ∀ position : Fin 3,
      (Direction.multiply (by decide : (0 : Rational) < 1)
        (Seams.Links.Integers.cornerPhase position)
        (if position.val = 0 then Direction.one else Direction.ofPair (⟨1, 1⟩ : Pair Rational 1) (by decide))).value =
      Direction.normalizedPair
        (⟨((if position.val = 0 then (⟨0, 1⟩ : Canonical) else ⟨1, 1⟩) * Corners.phaseFactor position).re,
          ((if position.val = 0 then (⟨0, 1⟩ : Canonical) else ⟨1, 1⟩) * Corners.phaseFactor position).im⟩ :
          Pair Rational 1) := by decide
  exact values corner.position

/-- The actual native corner and its retained endpoint phase cross no full-turn branch when composed locally. -/
private theorem correction_carry (corner : Corner Octahedron.owner) :
    Direction.carry Reference.common.positive (Reference.common.corner corner).direction
      (Direction.ofPair ⟨(Corners.phaseFactor corner.position).re, (Corners.phaseFactor corner.position).im⟩
        (correction_nonzero corner.position)) = 0 := by
  rewrite [Seams.Links.Integers.corner_turn, correction_direction]
  have values : ∀ position : Fin 3,
      Direction.carry (by decide : (0 : Rational) < 1) (Seams.Links.Integers.cornerPhase position)
        (if position.val = 0 then Direction.one else Direction.ofPair (⟨1, 1⟩ : Pair Rational 1) (by decide)) = 0 :=
    by decide
  exact values corner.position

/-- Whole affine-sector geometry fixes the saved scan's complete phase-corrected native corner lift.

The endpoint product supplies only the projected relation. The same
original independently scanned affine sector and its genuine orientation
fix zero local winding before the true branch carry is evaluated; no
count or full-lift relation is inferred from endpoints alone.
-/
public theorem turn (corner : Corner Octahedron.owner) :
    (comparison corner).traversal.turn = Lifted.compose (Reference.common.corner corner)
      (Lifted.positiveTurn Reference.common.positive
        (Direction.ofPair ⟨(Corners.phaseFactor corner.position).re, (Corners.phaseFactor corner.position).im⟩
          (correction_nonzero corner.position))) := by
  have sector := Scans.turn_value (Cells.quadrant corner.face) corner.position
  change (comparison corner).traversal.turn = _ at sector
  apply Lifted.ext
  · exact (congrArg Lifted.direction sector).trans (projected corner).symm
  · have carry := correction_carry corner
    rewrite [Seams.Links.Integers.corner_turn] at carry
    rewrite [sector, Seams.Links.Integers.corner_turn, Lifted.compose_winding]
    exact (congrArg (fun count : Int => 0 + 0 + count) carry).symm

/-- The same saved comparison retains its absolute cut carry and both original raw endpoint phases after correction. -/
private theorem readings (corner : Corner Octahedron.owner) :
    let actual := comparison corner
    let correction := Direction.ofPair
      ⟨(Corners.phaseFactor corner.position).re, (Corners.phaseFactor corner.position).im⟩
      (correction_nonzero corner.position)
    let corrected := Lifted.compose (Reference.common.corner corner)
      (Lifted.positiveTurn Reference.common.positive correction)
    actual.traversal.turn = corrected ∧
      actual.traversal.crossings = Direction.carry actual.traversal.positive
        actual.traversal.initial.direction corrected.direction ∧
      (Scans.view (Cells.quadrant corner.face) corner.position).edge.doubledWinding =
        Winding.quarterPhase (Scans.view (Cells.quadrant corner.face) corner.position).edge
          (Scans.view (Cells.quadrant corner.face) corner.position).edge.stop -
        Winding.quarterPhase (Scans.view (Cells.quadrant corner.face) corner.position).edge
          (Scans.view (Cells.quadrant corner.face) corner.position).edge.start +
        4 * Direction.carry actual.traversal.positive actual.traversal.initial.direction corrected.direction := by
  dsimp only
  have original := (comparison corner).traversal.final_winding
  have sector := Scans.turn_value (Cells.quadrant corner.face) corner.position
  have zero : (comparison corner).traversal.turn.winding = 0 := congrArg Lifted.winding sector
  rewrite [Lifted.compose_winding, zero] at original
  change 0 + 0 + Direction.carry (comparison corner).traversal.positive
    (comparison corner).traversal.initial.direction (comparison corner).traversal.turn.direction =
      (comparison corner).traversal.crossings at original
  have counted := (Int.Arithmetic.zero_add _).symm.trans original
  have carried := counted.symm.trans (congrArg (fun value : Lifted 1 =>
    Direction.carry (comparison corner).traversal.positive (comparison corner).traversal.initial.direction
      value.direction) (turn corner))
  have raw := (comparison corner).raw_eq
  rewrite [carried] at raw
  exact ⟨turn corner, carried, raw⟩

/-- The original face-major corner word retains its independently scanned native and endpoint-phase factors.

The same original enumeration projects the twelve cached affine scans at
all twenty-four face occurrences. Their geometric phase-corrected lifts
compose in that exact order; the endpoint phase word remains an explicit
signed lift rather than being identified with zero or a source bank.
-/
public theorem face_fold :
    Lifted.sum Reference.common.positive (fun corner => (comparison corner).traversal.turn)
      Reference.enumeration.faces =
    Lifted.compose (Lifted.sum Reference.common.positive Reference.common.corner Reference.enumeration.faces)
      (Lifted.sum Reference.common.positive (fun corner : Corner Octahedron.owner =>
        Lifted.positiveTurn Reference.common.positive
          (Direction.ofPair ⟨(Corners.phaseFactor corner.position).re, (Corners.phaseFactor corner.position).im⟩
            (correction_nonzero corner.position))) Reference.enumeration.faces) := by
  exact (Lifted.sum_congr Reference.common.positive Reference.enumeration.faces
    (fun corner => (comparison corner).traversal.turn)
    (fun corner => Lifted.compose (Reference.common.corner corner)
      (Lifted.positiveTurn Reference.common.positive
        (Direction.ofPair ⟨(Corners.phaseFactor corner.position).re, (Corners.phaseFactor corner.position).im⟩
          (correction_nonzero corner.position)))) (fun corner _member => turn corner)).trans
    (Lifted.sum_compose Reference.common.positive Reference.common.corner _ Reference.enumeration.faces)

/-- Independent native Euler normalization retains the genuine phase residual of the saved curved-corner word.

The original manifold, common parameter and corner enumeration derive
Euler through their existing geometric vertex law. The saved curved
corner scans contribute their actual additional endpoint phases, whose
inverse remains in the full lifted normalization. No source reading or
Euler equality is assumed as an input.
-/
public theorem euler :
    Lifted.compose
      (Lifted.multiple (Lifted.halfTurn Reference.common.positive)
        (2 * (Octahedron.surface.interiorVertices.length : Int) +
          (Octahedron.surface.boundaryVertices.length : Int)))
      (Lifted.sum Reference.common.positive (fun corner => (comparison corner).traversal.turn)
        Reference.enumeration.faces).inverse =
    Lifted.compose (Lifted.multiple (Lifted.fullTurn Reference.common.positive)
      Octahedron.owner.eulerCharacteristic)
      (Lifted.sum Reference.common.positive (fun corner : Corner Octahedron.owner =>
        Lifted.positiveTurn Reference.common.positive
          (Direction.ofPair ⟨(Corners.phaseFactor corner.position).re, (Corners.phaseFactor corner.position).im⟩
            (correction_nonzero corner.position))) Reference.enumeration.faces).inverse := by
  rewrite [face_fold, Lifted.inverse_compose_eq, ← Lifted.compose_assoc]
  exact congrArg (fun value : Lifted 1 => Lifted.compose value
    (Lifted.sum Reference.common.positive (fun corner : Corner Octahedron.owner =>
      Lifted.positiveTurn Reference.common.positive
        (Direction.ofPair ⟨(Corners.phaseFactor corner.position).re, (Corners.phaseFactor corner.position).im⟩
          (correction_nonzero corner.position))) Reference.enumeration.faces).inverse)
    ((Reference.common.vertex_sum Reference.enumeration).symm.trans
      (Reference.common.gaussBonnet Reference.enumeration))

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Native

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Sources.Phase

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Incidence (halfIndex)
open Purelib.Examples.Geometry.Sphere.Ordinary.Incidence

/-- The two saved phase halves retain their true first and second nonradial canonical sectors. -/
private theorem native_quarter (face : Quadrant) (index : Fin 2) :
    quarter face (halfIndex index) = sector face index.succ :=
  (by decide : ∀ (face : Quadrant) (index : Fin 2),
    quarter face (halfIndex index) = sector face index.succ) face index

/-- The original phase-half preparation still has its original unit denominator everywhere. -/
private theorem native_denominator (face : Quadrant) (index : Fin 2) (time : Rational) :
    (Realized.Canonical.canonical.curves (quarter face (halfIndex index))).denominatorAt time = 1 := by
  rewrite [Realized.Canonical.canonical.curves_eq]
  exact Line.segment_denominator _ _ time

/-- Each saved phase-half curve excludes zero through the same original canonical coordinate geometry. -/
private theorem native_nonzero (face : Quadrant) (index : Fin 2) (time : Rational) :
    ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).position 1 time ≠ 0 := by
  change (Realized.Canonical.canonical.preparations.get (quarter face (halfIndex index))).position 1 time ≠ 0
  exact Coefficients.canonical_nonzero _ time

/-- The saved unit denominator identifies the actual cleared coordinates with their own quotient position. -/
private theorem native_position (face : Quadrant) (index : Fin 2) (time : Rational) :
    Path.value ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge 1 time =
      (⟨((Realized.Canonical.canonical.curves (quarter face (halfIndex index))).point time).re,
        ((Realized.Canonical.canonical.curves (quarter face (halfIndex index))).point time).im⟩ : Pair Rational 1) := by
  let part := (pieces.get (quarter face (halfIndex index))).get (halfIndex index)
  have actual := part.value_eq 1 time (show
    (Realized.Canonical.canonical.curves (quarter face (halfIndex index))).denominatorAt time ≠ 0 from
      (native_denominator face index time).trans_ne (by decide))
  rewrite [native_denominator, show (1 : Canonical).normSq = 1 by decide, Pair.scale_one] at actual
  exact actual

/-- The saved phase-half polynomial path is exactly its actual original canonical affine position.

The retained preparation's quotient readback uses its genuine unit
denominator. Only the same original interval endpoints are restricted;
neither a new cleared edge nor a replacement scan is constructed.
-/
private theorem native_value (face : Quadrant) (index : Fin 2) (time : Rational) :
    Path.value ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge 1 time =
      (⟨(Sector.base face * (if index.val = 0 then (⟨-time, 1 - time⟩ : Canonical)
          else ⟨time, time - 1⟩)).re,
        (Sector.base face * (if index.val = 0 then (⟨-time, 1 - time⟩ : Canonical)
          else ⟨time, time - 1⟩)).im⟩ : Pair Rational 1) := by
  rewrite [native_position]
  rewrite [native_quarter, canonical_point]
  have choices : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases choices index with rfl | rfl <;> rfl

/-- The same saved formal derivative bank retains the actual constant tangent of its canonical half.

This is read from the retained restricted preparation and original
canonical differential, rather than differentiation of a point equality.
-/
private theorem native_tangent (face : Quadrant) (index : Fin 2) (time : Rational) :
    ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).differential.tangent time =
      Sector.base face * (if index.val = 0 then (⟨-1, -1⟩ : Canonical) else ⟨1, 1⟩) := by
  rewrite [pieces_original, Prepared.restrict_differential, native_quarter,
    Differentials.canonical_tangent]
  have choices : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases choices index with rfl | rfl <;> rfl

/-- Increasing original times have their genuine positive canonical determinant before normalization. -/
private theorem native_cross_value (face : Quadrant) (index : Fin 2) (first last : Rational) :
    (Path.value ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge 1 first).re *
        (Path.value ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge 1 last).im -
      (Path.value ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge 1 first).im *
        (Path.value ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge 1 last).re =
      last - first := by
  rewrite [native_value, native_value]
  have choices : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  have norm : (Sector.base face).re * (Sector.base face).re +
      (Sector.base face).im * (Sector.base face).im = 1 :=
    (by decide : ∀ face : Quadrant, (Sector.base face).re * (Sector.base face).re +
      (Sector.base face).im * (Sector.base face).im = 1) face
  rcases choices index with rfl | rfl
  all_goals
    first
    | change (Sector.base face * (⟨-first, 1 - first⟩ : Canonical)).re *
          (Sector.base face * (⟨-last, 1 - last⟩ : Canonical)).im -
        (Sector.base face * (⟨-first, 1 - first⟩ : Canonical)).im *
          (Sector.base face * (⟨-last, 1 - last⟩ : Canonical)).re = last - first
    | change (Sector.base face * (⟨first, first - 1⟩ : Canonical)).re *
          (Sector.base face * (⟨last, last - 1⟩ : Canonical)).im -
        (Sector.base face * (⟨first, first - 1⟩ : Canonical)).im *
          (Sector.base face * (⟨last, last - 1⟩ : Canonical)).re = last - first
    calc
      _ = (last - first) * ((Sector.base face).re * (Sector.base face).re +
          (Sector.base face).im * (Sector.base face).im) := by
        simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im]
        ring1
      _ = _ := by rewrite [norm]; exact Fraction.Field.mul_one_direct _

/-- The actual affine coefficient geometry gives strict sector order for any supplied original half-path samples. -/
private theorem native_cross (face : Quadrant) (index : Fin 2) {firstTime lastTime : Rational}
    (first : Sample ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge 1 firstTime)
    (last : Sample ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge 1 lastTime)
    (ordered : firstTime < lastTime) : 0 < Direction.cross first.direction last.direction := by
  have firstReal := congrArg (fun value : Pair Rational 1 => value.re) first.source_eq
  have firstImaginary := congrArg (fun value : Pair Rational 1 => value.im) first.source_eq
  have lastReal := congrArg (fun value : Pair Rational 1 => value.re) last.source_eq
  have lastImaginary := congrArg (fun value : Pair Rational 1 => value.im) last.source_eq
  have actual : (first.length * last.length) * Direction.cross first.direction last.direction =
      lastTime - firstTime := by
    calc
      _ = (first.length * first.direction.value.re) * (last.length * last.direction.value.im) -
          (first.length * first.direction.value.im) * (last.length * last.direction.value.re) := by
        dsimp only [Direction.cross]
        ring1
      _ = _ := by
        change _ = first.length * first.direction.value.re at firstReal
        change _ = first.length * first.direction.value.im at firstImaginary
        change _ = last.length * last.direction.value.re at lastReal
        change _ = last.length * last.direction.value.im at lastImaginary
        rewrite [← firstReal, ← firstImaginary, ← lastReal, ← lastImaginary]
        exact native_cross_value face index firstTime lastTime
  have positive := Arithmetic.sub_pos_direct ordered
  rewrite [← actual] at positive
  exact Arithmetic.pos_of_mul_pos_right_direct positive
    (Arithmetic.mul_pos_direct first.positive last.positive).le

/-- A supplied original phase-half comparison has its full positive-sector turn from actual whole-time geometry.

The original interval, cover and both endpoint samples remain supplied.
Strict determinant order of the actual affine path fixes the lift. This
law constructs no scan, and does not claim that an additional independent
phase-half scan is already present in the saved analytic source bank.
-/
private theorem native_sector_turn (face : Quadrant) (index : Fin 2)
    (actual : Comparison ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge 1) :
    actual.traversal.turn = Lifted.positiveTurn actual.traversal.positive
      (Direction.multiply actual.traversal.positive actual.traversal.initial.direction.conjugate
        actual.traversal.terminal.direction) := by
  apply actual.traversal.turn_of_sector
  · have first := actual.start_eq.trans
      ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge_start
    have last := actual.stop_eq.trans
      ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge_stop
    rewrite [first, last]
    exact (cell (halfIndex index)).ordered
  · intro firstTime lastTime first last firstInside _lastInside ordered
    have step := native_cross face index first last ordered
    refine ⟨step, ?_⟩
    rcases lt_trichotomy firstTime actual.interval.lower with negative | zero | positive
    · exact False.elim (negative.not_ge firstInside.1)
    · exact .inl (Sample.direction_eq_of_value_eq first actual.traversal.initial
        (congrArg (Path.value _ 1) zero))
    · exact .inr (.inl ⟨native_cross face index actual.traversal.initial first positive, step⟩)

open Purelib.Data.Vector (DependentVector)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans

/-- A true doubled original head reads half of that same supplied target through finite scalar arithmetic. -/
public def native_half_of_doubled (value target : CoherentNamed)
    (same : NamedEquivalent (CoherentNamed.add value value).name target.name) :
    NamedEquivalent value.name (CoherentNamed.mul (CoherentNamed.Coherence.exact (1 / 2)) target).name := by
  let scalar := CoherentNamed.Coherence.exact (1 / 2)
  let two := CoherentNamed.Coherence.exact 2
  have factor : NamedEquivalent (CoherentNamed.mul scalar two).name
      (CoherentNamed.Coherence.exact 1).name :=
    Eq.ndrec (motive := fun constant : Canonical => NamedEquivalent
      (CoherentNamed.mul scalar two).name (CoherentNamed.Coherence.exact constant).name)
      (exact_mul (1 / 2) 2) (show (1 / 2 : Canonical) * 2 = 1 by decide)
  let reduced := (Product.Laws.coherentMul_assoc scalar two value).symm.trans
    ((Product.Congruence.coherentMul_respects (CoherentNamed.mul scalar two)
      (CoherentNamed.Coherence.exact 1) value value factor (NamedEquivalent.refl _)).trans
        (Mul.coherentMul_one_left value))
  let transported := Product.Congruence.coherentMul_respects scalar scalar
    (CoherentNamed.mul two value) target (NamedEquivalent.refl _)
    ((Mul.coherentMul_two_left value).trans same)
  exact reduced.symm.trans transported

/-- Exact retained scalar multiplication combines its same two finite coefficients without a new source operation. -/
public def native_scale_compose (first last product : Canonical) (original : first * last = product)
    (value : CoherentNamed) :
    NamedEquivalent (CoherentNamed.mul (CoherentNamed.Coherence.exact first)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact last) value)).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact product) value).name :=
  (Product.Laws.coherentMul_assoc (CoherentNamed.Coherence.exact first)
    (CoherentNamed.Coherence.exact last) value).symm.trans
      (Product.Congruence.coherentMul_respects
        (CoherentNamed.mul (CoherentNamed.Coherence.exact first) (CoherentNamed.Coherence.exact last))
        (CoherentNamed.Coherence.exact product) value value
        (Eq.ndrec (motive := fun scalar : Canonical => NamedEquivalent
          (CoherentNamed.mul (CoherentNamed.Coherence.exact first) (CoherentNamed.Coherence.exact last)).name
          (CoherentNamed.Coherence.exact scalar).name) (exact_mul first last) original)
        (NamedEquivalent.refl _))

/-- The positive diagonal canonical phase uses one retained eighth of the same original canonical period. -/
private def native_eighth := CoherentNamed.mul (CoherentNamed.Coherence.exact (1 / 8))
  Realized.Canonical.canonicalFolds.1

/-- Actual saved half-partition and quarter controllers derive this same original half-head's period normalization.

The comparison consumes the original half heads, full quarter heads and
canonical period. Its three exact doublings come from the retained
weighted half equivalence, original exhaustive quarter partition and
four-quarter source word. No winding, phase or period equality is assumed.
-/
private def native_calibration : NamedEquivalent
    (Sources.heads 0 (halfIndex 0)).name native_eighth.name := by
  let scalar := CoherentNamed.Coherence.exact (1 / 2)
  let part := Sources.heads 0 (halfIndex 0)
  let quarter := Realized.Canonical.canonicalHeads 0
  let half := Weights.Euler.half
  let period := Realized.Canonical.canonicalFolds.1
  let first := native_half_of_doubled part quarter Weights.Euler.halves_quarter
  let middle := native_half_of_doubled quarter half (NamedEquivalent.refl _)
  let last := native_half_of_doubled half period Weights.Euler.twiceHalf
  let inside := middle.trans (Product.Congruence.coherentMul_respects scalar scalar half
    (CoherentNamed.mul scalar period) (NamedEquivalent.refl _) last)
  let replaced := first.trans (Product.Congruence.coherentMul_respects scalar scalar quarter
    (CoherentNamed.mul scalar (CoherentNamed.mul scalar period)) (NamedEquivalent.refl _) inside)
  exact replaced.trans ((native_scale_compose (1 / 2) (1 / 2) (1 / 4) (by decide)
    (CoherentNamed.mul scalar period)).trans
      (native_scale_compose (1 / 4) (1 / 2) (1 / 8) (by decide) period))

/-- An actual phase half retains its same old canonical head through the saved geometric controllers. -/
private def native_compare (face : Quadrant) (index : Fin 2) :
    NamedEquivalent (head face (halfIndex index)).name (Sources.heads 0 (halfIndex 0)).name := by
  let retained := (Weights.halfQuarterMeanings.get (quarter face (halfIndex index))).get index
  have canonical : NamedEquivalent (Sources.heads 0 (halfIndex index)).name
      (Sources.heads 0 (halfIndex 0)).name := by
    by_cases first : index.val = 0
    · have original : index = 0 := Fin.ext first
      subst index
      exact NamedEquivalent.refl _
    · have original : index = 1 := Fin.ext (by have bound := index.isLt; omega0)
      subst index
      exact Weights.halves_meaning.symm
  exact retained.symm.trans canonical

/-- Retain the eight actual half-to-canonical controller compositions before their normalization requests. -/
private def native_compared : DependentVector (fun face : Quadrant => DependentVector (fun index : Fin 2 =>
    NamedEquivalent (head face (halfIndex index)).name (Sources.heads 0 (halfIndex 0)).name)) :=
  .ofFn fun face => .ofFn (native_compare face)

/-- Retain the eight genuinely missing phase-half normalization controllers before any original occurrence callback. -/
private def native_meanings : DependentVector (fun face : Quadrant => DependentVector (fun index : Fin 2 =>
    NamedEquivalent (head face (halfIndex index)).name native_eighth.name)) :=
  .ofFn fun face => .ofFn fun index => ((native_compared.get face).get index).trans native_calibration

/-- Every actual phase-half request projects its same completed retained controller. -/
private theorem native_meanings_original (face : Quadrant) (index : Fin 2) :
    (native_meanings.get face).get index = (native_compare face index).trans native_calibration := by
  dsimp only [native_meanings]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  dsimp only [native_compared]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- The full native endpoint correction is the same positive diagonal corner lift for either nonradial occurrence. -/
private theorem native_lift (face : Fin 8) (index : Fin 2) :
    Lifted.positiveTurn Reference.common.positive
      (Direction.ofPair ⟨(Corners.phaseFactor index.succ).re, (Corners.phaseFactor index.succ).im⟩
        (Native.correction_nonzero index.succ)) = Reference.common.corner ⟨face, index.succ⟩ := by
  rewrite [Native.correction_direction, Reference.Seams.Links.Integers.corner_turn]
  have nonzero : index.succ.val ≠ 0 := (by decide : ∀ index : Fin 2, index.succ.val ≠ 0) index
  rewrite [ite_eq_right nonzero]
  change Lifted.positiveTurn Reference.common.positive _ =
    Lifted.positiveTurn Reference.common.positive
      (if index.succ.val = 0 then Direction.imaginary else Direction.ofPair (⟨1, 1⟩ : Pair Rational 1) (by decide))
  rewrite [ite_eq_right nonzero]
  rfl

/-- Both actual polynomial endpoint samples retain the original phase factor with its genuine positive clearing. -/
private theorem native_product (face : Quadrant) (index : Fin 2) :
    (Path.value ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge 1
        (cell (halfIndex index)).lower).conjugate *
      Path.value ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge 1
        (cell (halfIndex index)).upper =
      (⟨(Corners.phaseFactor index.succ * (if index.val = 0 then (⟨1 / 2, 0⟩ : Canonical) else 1)).re,
        (Corners.phaseFactor index.succ * (if index.val = 0 then (⟨1 / 2, 0⟩ : Canonical) else 1)).im⟩ :
        Pair Rational 1) := by
  rewrite [native_position, native_position]
  have scalar := Incidence.phase_factor face index
  have embedding (before after : Canonical) :
      (⟨before.re, before.im⟩ : Pair Rational 1).conjugate * ⟨after.re, after.im⟩ =
        ⟨(Basic.conj before * after).re, (Basic.conj before * after).im⟩ := by
    apply Pair.ext
    · change before.re * after.re - 1 * (-before.im) * after.im =
        before.re * after.re - (-before.im) * after.im
      ring1
    · change before.re * after.im + (-before.im) * after.re =
        before.re * after.im + (-before.im) * after.re
      rfl
  exact (embedding _ _).trans (congrArg (fun value : Canonical =>
    (⟨value.re, value.im⟩ : Pair Rational 1)) scalar)

/-- Genuine positive endpoint clearing retains the exact normalized phase and nonzero product. -/
private theorem native_product_direction (index : Fin 2) :
    let product : Pair Rational 1 :=
      ⟨(Corners.phaseFactor index.succ * (if index.val = 0 then (⟨1 / 2, 0⟩ : Canonical) else 1)).re,
        (Corners.phaseFactor index.succ * (if index.val = 0 then (⟨1 / 2, 0⟩ : Canonical) else 1)).im⟩
    product ≠ 0 ∧ Direction.normalizedPair product =
      (Direction.ofPair ⟨(Corners.phaseFactor index.succ).re, (Corners.phaseFactor index.succ).im⟩
        (Native.correction_nonzero index.succ)).value :=
  (by decide : ∀ index : Fin 2,
    let product : Pair Rational 1 :=
      ⟨(Corners.phaseFactor index.succ * (if index.val = 0 then (⟨1 / 2, 0⟩ : Canonical) else 1)).re,
        (Corners.phaseFactor index.succ * (if index.val = 0 then (⟨1 / 2, 0⟩ : Canonical) else 1)).im⟩
    product ≠ 0 ∧ Direction.normalizedPair product =
      (Direction.ofPair ⟨(Corners.phaseFactor index.succ).re, (Corners.phaseFactor index.succ).im⟩
        (Native.correction_nonzero index.succ)).value) index

/-- The same supplied original half-path comparison reads its actual normalized original phase factor. -/
private theorem native_relative_direction (face : Quadrant) (index : Fin 2)
    (actual : Comparison ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge 1) :
    Direction.multiply actual.traversal.positive actual.traversal.initial.direction.conjugate
      actual.traversal.terminal.direction =
      Direction.ofPair ⟨(Corners.phaseFactor index.succ).re, (Corners.phaseFactor index.succ).im⟩
        (Native.correction_nonzero index.succ) := by
  have first := actual.start_eq.trans
    ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge_start
  have last := actual.stop_eq.trans
    ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge_stop
  have product := (congrArg₂ (fun firstTime lastTime : Rational =>
    (Path.value ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge 1 firstTime).conjugate *
      Path.value ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge 1 lastTime)
    first last).trans (native_product face index)
  have nonzero := (native_product_direction index).1
  have sourceNonzero : (Path.value _ 1 actual.interval.lower).conjugate *
      Path.value _ 1 actual.interval.upper ≠ 0 := product.trans_ne nonzero
  exact (actual.traversal.initial.relative_direction actual.traversal.terminal actual.traversal.positive
    sourceNonzero).trans (Direction.ext ((congrArg Direction.normalizedPair product).trans
      (native_product_direction index).2))

/-- Actual restricted-path geometry derives full phase, absolute cut and raw-four readings of any supplied half scan.

The original saved half bank has analytic observations, not additional
independent Comparison values. This conditional reading retains any
supplied same-edge comparison, its two original endpoint phases and cut
convention. No phase-half comparison is constructed or presumed cached.
-/
private theorem native_readings (face : Quadrant) (index : Fin 2)
    (actual : Comparison ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge 1) :
    let phase := Direction.ofPair ⟨(Corners.phaseFactor index.succ).re, (Corners.phaseFactor index.succ).im⟩
      (Native.correction_nonzero index.succ)
    actual.traversal.turn = Lifted.positiveTurn actual.traversal.positive phase ∧
      actual.traversal.crossings = Direction.carry actual.traversal.positive actual.traversal.initial.direction phase ∧
      ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge.doubledWinding =
        Winding.quarterPhase ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge
          ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge.stop -
        Winding.quarterPhase ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge
          ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge.start +
        4 * Direction.carry actual.traversal.positive actual.traversal.initial.direction phase := by
  dsimp only
  have full := (native_sector_turn face index actual).trans
    (congrArg (Lifted.positiveTurn actual.traversal.positive) (native_relative_direction face index actual))
  have original := actual.traversal.final_winding
  rewrite [Lifted.compose_winding, full] at original
  change 0 + 0 + Direction.carry actual.traversal.positive actual.traversal.initial.direction
    (Direction.ofPair ⟨(Corners.phaseFactor index.succ).re, (Corners.phaseFactor index.succ).im⟩
      (Native.correction_nonzero index.succ)) = actual.traversal.crossings at original
  have count := ((Purelib.Data.Int.Arithmetic.zero_add _).symm.trans original).symm
  have raw := actual.raw_eq
  rewrite [count] at raw
  exact ⟨full, count, raw⟩

open Purelib.Data.List
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)

/-- The same source word retains exactly its original initial-half then terminal-half programme pointers. -/
private theorem native_word (face : Quadrant) :
    words face = [program face (halfIndex 0), program face (halfIndex 1)] := by
  have table := OfFn.Basic.ofFn_congr_size division_count (program face)
    (fun index : Fin 2 => program face (halfIndex index))
    (fun first last same => congrArg (program face) (Fin.ext same))
  exact (words_original face).trans table

/-- The original two-head phase fold reads its actual two normalized eighths in the same chronological order. -/
private def native_row (face : Quadrant) : NamedEquivalent (outputs face).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (2 : Canonical)) native_eighth).name := by
  have original := Ordinary.Incidence.phase_original face
  have each := coherentAdd_respects (head face (halfIndex 0)) native_eighth
    (CoherentNamed.add (head face (halfIndex 1)) (CoherentNamed.Coherence.exact 0)) native_eighth
    ((native_meanings.get face).get 0)
    ((Add.coherentAdd_zero_right (head face (halfIndex 1))).trans ((native_meanings.get face).get 1))
  have retained : NamedEquivalent (outputs face).name
      (CoherentNamed.add native_eighth native_eighth).name :=
    Eq.ndrec (motive := fun actual : CoherentNamed => NamedEquivalent actual.name
      (CoherentNamed.add native_eighth native_eighth).name) each original.symm
  exact retained.trans (Mul.coherentMul_two_left native_eighth).symm

/-- Retain the four completed half-word normalization controllers before the nonlinear row requests. -/
private def native_row_meanings : DependentVector (fun face : Quadrant => NamedEquivalent (outputs face).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (2 : Canonical)) native_eighth).name) :=
  .ofFn native_row

/-- Retain all four old nonlinear-phase output controllers with their same selected half heads and canonical period. -/
private def native_rows : DependentVector (fun face : Quadrant => NamedEquivalent
    (Reference.Seams.Phase.Readings.outputs face).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (2 : Canonical)) native_eighth).name) :=
  .ofFn fun face => (meanings.get face).symm.trans (native_row_meanings.get face)

/-- The original finite period-sum engine reads eight supplied row heads without expanding their source factories. -/
private def native_sum_reading (period : CoherentNamed) (heads : Fin 8 → CoherentNamed) (whole : CoherentNamed)
    (compared : ∀ face, NamedEquivalent (heads face).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (2 : Canonical)) period).name)
    (original : whole = Sum.sumList ((List.ofFn fun face : Fin 8 => face).map heads)) :
    NamedEquivalent whole.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (16 : Canonical)) period).name := by
  let counts : Fin 8 → Int := fun _ => 2
  let word := List.ofFn fun face : Fin 8 => face
  have entries (face : Fin 8) : NamedEquivalent (heads face).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (counts face : Canonical)) period).name := by
    have scalar : (counts face : Canonical) = 2 := by change ((2 : Int) : Canonical) = 2; decide
    exact Eq.ndrec (motive := fun value : Canonical => NamedEquivalent (heads face).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact value) period).name) (compared face) scalar.symm
  let retained := Sum.periods_ofObservations heads counts period entries word whole original
  have count : (word.map counts).foldl Int.add 0 = 16 := by decide
  let counted := Eq.ndrec (motive := fun actual : Int => NamedEquivalent whole.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (actual : Canonical)) period).name) retained count
  exact Eq.ndrec (motive := fun value : Canonical => NamedEquivalent whole.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact value) period).name) counted
    (show ((16 : Int) : Canonical) = (16 : Canonical) by decide)

/-- The original face traversal keeps its actual eight ordinary phase occurrences without a new whole-output fold.

Each row uses the retained initial and terminal half programmes and both
saved row controllers. The existing finite period-sum engine consumes the
old ordinaryWhole value; only its missing arithmetic comparison is built.
The intermediate coefficient counts actual half-source occurrences, and
the final calibration uses the original canonical whole period.
-/
public def native_source_fold : NamedEquivalent Total.ordinaryWhole.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (2 : Canonical)) Realized.Canonical.canonicalFolds.1).name := by
  have original : Total.ordinaryWhole = Sum.sumList
      ((List.ofFn fun face : Fin 8 => face).map Total.ordinaryFace) := by
    rewrite [OfFn.Basic.map_ofFn]
    rfl
  let retained : NamedEquivalent Total.ordinaryWhole.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (16 : Canonical)) native_eighth).name :=
    native_sum_reading native_eighth Total.ordinaryFace Total.ordinaryWhole
      (fun face => native_rows.get (Cells.quadrant face)) original
  let calibrated : NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (16 : Canonical)) native_eighth).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (2 : Canonical)) Realized.Canonical.canonicalFolds.1).name :=
    native_scale_compose 16 (1 / 8) 2 (by decide) Realized.Canonical.canonicalFolds.1
  exact retained.trans calibrated

/-- The collapsed identity phase needs no canonical arc or programme, and retains its true zero lifted turn. -/
private theorem native_zero_lift :
    Lifted.positiveTurn Reference.common.positive
      (Direction.ofPair ⟨(Corners.phaseFactor 0).re, (Corners.phaseFactor 0).im⟩
        (Native.correction_nonzero 0)) = Lifted.zero Reference.common.positive := by
  rewrite [Native.correction_direction]
  rfl

/-- The two genuine nonradial phase factors compose to the same native right-angle lift in each original face.

Both positive diagonal sectors retain zero local winding and their true
composition carry. The zero first slot is kept explicitly in the original
three-corner word; no corner or source occurrence is permuted away.
-/
private theorem native_face_lift (face : Fin 8) :
    Lifted.sum Reference.common.positive (fun corner : Corner Octahedron.owner =>
      Lifted.positiveTurn Reference.common.positive
        (Direction.ofPair ⟨(Corners.phaseFactor corner.position).re, (Corners.phaseFactor corner.position).im⟩
          (Native.correction_nonzero corner.position))) (Corner.faceEnumeration Octahedron.owner face) =
      Reference.common.corner ⟨face, 0⟩ := by
  rewrite [Reference.Seams.Links.Integers.corner_turn]
  change Lifted.compose (Lifted.positiveTurn Reference.common.positive
    (Direction.ofPair ⟨(Corners.phaseFactor 0).re, (Corners.phaseFactor 0).im⟩ (Native.correction_nonzero 0)))
    (Lifted.compose (Lifted.positiveTurn Reference.common.positive
      (Direction.ofPair ⟨(Corners.phaseFactor 1).re, (Corners.phaseFactor 1).im⟩ (Native.correction_nonzero 1)))
      (Lifted.compose (Lifted.positiveTurn Reference.common.positive
        (Direction.ofPair ⟨(Corners.phaseFactor 2).re, (Corners.phaseFactor 2).im⟩ (Native.correction_nonzero 2)))
        (Lifted.zero Reference.common.positive))) = Lifted.positiveTurn Reference.common.positive Direction.imaginary
  rewrite [Native.correction_direction, Native.correction_direction, Native.correction_direction]
  apply Lifted.ext <;> decide

/-- Actual original occurrence order gives the full nonzero two-period phase lift of the native-corner correction.

The true corner enumeration is transported through its original face
permutation. The three-slot local phase words keep the identity occurrence
and both actual diagonal sectors, and the same finite lifted-sum laws give
both direction and winding. No source mean or exponential fixes the count.
-/
private theorem native_phase_fold :
    Lifted.sum Reference.common.positive (fun corner : Corner Octahedron.owner =>
      Lifted.positiveTurn Reference.common.positive
        (Direction.ofPair ⟨(Corners.phaseFactor corner.position).re, (Corners.phaseFactor corner.position).im⟩
          (Native.correction_nonzero corner.position))) Reference.enumeration.faces =
      Lifted.integerTurns Reference.common.positive 2 := by
  let phase := fun corner : Corner Octahedron.owner => Lifted.positiveTurn Reference.common.positive
    (Direction.ofPair ⟨(Corners.phaseFactor corner.position).re, (Corners.phaseFactor corner.position).im⟩
      (Native.correction_nonzero corner.position))
  have order : List.Perm Reference.enumeration.faces Weights.Euler.faceWord := by
    rewrite [Reference.enumeration.faces_eq]
    exact Corner.enumeration_faceBlocks Octahedron.owner
  have reordered := Lifted.sum_permutation Reference.common.positive phase order
  have flattened := Lifted.sum_flatMap Reference.common.positive phase
    (Corner.faceEnumeration Octahedron.owner) (List.ofFn fun face : Fin 8 => face)
  have each := Lifted.sum_congr Reference.common.positive (List.ofFn fun face : Fin 8 => face)
    (fun face => Lifted.sum Reference.common.positive phase (Corner.faceEnumeration Octahedron.owner face))
    (fun _ => Lifted.positiveTurn Reference.common.positive (Direction.imaginary : Direction 1))
    (fun face _member => (native_face_lift face).trans (Reference.Seams.Links.Integers.corner_turn ⟨face, 0⟩))
  have combined := reordered.trans (flattened.trans each)
  apply combined.trans
  have repeated := Lifted.sum_constant
    (Lifted.positiveTurn Reference.common.positive (Direction.imaginary : Direction 1))
    (List.ofFn fun face : Fin 8 => face)
  apply repeated.trans
  change Lifted.naturalMultiple
    (Lifted.positiveTurn Reference.common.positive (Direction.imaginary : Direction 1)) 8 =
      Lifted.integerTurns Reference.common.positive 2
  let quarter := Lifted.positiveTurn Reference.common.positive (Direction.imaginary : Direction 1)
  have twice : Lifted.naturalMultiple quarter 2 = Lifted.halfTurn Reference.common.positive := by
    change Lifted.compose (Lifted.compose (Lifted.zero Reference.common.positive) quarter) quarter = _
    rewrite [Lifted.zero_compose]
    apply Lifted.ext <;> decide
  have four : Lifted.naturalMultiple quarter 4 = Lifted.fullTurn Reference.common.positive :=
    (Lifted.naturalMultiple_add quarter 2 2).trans
      ((congrArg₂ Lifted.compose twice twice).trans (Lifted.halfTurn_compose Reference.common.positive))
  exact (Lifted.naturalMultiple_add quarter 4 4).trans
    ((congrArg₂ Lifted.compose four four).trans (Lifted.integerTurns_compose Reference.common.positive 1 1))

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Sources.Phase

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Sources.Phase

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Examples.Geometry.Sphere.Ordinary.Incidence
open Incidence (halfIndex)

/-- Each original cleared phase half has the same actual quadratic norm at every rational time. -/
private theorem native_scan_norm (face : Quadrant) (index : Fin 2) (time : Rational) :
    ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge.realPart.eval time ^ 2 +
      ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge.imagPart.eval time ^ 2 =
      time ^ 2 + (1 - time) ^ 2 := by
  have actual := congrArg (fun point : Pair Rational 1 => point.re ^ 2 + point.im ^ 2)
    (native_value face index time)
  apply actual.trans
  have norm : (Sector.base face).re * (Sector.base face).re +
      (Sector.base face).im * (Sector.base face).im = 1 :=
    (by decide : ∀ face : Quadrant, (Sector.base face).re * (Sector.base face).re +
      (Sector.base face).im * (Sector.base face).im = 1) face
  have choices : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases choices index with rfl | rfl
  all_goals
    first
    | change (Sector.base face * (⟨-time, 1 - time⟩ : Canonical)).re ^ 2 +
        (Sector.base face * (⟨-time, 1 - time⟩ : Canonical)).im ^ 2 = _
    | change (Sector.base face * (⟨time, time - 1⟩ : Canonical)).re ^ 2 +
        (Sector.base face * (⟨time, time - 1⟩ : Canonical)).im ^ 2 = _
    calc
      _ = ((Sector.base face).re * (Sector.base face).re +
          (Sector.base face).im * (Sector.base face).im) * (time ^ 2 + (1 - time) ^ 2) := by
        simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im]
        ring1
      _ = _ := by rewrite [norm]; ring1

/-- The actual phase-half quadrance has the uniform positive floor one half, including both cut endpoints. -/
private theorem native_scan_floor (face : Quadrant) (index : Fin 2) (time : Rational) :
    1 / 2 ≤ ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge.realPart.eval time ^ 2 +
      ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge.imagPart.eval time ^ 2 := by
  rewrite [native_scan_norm]
  have nonnegative := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 1 / 2)
    (Arithmetic.sq_nonneg_direct (2 * time - 1))
  have identity (half point : Rational) (twice : 2 * half = 1) :
      half * (2 * point - 1) ^ 2 = point ^ 2 + (1 - point) ^ 2 - half := by
    calc
      _ = (2 * half) * (point ^ 2 + (1 - point) ^ 2) - half := by ring1
      _ = _ := by rewrite [twice]; ring1
  have scalar := identity (1 / 2) time (by decide)
  rewrite [scalar] at nonnegative
  exact Arithmetic.le_of_sub_nonneg_direct nonnegative

/-- The same saved preparations keep the true strict endpoints of their original midpoint cells. -/
private theorem native_scan_proper (face : Quadrant) (index : Fin 2) :
    ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge.start <
      ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge.stop := by
  rewrite [Prepared.edge_start, Prepared.edge_stop]
  exact (cell (halfIndex index)).ordered

/-- A genuine clearance certificate retains the same original cleared edge and its whole oriented half interval. -/
private def native_scan_clearance (face : Quadrant) (index : Fin 2) :
    Certificate ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge.realPart
      ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge.imagPart
      ⟨((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge.start,
        ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge.stop,
        (native_scan_proper face index).le⟩ where
  bound := 1 / 2
  positive := by decide
  lower := fun time _inside => native_scan_floor face index time

/-- Construct and retain only the eight missing independent phase-half scans from their actual uniform clearance.

Every comparison keeps the original saved preparation's exact polynomial
edge and actual half interval. Its original finite scanner, endpoint
samples, directed sectors and raw normalization are computed once here;
the old programme and observation banks are not reconstructed.
-/
private def native_scans : DependentVector (fun face : Quadrant => DependentVector (fun index : Fin 2 =>
    Comparison ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge 1)) :=
  .ofFn fun face => .ofFn fun index => Comparison.scan
    ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge (by decide)
    (native_scan_proper face index) (native_scan_clearance face index)

/-- Every new half-scan occurrence retrieves its complete retained comparison with the original edge index. -/
private theorem native_scans_original (face : Quadrant) (index : Fin 2) :
    (native_scans.get face).get index = Comparison.scan
      ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge (by decide)
      (native_scan_proper face index) (native_scan_clearance face index) := by
  dsimp only [native_scans]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- The actual new retained half scans read their complete phase lift, absolute carry and raw-four normalization.

Both original endpoint branch phases and the fixed original cut convention
remain in the formula. The scan is the saved bank entry, not an assumed
comparison or a value inferred from the source mean.
-/
private theorem native_scan_readings (face : Quadrant) (index : Fin 2) :
    let actual := (native_scans.get face).get index
    let phase := Direction.ofPair ⟨(Corners.phaseFactor index.succ).re, (Corners.phaseFactor index.succ).im⟩
      (Native.correction_nonzero index.succ)
    actual.traversal.turn = Lifted.positiveTurn Reference.common.positive phase ∧
      actual.traversal.crossings = Direction.carry Reference.common.positive actual.traversal.initial.direction phase ∧
      ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge.doubledWinding =
        Winding.quarterPhase ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge
          ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge.stop -
        Winding.quarterPhase ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge
          ((pieces.get (quarter face (halfIndex index))).get (halfIndex index)).edge.start +
        4 * Direction.carry Reference.common.positive actual.traversal.initial.direction phase :=
  native_readings face index ((native_scans.get face).get index)

/-- The actual corner occurrence selects its retained phase-half turn, keeping the identity slot without a new scan. -/
private def native_scanned_phase (corner : Corner Octahedron.owner) : Lifted 1 :=
  Fin.cases (Lifted.zero Reference.common.positive)
    (fun index => ((native_scans.get (Cells.quadrant corner.face)).get index).traversal.turn) corner.position

/-- Each actual occurrence's computed full scan lift is the original geometric correction, including its winding. -/
private theorem native_scanned_phase_value (corner : Corner Octahedron.owner) :
    native_scanned_phase corner = Lifted.positiveTurn Reference.common.positive
      (Direction.ofPair ⟨(Corners.phaseFactor corner.position).re, (Corners.phaseFactor corner.position).im⟩
        (Native.correction_nonzero corner.position)) := by
  rcases corner with ⟨face, position⟩
  refine Fin.cases ?_ (fun index => ?_) position
  · exact native_zero_lift.symm
  · exact (native_scan_readings (Cells.quadrant face) index).1

/-- Retain the actual ordered twenty-four-occurrence lifted fold of the eight saved independent half scans. -/
private def native_scan_fold : Lifted 1 :=
  Lifted.sum Reference.common.positive native_scanned_phase Reference.enumeration.faces

/-- The genuine retained scan bank and original occurrence telescope derive the full nonzero two-turn correction.

The identity slot and both nonradial phases remain in every actual face.
The local full scan laws precede the same original enumeration telescope;
no projected product, numerical source mean or count premise fixes the lift.
-/
private theorem native_scan_fold_value : native_scan_fold = Lifted.integerTurns Reference.common.positive 2 := by
  dsimp only [native_scan_fold]
  exact (Lifted.sum_congr Reference.common.positive Reference.enumeration.faces native_scanned_phase
    (fun corner => Lifted.positiveTurn Reference.common.positive
      (Direction.ofPair ⟨(Corners.phaseFactor corner.position).re, (Corners.phaseFactor corner.position).im⟩
        (Native.correction_nonzero corner.position)))
    (fun corner _member => native_scanned_phase_value corner)).trans native_phase_fold

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- The same saved source-head controller reads the independently computed phase-bank winding in its original period.

The full phase lift is derived from the actual new scans before the
integer is transported into the old source comparison. The retained
ordinaryWhole, canonical period and completed controller are reused;
no programme, head, request or source output is reconstructed.
-/
private def native_scan_source : NamedEquivalent Total.ordinaryWhole.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (native_scan_fold.winding : Canonical))
      Realized.Canonical.canonicalFolds.1).name := by
  have count : native_scan_fold.winding = 2 := congrArg Lifted.winding native_scan_fold_value
  have coefficient : (native_scan_fold.winding : Canonical) = (2 : Canonical) :=
    (congrArg (fun value : Int => (value : Canonical)) count).trans (by decide)
  exact Eq.ndrec (motive := fun value : Canonical => NamedEquivalent Total.ordinaryWhole.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact value) Realized.Canonical.canonicalFolds.1).name)
    native_source_fold coefficient.symm

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Sources.Phase
