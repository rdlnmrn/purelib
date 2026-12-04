module

import Purelib.Geometry.Space.Sphere.Stereographic.Primitive
import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Homotopy
import Purelib.Geometry.Space.Sphere.Stereographic.Sector
import Purelib.RationalFunctions.Ascending.Rational.Primitive
import Purelib.RationalFunctions.Ascending.Rational.Derivative
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quadratic.Path
import Purelib.RationalFunctions.Curve.Turning.Join
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic

/-!
# The original sphere primitive and its actual unit-circle boundary reductions

The nonsingular center and a second exact point exercise the retained actual
RF partial bank. Both actual original circle preparations adopt their original
derivatives once. Their supplied geometric comparisons retain the original
whole-cell covers and normalization caches, with independent crossing counts,
axis endpoint phases and original factor-four raw readings. The checked
pullback uses the same actual quotient positions and tangents. These laws
supply no analytic integral or two-dimensional region-coverage claim.
-/

namespace TestPurelib.Geometry.SpherePrimitive

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.RationalEmbedding
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Primitive
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Algebra.Quadratic (Pair)

/-- The actual original unit-circle derivative is prepared once. -/
private def rightDifferential := Differential.ofCurve (Circle.circle 1)

/-- The actual original opposite unit-circle derivative has its distinct retained owner. -/
private def leftDifferential := Differential.ofCurve (Circle.circle (-1))

/-- Retain the right original quotient path while adopting its same original derivative cache. -/
private def right := Turning.Prepared.ofDifferential rightDifferential (-1) 1

/-- Retain the opposite original quotient path and its own original derivative cache. -/
private def left := Turning.Prepared.ofDifferential leftDifferential (-1) 1

/-- Construct the actual right original comparison by transporting the original curve constructor. -/
private def rightComparison := Circle.circle_one_comparison right

/-- Construct the actual opposite original comparison while retaining its same original path. -/
private def leftComparison := Circle.circle_neg_one_comparison left

/-- Adopt the supplied right original comparison and its actual original differential identity. -/
private def rightReduction : Turning.Reduction right Circle.kernel (1 : Rational) :=
  Turning.Reduction.ofComparison rightComparison (Circle.pullback 1 (by decide) right rightComparison.interval)

/-- Adopt the supplied opposite original comparison with its own retained differential and normalization samples. -/
private def leftReduction : Turning.Reduction left Circle.kernel (1 : Rational) :=
  Turning.Reduction.ofComparison leftComparison (Circle.pullback (-1) (by decide) left leftComparison.interval)

/-- Cache the composed turn and raw reading of those two actual original boundary reductions once. -/
private def boundary := Circle.circle_join rightReduction leftReduction

/-- Both actual original preparations and reductions consume the same supplied derivative and comparison caches. -/
theorem original_cache_adoption : right.differential = rightDifferential ∧
    left.differential = leftDifferential ∧ rightReduction.1 = rightComparison ∧
      leftReduction.1 = leftComparison := ⟨rfl, rfl, rfl, rfl⟩

/-- The original primitive is nonsingular at the actual center, with zero tangent reading and density four. -/
theorem nonsingular_center : Primitive.value ⟨0, 0⟩ ⟨3, 4⟩ = 0 ∧
    Primitive.exterior.eval (Point.environment ⟨0, 0⟩) = 4 ∧
      Primitive.exterior.Defined (Point.environment ⟨0, 0⟩) := by
  constructor
  · rewrite [Primitive.value_readback]
    decide
  constructor
  · rewrite [Primitive.exterior_eval, Stereographic.density_eval]
    decide
  · exact Primitive.exterior_defined _

/-- A second actual rational point reads density four ninths from the retained actual derivative bank. -/
theorem exact_second_density : Primitive.exterior.eval (Point.environment ⟨1, 1⟩) = (4 / 9 : Rational) := by
  rewrite [Primitive.exterior_eval, Stereographic.density_eval]
  decide

/-- Every original boundary point has both original primitive coefficient domains and the actual exterior domain. -/
theorem original_primitive_domains (time : Rational) (index : Fin 2) :
    (Primitive.coefficients index).Defined
      (Point.environment ⟨(right.position 1 time).re, (right.position 1 time).im⟩) ∧
    (Primitive.coefficients index).Defined
      (Point.environment ⟨(left.position 1 time).re, (left.position 1 time).im⟩) ∧
    Primitive.exterior.Defined
      (Point.environment ⟨(right.position 1 time).re, (right.position 1 time).im⟩) ∧
    Primitive.exterior.Defined
      (Point.environment ⟨(left.position 1 time).re, (left.position 1 time).im⟩) :=
  ⟨Primitive.coefficients_defined _ index, Primitive.coefficients_defined _ index,
    Primitive.exterior_defined _, Primitive.exterior_defined _⟩

/-- The two actual original boundary reductions preserve their original quotient denominators and zero exclusions. -/
theorem original_curve_domains (time : Rational) :
    (Circle.circle 1).denominatorAt time ≠ 0 ∧ (Circle.circle (-1)).denominatorAt time ≠ 0 ∧
    (Circle.circle 1).point time ≠ 0 ∧ (Circle.circle (-1)).point time ≠ 0 ∧
      Circle.kernel.Defined (Gaussian.Cast.Path.ofCoordinate time) :=
  ⟨Circle.circle_denominator_ne _ _, Circle.circle_denominator_ne _ _,
    Circle.point_nonzero _ (by decide) _, Circle.point_nonzero _ (by decide) _, Circle.kernel_defined _⟩

/-- The same original unit-circle quotient positions and cached tangents pull beta back to eta_1 on both arcs. -/
theorem actual_differential_pullbacks (time : Rational) :
    Primitive.value ⟨(right.position 1 time).re, (right.position 1 time).im⟩
      ⟨(right.tangent 1 time).re, (right.tangent 1 time).im⟩ =
      Turn.Differential.eta (right.position 1 time) (right.tangent 1 time) ∧
    Primitive.value ⟨(left.position 1 time).re, (left.position 1 time).im⟩
      ⟨(left.tangent 1 time).re, (left.tangent 1 time).im⟩ =
      Turn.Differential.eta (left.position 1 time) (left.tangent 1 time) :=
  ⟨Primitive.circle_value right (by decide) time, Primitive.circle_value left (by decide) time⟩

/-- The original circle expression agrees with beta on each supplied original comparison interval. -/
theorem original_expression_pullbacks (time : Rational)
    (inRight : rightReduction.1.interval.Contains time) (inLeft : leftReduction.1.interval.Contains time) :
    Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate time) =
      PolynomialEmbedding.coordinate
        (Primitive.value ⟨(right.position 1 time).re, (right.position 1 time).im⟩
          ⟨(right.tangent 1 time).re, (right.tangent 1 time).im⟩) ∧
    Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate time) =
      PolynomialEmbedding.coordinate
        (Primitive.value ⟨(left.position 1 time).re, (left.position 1 time).im⟩
          ⟨(left.tangent 1 time).re, (left.tangent 1 time).im⟩) :=
  ⟨Primitive.circle_reduction_identity rightReduction (by decide) time inRight,
    Primitive.circle_reduction_identity leftReduction (by decide) time inLeft⟩

/-- The original axis endpoints and opposite real-axis points retain their actual coordinates. -/
theorem original_axis_points : (Circle.circle 1).point (-1) = (⟨0, -1⟩ : Gaussian.Basic.Canonical) ∧
    (Circle.circle 1).point 1 = (⟨0, 1⟩ : Gaussian.Basic.Canonical) ∧
    (Circle.circle (-1)).point (-1) = (⟨0, 1⟩ : Gaussian.Basic.Canonical) ∧
    (Circle.circle (-1)).point 1 = (⟨0, -1⟩ : Gaussian.Basic.Canonical) ∧
    (Circle.circle 1).point 0 = 1 ∧ (Circle.circle (-1)).point 0 = -1 := by
  constructor
  · apply Gaussian.Basic.ext <;> decide
  constructor
  · apply Gaussian.Basic.ext <;> decide
  constructor
  · apply Gaussian.Basic.ext <;> decide
  constructor
  · apply Gaussian.Basic.ext <;> decide
  constructor <;> apply Gaussian.Basic.ext <;> decide

/-- The supplied original geometric covers independently determine the two signed cut-crossing counts. -/
theorem original_crossings : rightReduction.1.traversal.crossings = 1 ∧
    leftReduction.1.traversal.crossings = 0 :=
  ⟨Circle.circle_one_crossings right rightComparison, Circle.circle_neg_one_crossings left leftComparison⟩

/-- Read the original cut phase of a retained actual direction. -/
private def directionPhase (direction : Turn.Direction (1 : Rational)) : Int :=
  Sign.Pair.Cut.quarterPhase (Sign.ofCoordinate direction.value.re) (Sign.ofCoordinate direction.value.im)

/-- The original boundary samples retain their four actual axis phases under the original positive-real cut. -/
theorem original_axis_phases : Turn.Path.Winding.quarterPhase right.edge right.edge.start = 3 ∧
    Turn.Path.Winding.quarterPhase right.edge right.edge.stop = 1 ∧
    Turn.Path.Winding.quarterPhase left.edge left.edge.start = 1 ∧
    Turn.Path.Winding.quarterPhase left.edge left.edge.stop = 3 := by
  have first := rightReduction.1.traversal.initial.quarterPhase_readback.trans
    (congrArg directionPhase rightReduction.initial_direction_eq)
  have second := rightReduction.1.traversal.terminal.quarterPhase_readback.trans
    (congrArg directionPhase rightReduction.terminal_direction_eq)
  have third := leftReduction.1.traversal.initial.quarterPhase_readback.trans
    (congrArg directionPhase leftReduction.initial_direction_eq)
  have fourth := leftReduction.1.traversal.terminal.quarterPhase_readback.trans
    (congrArg directionPhase leftReduction.terminal_direction_eq)
  have lowerRight : rightReduction.1.interval.lower = -1 := rightComparison.start_eq.trans (by
    rewrite [right.edge_eq]
    rfl)
  have upperRight : rightReduction.1.interval.upper = 1 := rightComparison.stop_eq.trans (by
    rewrite [right.edge_eq]
    rfl)
  have lowerLeft : leftReduction.1.interval.lower = -1 := leftComparison.start_eq.trans (by
    rewrite [left.edge_eq]
    rfl)
  have upperLeft : leftReduction.1.interval.upper = 1 := leftComparison.stop_eq.trans (by
    rewrite [left.edge_eq]
    rfl)
  have firstPhase := congrArg (fun time => Sign.Pair.Cut.quarterPhase
    (Sign.ofCoordinate (Turn.Direction.normalizedPair (right.position 1 time)).re)
    (Sign.ofCoordinate (Turn.Direction.normalizedPair (right.position 1 time)).im)) lowerRight
  have secondPhase := congrArg (fun time => Sign.Pair.Cut.quarterPhase
    (Sign.ofCoordinate (Turn.Direction.normalizedPair (right.position 1 time)).re)
    (Sign.ofCoordinate (Turn.Direction.normalizedPair (right.position 1 time)).im)) upperRight
  have thirdPhase := congrArg (fun time => Sign.Pair.Cut.quarterPhase
    (Sign.ofCoordinate (Turn.Direction.normalizedPair (left.position 1 time)).re)
    (Sign.ofCoordinate (Turn.Direction.normalizedPair (left.position 1 time)).im)) lowerLeft
  have fourthPhase := congrArg (fun time => Sign.Pair.Cut.quarterPhase
    (Sign.ofCoordinate (Turn.Direction.normalizedPair (left.position 1 time)).re)
    (Sign.ofCoordinate (Turn.Direction.normalizedPair (left.position 1 time)).im)) upperLeft
  have firstReading : Turn.Path.Winding.quarterPhase right.edge rightReduction.1.interval.lower = 3 :=
    first.trans (firstPhase.trans (by decide))
  have secondReading : Turn.Path.Winding.quarterPhase right.edge rightReduction.1.interval.upper = 1 :=
    second.trans (secondPhase.trans (by decide))
  have thirdReading : Turn.Path.Winding.quarterPhase left.edge leftReduction.1.interval.lower = 1 :=
    third.trans (thirdPhase.trans (by decide))
  have fourthReading : Turn.Path.Winding.quarterPhase left.edge leftReduction.1.interval.upper = 3 :=
    fourth.trans (fourthPhase.trans (by decide))
  rewrite [rightReduction.1.start_eq] at firstReading
  rewrite [rightReduction.1.stop_eq] at secondReading
  rewrite [leftReduction.1.start_eq] at thirdReading
  rewrite [leftReduction.1.stop_eq] at fourthReading
  exact ⟨firstReading, secondReading, thirdReading, fourthReading⟩

/-- Both open original semicircle raw readings retain their distinct actual axis correction and crossing terms. -/
theorem original_open_raw : right.edge.doubledWinding = 2 ∧ left.edge.doubledWinding = 2 := by
  have first := rightReduction.raw_eq
  have second := leftReduction.raw_eq
  rewrite [original_axis_phases.1, original_axis_phases.2.1, original_crossings.1] at first
  rewrite [original_axis_phases.2.2.1, original_axis_phases.2.2.2, original_crossings.2] at second
  exact ⟨first, second⟩

/-- The actual original boundary reductions retain one positive full turn and raw reading four. -/
theorem original_boundary_period : boundary.turn = Turn.Lifted.fullTurn (by decide) ∧ boundary.raw = 4 :=
  ⟨Circle.circle_join_turn rightReduction leftReduction, Circle.circle_join_raw rightReduction leftReduction⟩

/-- Reversing both original boundary traversals adopts their original caches and gives the inverse signed turn. -/
theorem original_reversed_period :
    Turn.Lifted.compose (Turn.Path.Winding.Reversal.ofComparison leftComparison).turn
      (Turn.Path.Winding.Reversal.ofComparison rightComparison).turn = boundary.turn.inverse :=
  boundary.reversed_turn

/-- The same original reversed boundary edge programs read negative four under their original raw normalization. -/
theorem original_reversed_raw : left.edge.reverse.doubledWinding + right.edge.reverse.doubledWinding = -4 := by
  have actual := boundary.reversed_raw
  rewrite [original_boundary_period.2] at actual
  exact actual


/-- An original interior chart point with squared radius one half and retained rational Cartesian coordinates. -/
private def interiorPoint : Point Rational := ⟨1 / 2, 1 / 2⟩

/-- Retain this same original point's rational primitive, actual derivative and shared coefficient bank once. -/
private def interiorCertificate := Homotopy.certificate interiorPoint

/-- The original homotopy certificate adopts its actual derivative and shares one original cross-product table. -/
theorem homotopy_cache_adoption : interiorCertificate.computation.differentiated =
    (Homotopy.candidate interiorPoint).derivative ∧
    interiorCertificate.computation.left = interiorCertificate.computation.right :=
  ⟨interiorCertificate.computation.differentiated_eq, rfl⟩

/-- The actual interior point has squared radius one half and returns to itself under the original contraction. -/
theorem original_interior_point : Stereographic.radiusSquared.eval (Point.environment interiorPoint) = 1 / 2 ∧
    Homotopy.contract interiorPoint 1 = interiorPoint ∧ Homotopy.contract interiorPoint 0 = ⟨0, 0⟩ := by
  constructor
  · rewrite [Stereographic.radiusSquared_eval]
    decide
  exact ⟨Homotopy.contract_one _, Homotopy.contract_zero _⟩

/-- The actual original interior point belongs to its original first closed sphere chart sector. -/
private theorem interior_sector : Sector.Contains 0 interiorPoint := by
  constructor
  · change Stereographic.radiusSquared.eval (Point.environment interiorPoint) ≤ 1
    rewrite [original_interior_point.1]
    decide
  · change (0 : Rational) ≤ 1 / 2 ∧ (0 : Rational) ≤ 1 / 2
    constructor <;> decide

/-- The same affine contraction stays inside the original closed sector at every admitted original scale. -/
theorem original_sector_contraction (scale : Rational) (lower : 0 ≤ scale) (upper : scale ≤ 1) :
    Sector.Contains 0 (Homotopy.contract interiorPoint scale) :=
  Homotopy.contract_in_sector 0 interiorPoint interior_sector scale lower upper

/-- The original contracted center and original terminal point both remain in that same original curved-cell domain. -/
theorem original_sector_endpoints : Sector.Contains 0 (Homotopy.contract interiorPoint 0) ∧
    Sector.Contains 0 (Homotopy.contract interiorPoint 1) :=
  ⟨original_sector_contraction 0 (by decide) (by decide),
    original_sector_contraction 1 (by decide) (by decide)⟩

/-- The original primitive and its same retained derivative have their actual domains at every rational scale. -/
theorem original_homotopy_domains (scale : Rational) :
    (Homotopy.candidate interiorPoint).Defined (Gaussian.Cast.Path.ofCoordinate scale) ∧
    interiorCertificate.computation.differentiated.Defined (Gaussian.Cast.Path.ofCoordinate scale) := by
  constructor
  · exact Homotopy.candidate_defined _ _
  · rewrite [interiorCertificate.computation.differentiated_eq]
    exact (Homotopy.candidate interiorPoint).derivative_defined _ (Homotopy.candidate_defined _ _)

/-- The actual original retained derivative at scale one half reads its original contracted density times that scale. -/
theorem exact_contracted_derivative :
    interiorCertificate.computation.differentiated.eval (Gaussian.Cast.Path.ofCoordinate (1 / 2)) =
      PolynomialEmbedding.coordinate (2 / ((9 / 8) * (9 / 8))) := by
  have actual := Homotopy.certificate_derivative_eval interiorPoint (1 / 2)
  apply actual.trans
  apply congrArg PolynomialEmbedding.coordinate
  rewrite [Stereographic.density_eval, Homotopy.contract_readback]
  decide

/-- Negative scales preserve the original denominator and reverse the actual signed density pullback. -/
theorem exact_negative_scale_derivative :
    interiorCertificate.computation.differentiated.eval (Gaussian.Cast.Path.ofCoordinate (-1)) =
      PolynomialEmbedding.coordinate (-(16 / 9)) := by
  have actual := Homotopy.certificate_derivative_eval interiorPoint (-1)
  apply actual.trans
  apply congrArg PolynomialEmbedding.coordinate
  rewrite [Stereographic.density_eval, Homotopy.contract_readback]
  decide

/-- The original center and interior-point primitives have distinct exact increments without a winding premise. -/
theorem exact_homotopy_increments :
    (Homotopy.candidate ⟨0, 0⟩).increment 0 1 = PolynomialEmbedding.coordinate 2 ∧
    (Homotopy.candidate interiorPoint).increment 0 1 =
      PolynomialEmbedding.coordinate (4 / 3) := by
  constructor
  · rewrite [Homotopy.increment, Stereographic.denominator_eval]
    decide
  · rewrite [Homotopy.increment, Stereographic.denominator_eval]
    decide

/-- Reversing the same original primitive's ordered scale endpoints negates its actual retained increment. -/
theorem exact_reversed_increment : (Homotopy.candidate interiorPoint).increment 1 0 =
    PolynomialEmbedding.coordinate (-(4 / 3)) := by
  rewrite [RationalPolynomial.increment_reverse,
    exact_homotopy_increments.2]
  apply Gaussian.Basic.ext <;> decide

/-- The original supplied circle preparations recover increment one at every same original quotient point. -/
theorem original_circle_transgression (time : Rational) :
    (Homotopy.candidate ⟨(right.position 1 time).re, (right.position 1 time).im⟩).increment 0 1 = 1 ∧
    (Homotopy.candidate ⟨(left.position 1 time).re, (left.position 1 time).im⟩).increment 0 1 = 1 :=
  ⟨Homotopy.increment_circle right (by decide) time, Homotopy.increment_circle left (by decide) time⟩

/-- Actual radial contractions of the retained boundary points have zero original beta reading even at the center. -/
theorem original_radial_readings (time scale : Rational) :
    Primitive.value (Homotopy.contract ⟨(right.position 1 time).re, (right.position 1 time).im⟩ scale)
      ⟨(right.position 1 time).re, (right.position 1 time).im⟩ = 0 ∧
    Primitive.value (Homotopy.contract ⟨(left.position 1 time).re, (left.position 1 time).im⟩ scale)
      ⟨(left.position 1 time).re, (left.position 1 time).im⟩ = 0 :=
  ⟨Homotopy.value_radial _ _, Homotopy.value_radial _ _⟩

end TestPurelib.Geometry.SpherePrimitive
