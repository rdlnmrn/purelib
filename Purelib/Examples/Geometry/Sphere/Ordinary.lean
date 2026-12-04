module

import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.RationalFunctions.Multivariate.Basic

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.Topology.Surface.Triangulation.Corners
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Data.Gaussian.Cast
import Purelib.Integration.Program.Gaussian.Scale
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Polynomial
import Purelib.Geometry.Rational.Box.Polynomial.Integral

import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.List.Map
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.List.Path
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source.Path
import Purelib.RationalFunctions.Curve.Canonical.Circle.Differential
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Basic
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Source
import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Contraction

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Integral
import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.RationalFunctions.Ascending.Rational.Evaluation

public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature

/-!
# Ordinary on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Ordinary

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open QuotientTrace
open Reference.Curved.Curvature

/-- Materialize only the four missing genuine velocity curves from the same retained original arc derivative caches. -/
@[expose] public def curves : VectorData RationalCurve 4 :=
  vectorOfFn fun quarter => (preparations.get quarter).differential.tangentCurve

/-- Every velocity curve has the exact original source differential and its genuine tangent-curve constructor. -/
public theorem curves_original (quarter : Quadrant) :
    curves quarter = (preparations.get quarter).differential.tangentCurve :=
  vectorOfFn_apply _ quarter

/-- Every velocity point is the actual tangent of the same original retained physical arc preparation. -/
public theorem point_original (quarter : Quadrant) (time : Rational) :
    (curves quarter).point time = (preparations.get quarter).differential.tangent time :=
  (congrArg (fun curve : RationalCurve => curve.point time) (curves_original quarter)).trans
    ((preparations.get quarter).differential.tangentCurve_point time)

/-- The true tangent remains nonzero under an exact original circle index transport. -/
private theorem tangent_nonzero {curve : RationalCurve} (base : Canonical) (baseNonzero : base ≠ 0)
    (original : curve = Circle.circle base) (source : Differential curve) (time : Rational) :
    source.tangent time ≠ 0 := by
  cases original
  exact Circle.tangent_nonzero base baseNonzero source time

/-- The true velocity curve remains nonzero at every actual original parameter. -/
public theorem nonzero (quarter : Quadrant) (time : Rational) : (curves quarter).point time ≠ 0 := by
  rewrite [point_original]
  exact tangent_nonzero (Sector.base quarter) (Sector.Boundaries.base_nonzero quarter)
    (boundaries.arc_curve quarter) (preparations.get quarter).differential time

/-- The same original whole-domain circle denominator clears the actual retained velocity curve. -/
public theorem defined (quarter : Quadrant) (time : Rational) : (curves quarter).denominatorAt time ≠ 0 := by
  rewrite [curves_original]
  exact (preparations.get quarter).differential.tangentCurve_defined time (boundaries.defined quarter 1 time)

/-- Compute each genuinely missing acceleration derivative bank once on that same retained velocity curve. -/
@[expose] public def differentials : DependentVector (fun quarter : Quadrant => Differential (curves quarter)) :=
  .ofFn fun quarter => Differential.ofCurve (curves quarter)

/-- Prepare only the missing velocity path while adopting each complete saved acceleration derivative bank. -/
@[expose] public def velocityPreparations : DependentVector (fun quarter : Quadrant => Prepared (curves quarter) 0 1) :=
  .ofFn fun quarter => Prepared.ofDifferential (differentials.get quarter) 0 1

/-- Each preparation retains its same supplied complete acceleration differential tuple. -/
public theorem velocityPreparations_original (quarter : Quadrant) :
    (velocityPreparations.get quarter).differential = differentials.get quarter := by
  rewrite [velocityPreparations, DependentVector.ofFn_get]
  rfl

/-- Adopt the true tangent eta statement at an exactly equal original curve index, without reducing either cache. -/
public theorem curve_eta (base : Canonical) (nonzero : base ≠ 0)
    {curve : RationalCurve} (circleOriginal : curve = Circle.circle base)
    (source : Differential curve) {target : RationalCurve} (original : target = source.tangentCurve)
    (velocity : Differential target) (time : Rational) :
    Differential.eta (⟨(target.point time).re, (target.point time).im⟩ : Pair Rational 1)
      ⟨(velocity.tangent time).re, (velocity.tangent time).im⟩ = 2 / (1 + time ^ 2) := by
  cases circleOriginal
  cases original
  rewrite [source.tangentCurve_point]
  exact Circle.tangent_turning_pullback base nonzero source velocity time

/-- Every actual velocity preparation has its true ordinary angular coefficient at all original parameters. -/
public theorem coefficient (quarter : Quadrant) (time : Rational) :
    (velocityPreparations.get quarter).turningCoefficient 1 time = (⟨2 / (1 + time ^ 2), 0⟩ : Canonical) :=
  ((velocityPreparations.get quarter).turningCoefficient_unit 1 time).trans
    (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
      (curve_eta (Sector.base quarter) (Sector.Boundaries.base_nonzero quarter)
        (boundaries.arc_curve quarter) (preparations.get quarter).differential (curves_original quarter)
        (velocityPreparations.get quarter).differential time))

/-- Every saved original chronological circle programme genuinely admits the true ordinary velocity turning.

The same original restored source admission supplies the paid programme
bound. Its genuine nonlinear window derivative and the actual velocity
eta theorem identify the integrand; neither overlap-frame eta nor a
winding, output or desired balance is supplied as a premise.
-/
public theorem admitted (quarter : Quadrant) (slot : Fin 3) :
    (Surface.Programs.targetProgram (quarter, slot)).Admits (fun time =>
      (velocityPreparations.get quarter).turningCoefficient 1 (Windows.map slot time) *
        (⟨Windows.tangent slot time, 0⟩ : Canonical)) := by
  change (Sewing.circleAt quarter slot).Admits _
  rewrite [Sewing.circleAt_original]
  apply ((Windows.original_admitted quarter slot).real_kernel_admits
    (Sector.Boundaries.base_nonzero quarter) (Windows.singleton quarter slot)).congr
  intro time lower upper
  have kernel := Circle.Parameter.window_kernel (Windows.window_bounds slot).1 (Windows.window_bounds slot).2.1
    (Windows.window_bounds slot).2.2.1 (Windows.window_bounds slot).2.2.2.1 lower upper
  have actual : Circle.kernel.eval (Cast.Path.ofCoordinate (Windows.map slot time)) =
      (velocityPreparations.get quarter).turningCoefficient 1 (Windows.map slot time) :=
    (Circle.kernel_eval _).trans (coefficient quarter _).symm
  exact kernel.trans (congrArg (fun value : Canonical => value * (⟨Windows.tangent slot time, 0⟩ : Canonical)) actual)

/-- Every ordinary source occurrence reads its same old cached programme output head. -/
private theorem head_original (quarter : Quadrant) (slot : Fin 3) : Surface.Programs.targetHead (quarter, slot) =
    (Surface.Programs.targetProgram (quarter, slot)).output := Surface.Programs.targetHead_original _

/-- The same complete retained eight-face curvature observation now targets the genuine ordinary velocity sources.

The original mixed cached/refinement programme comparison is adopted
literally. The new per-occurrence admission proves the physical meaning
of each existing target programme; no programme, observer, output head or
whole fold is built again, and corner/frame identification remains separate.
-/
@[expose] public def compared := Surface.Programs.certified

end Purelib.Examples.Geometry.Sphere.Ordinary

namespace Purelib.Examples.Geometry.Sphere.Ordinary.Scans

open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Sign.Typed.Compatibility (ofCoordinate_mul_pos_left)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Reference.Curved

/-- Retain each complete saved velocity preparation under its exact original tangent-curve index. -/
@[expose] public def views (quarter : Quadrant) :=
  (velocityPreparations.get quarter).cast (curves_original quarter)

/-- Each velocity view adopts the same complete original preparation tuple. -/
private theorem views_original (quarter : Quadrant) : HEq (views quarter) (velocityPreparations.get quarter) :=
  Prepared.cast_original _ (curves_original quarter)

/-- The stored velocity path keeps its genuine original forward endpoints. -/
public theorem proper (quarter : Quadrant) : (views quarter).edge.start < (views quarter).edge.stop := by
  rewrite [(views quarter).edge_start, (views quarter).edge_stop]
  decide

/-- Cache only the missing uniform clearances on the same retained velocity coordinate tables. -/
@[expose] public def clearances : DependentVector fun quarter : Quadrant =>
    Certificate (views quarter).edge.realPart (views quarter).edge.imagPart
      ⟨(views quarter).edge.start, (views quarter).edge.stop, (proper quarter).le⟩ :=
  .ofFn fun quarter => Circle.tangentClearance (Sector.base quarter) (Sector.Boundaries.base_nonzero quarter)
    (boundaries.arc_curve quarter) (preparations.get quarter).differential (views quarter) _

/-- Construct each genuinely missing independent velocity scan once from its saved path and actual clearance. -/
@[expose] public def comparisons :
    DependentVector fun quarter : Quadrant => Winding.Comparison (views quarter).edge 1 :=
  .ofFn fun quarter => Winding.Comparison.scan (views quarter).edge (by decide)
    (proper quarter) (clearances.get quarter)

/-- The same retained velocity scan owns the actual original unit parameter interval. -/
public theorem interval (quarter : Quadrant) :
    (comparisons.get quarter).interval = Transition.FramePath.parameterBounds := by
  have equality (value : Interval.Bounds) (lower : value.lower = 0) (upper : value.upper = 1) :
      value = Transition.FramePath.parameterBounds := by
    cases value
    cases lower
    cases upper
    rfl
  exact equality _ ((comparisons.get quarter).start_eq.trans (views quarter).edge_start)
    ((comparisons.get quarter).stop_eq.trans (views quarter).edge_stop)

/-- Adopt the same independent velocity scan and true original kernel pullback without another observer. -/
private def reductions := DependentVector.ofFn fun quarter : Quadrant =>
  Purelib.RationalFunctions.Curve.RationalCurve.Turning.Reduction.ofComparison (comparisons.get quarter)
    (Circle.tangent_pullback (Sector.base quarter) (Sector.Boundaries.base_nonzero quarter)
      (boundaries.arc_curve quarter) (preparations.get quarter).differential (views quarter) _)

/-- Every retained velocity coordinate table reads the original source's full formal polynomial velocity. -/
public theorem value (quarter : Quadrant) (time : Rational) :
    Path.value (views quarter).edge 1 time = Pair.scale ((time ^ 2 + 1) ^ 2)
      (⟨(Sector.base quarter * (⟨-(4 * time), 2 * (1 - time ^ 2)⟩ : Canonical)).re,
        (Sector.base quarter * (⟨-(4 * time), 2 * (1 - time ^ 2)⟩ : Canonical)).im⟩ : Pair Rational 1) :=
  Circle.tangent_value (Sector.base quarter) (boundaries.arc_curve quarter)
    (preparations.get quarter).differential (views quarter) time

/-- The genuine next quadrant is the fixed positive quarter rotation of the same original axis. -/
public theorem next_base (quarter : Quadrant) :
    Sector.base (Quadrant.next quarter) = Sector.base quarter * (⟨0, 1⟩ : Canonical) :=
  (by decide : ∀ selected : Quadrant,
    Sector.base (Quadrant.next selected) = Sector.base selected * (⟨0, 1⟩ : Canonical)) quarter

/-- Each true velocity has separately positive real and imaginary scales in the next quadrant coordinates. -/
private theorem rotated_value (quarter : Quadrant) (time : Rational) :
    Path.value (views quarter).edge 1 time =
      (⟨(Sector.base (Quadrant.next quarter) *
          ⟨(2 * (time ^ 2 + 1) ^ 2 * (1 + time)) * (1 - time),
            (4 * (time ^ 2 + 1) ^ 2) * time⟩).re,
        (Sector.base (Quadrant.next quarter) *
          ⟨(2 * (time ^ 2 + 1) ^ 2 * (1 + time)) * (1 - time),
            (4 * (time ^ 2 + 1) ^ 2) * time⟩).im⟩ : Pair Rational 1) := by
  rewrite [value, next_base]
  apply Pair.ext <;>
    dsimp only [Pair.scale] <;>
    simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- Each separately positive coordinate scaling preserves the actual quarter-axis coordinate signs. -/
private theorem axis_signs (quarter : Quadrant) (real imaginary firstFactor secondFactor : Rational)
    (firstPositive : 0 < firstFactor) (secondPositive : 0 < secondFactor) :
    Sign.ofCoordinate (Sector.base quarter * (⟨firstFactor * real, secondFactor * imaginary⟩ : Canonical)).re =
        Sign.ofCoordinate (Sector.base quarter * (⟨real, imaginary⟩ : Canonical)).re ∧
      Sign.ofCoordinate (Sector.base quarter * (⟨firstFactor * real, secondFactor * imaginary⟩ : Canonical)).im =
        Sign.ofCoordinate (Sector.base quarter * (⟨real, imaginary⟩ : Canonical)).im := by
  have read (first last factor : Rational) (positive : 0 < factor) (same : first = factor * last) :
      Sign.ofCoordinate first = Sign.ofCoordinate last :=
    (congrArg Sign.ofCoordinate same).trans (ofCoordinate_mul_pos_left _ _ positive)
  have cases : ∀ selected : Quadrant, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 := by decide
  rcases cases quarter with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | apply read _ _ firstFactor firstPositive
      dsimp only [Sector.base, Quadrant.axis]
      simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Quadrant.rotate_zero, Quadrant.rotate_one, Quadrant.rotate_two, Quadrant.rotate_three]
      ring1
    | apply read _ _ secondFactor secondPositive
      dsimp only [Sector.base, Quadrant.axis]
      simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Quadrant.rotate_zero, Quadrant.rotate_one, Quadrant.rotate_two, Quadrant.rotate_three]
      ring1

/-- The same retained actual curved-corner quarter reads its original affine endpoint interpolation. -/
private theorem corner_value (quarter : Quadrant) (time : Rational) :
    Path.value (Corners.Scans.view quarter 0).edge 1 time =
      (⟨(Sector.base quarter * (⟨1 - time, time⟩ : Canonical)).re,
        (Sector.base quarter * (⟨1 - time, time⟩ : Canonical)).im⟩ : Pair Rational 1) := by
  apply Pair.ext
  · change (Corners.Scans.view quarter 0).edge.realPart.eval time = _
    rewrite [Line.segment_edge_real, (Corners.actual_pair quarter 0).1, (Corners.actual_pair quarter 0).2]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 3).val = 0 by rfl), Gaussian.Basic.mul_re]
    ring1
  · change (Corners.Scans.view quarter 0).edge.imagPart.eval time = _
    rewrite [Line.segment_edge_imaginary, (Corners.actual_pair quarter 0).1, (Corners.actual_pair quarter 0).2]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 3).val = 0 by rfl), Gaussian.Basic.mul_im]
    ring1

/-- The original corner scan retains the same actual unit interval as the velocity scan. -/
private theorem corner_interval (quarter : Quadrant) :
    ((Corners.Scans.comparisons.get quarter).get 0).interval = Transition.FramePath.parameterBounds := by
  have equality (value : Interval.Bounds) (lower : value.lower = 0) (upper : value.upper = 1) :
      value = Transition.FramePath.parameterBounds := by
    cases value
    cases lower
    cases upper
    rfl
  exact equality _
    (((Corners.Scans.comparisons.get quarter).get 0).start_eq.trans
      (Line.segment_edge_start _ _ (Corners.Scans.view quarter 0)))
    (((Corners.Scans.comparisons.get quarter).get 0).stop_eq.trans
      (Line.segment_edge_stop _ _ (Corners.Scans.view quarter 0)))

/-- The full velocity polynomial and the genuine next-quarter corner have the same all-time coordinate signs. -/
private theorem coordinate_signs (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) (_upper : time ≤ 1) :
    Sign.ofCoordinate ((views quarter).edge.realPart.eval time) =
        Sign.ofCoordinate ((Corners.Scans.view (Quadrant.next quarter) 0).edge.realPart.eval time) ∧
      Sign.ofCoordinate ((views quarter).edge.imagPart.eval time) =
        Sign.ofCoordinate ((Corners.Scans.view (Quadrant.next quarter) 0).edge.imagPart.eval time) := by
  change Sign.ofCoordinate (Path.value (views quarter).edge 1 time).re =
      Sign.ofCoordinate (Path.value (Corners.Scans.view (Quadrant.next quarter) 0).edge 1 time).re ∧
    Sign.ofCoordinate (Path.value (views quarter).edge 1 time).im =
      Sign.ofCoordinate (Path.value (Corners.Scans.view (Quadrant.next quarter) 0).edge 1 time).im
  rewrite [rotated_value, corner_value]
  have positive : 0 < time ^ 2 + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.sq_nonneg_direct time) (by decide)
  have square := Arithmetic.pow_pos_direct positive 2
  exact axis_signs (Quadrant.next quarter) (1 - time) time _ _
    (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide) square)
      (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) lower))
    (Arithmetic.mul_pos_direct (by decide) square)

/-- Both retained independent covers compute the same genuine cut count from their all-time coordinate signs. -/
private theorem crossings (quarter : Quadrant) : (comparisons.get quarter).traversal.crossings =
    ((Corners.Scans.comparisons.get (Quadrant.next quarter)).get 0).traversal.crossings := by
  have covered := Cover.crossings_eq_of_signs (comparisons.get quarter).traversal.cover
    ((Corners.Scans.comparisons.get (Quadrant.next quarter)).get 0).traversal.cover
    ((interval quarter).trans (corner_interval (Quadrant.next quarter)).symm)
    (fun time inside => by
      have original : Transition.FramePath.parameterBounds.Contains time := (interval quarter) ▸ inside
      exact coordinate_signs quarter time original.1 original.2)
  exact (comparisons.get quarter).traversal.crossings_eq.trans
    (covered.trans ((Corners.Scans.comparisons.get (Quadrant.next quarter)).get 0).traversal.crossings_eq.symm)

/-- The genuine velocity initial sample is twice the saved next-quarter corner's original first vector. -/
private theorem initial_value (quarter : Quadrant) :
    Path.value (views quarter).edge 1 (comparisons.get quarter).interval.lower = Pair.scale 2
      (Path.value (Corners.Scans.view (Quadrant.next quarter) 0).edge 1
        ((Corners.Scans.comparisons.get (Quadrant.next quarter)).get 0).interval.lower) := by
  rewrite [congrArg Interval.Bounds.lower (interval quarter),
    congrArg Interval.Bounds.lower (corner_interval (Quadrant.next quarter))]
  change Path.value (views quarter).edge 1 0 = Pair.scale 2
    (Path.value (Corners.Scans.view (Quadrant.next quarter) 0).edge 1 0)
  rewrite [value, corner_value, next_base]
  apply Pair.ext <;> dsimp only [Pair.scale] <;>
    simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- The genuine velocity terminal sample has its retained sixteen-fold positive normalization factor. -/
private theorem terminal_value (quarter : Quadrant) :
    Path.value (views quarter).edge 1 (comparisons.get quarter).interval.upper = Pair.scale 16
      (Path.value (Corners.Scans.view (Quadrant.next quarter) 0).edge 1
        ((Corners.Scans.comparisons.get (Quadrant.next quarter)).get 0).interval.upper) := by
  rewrite [congrArg Interval.Bounds.upper (interval quarter),
    congrArg Interval.Bounds.upper (corner_interval (Quadrant.next quarter))]
  change Path.value (views quarter).edge 1 1 = Pair.scale 16
    (Path.value (Corners.Scans.view (Quadrant.next quarter) 0).edge 1 1)
  rewrite [value, corner_value, next_base]
  apply Pair.ext <;> dsimp only [Pair.scale] <;>
    simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- The actual two complete normalization banks retain their own equal initial rays. -/
private theorem initial_direction (quarter : Quadrant) :
    (comparisons.get quarter).traversal.initial.direction =
      ((Corners.Scans.comparisons.get (Quadrant.next quarter)).get 0).traversal.initial.direction :=
  Sample.direction_eq_of_positive_scale
    ((Corners.Scans.comparisons.get (Quadrant.next quarter)).get 0).traversal.initial
    (comparisons.get quarter).traversal.initial 2 (by decide) (initial_value quarter)

/-- The actual two complete normalization banks retain their own equal terminal rays. -/
private theorem terminal_direction (quarter : Quadrant) :
    (comparisons.get quarter).traversal.terminal.direction =
      ((Corners.Scans.comparisons.get (Quadrant.next quarter)).get 0).traversal.terminal.direction :=
  Sample.direction_eq_of_positive_scale
    ((Corners.Scans.comparisons.get (Quadrant.next quarter)).get 0).traversal.terminal
    (comparisons.get quarter).traversal.terminal 16 (by decide) (terminal_value quarter)

/-- True whole-path signs and both retained endpoint banks identify the actual velocity's full quarter lift. -/
public theorem turn (quarter : Quadrant) : (comparisons.get quarter).traversal.turn =
    Lifted.positiveTurn (by decide : (0 : Rational) < 1) (Direction.imaginary : Direction 1) := by
  have same : (comparisons.get quarter).traversal.turn =
      ((Corners.Scans.comparisons.get (Quadrant.next quarter)).get 0).traversal.turn := by
    dsimp only [Traversal.turn]
    rewrite [initial_direction, terminal_direction, crossings]
    rfl
  exact same.trans (Corners.Scans.turn_value (Quadrant.next quarter) 0)

end Purelib.Examples.Geometry.Sphere.Ordinary.Scans

namespace Purelib.Examples.Geometry.Sphere.Ordinary.Incidence

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Coherent.Additive
open Reference.Curved.Corners.Scans.Radial
open Reference.Curved.Corners.Scans.Radial.Readings
open Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves
open ReferenceHalves.Incidence (halfIndex)
open Reference.Seams.Links.Rows
open Reference.Seams
open QuotientTrace.Sources.Radial.Realized.Canonical

/-- The old phase and new ordinary interpretations retain exactly the same chronological programme occurrence. -/
public theorem program_original (quarter : Quadrant) (slot : Fin 3) :
    Phase.Source.program quarter slot = Reference.Curved.Curvature.Surface.Programs.targetProgram (quarter, slot) := rfl

/-- The same saved moving-phase programme genuinely admits the true ordinary velocity coefficient. -/
private theorem admitted (quarter : Quadrant) (slot : Fin 3) :
    (Phase.Source.program quarter slot).Admits (fun time =>
      (velocityPreparations.get quarter).turningCoefficient 1 (QuotientTrace.Windows.map slot time) *
        ⟨QuotientTrace.Windows.tangent slot time, 0⟩) :=
  (program_original quarter slot).symm ▸ Ordinary.admitted quarter slot

/-- Adopt the actual complete old chronological row head as the ordinary source head. -/
@[expose] public def ordinary (quarter : Quadrant) : CoherentNamed := Phase.Readings.outputs quarter

/-- Each ordinary row is the whole output of its exact same old original three-programme word. -/
public theorem ordinary_original (quarter : Quadrant) :
    ordinary quarter = Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.outputSum
      (Phase.Readings.words quarter) := Phase.Readings.outputs_original quarter

/-- The actual curved interior corner keeps its same retained whole radial source output. -/
@[expose] public def curved (quarter : Quadrant) (side : Fin 3) : CoherentNamed := (Readings.outputs.get quarter) side

/-- The reference corner retains its selected whole or complementary-half programme head. -/
public def reference (quarter : Quadrant) (side : Fin 3) : CoherentNamed :=
  Weights.referenceHead (sector quarter side) side

/-- The saved first complementary half belongs to the actual first nonradial sector. -/
@[expose] public def first (quarter : Quadrant) : CoherentNamed := Sources.Phase.head quarter (halfIndex 0)

/-- The saved second complementary half belongs to the actual second nonradial sector. -/
@[expose] public def last (quarter : Quadrant) : CoherentNamed := Sources.Phase.head quarter (halfIndex 1)

/-- The original exhaustive half partition retains the exact two-head chronological arithmetic word. -/
public theorem halves_original (quarter : Quadrant) : Sources.outputs quarter =
    CoherentNamed.add (Sources.heads quarter (halfIndex 0))
      (CoherentNamed.add (Sources.heads quarter (halfIndex 1)) (CoherentNamed.Coherence.exact 0)) := by
  have table := OfFn.Basic.ofFn_congr_size Sources.division_count
    (Sources.heads quarter) (fun index : Fin 2 => Sources.heads quarter (halfIndex index))
    (fun first second same => congrArg (Sources.heads quarter) (Fin.ext same))
  exact (vectorOfFn_apply _ quarter).trans (congrArg Sum.sumList table)

/-- The exact old phase-half whole retains both selected source heads in their chronological order. -/
public theorem phase_original (quarter : Quadrant) : Sources.Phase.outputs quarter =
    CoherentNamed.add (first quarter) (CoherentNamed.add (last quarter) (CoherentNamed.Coherence.exact 0)) := by
  have table := OfFn.Basic.ofFn_congr_size Sources.division_count
    (Sources.Phase.head quarter) (fun index : Fin 2 => Sources.Phase.head quarter (halfIndex index))
    (fun first second same => congrArg (Sources.Phase.head quarter) (Fin.ext same))
  exact (vectorOfFn_apply _ quarter).trans (congrArg Sum.sumList table)

/-- The genuine first nonradial reference and phase complement select opposite halves of the same saved quarter. -/
private theorem first_selection (quarter : Quadrant) :
    reference quarter 1 = Sources.heads (sector quarter 1) (halfIndex 1) ∧
      first quarter = Sources.heads (sector quarter 1) (halfIndex 0) := ⟨rfl, rfl⟩

/-- The genuine second nonradial reference and phase complement retain the opposite chronological half choices. -/
private theorem last_selection (quarter : Quadrant) :
    reference quarter 2 = Sources.heads (sector quarter 2) (halfIndex 0) ∧
      last quarter = Sources.heads (sector quarter 2) (halfIndex 1) := ⟨rfl, rfl⟩

/-- The actual radial corner and its original reference keep the same full-quarter source comparison. -/
private def radial (quarter : Quadrant) : NamedEquivalent (curved quarter 0).name (reference quarter 0).name :=
  ((Readings.meanings.get quarter).get 0).symm

/-- The actual first nonradial curved source is its reference second half plus genuine initial phase half. -/
public def middle (quarter : Quadrant) : NamedEquivalent (curved quarter 1).name
    (CoherentNamed.add (reference quarter 1) (first quarter)).name := by
  let selected := sector quarter 1
  let initial := Sources.heads selected (halfIndex 0)
  let terminal := Sources.heads selected (halfIndex 1)
  have whole := ((Readings.meanings.get quarter).get 1).symm.trans (Sources.meanings.get selected)
  have trimmed := coherentAdd_respects initial initial (CoherentNamed.add terminal (CoherentNamed.Coherence.exact 0))
    terminal (NamedEquivalent.refl _) (Add.coherentAdd_zero_right terminal)
  have adopted : NamedEquivalent (curved quarter 1).name (CoherentNamed.add initial terminal).name :=
    Eq.ndrec (motive := fun target : CoherentNamed => NamedEquivalent (curved quarter 1).name target.name)
      whole (halves_original selected)
      |>.trans trimmed
  rewrite [(first_selection quarter).1, (first_selection quarter).2]
  exact adopted.trans (Add.coherentAdd_comm initial terminal)

/-- The actual second nonradial curved source is its reference first half plus genuine terminal phase half. -/
private def terminal (quarter : Quadrant) : NamedEquivalent (curved quarter 2).name
    (CoherentNamed.add (reference quarter 2) (last quarter)).name := by
  let selected := sector quarter 2
  let initial := Sources.heads selected (halfIndex 0)
  let terminal := Sources.heads selected (halfIndex 1)
  have whole := ((Readings.meanings.get quarter).get 2).symm.trans (Sources.meanings.get selected)
  have trimmed := coherentAdd_respects initial initial (CoherentNamed.add terminal (CoherentNamed.Coherence.exact 0))
    terminal (NamedEquivalent.refl _) (Add.coherentAdd_zero_right terminal)
  rewrite [(last_selection quarter).1, (last_selection quarter).2]
  exact (Eq.ndrec (motive := fun target : CoherentNamed => NamedEquivalent (curved quarter 2).name target.name)
    whole (halves_original selected)).trans trimmed

/-- The same two saved complementary heads read the complete old phase-half word. -/
@[expose] public def phase (quarter : Quadrant) : NamedEquivalent
    (CoherentNamed.add (first quarter) (last quarter)).name (Sources.Phase.outputs quarter).name := by
  have expanded : NamedEquivalent (CoherentNamed.add (first quarter) (last quarter)).name
      (CoherentNamed.add (first quarter) (CoherentNamed.add (last quarter) (CoherentNamed.Coherence.exact 0))).name :=
    coherentAdd_respects (first quarter) (first quarter) (last quarter)
    (CoherentNamed.add (last quarter) (CoherentNamed.Coherence.exact 0))
    (NamedEquivalent.refl _) (Add.coherentAdd_zero_right (last quarter)).symm
  exact Eq.ndrec (motive := fun target : CoherentNamed => NamedEquivalent
    (CoherentNamed.add (first quarter) (last quarter)).name target.name) expanded (phase_original quarter).symm

/-- Materialize only the missing three-corner arithmetic head from the same saved curved source outputs. -/
public def curvedTriple := vectorOfFn fun quarter : Quadrant =>
  CoherentNamed.add (CoherentNamed.add (curved quarter 0) (curved quarter 1)) (curved quarter 2)

/-- Materialize only the missing reference three-corner head without changing any original selected source. -/
public def referenceTriple := vectorOfFn fun quarter : Quadrant =>
  CoherentNamed.add (CoherentNamed.add (reference quarter 0) (reference quarter 1)) (reference quarter 2)

/-- Genuine corner partitions and moving-phase incidence give the original ordinary source correction.

The full curved and reference corner banks remain distinct. Their same
original complementary source programmes identify each nonradial excess;
the retained nonlinear phase controller interprets that ordered pair as
the SAME chronological ordinary velocity row. No count, Euler or global
source balance is a premise.
-/
public def faceMeaning (quarter : Quadrant) : NamedEquivalent (curvedTriple quarter).name
    (CoherentNamed.add (referenceTriple quarter) (ordinary quarter)).name := by
  rewrite [show curvedTriple quarter = _ from vectorOfFn_apply _ quarter,
    show referenceTriple quarter = _ from vectorOfFn_apply _ quarter]
  have replaced := coherentAdd_respects
    (CoherentNamed.add (curved quarter 0) (curved quarter 1))
    (CoherentNamed.add (reference quarter 0) (CoherentNamed.add (reference quarter 1) (first quarter)))
    (curved quarter 2) (CoherentNamed.add (reference quarter 2) (last quarter))
    (coherentAdd_respects _ _ _ _ (radial quarter) (middle quarter)) (terminal quarter)
  have associated := coherentAdd_respects
    (CoherentNamed.add (reference quarter 0) (CoherentNamed.add (reference quarter 1) (first quarter)))
    (CoherentNamed.add (CoherentNamed.add (reference quarter 0) (reference quarter 1)) (first quarter))
    (CoherentNamed.add (reference quarter 2) (last quarter))
    (CoherentNamed.add (reference quarter 2) (last quarter))
    (Add.coherentAdd_assoc (reference quarter 0) (reference quarter 1) (first quarter)).symm
    (NamedEquivalent.refl (CoherentNamed.add (reference quarter 2) (last quarter)).name)
  have exchanged := coherentAdd_interchange (CoherentNamed.add (reference quarter 0) (reference quarter 1))
    (first quarter) (reference quarter 2) (last quarter)
  exact replaced.trans (associated.trans (exchanged.trans (coherentAdd_respects _ _ _ _
    (NamedEquivalent.refl _) ((phase quarter).trans (Sources.Phase.meanings.get quarter)))))

/-- Complete the actual four face-sector controllers once before any eight-face incidence callback. -/
@[expose] public def faces := DependentVector.ofFn faceMeaning

end Purelib.Examples.Geometry.Sphere.Ordinary.Incidence

namespace Purelib.Examples.Geometry.Sphere.Ordinary.Incidence.Total

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Topology.Surface.Triangulation
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Coherent.Additive
open Reference.Seams.Links.Rows.Weights

/-- The actual curved corner reads its own saved radial source at the original face and position. -/
@[expose] public def selected (corner : Corner Octahedron.owner) : CoherentNamed :=
  curved (Cells.quadrant corner.face) corner.position

/-- Retain only the missing bounded view of the actual twenty-four curved source heads. -/
public def bank := vectorOfFn fun index : Fin 24 => selected (Corner.ofCode Octahedron.owner index)

/-- A corner request projects the complete saved head from its same bounded occurrence. -/
@[expose] public def heads (corner : Corner Octahedron.owner) : CoherentNamed := bank corner.code

/-- The bounded view retains the exact actual curved source occurrence and its complete head. -/
public theorem heads_selected (corner : Corner Octahedron.owner) : heads corner = selected corner :=
  (vectorOfFn_apply _ corner.code).trans (congrArg selected corner.ofCode_code)

/-- Both missing curved corner folds retain the same original vertex and face occurrence words. -/
@[expose] public def folds := (Sum.sumList (Euler.vertexWord.map heads), Sum.sumList (Euler.faceWord.map heads))

/-- Retain canonical finite samplers only for the genuinely missing curved head view. -/
public def viewBank := vectorOfFn fun index : Fin 24 => GeometricApproximation.ofNamed (bank index).name

/-- Each occurrence projects its complete retained finite sampler. -/
@[expose] public def views (corner : Corner Octahedron.owner) := viewBank corner.code

/-- The sampler view has precisely its original retained productive head as parent. -/
public theorem views_original (corner : Corner Octahedron.owner) :
    views corner = GeometricApproximation.ofNamed (heads corner).name := vectorOfFn_apply _ corner.code

/-- Both finite geometric folds use the same original two occurrence orders as their productive folds. -/
@[expose] public def geometries := (Sum.geometricList (Euler.vertexWord.map views),
  Sum.geometricList (Euler.faceWord.map views))

/-- The same checked original corner order exhausts precisely the original cyclic face blocks. -/
public theorem order : List.Perm Euler.vertexWord Euler.faceWord := by
  have retained := Reference.enumeration.ordering
  rewrite [Reference.enumeration.faces_eq] at retained
  exact retained.trans (Corner.enumeration_faceBlocks Octahedron.owner)

/-- The original corner permutation reorders the curved bank without identifying it with the reference bank. -/
public def reordered := Sum.reordering_ofObservations heads views views_original order
  folds.1 folds.2 geometries.1 geometries.2 rfl rfl rfl rfl

/-- Reuse the complete old reference head/view/fold banks with their same genuine corner permutation. -/
public def referenceReordered := Sum.reordering_ofObservations Euler.heads Euler.views Euler.views_original order
  Euler.folds.1 Euler.folds.2 Euler.geometries.1 Euler.geometries.2 rfl rfl rfl rfl

/-- The actual eight faces retain their original cyclic three-corner rows. -/
private def cornerRows : VectorData (List (Corner Octahedron.owner)) 8 :=
  vectorOfFn (Corner.faceEnumeration Octahedron.owner)

/-- The grouped target retains exactly the same original face occurrence once. -/
private def tripleRows : VectorData (List (Fin 8)) 8 := vectorOfFn fun face => [face]

/-- The curved triple projects the already completed source head for its same original chart quadrant. -/
public def curvedFace (face : Fin 8) := curvedTriple (Cells.quadrant face)

/-- The reference triple projects its distinct completed head at that same original face. -/
public def referenceFace (face : Fin 8) := referenceTriple (Cells.quadrant face)

/-- The ordinary source is the same saved nonlinear three-window row at its true face occurrence. -/
@[expose] public def ordinaryFace (face : Fin 8) := ordinary (Cells.quadrant face)

/-- Retain only missing eight-face arithmetic folds over the already completed local heads. -/
public def tripleFolds := (Sum.sumList (List.ofFn curvedFace), Sum.sumList (List.ofFn referenceFace))

/-- The ordinary whole retains the eight true chart occurrences of the same twelve original programmes. -/
@[expose] public def ordinaryWhole := Sum.sumList (List.ofFn ordinaryFace)

/-- An original three-corner row regroups into its retained triple without new source observations. -/
private def row (read : Corner Octahedron.owner → CoherentNamed) (triple : Fin 8 → CoherentNamed)
    (original : ∀ face, triple face = CoherentNamed.add
      (CoherentNamed.add (read ⟨face, 0⟩) (read ⟨face, 1⟩)) (read ⟨face, 2⟩)) (face : Fin 8) :
    Sum.OutputComparison ((cornerRows face).map read) ((tripleRows face).map triple) := by
  let first := Sum.sumList ((cornerRows face).map read)
  let last := CoherentNamed.add (triple face) (CoherentNamed.Coherence.exact 0)
  have source : first = CoherentNamed.add (read ⟨face, 0⟩)
      (CoherentNamed.add (read ⟨face, 1⟩)
        (CoherentNamed.add (read ⟨face, 2⟩) (CoherentNamed.Coherence.exact 0))) := by
    dsimp only [first, cornerRows]
    rewrite [vectorOfFn_apply]
    rfl
  have target : last = Sum.sumList ((tripleRows face).map triple) := by
    dsimp only [tripleRows]
    rewrite [vectorOfFn_apply]
    rfl
  refine ⟨first, last, ⟨?_, rfl, target⟩⟩
  rewrite [source]
  change NamedEquivalent _ (CoherentNamed.add (triple face) (CoherentNamed.Coherence.exact 0)).name
  rewrite [original face]
  exact (Add.coherentAdd_assoc (read ⟨face, 0⟩) (read ⟨face, 1⟩)
    (CoherentNamed.add (read ⟨face, 2⟩) (CoherentNamed.Coherence.exact 0))).symm.trans
      (Add.coherentAdd_assoc (CoherentNamed.add (read ⟨face, 0⟩) (read ⟨face, 1⟩))
        (read ⟨face, 2⟩) (CoherentNamed.Coherence.exact 0)).symm

/-- Each actual curved triple retains all three original source occurrences. -/
private theorem curvedFace_original (face : Fin 8) : curvedFace face =
    CoherentNamed.add (CoherentNamed.add (heads ⟨face, 0⟩) (heads ⟨face, 1⟩)) (heads ⟨face, 2⟩) := by
  rewrite [heads_selected, heads_selected, heads_selected]
  exact vectorOfFn_apply _ _

/-- Each original reference triple retains its distinct three selected source occurrences. -/
private theorem referenceFace_original (face : Fin 8) : referenceFace face =
    CoherentNamed.add (CoherentNamed.add (Euler.heads ⟨face, 0⟩) (Euler.heads ⟨face, 1⟩))
      (Euler.heads ⟨face, 2⟩) := by
  rewrite [Euler.heads_selected, Euler.heads_selected, Euler.heads_selected]
  exact vectorOfFn_apply _ _

/-- Cache the missing curved-row arithmetic comparisons once before whole-fold flattening. -/
private def curvedRows := DependentVector.ofFn (row heads curvedFace curvedFace_original)

/-- Cache the missing reference-row arithmetic comparisons using the same old selected heads. -/
private def referenceRows := DependentVector.ofFn (row Euler.heads referenceFace referenceFace_original)

/-- The singleton face traversal is exactly the original list of all eight face indices. -/
private theorem triple_word : (List.ofFn fun face : Fin 8 => face).flatMap (fun face => tripleRows face) =
    List.ofFn fun face : Fin 8 => face := rfl

/-- The three-corner row traversal is the same original exhaustive face-corner word. -/
private theorem corner_word : (List.ofFn fun face : Fin 8 => face).flatMap (fun face => cornerRows face) =
    Euler.faceWord := rfl

/-- Adopt both curved whole operands to flatten their same eight actual corner rows. -/
private def curvedFlattened := Sum.flatMap_ofObservations cornerRows tripleRows heads curvedFace curvedRows
  (List.ofFn fun face : Fin 8 => face) folds.2 tripleFolds.1
  (congrArg (fun word : List (Corner Octahedron.owner) => Sum.sumList (word.map heads)) corner_word).symm
  (by rewrite [triple_word, OfFn.Basic.map_ofFn]; rfl)

/-- Adopt both old reference whole operands and the same exhaustive original face traversal. -/
private def referenceFlattened := Sum.flatMap_ofObservations
  cornerRows tripleRows Euler.heads referenceFace referenceRows
  (List.ofFn fun face : Fin 8 => face) Euler.folds.2 tripleFolds.2
  (congrArg (fun word : List (Corner Octahedron.owner) =>
    Sum.sumList (word.map Euler.heads)) corner_word).symm
  (by rewrite [triple_word, OfFn.Basic.map_ofFn]; rfl)

/-- The complete flattened curved comparison keeps both supplied whole heads. -/
public def curved_order : NamedEquivalent folds.1.name tripleFolds.1.name := by
  have same := Sum.flatMap_ofObservations_original cornerRows tripleRows heads curvedFace curvedRows
    (List.ofFn fun face : Fin 8 => face) folds.2 tripleFolds.1
    (congrArg (fun word : List (Corner Octahedron.owner) => Sum.sumList (word.map heads)) corner_word).symm
    (by rewrite [triple_word, OfFn.Basic.map_ofFn]; rfl)
  have kept := curvedFlattened.2.2.val
  have first : curvedFlattened.1 = folds.2 := same.1
  have last : curvedFlattened.2.1 = tripleFolds.1 := same.2
  rewrite [last, first] at kept
  exact reordered.trans kept

/-- The complete flattened reference comparison retains both independent old whole heads. -/
public def reference_order : NamedEquivalent Euler.folds.1.name tripleFolds.2.name := by
  have same := Sum.flatMap_ofObservations_original cornerRows tripleRows Euler.heads referenceFace referenceRows
    (List.ofFn fun face : Fin 8 => face) Euler.folds.2 tripleFolds.2
    (congrArg (fun word : List (Corner Octahedron.owner) =>
    Sum.sumList (word.map Euler.heads)) corner_word).symm
    (by rewrite [triple_word, OfFn.Basic.map_ofFn]; rfl)
  have kept := referenceFlattened.2.2.val
  have first : referenceFlattened.1 = Euler.folds.2 := same.1
  have last : referenceFlattened.2.1 = tripleFolds.2 := same.2
  rewrite [last, first] at kept
  exact referenceReordered.trans kept

/-- Genuine complementary-half incidence identifies the ordinary row with its curved-minus-reference difference. -/
public def localDifference (face : Fin 8) : NamedEquivalent (ordinaryFace face).name
    (CoherentNamed.add (curvedFace face) (CoherentNamed.neg (referenceFace face))).name := by
  let first := referenceFace face
  let last := ordinaryFace face
  let negative := CoherentNamed.neg first
  have replaced := coherentAdd_respects (curvedFace face) (CoherentNamed.add first last)
    negative negative (faces.get (Cells.quadrant face)) (NamedEquivalent.refl _)
  have swapped := coherentAdd_respects (CoherentNamed.add first last) (CoherentNamed.add last first)
    negative negative (Add.coherentAdd_comm first last) (NamedEquivalent.refl _)
  have cancel := coherentAdd_respects last last (CoherentNamed.add first negative)
    (CoherentNamed.Coherence.exact 0) (NamedEquivalent.refl _) (Neg.coherentAdd_neg_right first)
  exact (replaced.trans (swapped.trans ((Add.coherentAdd_assoc last first negative).trans
    (cancel.trans (Add.coherentAdd_zero_right last))))).symm

/-- Complete the same eight genuine source-difference controllers once, without scanning or observing a source again. -/
public def differences := DependentVector.ofFn localDifference

/-- Genuine face-local source differences determine the whole ordinary source from both independent corner banks. -/
public def difference := Sum.difference_ofObservations curvedFace referenceFace ordinaryFace
  (fun face first last correction firstOriginal lastOriginal correctionOriginal => by
    cases firstOriginal
    cases lastOriginal
    cases correctionOriginal
    exact differences.get face)
  (List.ofFn fun face : Fin 8 => face) tripleFolds.1 tripleFolds.2 ordinaryWhole
  (by rewrite [OfFn.Basic.map_ofFn]; rfl) (by rewrite [OfFn.Basic.map_ofFn]; rfl)
  (by rewrite [OfFn.Basic.map_ofFn]; rfl)

/-- Both true vertex-order source banks retain their own actual face correction through the checked incidence. -/
private def vertex_difference : NamedEquivalent ordinaryWhole.name
    (CoherentNamed.add folds.1 (CoherentNamed.neg Euler.folds.1)).name :=
  difference.trans (coherentAdd_respects _ _ _ _ curved_order.symm
    (coherentNeg_respects _ _ reference_order.symm))

/-- Materialize only the missing original signed vertex-expression arithmetic over the actual curved source heads. -/
@[expose] public def output := Expression.sourceReading (realization := Reference.realization.bank) Euler.half heads
  (Expression.totalContribution (orders := Octahedron.orders))

/-- The public exact corner-expression readback retains the same original occurrence head fold. -/
public theorem corners_original (read : Corner Octahedron.owner → CoherentNamed) :
    Expression.sourceReading (realization := Reference.realization.bank) Euler.half read
      (Expression.corners Octahedron.surface.vertexCorners) =
        Sum.sumList (Octahedron.surface.vertexCorners.map read) := by
  have same := Expression.Source.sum_eq (realization := Reference.realization.bank) Euler.half read
    (Octahedron.surface.vertexCorners.map Expression.corner)
  rewrite [Map.map_map] at same
  have clauses := Map.map_congr_left (values := Octahedron.surface.vertexCorners)
    (function := Expression.sourceReading (realization := Reference.realization.bank) Euler.half read ∘
      Expression.corner)
    (other := read) (fun corner _ => Expression.Source.corner_eq Euler.half read corner)
  exact same.trans (congrArg Sum.sumList clauses)

/-- Both actual normalized readings keep the same geometric weight and their distinct whole corner folds. -/
@[expose] public def normalized (read : Corner Octahedron.owner → CoherentNamed) (fold : CoherentNamed)
    (original : fold = Sum.sumList (Euler.vertexWord.map read)) :
    NamedEquivalent (Expression.sourceReading (realization := Reference.realization.bank) Euler.half read
      (Expression.totalContribution (orders := Octahedron.orders))).name
      (CoherentNamed.add (Multiple.intMultiple
        (2 * (Octahedron.surface.interiorVertices.length : Int) + (Octahedron.surface.boundaryVertices.length : Int))
        Euler.half) (CoherentNamed.neg fold)).name := by
  have corner := corners_original read
  have word := Reference.enumeration.vertices_eq
  change Euler.vertexWord = Octahedron.surface.vertexCorners at word
  rewrite [← word] at corner
  have same := corner.trans original.symm
  have result := Expression.Source.vertex_normalize (surface := Octahedron.surface)
    (realization := Reference.realization.bank) (orders := Octahedron.orders) Euler.half read
  rewrite [Expression.Source.add_eq, Expression.Source.half_eq, Expression.Source.negate_eq] at result
  rewrite [← word, same] at result
  exact result

/-- Actual ordered incidence identifies the independent reference Euler source with the physical contributions.

Both complete corner-source banks and both true occurrence orders remain
operands. The original vertex-normalization branch and finite source
cancellation use genuine local complementary-half controllers. No Euler,
zero, winding, period or desired source-balance identity is a premise.
-/
public def meaning : NamedEquivalent Euler.output.name (CoherentNamed.add output ordinaryWhole).name := by
  let units := Multiple.intMultiple
    (2 * (Octahedron.surface.interiorVertices.length : Int) + (Octahedron.surface.boundaryVertices.length : Int))
    Euler.half
  have replace := coherentAdd_respects output (CoherentNamed.add units (CoherentNamed.neg folds.1))
    ordinaryWhole (CoherentNamed.add folds.1 (CoherentNamed.neg Euler.folds.1))
    (normalized heads folds.1 rfl) vertex_difference
  have swap := Add.coherentAdd_comm (CoherentNamed.add units (CoherentNamed.neg folds.1))
    (CoherentNamed.add folds.1 (CoherentNamed.neg Euler.folds.1))
  have cancel := coherentSub_add Euler.folds.1 folds.1 units
  exact (normalized Euler.heads Euler.folds.1 rfl).trans
    (replace.trans (swap.trans cancel)).symm

end Purelib.Examples.Geometry.Sphere.Ordinary.Incidence.Total

namespace Purelib.Examples.Geometry.Sphere.Ordinary.Incidence.Balance

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam (Filling)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Reference.Seams
open Reference.Seams.Links.Rows.Weights
open Links.Based.Star.Whole.Actual.Matched
open QuotientTrace.Sources.Radial.Realized.Canonical

/-- The two retained original Euler source owners read the same independently proved incidence in the same period.

Each owner keeps its own completed source/controller tuple. The original
corner enumeration derives one reading; the original reference scan
derives the other. The exact octahedron incidence determines their common
integer without an output, exponential or desired-count premise.
-/
private def euler : NamedEquivalent Euler.output.name Links.Frame.eulerOutput.name := by
  have read := Euler.reading
  rewrite [Octahedron.euler] at read
  exact read.trans ((Multiple.intMultiple_mul canonicalFolds.1 2).trans Links.Frame.euler_reading.symm)

/-- The actual twelve-programme frame is the negative of the genuine ordinary-plus-curved-corner contribution.

The full ordinary coefficient uses the true velocity and acceleration
banks. Actual complementary-half programmes and the checked occurrence
permutation identify its curved-corner correction. Both original frame
and corner/source owners remain distinct operands; their relation is
derived through the independently constructed geometric Euler readers.
-/
private def frame : NamedEquivalent QuotientTrace.quotientOutput.name
    (CoherentNamed.neg (CoherentNamed.add Total.output Total.ordinaryWhole)).name :=
  Links.Frame.frame_euler.trans (coherentNeg_respects _ _ (euler.symm.trans Total.meaning))

/-- The same admitted eight-face curvature whole has the actual ordinary and curved-corner source interpretation. -/
public def curvature : NamedEquivalent Reference.Curved.Curvature.Surface.output.name
    (CoherentNamed.add Total.output Total.ordinaryWhole).name :=
  Euler.curvature.trans Total.meaning

/-- Retain the actual signed physical contribution from the two distinct complete source folds. -/
@[expose] public def negativeContribution := CoherentNamed.neg (CoherentNamed.add Total.output Total.ordinaryWhole)

/-- Retain the full corrected interior head without discarding any canonical or filled source occurrence. -/
@[expose] public def negativeInterior := CoherentNamed.neg Fold.correctedInterior

/-- The source residual retains boundary, the physical contributions and the full corrected interior. -/
@[expose] public def residual := Sum.sumList [Links.balance.1.1, negativeContribution, negativeInterior]

/-- The source-residual transplant changes only its middle head through the genuine frame/source controller. -/
private def residual_meaning : NamedEquivalent Fold.residual.name residual.name := by
  let zero := CoherentNamed.Coherence.exact 0
  let tail := CoherentNamed.add negativeInterior zero
  have middle := coherentAdd_respects QuotientTrace.quotientOutput negativeContribution tail tail
    frame (NamedEquivalent.refl _)
  have compared := coherentAdd_respects Links.balance.1.1 Links.balance.1.1
    (CoherentNamed.add QuotientTrace.quotientOutput tail) (CoherentNamed.add negativeContribution tail)
    (NamedEquivalent.refl _) middle
  have before : NamedEquivalent Fold.residual.name
      (Sum.sumList [Links.balance.1.1, negativeContribution, negativeInterior]).name :=
    Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent head.name
      (Sum.sumList [Links.balance.1.1, negativeContribution, negativeInterior]).name)
      compared Fold.residual_original.symm
  exact before

/-- The actual original SourceBalance has its true physical ordinary/corner/frame interpretation with full residual.

The six canonical-minus-filled sources, the developed term, both signed
reference folds, old twelve frame programmes and both independent integer
inventories remain retained. No correction is assigned zero and no Euler,
curvature, winding or source balance is supplied as a premise.
-/
public def source_balance : NamedEquivalent Links.balance.output.name residual.name :=
  Fold.source_balance.trans residual_meaning

/-- The complete physical residual reads the same original computed integer and canonical period. -/
private def residual_reading : NamedEquivalent residual.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (Filling.physicalSourceResidual Links.cached Links.observed Links.components Links.componentObserved : Canonical))
      canonicalFolds.1).name := source_balance.symm.trans Links.reading

end Purelib.Examples.Geometry.Sphere.Ordinary.Incidence.Balance
