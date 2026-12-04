module

import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.Algebra.Field.ExplicitField
import Purelib.Polynomial.Dense.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.RationalFunctions.Multivariate.Basic

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.Geometry.Space.Face.Chart
import Purelib.Topology.Surface.Triangulation.Corners
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Map
import Purelib.Data.Gaussian.Cast
import Purelib.Integration.Program.Gaussian.Scale
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Polynomial
import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Pullback
import Purelib.Geometry.Rational.Box.Polynomial.Integral

import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
import Purelib.Integration.Program.Comparison
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.List.Map
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source.Occurrences
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Data.List.Path
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source.Path
import Purelib.Geometry.Plane.Point.Vector
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quarter
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Gaussian.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source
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
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Integral
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Integral
import Purelib.Geometry.Plane.RationalForm
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection.Boundary
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary.Logarithm
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection
import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Primitive
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Differential
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Pullback.Differential
public import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Source
import Purelib.Geometry.Space.Sphere.Stereographic.Atlas.Period
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Integration.CertifiedProgram.Comparison
import Purelib.RationalFunctions.Ascending.Rational.Evaluation

public import Purelib.Examples.Geometry.Sphere.Reference.Seams.Links

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Reference Curved Curvature on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Plane.Point (RationalMap)

/-- The same retained sphere expression bank supplies its numeric curvature chain only at requested physical points. -/
@[expose] public def values (point : Point Rational) :=
  Metric.Curvature.Values.ofExpressions connectionExpressions point (metric_admitted point)

/-- The genuine cap polynomial boundary family is shared before selecting any original curved-map occurrence. -/
public def capFamily : Cap.Integral.ModelFamily :=
  let initial := Cap.Integral.boundary 0
  fun
    | 0 => initial
    | stage + 1 => Cap.Integral.boundary (stage + 1)

/-- Retain one shared cap program using the original quarter-zero map and differential. -/
@[expose] public def capProgram := Cap.Integral.programOfFamily
  (preparations.get 0) (cap_original 0) (capPartials.get 0) capFamily

/-- The shared program retains its complete original family construction at every genuine cap occurrence. -/
public theorem capProgram_original (quarter : Quadrant) : capProgram =
    Cap.Integral.programOfFamily
      (preparations.get quarter) (cap_original quarter) (capPartials.get quarter) capFamily := by
  rfl

/-- The actual retained cap program integrates the true scaled curvature through its same original map and determinant.

The old cap maps, preparations and formal partial banks remain the
geometric owners. The signed forward Jacobian and all original model
scales remain in the integrand; no period, count or Euler value is assigned.
-/
public theorem cap_curvature (quarter : Quadrant) : PolynomialBoundary.Family.Integrates capFamily
    (fun point => scaled.curvatureCoefficient.eval
      (Point.environment ((capMaps quarter).eval ⟨point.re, point.im⟩)) *
        (capPartials.get quarter).determinant.eval (Point.environment ⟨point.re, point.im⟩)) 64 capProgram :=
  Cap.Integral.curvature_integrates scaled values
    (preparations.get quarter) (cap_original quarter) (capPartials.get quarter)
    capFamily capProgram (capProgram_original quarter)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Rational.Box (PolynomialBoundary)

/-- Retain the missing original four triangle contraction maps once beside the same old curved cap maps. -/
@[expose] public def triangleMaps := Triangle.Radial.Map.ofQuadrants

/-- Each actual retained triangle map has its original bounded-quadrant construction. -/
public theorem triangle_original (quarter : Quadrant) : triangleMaps.get quarter =
    Triangle.Radial.Map.ofQuadrant quarter := Triangle.Radial.Map.ofQuadrants_get quarter

/-- Retain each missing triangle formal partial and determinant bank on its same supplied map. -/
@[expose] public def trianglePartials := DependentVector.ofFn fun quarter : Quadrant =>
  RationalMap.Expressions.ofMap (triangleMaps.get quarter)

/-- Each initial triangle Green cache is materialized before the original stage-producing callbacks. -/
private def initialTriangles := DependentVector.ofFn fun quarter : Quadrant =>
  Triangle.Integral.boundary (trianglePartials.get quarter) 0

/-- Each triangle family retains its initial Green cache and computes later caches with the shared recurrence. -/
public def triangleFamilies : DependentVector (fun quarter : Quadrant =>
    Triangle.Integral.ModelFamily (trianglePartials.get quarter)) :=
  DependentVector.ofFn fun quarter => fun
    | 0 => initialTriangles.get quarter
    | stage + 1 => Triangle.Integral.factoredBoundary (trianglePartials.get quarter) (stage + 1)

/-- Construct each genuinely missing whole triangle program once from its retained family and original geometry. -/
@[expose] public def trianglePrograms := DependentVector.ofFn fun quarter : Quadrant =>
  Triangle.Integral.programOfFamily (triangle_original quarter)
    (trianglePartials.get quarter) (triangleFamilies.get quarter)

/-- The saved triangle program retains the complete same original family constructor. -/
public theorem triangle_program_original (quarter : Quadrant) : trianglePrograms.get quarter =
    Triangle.Integral.programOfFamily (triangle_original quarter)
      (trianglePartials.get quarter) (triangleFamilies.get quarter) := DependentVector.ofFn_get _ quarter

/-- The same actual triangle program integrates genuine sphere curvature with its true signed forward determinant. -/
public theorem triangle_curvature (quarter : Quadrant) :
    PolynomialBoundary.Family.Integrates (triangleFamilies.get quarter)
      (fun point => scaled.curvatureCoefficient.eval
        (Point.environment ((triangleMaps.get quarter).eval ⟨point.re, point.im⟩)) *
          (trianglePartials.get quarter).determinant.eval (Point.environment ⟨point.re, point.im⟩))
      64 (trianglePrograms.get quarter) :=
  Triangle.Integral.curvature_integrates scaled values
    (triangle_original quarter) (trianglePartials.get quarter)
    (triangleFamilies.get quarter) (trianglePrograms.get quarter) (triangle_program_original quarter)

/-- The actual unit-scale triangle edge is the same original full reference chord at identical parameter. -/
public theorem triangle_chord (quarter : Quadrant) (time : Rational) :
    (triangleMaps.get quarter).eval ⟨1, time⟩ =
      (⟨((chords quarter).point time).re, ((chords quarter).point time).im⟩ : Point Rational) := by
  rewrite [triangle_original, Triangle.Radial.Map.eval, Triangle.Radial.parameterize_one]
  exact (chord_point quarter time).symm

/-- The old curved cap and new triangle share their true whole chord restriction before signed source cancellation. -/
private theorem chord_meets (quarter : Quadrant) (time : Rational) :
    (capMaps quarter).eval ⟨time, 1⟩ = (triangleMaps.get quarter).eval ⟨1, time⟩ :=
  (cap_chord quarter time).trans (triangle_chord quarter time).symm

/-- The triangle's actual time partial is the same old chord formal tangent, with both derivative owners retained. -/
public theorem triangle_chord_partial (quarter : Quadrant) (time : Rational) :
    (⟨(((trianglePartials.get quarter).first.get 1).get 0).eval (Point.environment ⟨1, time⟩),
      (((trianglePartials.get quarter).first.get 1).get 1).eval (Point.environment ⟨1, time⟩)⟩ : Point Rational) =
      ⟨((chordDifferentials.get quarter).tangent time).re,
        ((chordDifferentials.get quarter).tangent time).im⟩ := by
  have fromEquation (map : RationalMap) (same : map = Triangle.Radial.Map.ofQuadrant quarter)
      (original : RationalMap.Expressions map) :
      (⟨((original.first.get 1).get 0).eval (Point.environment ⟨1, time⟩),
        ((original.first.get 1).get 1).eval (Point.environment ⟨1, time⟩)⟩ : Point Rational) =
        Point.Vector.scale 1 (Point.Vector.displacement (Quadrant.axis quarter)
          (Quadrant.axis (Quadrant.next quarter))) := by
    cases same
    rewrite [original.first_eq, original.first_eq, Point.environment_zero, Point.environment_one]
    exact Triangle.Radial.Map.time_partial quarter ⟨1, time⟩
  apply (fromEquation _ (triangle_original quarter) (trianglePartials.get quarter)).trans
  rewrite [chord_velocity]
  apply Point.ext <;> dsimp only [Point.Vector.scale, Point.Vector.displacement, Sector.base]
  all_goals
    simp only [-eq_self, -iff_self, Purelib.Data.Gaussian.Basic.sub_re, Purelib.Data.Gaussian.Basic.sub_im]
    ring1

/-- The retained physical sphere connection is the negative original nonsingular primitive on every true velocity. -/
public theorem connection_primitive (point velocity : Point Rational) :
    Purelib.Geometry.Plane.RationalForm.value scaled.forms point velocity = -Primitive.value point velocity :=
  scaled_primitive_value scaled (values point).differential velocity

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector

/-- Read the genuine cap chord velocity from its same retained scale-partial bank at the actual parameter. -/
@[expose] public def capChordVelocity (quarter : Quadrant) (time : Rational) : Point Rational :=
  ⟨(((capPartials.get quarter).first.get 0).get 0).eval (Point.environment ⟨time, 1⟩),
    (((capPartials.get quarter).first.get 0).get 1).eval (Point.environment ⟨time, 1⟩)⟩

/-- Read the genuine triangle chord velocity from its same retained time-partial bank at the actual parameter. -/
@[expose] public def triangleChordVelocity (quarter : Quadrant) (time : Rational) : Point Rational :=
  ⟨(((trianglePartials.get quarter).first.get 1).get 0).eval (Point.environment ⟨1, time⟩),
    (((trianglePartials.get quarter).first.get 1).get 1).eval (Point.environment ⟨1, time⟩)⟩

/-- Both independently retained formal partials read the same original full chord tangent. -/
private theorem chord_velocities (quarter : Quadrant) (time : Rational) :
    capChordVelocity quarter time = triangleChordVelocity quarter time :=
  (chord_partial quarter time).trans (triangle_chord_partial quarter time).symm

/-- The actual cap chord connection coefficient is minus its original physical primitive coefficient. -/
public theorem cap_chord_primitive (quarter : Quadrant) (time : Rational) :
    RationalForm.value scaled.forms ((capMaps quarter).eval ⟨time, 1⟩) (capChordVelocity quarter time) =
      -Primitive.value
        (⟨((chords quarter).point time).re, ((chords quarter).point time).im⟩ : Point Rational)
        ⟨((chordDifferentials.get quarter).tangent time).re,
          ((chordDifferentials.get quarter).tangent time).im⟩ :=
  (connection_primitive _ _).trans
    (congrArg₂ (fun point velocity : Point Rational => -Primitive.value point velocity)
      (cap_chord quarter time) (chord_partial quarter time))

/-- The actual triangle chord connection coefficient has the same full primitive reading and derivative owner. -/
public theorem triangle_chord_primitive (quarter : Quadrant) (time : Rational) :
    RationalForm.value scaled.forms ((triangleMaps.get quarter).eval ⟨1, time⟩)
      (triangleChordVelocity quarter time) =
      -Primitive.value
        (⟨((chords quarter).point time).re, ((chords quarter).point time).im⟩ : Point Rational)
        ⟨((chordDifferentials.get quarter).tangent time).re,
          ((chordDifferentials.get quarter).tangent time).im⟩ :=
  (connection_primitive _ _).trans
    (congrArg₂ (fun point velocity : Point Rational => -Primitive.value point velocity)
      (triangle_chord quarter time) (triangle_chord_partial quarter time))

/-- Both true restrictions have the same physical connection coefficient on their shared forward chord. -/
private theorem chord_forms (quarter : Quadrant) (time : Rational) :
    RationalForm.value scaled.forms ((capMaps quarter).eval ⟨time, 1⟩) (capChordVelocity quarter time) =
      RationalForm.value scaled.forms ((triangleMaps.get quarter).eval ⟨1, time⟩)
        (triangleChordVelocity quarter time) :=
  (cap_chord_primitive quarter time).trans (triangle_chord_primitive quarter time).symm

/-- The actual descending cap parameter contributes the negative of the same full triangle chord coefficient. -/
private theorem reversed_chord_form (quarter : Quadrant) (time : Rational) :
    RationalForm.value scaled.forms ((capMaps quarter).eval ⟨1 - time, 1⟩)
      (Point.Vector.scale (-1) (capChordVelocity quarter (1 - time))) =
      -(RationalForm.value scaled.forms ((triangleMaps.get quarter).eval ⟨1, 1 - time⟩)
        (triangleChordVelocity quarter (1 - time))) := by
  have sign (point velocity : Point Rational) :
      RationalForm.value scaled.forms point (Point.Vector.scale (-1) velocity) =
        -(RationalForm.value scaled.forms point velocity) := by
    dsimp only [RationalForm.value, Point.Vector.scale]
    ring1
  exact (sign _ _).trans (congrArg (fun value : Rational => -value) (chord_forms quarter (1 - time)))

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Sewing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Riemann.Periods
open QuotientTrace

/-- The saved real circle-program list retains the original twelve occurrence positions. -/
public theorem circle_length : circlePrograms.length = 12 := by
  dsimp only [circlePrograms]
  rewrite [Map.length_map]
  exact Windows.original_length

/-- Read the same saved real circle programme at its original quarter and window position. -/
@[expose] public def circleAt (quarter : Quadrant) (slot : Fin 3) : RefinementProgram :=
  Transition.Source.Occurrences.programAt circlePrograms circle_length (Windows.index quarter slot)

/-- Each saved real programme has precisely its old minus-imaginary-unit scaling of the same original source. -/
public theorem circleAt_original (quarter : Quadrant) (slot : Fin 3) :
    circleAt quarter slot = (Windows.original quarter slot).scale (⟨0, -1⟩ : Canonical) := by
  have bound : (Windows.index quarter slot).val < programs.length := by
    rewrite [Windows.original_length]
    exact (Windows.index quarter slot).isLt
  have targetBound : (Windows.index quarter slot).val <
      (programs.map (fun program : RefinementProgram => program.scale (⟨0, -1⟩ : Canonical))).length := by
    rewrite [Map.length_map]
    exact bound
  dsimp only [circleAt, Windows.original, Transition.Source.Occurrences.programAt, circlePrograms]
  exact Map.getElem_map (fun program : RefinementProgram => program.scale (⟨0, -1⟩ : Canonical))
    programs (Windows.index quarter slot).val bound targetBound

/-- Retain the three original unscaled source pointers in each actual quarter order. -/
public def sourceRows := DependentVector.ofFn fun quarter : Quadrant =>
  [Windows.original quarter 0, Windows.original quarter 1, Windows.original quarter 2]

/-- Each saved unscaled row reads its complete original ordered source entries. -/
private theorem sourceRows_original (quarter : Quadrant) : sourceRows.get quarter =
    [Windows.original quarter 0, Windows.original quarter 1, Windows.original quarter 2] :=
  DependentVector.ofFn_get _ quarter

/-- Retain the three already scaled circle programmes without invoking their source or scaling factories. -/
public def circleRows := DependentVector.ofFn fun quarter : Quadrant =>
  [circleAt quarter 0, circleAt quarter 1, circleAt quarter 2]

/-- Each saved circle row retains its original three programme pointers and chronological positions. -/
public theorem circleRows_original (quarter : Quadrant) : circleRows.get quarter =
    [circleAt quarter 0, circleAt quarter 1, circleAt quarter 2] :=
  DependentVector.ofFn_get _ quarter

/-- Each newly missing whole-row geometric view consumes its same saved three programme entries. -/
public def rowGeometries := DependentVector.ofFn fun quarter : Quadrant =>
  RefinementProgram.geometricSum (circleRows.get quarter)

/-- The whole row samples exactly the same three original scaled programme models. -/
private theorem row_samples (quarter : Quadrant) (stage : Nat) :
    (rowGeometries.get quarter).sample stage =
      (sourceRows.get quarter).foldr (fun program total =>
        ((program.scale (⟨0, -1⟩ : Canonical)).model stage).integralSample + total) 0 := by
  dsimp only [rowGeometries]
  rewrite [DependentVector.ofFn_get, RefinementProgram.geometricSum_sample,
    circleRows_original, sourceRows_original]
  dsimp only [List.foldr_cons, List.foldr_nil]
  rewrite [circleAt_original, circleAt_original, circleAt_original]
  rfl

/-- Original nonlinear-window admissions compare the actual outward cap source with the same saved circle row.

The three retained singleton models supply the original finite primitive
estimates. Their true restoring endpoints telescope; no source value,
period, winding or desired curvature balance is a hypothesis.
-/
public theorem row_error (quarter : Quadrant) (stage : Nat) :
    Norm.Basic.normSq ((capFamily stage).rightSource.integralSample -
      (rowGeometries.get quarter).sample stage) ≤
        quarterRadius (Cap.Boundary.quarterScale (sourceRows.get quarter)) stage := by
  let boundary := capFamily stage
  let primitive := DensePrimitive.ofPolynomial
    (Cell.Primitive.displacedPolynomial boundary.rightSource.model) Cell.Primitive.unitBox
  have one (slot : Fin 3) :
      Norm.Basic.normSq
        (primitive.value.eval ((Circle.Parameter.restore (Windows.windows slot).1).eval
          (Cast.Path.ofCoordinate (Windows.windows slot).2)) -
          primitive.value.eval ((Circle.Parameter.restore (Windows.windows slot).1).eval
            (Cast.Path.ofCoordinate 0)) -
          (((Windows.original quarter slot).scale (⟨0, -1⟩ : Canonical)).model stage).integralSample) ≤
        quarterRadius (4 * (64 + (Windows.original quarter slot).errorScale)) stage := by
    obtain ⟨cell, model⟩ := Windows.singleton quarter slot stage
    exact Cap.Boundary.restored_program_error_le stage boundary _ rfl
      (Windows.window_bounds slot).1 (Windows.window_bounds slot).2.1
      (Windows.window_bounds slot).2.2.1 (Windows.window_bounds slot).2.2.2.1
      (Windows.window_bounds slot).2.2.2.2 (base := Sector.base quarter) (Boundaries.base_nonzero quarter)
      (canonicalDifferentials quarter) _ (Windows.original_admitted quarter slot) cell model primitive
  have errors : List.Forall₂ (fun program (window : Rational × Rational) =>
      Norm.Basic.normSq
        (primitive.value.eval ((Circle.Parameter.restore window.1).eval (Cast.Path.ofCoordinate window.2)) -
          primitive.value.eval ((Circle.Parameter.restore window.1).eval (Cast.Path.ofCoordinate 0)) -
          ((program.scale (⟨0, -1⟩ : Canonical)).model stage).integralSample) ≤
        quarterRadius (4 * (64 + program.errorScale)) stage)
      (sourceRows.get quarter) [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] := by
    rewrite [sourceRows_original]
    exact .cons (one 0) (.cons (one 1) (.cons (one 2) .nil))
  have estimate := Cap.Boundary.sum_program_errors stage (fun window =>
    primitive.value.eval ((Circle.Parameter.restore window.1).eval (Cast.Path.ofCoordinate window.2)) -
      primitive.value.eval ((Circle.Parameter.restore window.1).eval (Cast.Path.ofCoordinate 0))) errors
  rewrite [Cap.Boundary.quarter_endpoints] at estimate
  change Norm.Basic.normSq
    ((DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial boundary.rightSource.model)
      Cell.Primitive.unitBox).value.eval 1 -
      (DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial boundary.rightSource.model)
        Cell.Primitive.unitBox).value.eval 0 - _) ≤ _ at estimate
  rewrite [Cell.Primitive.displacedPrimitive_increment,
    Segment.Basic.PolynomialSegment.model_integralSample] at estimate
  rewrite [row_samples]
  exact estimate

/-- Retain each actual triangle-plus-cap geometric sum once, with both original programme owners. -/
public def pairedGeometries := DependentVector.ofFn fun quarter : Quadrant =>
  (trianglePrograms.get quarter).geometric.add capProgram.geometric

/-- Actual signed chord cancellation gives the saved paired geometry its original outward sample. -/
public theorem paired_samples (quarter : Quadrant) (stage : Nat) :
    (pairedGeometries.get quarter).sample stage = (capFamily stage).rightSource.integralSample := by
  dsimp only [pairedGeometries]
  rewrite [DependentVector.ofFn_get, triangle_program_original, capProgram_original quarter]
  exact Dissection.Boundary.programOfFamily_geometric_sample_eq_outer
    (preparations.get quarter) (triangle_original quarter) (cap_original quarter)
    (trianglePartials.get quarter) (capPartials.get quarter) (triangleFamilies.get quarter) capFamily stage

/-- Cache each original three-programme comparison payment once before requested-scale controller calls. -/
public def rowScales := DependentVector.ofFn fun quarter : Quadrant =>
  Cap.Boundary.quarterScale (sourceRows.get quarter)

/-- Each retained payment reads precisely the original source-dependent finite squared-sum scale. -/
public theorem rowScales_original (quarter : Quadrant) : rowScales.get quarter =
    Cap.Boundary.quarterScale (sourceRows.get quarter) := DependentVector.ofFn_get _ quarter

/-- The retained paired curvature geometry approaches its original saved chronological circle-source row. -/
public def rowComparisons := DependentVector.ofFn fun quarter : Quadrant =>
  Comparison.geometricNamed_equivalent_of_samples_close
    (pairedGeometries.get quarter) (rowGeometries.get quarter)
    (rowScales.get quarter)
    (by rewrite [rowScales_original]; exact Cap.Boundary.quarterScale_nonnegative (sourceRows.get quarter)) (by
      intro stage
      rewrite [paired_samples, rowScales_original]
      exact row_error quarter stage)

/-- Retain each actual triangle-plus-cap output sum once beside its same paired geometric cache. -/
public def pairedOutputs := DependentVector.ofFn fun quarter : Quadrant =>
  CoherentNamed.add (trianglePrograms.get quarter).output capProgram.output

/-- The saved paired head retains the full original output addition of both actual curvature programmes. -/
public theorem pairedOutputs_original (quarter : Quadrant) : pairedOutputs.get quarter =
    CoherentNamed.add (trianglePrograms.get quarter).output capProgram.output :=
  DependentVector.ofFn_get _ quarter

/-- Retain the actual chronological three-programme circle output in each original quarter. -/
public def rowOutputs := DependentVector.ofFn fun quarter : Quadrant =>
  RefinementProgram.outputSum (circleRows.get quarter)

/-- Each saved row output has its same retained original programme fold. -/
public theorem rowOutputs_original (quarter : Quadrant) : rowOutputs.get quarter =
    RefinementProgram.outputSum (circleRows.get quarter) := DependentVector.ofFn_get _ quarter

/-- Original dissection cancellation reads the saved paired output through its same retained paired geometry. -/
public def pairedMeanings := DependentVector.ofFn fun quarter : Quadrant =>
  show Equivalence.NamedEquivalent (pairedOutputs.get quarter).name
      (PeriodMatrix.geometricNamed (pairedGeometries.get quarter)).name from by
    rewrite [pairedOutputs_original]
    exact Dissection.Boundary.programOfFamily_output_equivalent
      (preparations.get quarter) (triangle_original quarter) (cap_original quarter)
      (trianglePartials.get quarter) (capPartials.get quarter) (triangleFamilies.get quarter) capFamily
      (trianglePrograms.get quarter) capProgram (triangle_program_original quarter) (capProgram_original quarter)
      (pairedGeometries.get quarter) (paired_samples quarter)

/-- The same three old programme heads supply the saved row's original output-to-geometric controller. -/
public def rowMeanings := DependentVector.ofFn fun quarter : Quadrant =>
  RefinementProgram.outputSum_equivalent_geometricSum_ofOutputs (circleRows.get quarter)
    (rowOutputs.get quarter) (rowGeometries.get quarter) (rowOutputs_original quarter)
    (DependentVector.ofFn_get _ quarter)

/-- The actual paired curvature outputs compare with their same three retained circle-source outputs.

Original geometric dissection, nonlinear restoring admissions and the two
saved output-to-model readings are composed. Both whole outputs and their
original programmes remain distinct; no period or global curvature value
is assigned by the comparison.
-/
public def sourceComparisons := DependentVector.ofFn fun quarter : Quadrant =>
  (pairedMeanings.get quarter).trans
    ((rowComparisons.get quarter).trans (rowMeanings.get quarter).symm)

/-- Each retained controller relates precisely the two saved complete output heads on that actual quarter. -/
private def source_meaning (quarter : Quadrant) :
    Equivalence.NamedEquivalent (pairedOutputs.get quarter).name (rowOutputs.get quarter).name :=
  sourceComparisons.get quarter

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Sewing

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Sewing.Whole

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Riemann.Periods
open QuotientTrace

/-- The original four source quarters are read in their increasing chronological order. -/
private def quarters : List Quadrant := [0, 1, 2, 3]

/-- The four saved three-cell rows recover the original twelve programme occurrences in exactly their old order. -/
private theorem bank_order :
    circleRows.get 0 ++ circleRows.get 1 ++ circleRows.get 2 ++ circleRows.get 3 = circlePrograms := by
  have saved := Transition.Source.Occurrences.programs_readback circlePrograms circle_length
  have positions : Transition.Source.Occurrences.indices =
      [Windows.index 0 0, Windows.index 0 1, Windows.index 0 2,
        Windows.index 1 0, Windows.index 1 1, Windows.index 1 2,
        Windows.index 2 0, Windows.index 2 1, Windows.index 2 2,
        Windows.index 3 0, Windows.index 3 1, Windows.index 3 2] := by decide
  rewrite [positions] at saved
  rewrite [circleRows_original, circleRows_original, circleRows_original, circleRows_original]
  exact saved

/-- Retain the whole output of the actual paired triangle/cap programmes in the same four-quarter order. -/
private def pairedWhole := Sum.sumList (quarters.map fun quarter => pairedOutputs.get quarter)

/-- Retain the missing ordered geometric fold of the same four saved circle rows. -/
private def rowWhole := Sum.geometricList (quarters.map fun quarter => rowGeometries.get quarter)

/-- The ordered row geometry reads the same original twelve-programme whole circle samples. -/
private theorem whole_samples (stage : Nat) : rowWhole.sample stage = circleView.sample stage := by
  have each (quarter : Quadrant) : (rowGeometries.get quarter).sample stage =
      (RefinementProgram.geometricSum (circleRows.get quarter)).sample stage :=
    congrArg (fun geometric : GeometricApproximation => geometric.sample stage)
      (DependentVector.ofFn_get (fun quarter => RefinementProgram.geometricSum (circleRows.get quarter)) quarter)
  change rowWhole.sample stage = (RefinementProgram.geometricSum circlePrograms).sample stage
  rewrite [← bank_order, RefinementProgram.geometricSum_append_sample,
    RefinementProgram.geometricSum_append_sample, RefinementProgram.geometricSum_append_sample]
  dsimp only [rowWhole]
  rewrite [Sum.geometricList_sample]
  change Purelib.Data.Gaussian.Norm.Sum.Basic.gaussianSum
    [(rowGeometries.get 0).sample stage, (rowGeometries.get 1).sample stage,
      (rowGeometries.get 2).sample stage, (rowGeometries.get 3).sample stage] = _
  dsimp only [Purelib.Data.Gaussian.Norm.Sum.Basic.gaussianSum]
  rewrite [each 0, each 1, each 2, each 3]
  ring1

/-- Retain each actual paired-output controller through its saved circle-row output and geometric reading. -/
private def rowReadings := DependentVector.ofFn fun quarter : Quadrant =>
  (sourceComparisons.get quarter).trans (rowMeanings.get quarter)

/-- The existing original observed fold adopts the saved four-quarter output and geometric wholes. -/
private def paired_reading := Sum.equivalent_geometric_ofHeadComparisons
  (fun quarter : Quadrant => pairedOutputs.get quarter) (fun quarter => rowGeometries.get quarter)
  (fun quarter => rowReadings.get quarter) quarters pairedWhole rowWhole rfl rfl

/-- Original sample identity compares the ordered row geometry to the same old whole-circle geometry. -/
private def circle_geometry : Equivalence.NamedEquivalent
    (PeriodMatrix.geometricNamed rowWhole).name (PeriodMatrix.geometricNamed circleView).name :=
  Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      rowWhole.toApproximation circleView.toApproximation whole_samples)

/-- Adopt the original saved circle output and its original saved geometric fold without rebuilding either whole. -/
private def circle_reading := RefinementProgram.outputSum_equivalent_geometricSum_ofOutputs
  circlePrograms circle circleView rfl rfl

/-- The chronological sum of actual paired curvature outputs has the same original twelve-cell circle-source reading.

The original per-quarter controllers, exact finite occurrence order and
both retained whole model/output folds supply this comparison. The source
relation is derived before any period, scanner count or Euler consequence.
-/
private def source_meaning : Equivalence.NamedEquivalent pairedWhole.name circle.name :=
  paired_reading.trans (circle_geometry.trans circle_reading.symm)

/-- Retain the genuine original minus-two source comparison once for both old physical/frame programme banks. -/
private def negative_source_meaning :=
  Multiple.intMultiple_respects circle pairedWhole source_meaning.symm (-2)

/-- The same saved physical frame source keeps its actual minus-two programme factor against the paired whole.

Only the original source-programme scaling comparison and the newly
proved complete circle reading are composed. This does not identify
those two chart occurrences with a geometric sphere coverage theorem.
-/
private def frame_source_meaning : Equivalence.NamedEquivalent physical.name
    (Multiple.intMultiple (-2) pairedWhole).name :=
  physical_period.trans negative_source_meaning

/-- The original quotient-frame programme fold has the same actual negative paired-curvature source reading.

The same retained quotient source comparison is composed with the cached
circle-to-paired-source operation. Its independent scanners, anchors,
phase conventions and full source residual remain unchanged.
-/
private def quotient_source_meaning : Equivalence.NamedEquivalent quotientOutput.name
    (Multiple.intMultiple (-2) pairedWhole).name :=
  QuotientTrace.quotient_period.trans negative_source_meaning

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Sewing.Whole

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Faces

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Topology.Surface.Triangulation
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The original chart/face/inverse witness reads the same retained map back to its ambient point. -/
private theorem cover_map_position {ambient : Vector3 Rational}
    (covered : Cells.Dissection.Cover boundaries ambient) :
    Cells.position covered.2.face
      (Dissection.Parameters.mapPoint covered.2.2 (triangleMaps.get (Cells.quadrant covered.2.face))
        (capMaps (Cells.quadrant covered.2.face))) = ambient :=
  covered.2.map_position (preparations.get (Cells.quadrant covered.2.face))
    (triangle_original (Cells.quadrant covered.2.face)) (cap_original (Cells.quadrant covered.2.face))

/-- Every original selected face keeps the true induced metric of its own primary or opposite chart tangent pair. -/
public theorem face_metric (face : Fin 8) (point : Point Rational) :
    metric.formAt point = Purelib.Geometry.Space.Face.Chart.gram
      (Cells.tangent face point 0) (Cells.tangent face point 1) := Cells.metric_induced face point

/-- Adopt the three old formal boundary derivatives in one typed quarter spine without rebuilding them. -/
@[expose] public def boundaryDifferentials : DependentVector (fun quarter : Quadrant =>
    DependentVector (fun side : Fin 3 => Differential (boundaries.curve quarter side))) :=
  .ofFn fun quarter =>
    let radial := Corners.radials.get quarter
    .cons radial.1 (.cons (preparations.get quarter).differential (.cons radial.2 .nil))

/-- Each typed boundary spine retains its complete original radial/arc/radial differential tuple. -/
public theorem boundaryDifferentials_original (quarter : Quadrant) : boundaryDifferentials.get quarter =
    .cons (Corners.radials.get quarter).1
      (.cons (preparations.get quarter).differential (.cons (Corners.radials.get quarter).2 .nil)) :=
  DependentVector.ofFn_get _ quarter

/-- Read the same complete original formal derivative at its actual face-corner occurrence. -/
@[expose] public def faceDifferential (corner : Corner Octahedron.owner) :
    Differential (Cells.boundaryCurve boundaries corner) :=
  (boundaryDifferentials.get (Cells.quadrant corner.face)).get corner.position

/-- Each actual arc occurrence reads the same old retained preparation differential. -/
public theorem arc_differential (face : Fin 8) : faceDifferential ⟨face, 1⟩ =
    (preparations.get (Cells.quadrant face)).differential := by
  dsimp only [faceDifferential]
  rewrite [boundaryDifferentials_original]
  rfl

/-- Read the genuine physical connection coefficient on the same retained original boundary point and formal tangent. -/
@[expose] public def connectionValue (corner : Corner Octahedron.owner) (time : Rational) : Rational :=
  let tangent := (faceDifferential corner).tangent time
  RationalForm.value scaled.forms (Cells.boundaryPoint boundaries corner time) ⟨tangent.re, tangent.im⟩

/-- Both actual radial occurrences have zero physical connection coefficient, including at their chart centers. -/
public theorem radial_zero (corner : Corner Octahedron.owner) (radial : corner.position.val ≠ 1)
    (time : Rational) : connectionValue corner time = 0 := by
  have actual := connection_primitive (Cells.boundaryPoint boundaries corner time)
    ⟨((faceDifferential corner).tangent time).re, ((faceDifferential corner).tangent time).im⟩
  change connectionValue corner time = -(Cells.Primitive.value boundaries corner (faceDifferential corner) time)
    at actual
  rewrite [Cells.Primitive.radial_value boundaries corner radial] at actual
  exact actual.trans (by decide)

/-- Each actual oriented curved-face arc reads the same negative circle kernel from its true formal tangent bank. -/
public theorem arc_value (face : Fin 8) (time : Rational) : connectionValue ⟨face, 1⟩ time =
    -(2 / (1 + time ^ 2)) := by
  dsimp only [connectionValue]
  rewrite [arc_differential]
  have actual := connection_primitive
    (Radial.arcPoint (preparations.get (Cells.quadrant face)) time)
    (Radial.arcTangent (preparations.get (Cells.quadrant face)) time)
  rewrite [Radial.outer_kernel, Circle.kernel_eval, Radial.arcPoint_eq] at actual
  exact actual

/-- The signed equatorial source term keeps the original nonlinear reversal's actual once-retained formal derivative. -/
@[expose] public def reversalFactor (time : Rational) : Rational :=
  (Reference.Reversal.parameterDerivative.eval (⟨time, 0⟩ : Canonical)).re

/-- Actual paired equatorial face occurrences give the original physical frame coefficient with its genuine sign.

The original primary and reflected opposite chart arcs meet under the
nonlinear quarter reversal. Its actual formal parameter derivative, rather
than an affine reversal, supplies the signed boundary-source difference.
The remaining coefficient is the same retained frame trace's turning.
-/
public theorem equatorial_source (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    Cells.boundaryPosition boundaries ⟨Cells.primaryFace quarter, 1⟩ time =
        Cells.boundaryPosition boundaries ⟨Cells.oppositeFace (Quadrant.reflected quarter), 1⟩
          (Circle.reverseQuarter time) ∧
      connectionValue ⟨Cells.primaryFace quarter, 1⟩ time - reversalFactor time *
          connectionValue ⟨Cells.oppositeFace (Quadrant.reflected quarter), 1⟩ (Circle.reverseQuarter time) =
        Turn.Path.turning
          (edges.get quarter).val (partials.get quarter).val 1 time := by
  constructor
  · exact Cells.equatorial_seam boundaries quarter time lower upper
  · rewrite [arc_value, arc_value, FramePath.turning_kernel]
    dsimp only [reversalFactor]
    rewrite [Reference.Reversal.tangent time lower]
    have signedProduct (x y z : Rational) : -x - y * -z = -x + z * y := by ring1
    have combine (inverse : Rational) : -(2 * inverse) + -2 * inverse = -2 * (2 * inverse) := by ring1
    change -(2 / (1 + time ^ 2)) - (-2 / (1 + time) ^ 2) *
      -(2 / (1 + (Circle.reverseQuarter time) ^ 2)) = -2 * (2 / (1 + time ^ 2))
    rw [signedProduct, Reference.Reversal.generator time lower]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    exact combine _

/-- The original radial incidence pairs its same full ambient curves and their actual zero physical source terms. -/
private theorem radial_source (cell : Fin Octahedron.owner.internalEdges.length)
    (radial : (Cells.seamCorner cell false).position.val ≠ 1) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    Cells.boundaryPosition boundaries (Cells.seamCorner cell false) time =
        Cells.boundaryPosition boundaries (Cells.seamCorner cell true) (Cells.seamParameter cell time) ∧
      connectionValue (Cells.seamCorner cell false) time - (-1) *
        connectionValue (Cells.seamCorner cell true) (Cells.seamParameter cell time) = 0 := by
  constructor
  · exact Cells.seam boundaries cell time lower upper
  · rewrite [radial_zero _ radial, radial_zero _ (Cells.Primitive.seam_radial cell radial)]
    decide

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Faces

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Surface

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Riemann.Periods
open Purelib.Topology.Surface.Triangulation
open Sewing

/-- Read all original eight bounded chart-face occurrences in their retained surface order. -/
public def faces : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

/-- Read each face's same previously saved paired triangle/cap whole output head. -/
public def faceHead (face : Fin 8) : CoherentNamed := pairedOutputs.get (Cells.quadrant face)

/-- The original face head reads its cached positive triangle and cap output pair. -/
public theorem faceHead_eq (face : Fin 8) : faceHead face = pairedOutputs.get (Cells.quadrant face) := by
  unfold faceHead
  rfl

/-- Read the genuine paired curvature-model geometry at that same original face/quadrant occurrence. -/
private def faceView (face : Fin 8) : GeometricApproximation := pairedGeometries.get (Cells.quadrant face)

/-- The actual eight-face triangle occurrences keep their original curvature programmes and signed Jacobians. -/
private theorem face_triangle (face : Fin 8) : PolynomialBoundary.Family.Integrates
    (triangleFamilies.get (Cells.quadrant face))
    (fun point => scaled.curvatureCoefficient.eval
      (Point.environment ((triangleMaps.get (Cells.quadrant face)).eval ⟨point.re, point.im⟩)) *
        (trianglePartials.get (Cells.quadrant face)).determinant.eval (Point.environment ⟨point.re, point.im⟩))
    64 (trianglePrograms.get (Cells.quadrant face)) := triangle_curvature (Cells.quadrant face)

/-- The actual eight-face cap occurrences keep the same original curvature family, programme and formal map bank. -/
private theorem face_cap (face : Fin 8) : PolynomialBoundary.Family.Integrates capFamily
    (fun point => scaled.curvatureCoefficient.eval
      (Point.environment ((capMaps (Cells.quadrant face)).eval ⟨point.re, point.im⟩)) *
        (capPartials.get (Cells.quadrant face)).determinant.eval (Point.environment ⟨point.re, point.im⟩))
    64 capProgram := cap_curvature (Cells.quadrant face)

/-- Retain the genuinely missing ordered whole of the same sixteen original curvature programme occurrences. -/
public def output := Sum.sumList (faces.map faceHead)

/-- The whole reads the exact original eight bounded face indices in their retained order. -/
public theorem output_eq :
    output = Sum.sumList (List.ofFn faceHead) := by
  unfold output faces
  rfl

/-- Retain the whole geometric fold of those same original paired curvature model caches. -/
private def geometric := Sum.geometricList (faces.map faceView)

/-- The eight-face output reading adopts only the already completed paired-output controllers and whole caches. -/
private def output_reading := Sum.equivalent_geometric_ofHeadComparisons faceHead faceView
  (fun face => pairedMeanings.get (Cells.quadrant face)) faces output geometric rfl rfl

/-- Retain the missing four-quarter curvature model whole beside its same old paired programme-output whole. -/
private def hemisphere := Sum.geometricList (Whole.quarters.map fun quarter => pairedGeometries.get quarter)

/-- The original four-sector paired output keeps its same actual curvature model whole. -/
private def hemisphere_reading := Sum.equivalent_geometric_ofHeadComparisons
  (fun quarter : Quadrant => pairedOutputs.get quarter) (fun quarter => pairedGeometries.get quarter)
  (fun quarter => pairedMeanings.get quarter) Whole.quarters Whole.pairedWhole hemisphere rfl rfl

/-- Retain the genuine two-chart curvature model sum without rebuilding either original hemisphere fold. -/
private def bothHemispheres := hemisphere.add hemisphere

/-- The actual primary/opposite face order reads exactly two copies of the retained four-sector curvature samples. -/
private theorem face_samples (stage : Nat) : geometric.sample stage = bothHemispheres.sample stage := by
  have first := Sum.geometricList_sample (faces.map faceView) stage
  have second := Sum.geometricList_sample
    (Whole.quarters.map fun quarter => pairedGeometries.get quarter) stage
  change geometric.sample stage = hemisphere.sample stage + hemisphere.sample stage
  dsimp only [geometric, hemisphere]
  rewrite [first, second]
  change gaussianSum
      [(pairedGeometries.get 0).sample stage, (pairedGeometries.get 1).sample stage,
        (pairedGeometries.get 2).sample stage, (pairedGeometries.get 3).sample stage,
        (pairedGeometries.get 0).sample stage, (pairedGeometries.get 1).sample stage,
        (pairedGeometries.get 2).sample stage, (pairedGeometries.get 3).sample stage] =
    gaussianSum
      [(pairedGeometries.get 0).sample stage, (pairedGeometries.get 1).sample stage,
        (pairedGeometries.get 2).sample stage, (pairedGeometries.get 3).sample stage] +
    gaussianSum
      [(pairedGeometries.get 0).sample stage, (pairedGeometries.get 1).sample stage,
        (pairedGeometries.get 2).sample stage, (pairedGeometries.get 3).sample stage]
  dsimp only [gaussianSum]
  ring1

/-- Exact actual chart-face model samples compare both retained geometric whole owners. -/
private def face_geometry : NamedEquivalent (PeriodMatrix.geometricNamed geometric).name
    (PeriodMatrix.geometricNamed bothHemispheres).name :=
  Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq geometric.toApproximation
      bothHemispheres.toApproximation face_samples)

/-- Retain the two original single-chart whole output heads in their genuine two-chart source addition. -/
private def bothOutputs := CoherentNamed.add Whole.pairedWhole Whole.pairedWhole

/-- The same two whole curvature-source outputs realize their retained two-chart geometric model sum. -/
private def both_reading := Geometric.Coherent.Comparison.coherentAdd_equivalent_geometricAdd
  Whole.pairedWhole Whole.pairedWhole hemisphere hemisphere hemisphere_reading hemisphere_reading

/-- The ordered eight-face curvature output reads the retained source whole in both genuine charts. -/
private def source_meaning : NamedEquivalent output.name bothOutputs.name :=
  output_reading.trans (face_geometry.trans both_reading.symm)

/-- Retain the original minus-one source operation once before its two actual chart occurrences. -/
private def negative_one := Multiple.intMultiple_neg_one Whole.pairedWhole

/-- Actual finite signed addition reads minus two of the old source whole as its two-chart negative. -/
private def negative_two : NamedEquivalent (Multiple.intMultiple (-2) Whole.pairedWhole).name
    (CoherentNamed.neg bothOutputs).name :=
  (Multiple.intMultiple_add Whole.pairedWhole (-1) (-1)).trans
    ((Congruence.coherentAdd_respects _ _ _ _ negative_one negative_one).trans
      (coherentNeg_add Whole.pairedWhole Whole.pairedWhole))

/-- The actual saved quotient-frame source is the negative of the genuine ordered eight-face curvature output.

The nonlinear chart incidence and physical coefficient signs are retained
by Faces.equatorial_source and Faces.radial_source. The original admitted
frame programme comparison, true sixteen-occurrence order and cached
paired curvature readings derive this whole-source controller.
-/
public def quotient_meaning : NamedEquivalent QuotientTrace.quotientOutput.name (CoherentNamed.neg output).name :=
  Whole.quotient_source_meaning.trans
    (negative_two.trans (coherentNeg_respects bothOutputs output source_meaning.symm))

/-- The old physical correction programme fold has the same genuine negative curvature-source reading. -/
private def physical_meaning : NamedEquivalent physical.name (CoherentNamed.neg output).name :=
  Whole.frame_source_meaning.trans
    (negative_two.trans (coherentNeg_respects bothOutputs output source_meaning.symm))

/-- The independently constructed geometric Euler source and actual ordered curvature programmes have the same output.

Both source owners remain distinct. Their two actual negative readings
meet at the same retained quotient-frame programme head; stateful double
negation derives the positive comparison without exponentiation or a
supplied Euler/count/output equation.
-/
private def euler_meaning : NamedEquivalent output.name Seams.Links.Frame.eulerOutput.name :=
  (coherent_doubleNeg output).trans
    ((coherentNeg_respects (CoherentNamed.neg output) (CoherentNamed.neg Seams.Links.Frame.eulerOutput)
      (quotient_meaning.symm.trans Seams.Links.Frame.frame_euler)).trans
        (coherent_doubleNeg Seams.Links.Frame.eulerOutput).symm)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Surface

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Surface

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Seams.Links.Based.Star.Whole.Actual.Matched

/-- Retain the missing signed eight-face curvature head once in the original source residual. -/
private def negativeOutput := CoherentNamed.neg output

/-- Retain the full old corrected-interior head with its original negative residual sign. -/
public def negativeInterior := CoherentNamed.neg Fold.correctedInterior

/-- The complete curvature residual keeps the actual boundary and every canonical and filled-reference term.

The middle head is the negative of the actual ordered sixteen-programme
curvature output. The final head remains the original canonical whole
minus the ordered period-reference minus corner-reference source whole;
neither the canonical nor the filled correction is set to zero.
-/
private def curvatureResidual := Sum.sumList [Seams.Links.balance.1.1, negativeOutput, negativeInterior]

/-- The saved curvature residual retains its exact original three-head arithmetic word. -/
private theorem curvatureResidual_original : curvatureResidual =
    Sum.sumList [Seams.Links.balance.1.1, negativeOutput, negativeInterior] := rfl

/-- The full original signed source residual adopts the actual derived curvature programme controller.

Both residual heads are retained. Only their middle source occurrence is
compared, using the independently proved quotient-frame to curvature
reading; the boundary and full corrected-interior occurrences keep their
original order and owners.
-/
private def curvature_residual_meaning : NamedEquivalent Fold.residual.name curvatureResidual.name :=
  let zero := CoherentNamed.Coherence.exact 0
  let tail := CoherentNamed.add negativeInterior zero
  let middle := Congruence.coherentAdd_respects QuotientTrace.quotientOutput negativeOutput tail tail
    quotient_meaning (NamedEquivalent.refl _)
  let compared := Congruence.coherentAdd_respects Seams.Links.balance.1.1 Seams.Links.balance.1.1
    (CoherentNamed.add QuotientTrace.quotientOutput tail) (CoherentNamed.add negativeOutput tail)
    (NamedEquivalent.refl _) middle
  let onFirst := Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent head.name
    (Sum.sumList [Seams.Links.balance.1.1, negativeOutput, negativeInterior]).name)
    compared Fold.residual_original.symm
  Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent Fold.residual.name head.name)
    onFirst curvatureResidual_original.symm

/-- The actual original source balance has its full curved-curvature, canonical and filled interpretation. -/
private def source_balance := Fold.source_balance.trans curvature_residual_meaning

/-- The full curvature residual retains the independently computed original source integer and same saved period.

This composes the genuine geometric SourceBalance reader with the actual
curvature programme interpretation. Its integer and period are the old
computed values; no desired output, winding or Euler relation is supplied.
-/
private def residual_reading := source_balance.symm.trans Seams.Links.reading

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Surface

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Pullbacks

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Rational.Box (PolynomialBoundary)

/-- Retain the genuinely missing exact primitive coefficient pairs on the same four original triangle map banks. -/
@[expose] public def triangleCoefficients := DependentVector.ofFn fun quarter : Quadrant =>
  Primitive.Pullback.coefficients (trianglePartials.get quarter)

/-- Each same triangle coefficient pair has its complete original construction and retains both partial occurrences. -/
public theorem triangleCoefficients_original (quarter : Quadrant) : triangleCoefficients.get quarter =
    Primitive.Pullback.coefficients (trianglePartials.get quarter) := DependentVector.ofFn_get _ quarter

/-- Compute the exact primitive coefficient pair for the requested supplied curved cap map. -/
public def capCoefficients (quarter : Quadrant) :=
  Primitive.Pullback.coefficients (capPartials.get quarter)

/-- Each supplied cap coefficient pair keeps the entire same original composition-and-partial cache constructor. -/
public theorem capCoefficients_original (quarter : Quadrant) : capCoefficients quarter =
    Primitive.Pullback.coefficients (capPartials.get quarter) := (rfl)

/-- The actual retained triangle primitive has the exact genuine curvature exterior on its same whole parameter map. -/
private theorem triangle_exterior (quarter : Quadrant) (point : Point Rational) :
    (Primitive.Pullback.exterior (triangleCoefficients.get quarter)).eval (Point.environment point) =
      scaled.curvatureCoefficient.eval (Point.environment ((triangleMaps.get quarter).eval point)) *
        (trianglePartials.get quarter).determinant.eval (Point.environment point) := by
  have defined : (triangleMaps.get quarter).Defined point := by
    rewrite [triangle_original]
    exact Triangle.Radial.Map.defined quarter point
  exact Primitive.Pullback.curvature_exterior_eval scaled (trianglePartials.get quarter)
    (triangleCoefficients.get quarter) (triangleCoefficients_original quarter) point defined
    (values ((triangleMaps.get quarter).eval point)).curvature

/-- The actual retained cap primitive has the same exact curvature exterior, including its collapsed boundary. -/
private theorem cap_exterior (quarter : Quadrant) (point : Point Rational) :
    (Primitive.Pullback.exterior (capCoefficients quarter)).eval (Point.environment point) =
      scaled.curvatureCoefficient.eval (Point.environment ((capMaps quarter).eval point)) *
        (capPartials.get quarter).determinant.eval (Point.environment point) := by
  have defined : (capMaps quarter).Defined point := by
    rewrite [cap_original]
    exact Cap.Map.defined (preparations.get quarter) point
  exact Primitive.Pullback.curvature_exterior_eval scaled (capPartials.get quarter)
    (capCoefficients quarter) (capCoefficients_original quarter) point defined
    (values ((capMaps quarter).eval point)).curvature

/-- The original triangle programme integrates the genuine exact exterior of its retained primitive coefficients.

Every original family, model, sample, request payment and completed output
is retained. The exact curvature exterior theorem supplies the integrand
identity; a source-output or period equivalence does not define it.
-/
private theorem triangle_integrates (quarter : Quadrant) :
    PolynomialBoundary.Family.Integrates (triangleFamilies.get quarter)
      (fun point => (Primitive.Pullback.exterior (triangleCoefficients.get quarter)).eval
        (Point.environment ⟨point.re, point.im⟩)) 64 (trianglePrograms.get quarter) := by
  have original := triangle_curvature quarter
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro stage point inside
  rewrite [triangle_exterior]
  exact original.residual stage point inside

/-- The same shared cap programme integrates its genuine retained exact primitive exterior at each actual quadrant.

The complete original cap programme and family keep their old indices,
head and geometric controllers. The original collapsed-edge convention
remains admitted through its true forward map domain, without an inverse.
-/
private theorem cap_integrates (quarter : Quadrant) : PolynomialBoundary.Family.Integrates capFamily
    (fun point => (Primitive.Pullback.exterior (capCoefficients quarter)).eval
      (Point.environment ⟨point.re, point.im⟩)) 64 capProgram := by
  have original := cap_curvature quarter
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro stage point inside
  rewrite [cap_exterior]
  exact original.residual stage point inside

/-- Every original sphere face adopts its same exact triangle primitive integration certificate in the true chart. -/
private theorem face_triangle (face : Fin 8) :
    PolynomialBoundary.Family.Integrates (triangleFamilies.get (Cells.quadrant face))
      (fun point => (Primitive.Pullback.exterior (triangleCoefficients.get (Cells.quadrant face))).eval
        (Point.environment ⟨point.re, point.im⟩)) 64 (trianglePrograms.get (Cells.quadrant face)) :=
  triangle_integrates (Cells.quadrant face)

/-- Every original sphere face adopts its same exact cap primitive certificate in the independently retained chart. -/
private theorem face_cap (face : Fin 8) : PolynomialBoundary.Family.Integrates capFamily
    (fun point => (Primitive.Pullback.exterior (capCoefficients (Cells.quadrant face))).eval
      (Point.environment ⟨point.re, point.im⟩)) 64 capProgram := cap_integrates (Cells.quadrant face)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Pullbacks

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Surface.Programs

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Geometry.Plane (Quadrant Point)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Sewing
open QuotientTrace

/-- Read the two retained original curvature programme kinds at their same quadrant. -/
@[expose] public def sourceProgram (cell : Quadrant × Fin 2) : CachedProgram :=
  if cell.2.val = 0 then trianglePrograms.get cell.1 else capProgram

/-- Read the same old circle programme at its original chronological quadrant and slot. -/
@[expose] public def targetProgram (cell : Quadrant × Fin 3) : RefinementProgram := circleAt cell.1 cell.2

/-- Retain the original cap output once before the eight repeated source occurrences. -/
public def capHead := capProgram.output

/-- Materialize the missing standalone triangle output references once from their same saved programmes. -/
public def triangleHeads := DependentVector.ofFn fun quarter : Quadrant => (trianglePrograms.get quarter).output

/-- Read only a saved individual original curvature output head. -/
@[expose] public def sourceHead (cell : Quadrant × Fin 2) : CoherentNamed :=
  if cell.2.val = 0 then triangleHeads.get cell.1 else capHead

/-- Each individual source head has its exact same original cached-programme owner. -/
public theorem sourceHead_original (cell : Quadrant × Fin 2) : sourceHead cell = (sourceProgram cell).output := by
  dsimp only [sourceHead, sourceProgram]
  split
  · exact DependentVector.ofFn_get _ cell.1
  · rfl

/-- Retain the missing individual circle head references without rebuilding any original programme. -/
public def circleHeads := DependentVector.ofFn fun quarter : Quadrant =>
  vectorOfFn fun slot : Fin 3 => (circleAt quarter slot).output

/-- Read only the original circle entry's cached productive head. -/
@[expose] public def targetHead (cell : Quadrant × Fin 3) : CoherentNamed := (circleHeads.get cell.1).get cell.2

/-- The cached circle head reads precisely its same original refinement-programme output. -/
public theorem targetHead_original (cell : Quadrant × Fin 3) : targetHead cell = (targetProgram cell).output := by
  dsimp only [targetHead, circleHeads]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Retain the original two-kind source indices in each actual quadrant row. -/
@[expose] public def sourceRows : VectorData (List (Quadrant × Fin 2)) 4 :=
  vectorOfFn fun quarter => [(quarter, 0), (quarter, 1)]

/-- Retain the same original three circle slots in chronological quadrant order. -/
@[expose] public def targetRows : VectorData (List (Quadrant × Fin 3)) 4 :=
  vectorOfFn fun quarter => [(quarter, 0), (quarter, 1), (quarter, 2)]

/-- The source row has its original triangle/cap programme pair. -/
public theorem sourceRows_original (quarter : Quadrant) : (sourceRows quarter).map sourceProgram =
    [trianglePrograms.get quarter, capProgram] := by
  dsimp only [sourceRows]
  rewrite [vectorOfFn_apply]
  rfl

/-- The target row reads the same saved three-programme circle word. -/
public theorem targetRows_original (quarter : Quadrant) :
    (targetRows quarter).map targetProgram = circleRows.get quarter := by
  rewrite [circleRows_original]
  dsimp only [targetRows]
  rewrite [vectorOfFn_apply]
  rfl

/-- Exact pointwise head readbacks transport only the finite word, without running any programme. -/
public theorem headWord {Cell Program : Type} (program : Cell → Program) (output : Program → CoherentNamed)
    (head : Cell → CoherentNamed) (original : ∀ cell, head cell = output (program cell)) :
    ∀ word : List Cell, Sum.sumList (word.map head) = Sum.sumList ((word.map program).map output)
  | [] => rfl
  | cell :: remaining => congrArg₂ CoherentNamed.add (original cell) (headWord program output head original remaining)

/-- Cache each genuinely missing literal two-programme output fold beside the old paired source head. -/
public def sourceOutputs := DependentVector.ofFn fun quarter : Quadrant =>
  Sum.sumList ((sourceRows quarter).map sourceHead)

/-- The literal source word compares with the already retained grouped pair by its actual terminal-zero law. -/
public def pairReadings := DependentVector.ofFn fun quarter : Quadrant =>
  show Equivalence.NamedEquivalent (sourceOutputs.get quarter).name (pairedOutputs.get quarter).name from by
    have first := headWord sourceProgram (fun program => program.output) sourceHead sourceHead_original
      (sourceRows quarter)
    rewrite [sourceRows_original] at first
    have source : sourceOutputs.get quarter = CoherentNamed.add (trianglePrograms.get quarter).output
        (CoherentNamed.add capProgram.output (CoherentNamed.Coherence.exact 0)) :=
      (DependentVector.ofFn_get _ quarter).trans first
    rewrite [source, pairedOutputs_original]
    exact Congruence.coherentAdd_respects _ _ _ _ (Equivalence.NamedEquivalent.refl _)
      (Arithmetic.Add.coherentAdd_zero_right capProgram.output)

/-- Adopt both same-quarter whole heads and the original saved nonlinear source comparison. -/
public def rows := DependentVector.ofFn fun quarter : Quadrant =>
  show Sum.OutputComparison ((sourceRows quarter).map sourceHead) ((targetRows quarter).map targetHead) from
    ⟨sourceOutputs.get quarter, rowOutputs.get quarter,
      ⟨(pairReadings.get quarter).trans (sourceComparisons.get quarter),
        DependentVector.ofFn_get _ quarter, by
          have first := headWord targetProgram (fun program => program.output) targetHead targetHead_original
            (targetRows quarter)
          rewrite [targetRows_original] at first
          exact (rowOutputs_original quarter).trans
            ((RefinementProgram.outputSum_eq_sumList _).trans first.symm)⟩⟩

/-- The public original hemisphere traversal recovers the same twelve old circle occurrences. -/
public theorem circle_word : (Cells.Integral.Surface.hemisphereCells targetRows).map targetProgram =
    circlePrograms := by
  have saved := Whole.bank_order
  rewrite [circleRows_original, circleRows_original, circleRows_original, circleRows_original] at saved
  exact saved

/-- The old complete circle whole is the exact target head fold, with no whole-source replay. -/
public theorem circle_original : circle =
    Sum.sumList ((Cells.Integral.Surface.hemisphereCells targetRows).map targetHead) := by
  have heads := headWord targetProgram (fun program => program.output) targetHead targetHead_original
    (Cells.Integral.Surface.hemisphereCells targetRows)
  rewrite [circle_word] at heads
  exact (RefinementProgram.outputSum_eq_sumList circlePrograms).trans heads.symm

/-- Construct only the missing literal eight-programme hemisphere fold from the same cached individual heads. -/
public def hemisphere := Sum.sumList ((Cells.Integral.Surface.hemisphereCells sourceRows).map sourceHead)

/-- Construct the missing sixteen-programme whole over that same completed hemisphere tail. -/
@[expose] public def output := (Cells.Integral.Surface.hemisphereCells sourceRows).foldr
  (fun cell total => CoherentNamed.add (sourceHead cell) total) hemisphere

/-- The literal sixteen-programme whole retains its exact actual source occurrence word. -/
public theorem output_original : output = Sum.sumList ((Cells.Integral.Surface.cells sourceRows).map sourceHead) :=
  Sum.foldHeads_original sourceHead (Cells.Integral.Surface.hemisphereCells sourceRows) hemisphere rfl
    (Cells.Integral.Surface.hemisphereCells sourceRows)

/-- Construct only the missing doubled-circle whole over the original complete twelve-programme tail. -/
public def doubledCircle := (Cells.Integral.Surface.hemisphereCells targetRows).foldr
  (fun cell total => CoherentNamed.add (targetHead cell) total) circle

/-- Both actual circle occurrences retain their original twelve-source chronological word and old whole operand. -/
public theorem doubledCircle_original : doubledCircle =
    Sum.sumList ((Cells.Integral.Surface.cells targetRows).map targetHead) :=
  Sum.foldHeads_original targetHead (Cells.Integral.Surface.hemisphereCells targetRows) circle circle_original
    (Cells.Integral.Surface.hemisphereCells targetRows)

/-- The public original constructor adopts the same programmes, heads, models, maps and complete circle controller.

The integral certificates come from the actual sphere metric and curvature
values with the same forward signed map Jacobians. The mixed source types
remain independent, and no Euler, count, period or desired balance is an
input to this construction.
-/
public def certified := Cells.Integral.Surface.ofPrograms sourceRows targetRows sourceProgram targetProgram
  sourceHead targetHead sourceHead_original targetHead_original rows hemisphere circle output doubledCircle
  rfl circle_original output_original doubledCircle_original preparations triangleMaps.get capMaps
  triangle_original cap_original trianglePartials.get capPartials.get triangleFamilies.get (fun _ => capFamily)
  trianglePrograms.get (fun _ => capProgram) triangle_program_original capProgram_original sourceRows_original
  scaled values

/-- The complete integral adopter retains the same mixed-owner sixteen/twenty-four programme comparison. -/
private theorem certified_original : certified.val = Cells.Integral.Surface.ofRows sourceRows targetRows
    sourceProgram targetProgram sourceHead targetHead sourceHead_original targetHead_original rows hemisphere circle
    output doubledCircle rfl circle_original output_original doubledCircle_original :=
  Cells.Integral.Surface.ofPrograms_original sourceRows targetRows sourceProgram targetProgram sourceHead targetHead
    sourceHead_original targetHead_original rows hemisphere circle output doubledCircle rfl circle_original
    output_original doubledCircle_original preparations triangleMaps.get capMaps triangle_original cap_original
    trianglePartials.get capPartials.get triangleFamilies.get (fun _ => capFamily) trianglePrograms.get
    (fun _ => capProgram) triangle_program_original capProgram_original sourceRows_original scaled values

/-- Every original face retains its actual triangle programme's true curvature-integral certificate. -/
private theorem triangle_integrates (face : Fin 8) : PolynomialBoundary.Family.Integrates
    (triangleFamilies.get (Cells.quadrant face))
    (fun point => scaled.curvatureCoefficient.eval
      (Point.environment ((triangleMaps.get (Cells.quadrant face)).eval ⟨point.re, point.im⟩)) *
        (trianglePartials.get (Cells.quadrant face)).determinant.eval (Point.environment ⟨point.re, point.im⟩))
    64 (trianglePrograms.get (Cells.quadrant face)) := certified.property.2.1 face

/-- Every original face retains its actual cap programme's true curvature-integral certificate. -/
private theorem cap_integrates (face : Fin 8) : PolynomialBoundary.Family.Integrates capFamily
    (fun point => scaled.curvatureCoefficient.eval
      (Point.environment ((capMaps (Cells.quadrant face)).eval ⟨point.re, point.im⟩)) *
        (capPartials.get (Cells.quadrant face)).determinant.eval (Point.environment ⟨point.re, point.im⟩))
    64 capProgram := certified.property.2.2 face

/-- The complete public adopter retains both actual whole-output operands on this original Sphere bank. -/
private theorem certified_heads : certified.val.1 = output ∧ certified.val.2.1 = doubledCircle := by
  rewrite [certified_original]
  exact Cells.Integral.Surface.ofRows_original sourceRows targetRows sourceProgram targetProgram sourceHead targetHead
    sourceHead_original targetHead_original rows hemisphere circle output doubledCircle rfl circle_original
    output_original doubledCircle_original

/-- The actual sixteen cached curvature programmes read the genuine doubled original circle source word. -/
public def reading : Equivalence.NamedEquivalent output.name doubledCircle.name := by
  let first : CoherentNamed := certified.val.1
  let last : CoherentNamed := certified.val.2.1
  let retained : Equivalence.NamedEquivalent first.name last.name := certified.val.2.2.val
  let start := Eq.ndrec (motive := fun value : CoherentNamed =>
    Equivalence.NamedEquivalent value.name last.name) retained certified_heads.1
  exact Eq.ndrec (motive := fun value : CoherentNamed =>
    Equivalence.NamedEquivalent output.name value.name) start certified_heads.2

/-- The supplied doubled target fold reads two occurrences of the same old complete circle whole. -/
public def doubled_circle_reading : Equivalence.NamedEquivalent doubledCircle.name
    (CoherentNamed.add circle circle).name :=
  Sum.append_ofObservations targetHead (Cells.Integral.Surface.hemisphereCells targetRows)
    (Cells.Integral.Surface.hemisphereCells targetRows) circle circle doubledCircle
    circle_original circle_original doubledCircle_original

/-- Retain the singleton row folds needed to compare the old grouped face heads with the literal source word. -/
private def singlePairedOutputs := DependentVector.ofFn fun quarter : Quadrant =>
  CoherentNamed.add (pairedOutputs.get quarter) (CoherentNamed.Coherence.exact 0)

/-- The singleton group and the literal two-programme source word are compared by their genuine zero-tail laws. -/
private def normalizations := DependentVector.ofFn fun quarter : Quadrant =>
  show Equivalence.NamedEquivalent (singlePairedOutputs.get quarter).name (sourceOutputs.get quarter).name from by
    dsimp only [singlePairedOutputs]
    rewrite [DependentVector.ofFn_get]
    exact (Arithmetic.Add.coherentAdd_zero_right (pairedOutputs.get quarter)).trans
      (pairReadings.get quarter).symm

/-- Read each original grouped face head by its retained quadrant cache. -/
private def groupHead (quarter : Quadrant) : CoherentNamed := pairedOutputs.get quarter

/-- Retain the original singleton quadrant rows before the same eight chart-face occurrences. -/
@[expose] public def groupRows : VectorData (List Quadrant) 4 := vectorOfFn fun quarter => [quarter]

/-- The actual singleton and two-programme rows retain their complete independent source-head folds. -/
private def groupComparisons := DependentVector.ofFn fun quarter : Quadrant =>
  show Sum.OutputComparison ((groupRows quarter).map groupHead) ((sourceRows quarter).map sourceHead) from
    ⟨singlePairedOutputs.get quarter, sourceOutputs.get quarter, ⟨normalizations.get quarter, by
      dsimp only [groupRows]
      rewrite [vectorOfFn_apply]
      exact DependentVector.ofFn_get _ quarter, DependentVector.ofFn_get _ quarter⟩⟩

/-- Both original chart hemispheres retain their actual chronological quadrant occurrences. -/
@[expose] public def occurrences : List Quadrant := [0, 1, 2, 3, 0, 1, 2, 3]

/-- The old grouped whole is exactly the original eight-face singleton traversal. -/
private theorem grouped_original : Surface.output = Sum.sumList
    ((occurrences.flatMap fun quarter => groupRows quarter).map groupHead) := by
  rfl

/-- The literal programme whole has the same actual eight-face source occurrence order. -/
private theorem word_original : output = Sum.sumList
    ((occurrences.flatMap fun quarter => sourceRows quarter).map sourceHead) := by
  have original := output_original
  rewrite [Cells.Integral.Surface.cells_faces] at original
  exact original

/-- Adopt both saved complete wholes to compare the grouped face head with the literal sixteen-programme output. -/
private def grouped := Sum.flatMap_ofObservations groupRows sourceRows groupHead sourceHead groupComparisons
  occurrences Surface.output output grouped_original word_original

/-- The grouped and literal whole owners remain separate and have their actual finite source comparison. -/
public def grouped_reading : Equivalence.NamedEquivalent Surface.output.name output.name := by
  have retained := grouped.2.2.val
  have heads := Sum.flatMap_ofObservations_original groupRows sourceRows groupHead sourceHead groupComparisons
    occurrences Surface.output output grouped_original word_original
  have first : grouped.1 = Surface.output := heads.1
  have last : grouped.2.1 = output := heads.2
  let start := Eq.ndrec (motive := fun value : CoherentNamed =>
    Equivalence.NamedEquivalent value.name grouped.2.1.name) retained first
  exact Eq.ndrec (motive := fun value : CoherentNamed =>
    Equivalence.NamedEquivalent Surface.output.name value.name) start last

/-- The grouped curvature whole reads the doubled circle through the actual mixed-programme construction. -/
private def circle_reading : Equivalence.NamedEquivalent Surface.output.name (CoherentNamed.add circle circle).name :=
  grouped_reading.trans (reading.trans doubled_circle_reading)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Surface.Programs

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Surface.Programs.Period

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical
open QuotientTrace.Sources.Radial.Realized.Canonical

/-- Adopt the original admitted kernel programme without replaying its source factory. -/
@[expose] public def kernel := Circle.Source.program

/-- Retain the one missing kernel output reference before its four original period occurrences. -/
public def kernelHead := kernel.output

/-- The four kernel occurrences share that same original programme pointer. -/
public def kernels := [kernel, kernel, kernel, kernel]

/-- Each original kernel occurrence reads the same one retained output head. -/
public def kernelHeads := vectorOfFn fun _ : Fin kernels.length => kernelHead

/-- All four saved kernel observations retain their exact original programme parents. -/
public theorem kernelHeads_original (index : Fin kernels.length) :
    kernelHeads index = (kernels[index.val]'index.isLt).output := by
  rewrite [show kernelHeads index = kernelHead from vectorOfFn_apply _ index]
  rcases index with ⟨index, bound⟩
  cases index with
  | zero => rfl
  | succ first =>
    cases first with
    | zero => rfl
    | succ second =>
      cases second with
      | zero => rfl
      | succ third =>
        cases third with
        | zero => rfl
        | succ fourth => exact (Nat.not_lt_zero fourth (Nat.lt_of_succ_lt_succ
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound))))).elim

/-- Complete only the missing four-kernel whole fold using the one retained programme output. -/
public def kernelOutput := Sum.sumList [kernelHead, kernelHead, kernelHead, kernelHead]

/-- The retained kernel whole has its exact original four-programme word. -/
public theorem kernelOutput_original : kernelOutput = RefinementProgram.outputSum kernels := by rfl

/-- Retain the missing finite model fold of the same four kernel occurrences. -/
public def kernelGeometric := RefinementProgram.geometricSum kernels

/-- Read the within-quarter original slot of a retained twelve-cell occurrence. -/
public def slot (index : Occurrences.Occurrence) : Fin 3 :=
  ⟨index.val % 3, Nat.mod_lt _ (by decide)⟩

/-- The original quadrant and the same within-quarter slot recover the retained occurrence. -/
private theorem index_original (index : Occurrences.Occurrence) :
    QuotientTrace.Windows.index (Occurrences.quadrant index) (slot index) = index := by
  have all : ∀ index : Occurrences.Occurrence,
      QuotientTrace.Windows.index (Occurrences.quadrant index) (slot index) = index := by decide
  exact all index

/-- Retain only the missing length-indexed view of the same old twelve individual circle heads.

Each entry decodes its original bounded quadrant and slot once, then reads
that exact retained head. The small index arithmetic is new; no programme
output, source, preparation or observer is reconstructed by this callback.
-/
public def observations := vectorOfFn fun index : Fin circlePrograms.length =>
  let bound : index.val < 12 := Eq.ndrec (motive := fun length => index.val < length) index.isLt Sewing.circle_length
  let actual : Occurrences.Occurrence := ⟨index.val, bound⟩
  targetHead (Occurrences.quadrant actual, slot actual)

/-- The saved twelve-position head view retains each same original chronological programme parent. -/
public theorem observations_original (index : Fin circlePrograms.length) :
    observations index = (circlePrograms[index.val]'index.isLt).output := by
  have bound : index.val < 12 := Eq.ndrec (motive := fun length => index.val < length) index.isLt Sewing.circle_length
  let actual : Occurrences.Occurrence := ⟨index.val, bound⟩
  have same : observations index =
      targetHead (Occurrences.quadrant actual, slot actual) := vectorOfFn_apply _ index
  have program : targetProgram (Occurrences.quadrant actual, slot actual) =
      circlePrograms[index.val]'index.isLt := by
    change Occurrences.programAt circlePrograms Sewing.circle_length
      (QuotientTrace.Windows.index (Occurrences.quadrant actual) (slot actual)) = _
    rewrite [index_original]
    rfl
  exact same.trans ((targetHead_original _).trans (congrArg RefinementProgram.output program))

/-- The existing canonical head bank retains each same original diamond programme. -/
public theorem canonicalHeads_original (index : Quadrant) : canonicalHeads index =
    (canonical.programs index).output := vectorOfFn_apply _ index

/-- The same original circle whole retains its exact unit-loop source factory. -/
public theorem programs_original : circlePrograms = (Circle.Logarithm.unitLoop seed).2.programs.map
    (fun program => program.scale (⟨0, -1⟩ : Purelib.Data.Gaussian.Basic.Canonical)) := rfl

/-- The genuine circle-to-diamond constructor adopts both complete old outputs and all original preparations.

The independent original kernel admission and genuine nonlinear window
source comparisons derive the period identification. The canonical source,
its heads/whole, all twelve circle heads/whole and the original differential
banks remain actual supplied caches; no count or period relation is assumed.
-/
public def comparison := Circle.Logarithm.unitLoop_diamond_compare canonical seed
  (canonicalDifferentials 0) (canonicalDifferentials 1) (canonicalDifferentials 2) (canonicalDifferentials 3)
  kernel Circle.Source.admitted kernels circlePrograms rfl programs_original canonicalHeads kernelHeads observations
  canonicalHeads_original kernelHeads_original observations_original canonicalFolds.1 kernelOutput circle
  kernelGeometric circleView canonicalOutput_original kernelOutput_original rfl rfl rfl

/-- The public period constructor adopts both complete original curvature and canonical observations.

All sixteen cached sources, twenty-four target occurrences and signed
curvature certificates remain those of the previous complete assembly.
The old circle and canonical folds are supplied literally. The independent
original octahedron Euler proof determines the final source multiplicity.
-/
public def normalized := Atlas.Period.ofObservations sourceRows targetRows sourceProgram targetProgram
  sourceHead targetHead sourceHead_original targetHead_original rows hemisphere circle output doubledCircle
  rfl circle_original output_original doubledCircle_original preparations triangleMaps.get capMaps
  triangle_original cap_original trianglePartials.get capPartials.get triangleFamilies.get (fun _ => capFamily)
  trianglePrograms.get (fun _ => capProgram) triangle_program_original capProgram_original sourceRows_original
  scaled values certified rfl canonical seed
  (canonicalDifferentials 0) (canonicalDifferentials 1) (canonicalDifferentials 2) (canonicalDifferentials 3)
  kernel Circle.Source.admitted kernels circlePrograms rfl programs_original circle_word
  canonicalHeads kernelHeads observations canonicalHeads_original kernelHeads_original observations_original
  canonicalFolds.1 kernelOutput kernelGeometric circleView canonicalOutput_original kernelOutput_original
  rfl rfl rfl comparison rfl doubled_circle_reading rfl

/-- The adopted result retains the entire original mixed curvature source observation. -/
private theorem normalized_surface : normalized.1 = certified := normalized.2.2.property.1

/-- The adopted result retains the same independently derived circle/canonical source observation. -/
private theorem normalized_period : normalized.2.1 = comparison := normalized.2.2.property.2.1

/-- The actual sixteen-programme curvature whole reads the independent octahedron Euler number in canonical units. -/
public def source_reading := normalized.2.2.val

/-- The old full eight-face curvature whole has the same independently normalized canonical reading.

The retained grouped-to-literal source comparison preserves the distinct
old whole head and all actual paired source occurrences. Its composition
does not replace the original corrected interior, frame or filling banks.
-/
public def whole_reading := grouped_reading.trans source_reading

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Surface.Programs.Period

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows.Weights.Euler

open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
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
open Purelib.Data.List
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial.Realized.Canonical
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings
open ReferenceHalves.Incidence

/-- The same original east-quarter head supplies the retained common half-period arithmetic. -/
@[expose] public def half := CoherentNamed.add (canonicalHeads 0) (canonicalHeads 0)

/-- The same two stored interval heads retain the original chronological partition fold. -/
private theorem partition_original : ReferenceHalves.Sources.outputs 0 =
    CoherentNamed.add (ReferenceHalves.Sources.heads 0 (halfIndex 0))
      (CoherentNamed.add (ReferenceHalves.Sources.heads 0 (halfIndex 1)) (CoherentNamed.Coherence.exact 0)) := by
  have table := OfFn.Basic.ofFn_congr_size ReferenceHalves.Sources.division_count
    (ReferenceHalves.Sources.heads 0) (fun index : Fin 2 => ReferenceHalves.Sources.heads 0 (halfIndex index))
    (fun first second same => congrArg (ReferenceHalves.Sources.heads 0) (Fin.ext same))
  exact (vectorOfFn_apply _ 0).trans (congrArg Sum.sumList table)

/-- The completed interval FTC identifies the actual two original half heads with their same quarter source. -/
public def halves_quarter : NamedEquivalent
    (CoherentNamed.add (ReferenceHalves.Sources.heads 0 (halfIndex 0))
      (ReferenceHalves.Sources.heads 0 (halfIndex 0))).name (canonicalHeads 0).name := by
  let first := ReferenceHalves.Sources.heads 0 (halfIndex 0)
  let last := ReferenceHalves.Sources.heads 0 (halfIndex 1)
  have both := coherentAdd_respects first first first last (NamedEquivalent.refl _) halves_meaning
  have terminal := coherentAdd_respects first first last
    (CoherentNamed.add last (CoherentNamed.Coherence.exact 0)) (NamedEquivalent.refl _)
    (Add.coherentAdd_zero_right last).symm
  have actual : NamedEquivalent (CoherentNamed.add first (CoherentNamed.add last
      (CoherentNamed.Coherence.exact 0))).name (ReferenceHalves.Sources.outputs 0).name :=
    Eq.ndrec (motive := fun target => NamedEquivalent
      (CoherentNamed.add first (CoherentNamed.add last (CoherentNamed.Coherence.exact 0))).name target.name)
      (NamedEquivalent.refl _) partition_original.symm
  exact both.trans (terminal.trans (actual.trans (ReferenceHalves.Sources.meanings.get 0).symm))

/-- Read the original source selection of one actual face-corner occurrence. -/
@[expose] public def selectedHead (corner : Corner Octahedron.owner) : CoherentNamed :=
  referenceHead (sector (Cells.quadrant corner.face) corner.position) corner.position

/-- Retain the missing twenty-four-entry view of original corner sources before incidence callbacks. -/
public def headBank := vectorOfFn fun index : Fin 24 => selectedHead (Corner.ofCode Octahedron.owner index)

/-- Every later corner request projects the same retained source head from that bounded bank. -/
@[expose] public def heads (corner : Corner Octahedron.owner) : CoherentNamed := headBank corner.code

/-- The stored corner view retains its original occurrence, phase-sector selection and complete head. -/
public theorem heads_selected (corner : Corner Octahedron.owner) : heads corner = selectedHead corner :=
  (vectorOfFn_apply _ corner.code).trans (congrArg selectedHead corner.ofCode_code)

/-- The retained corner head is the output of its same selected original quarter or complementary-half programme. -/
public theorem heads_original (corner : Corner Octahedron.owner) : heads corner =
    (referenceProgram (sector (Cells.quadrant corner.face) corner.position) corner.position).output :=
  (heads_selected corner).trans (referenceHead_original _ _)

/-- The three retained triangle corner sources read the common half-period by their actual formal source controllers. -/
public def faceMeaning (face : Fin 8) : NamedEquivalent
    (CoherentNamed.add (CoherentNamed.add (heads ⟨face, 0⟩) (heads ⟨face, 1⟩))
      (heads ⟨face, 2⟩)).name half.name := by
  have first : NamedEquivalent (heads ⟨face, 0⟩).name (sourceHead 0).name := by
    rewrite [heads_selected]
    exact (source_reference (sector (Cells.quadrant face) 0) 0).symm
  have middle : NamedEquivalent (heads ⟨face, 1⟩).name (sourceHead 1).name := by
    rewrite [heads_selected]
    exact (source_reference (sector (Cells.quadrant face) 1) 1).symm
  have last : NamedEquivalent (heads ⟨face, 2⟩).name (sourceHead 2).name := by
    rewrite [heads_selected]
    exact (source_reference (sector (Cells.quadrant face) 2) 2).symm
  let source := ReferenceHalves.Sources.heads 0 (halfIndex 0)
  have localHeads := coherentAdd_respects
    (CoherentNamed.add (heads ⟨face, 0⟩) (heads ⟨face, 1⟩))
    (CoherentNamed.add (sourceHead 0) (sourceHead 1))
    (heads ⟨face, 2⟩) (sourceHead 2)
    (coherentAdd_respects (heads ⟨face, 0⟩) (sourceHead 0) (heads ⟨face, 1⟩) (sourceHead 1)
      first middle) last
  change NamedEquivalent _ (CoherentNamed.add (canonicalHeads 0) (canonicalHeads 0)).name
  exact localHeads.trans ((Add.coherentAdd_assoc (canonicalHeads 0) source source).trans
    (coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _) halves_quarter))

/-- Twice the same retained half-period reads the original canonical whole in its genuine four-quarter order. -/
@[expose] public def twiceHalf : NamedEquivalent (CoherentNamed.add half half).name canonicalFolds.1.name := by
  let q0 := canonicalHeads 0
  let q1 := canonicalHeads 1
  let q2 := canonicalHeads 2
  let q3 := canonicalHeads 3
  have first := coherentAdd_respects q0 q0 q0 q1 (NamedEquivalent.refl _) (quarterMeanings.get 1)
  have last := coherentAdd_respects q0 q2 q0 q3 (quarterMeanings.get 2) (quarterMeanings.get 3)
  have grouped := coherentAdd_respects (CoherentNamed.add q0 q0) (CoherentNamed.add q0 q1)
    (CoherentNamed.add q0 q0) (CoherentNamed.add q2 q3) first last
  have terminal := coherentAdd_respects q2 q2 q3
    (CoherentNamed.add q3 (CoherentNamed.Coherence.exact 0)) (NamedEquivalent.refl _)
    (Add.coherentAdd_zero_right q3).symm
  have outer := coherentAdd_respects q0 q0 (CoherentNamed.add q1 (CoherentNamed.add q2 q3))
    (CoherentNamed.add q1 (CoherentNamed.add q2 (CoherentNamed.add q3 (CoherentNamed.Coherence.exact 0))))
    (NamedEquivalent.refl _) (coherentAdd_respects q1 q1 (CoherentNamed.add q2 q3)
      (CoherentNamed.add q2 (CoherentNamed.add q3 (CoherentNamed.Coherence.exact 0)))
      (NamedEquivalent.refl _) terminal)
  exact grouped.trans ((Add.coherentAdd_assoc q0 q1 (CoherentNamed.add q2 q3)).trans outer)

/-- Complete the eight genuine local triangle controllers once before any incidence fold callback. -/
public def faces := DependentVector.ofFn faceMeaning

/-- The same original vertex traversal selects its actual retained corner-head occurrences. -/
@[expose] public def vertexWord := enumeration.vertices

/-- The same original face traversal selects its three genuine corner sources in cyclic order. -/
@[expose] public def faceWord := (List.ofFn fun face : Fin 8 => face).flatMap (Corner.faceEnumeration Octahedron.owner)

/-- Retain the genuinely missing arithmetic folds of the same source heads in both original orders. -/
@[expose] public def folds := (Sum.sumList (vertexWord.map heads), Sum.sumList (faceWord.map heads))

/-- Retain the missing canonical geometric head views once in the same original corner-code order. -/
public def viewBank := vectorOfFn fun index : Fin 24 => GeometricApproximation.ofNamed (headBank index).name

/-- A corner request reads only its already retained canonical geometric view. -/
@[expose] public def views (corner : Corner Octahedron.owner) := viewBank corner.code

/-- Each geometric entry is the exact canonical view of its same retained original source head. -/
public theorem views_original (corner : Corner Octahedron.owner) :
    views corner = GeometricApproximation.ofNamed (heads corner).name := vectorOfFn_apply _ corner.code

/-- Both geometric folds follow the same retained vertex and face occurrence orders. -/
@[expose] public def geometries := (Sum.geometricList (vertexWord.map views), Sum.geometricList (faceWord.map views))

/-- Interpret the original signed reference expression using its actual saved canonical corner sources. -/
@[expose] public def output :=
  Expression.sourceReading (realization := realization.bank) half heads
    (Expression.totalContribution (orders := Octahedron.orders))

/-- The true original incidence derives the source Euler charge in the same retained canonical period.

Every local triangle controller comes from its actual full-quarter and
complementary-half source programmes. The original CornerEnumeration and
independent surface incidence derive the Euler multiplicity; no requested
source balance, winding integer or period reading is supplied as a premise.
-/
public def reading := Expression.Source.total_period (realization := realization.bank) half heads canonicalFolds.1
  twiceHalf faces.get enumeration views views_original folds.1 folds.2 geometries.1 geometries.2
  rfl rfl rfl rfl output rfl

/-- The same admitted eight-face curvature whole compares with the actual geometric corner-incidence source.

Both original source inventories retain their separate programme and
geometric owners. Their independently derived common-period readings
supply this operational comparison without a desired source balance or
an equality of their different occurrence words.
-/
public def curvature := Curved.Curvature.Surface.Programs.Period.whole_reading.trans reading.symm

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows.Weights.Euler
