module

import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.Integration.Partition.Affine
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Polynomial.Dense.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.HalfPlane
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Geometry.Rational.Plane.Turn.Path.Branch
import Purelib.Topology.Chain.PathBoundary
import Purelib.RationalFunctions.Multivariate.Basic

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Data.Gaussian.Cast
import Purelib.Integration.Program.Gaussian.Scale

import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Integration.Program.Comparison
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Int.Arithmetic
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Algebra.Quadratic.Pair.Norm
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Period
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Trace
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Winding
public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Phase
public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Trace.Source
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Data.List.Map
import Purelib.Data.Vector.Dependent
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Bounds.Horner
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.List.Minimum
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.Tactic.Ring
public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source.Occurrences
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Bounds
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization.Chain
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Fold
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Coefficients
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources
import Purelib.Polynomial.Dense.Derivative
import Purelib.RationalFunctions.Curve.Canonical.Line.Weights.Program
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.Flatten
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Data.List.Path
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quarter
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Differential
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Plane.Metric.Isometry
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Integration.Partition.Interval.Coverage
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Reversal
import Purelib.RationalFunctions.Ascending.Rational.Substitution
import Purelib.RationalFunctions.Ascending.Rational.Affine
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Cell
import Purelib.RationalFunctions.Curve.Logarithm.Reversal
import Purelib.Geometry.Space.Sphere.Stereographic.Transition
import Purelib.RationalFunctions.Ascending.Rational.Evaluation

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning.Composition

/-!
# FrameSources on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- The retained original curved-sector boundary coefficient bank. -/
@[expose] public def boundaries := Sector.Boundaries.ofQuadrants

/-- The four original quotient derivative banks are computed before their preparations. -/
@[expose] public def differentials := Sector.Boundaries.Differentials.ofCurves boundaries

/-- The original preparations adopt those same retained quotient derivative banks. -/
@[expose] public def preparations := Sector.Boundaries.Preparations.ofDifferentials differentials

/-- The original negative-conjugate-square frame edges are computed once from those preparations. -/
@[expose] public def edges := FramePath.Edges.ofPreparations preparations

/-- Actual dense derivative tables are retained for those same original stored frame edges. -/
@[expose] public def partials := FramePath.Derivatives.ofEdges edges

/-- The original independent frame scans consume those same stored edge tables and original clearance. -/
@[expose] public def comparisons := FramePath.Comparisons.ofEdges edges

/-- The independently computed original crossing count is retained separately from every source model. -/
@[expose] public def winding := comparisons.wholeCrossings

/-- Each original arc tangent is viewed at its equal canonical curve index without rebuilding its caches. -/
@[expose] public def canonicalDifferentials (index : Quadrant) :
    RationalCurve.Differential (Circle.circle (Sector.base index)) :=
  (preparations.get index).differential.cast (boundaries.arc_curve index)

/-- The actual circle source loop begins at the original exact unit branch. -/
@[expose] public def seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1) :=
  Chart.Anchor.Unit.exactOneAnchor

/-- All twelve original source programs are built once in their original continued branch. -/
@[expose] public def loop := Circle.Logarithm.unitLoop seed

/-- The actual ordered program occurrences are read from the same retained original primitive path. -/
@[expose] public def programs := loop.2.programs

/-- Actual real circle source models scale those same stored program occurrences by minus the imaginary unit. -/
@[expose] public def circlePrograms := programs.map (fun program => program.scale ⟨0, -1⟩)

/-- Actual physical frame source models scale the same original occurrences by twice the imaginary unit. -/
@[expose] public def physicalPrograms := programs.map (fun program => program.scale ⟨0, 2⟩)

/-- The actual real-circle source output sum is retained before constructing its original sample view. -/
@[expose] public def circle := RefinementProgram.outputSum circlePrograms

/-- The actual physical-frame source output sum retains its own program occurrences. -/
@[expose] public def physical := RefinementProgram.outputSum physicalPrograms

/-- The actual same-index circle model view retains its original program bank. -/
@[expose] public def circleView := RefinementProgram.geometricSum circlePrograms

/-- The actual same-index physical model view retains its original scaled bank. -/
@[expose] public def physicalView := RefinementProgram.geometricSum physicalPrograms

/-- The original metric expression bank is retained once for the target chart and all its source-point reads. -/
@[expose] public def metricPartials := Field.Expressions.ofMetric metric

/-- The same original first bank determines the actual retained connection expressions. -/
@[expose] public def connectionExpressions := Connection.Expressions.ofPartials metricPartials

/-- The original connection expression bank supplies its actual curvature expressions. -/
@[expose] public def curvatureExpressions := Curvature.Expressions.ofConnection connectionExpressions

/-- The actual target scaled connection retains the same original sphere density and coefficient banks. -/
@[expose] public def scaled := Connection.Scaled.ofCurvature curvatureExpressions densityFactor.factorization

/-- The actual original frame-change coordinate, partial, norm and correction banks are computed once. -/
@[expose] public def change := Connection.Scaled.FrameChange.ofPullback scaled Transition.pullback

/-- An interior point of the first original source cell uses its actual restoring-coordinate expression. -/
@[expose] public def sourceTime : Rational := (0 + (1 / 2) * (1 / 3)) / (1 - 0 * ((1 / 2) * (1 / 3)))

/-- The actual original map caches retain that same original quarter/source point. -/
@[expose] public def mapData :=
  Transition.differential (boundaries.point 0 1 sourceTime) (boundaries.arc_overlap 0 sourceTime)

/-- The actual target metric differential reads the same stored bank at the original map's cached image. -/
@[expose] public def targetData :=
  Field.Differential.ofPoint metricPartials mapData.image (metric_admitted mapData.image)

/-- The same original metric differential supplies its cached Levi–Civita coefficients. -/
@[expose] public def targetConnection := Connection.ofDifferential targetData

/-- The supplied original coordinate frame retains the same metric, axis and density factor. -/
@[expose] public def targetFrame := densityFactor.frame targetData

/-- The original retained twelve-program bank supplies its actual first-index bound. -/
public theorem physical_nonempty : 0 < physicalPrograms.length := by
  have length := Circle.Logarithm.unitLoop_programs_length seed
  rewrite [physicalPrograms, Purelib.Data.List.Map.length_map]
  change 0 < (Circle.Logarithm.unitLoop seed).2.programs.length
  rewrite [length]
  decide

/-- The first actual physical source occurrence is retained with its original list-bound proof. -/
@[expose] public def firstProgram := physicalPrograms[0]'physical_nonempty

/-- The actual first program's whole-cell admission follows from the original retained loop decomposition. -/
public theorem first_admitted :
    FramePath.RestoredAdmission (edges.get 0).val (partials.get 0).val firstProgram 0 (1 / 3) := by
  obtain ⟨first, second, third, fourth, order, firstAdmission, _, _, _⟩ :=
    FramePath.unitLoop_admission edges partials canonicalDifferentials (fun _ => rfl)
      seed loop rfl programs physicalPrograms rfl rfl
  cases firstAdmission with
  | @cons head window tail windows admitted remaining =>
    have transfer (original : List RefinementProgram) (bound : 0 < original.length)
        (same : original = ((head :: tail ++ second) ++ third) ++ fourth) :
        FramePath.RestoredAdmission (edges.get 0).val (partials.get 0).val (original[0]'bound) 0 (1 / 3) := by
      cases same
      exact admitted
    exact transfer physicalPrograms physical_nonempty order

/-- Actual source model samples derive the minus-two operational frame period independently of the scanner. -/
public def physical_period : Equivalence.NamedEquivalent physical.name (intMultiple (-2) circle).name :=
  FramePath.source_period programs physical circle physicalView circleView
    (RefinementProgram.outputSum_equivalent_geometricSum physicalPrograms)
    (RefinementProgram.outputSum_equivalent_geometricSum circlePrograms)
    (RefinementProgram.geometricSum_map_sample programs (fun program => program.scale ⟨0, 2⟩))
    (RefinementProgram.geometricSum_map_sample programs (fun program => program.scale ⟨0, -1⟩))

/-- The separately retained original scan agrees with that actual admitted-source factor. -/
private def scanned_period : Equivalence.NamedEquivalent physical.name (intMultiple winding circle).name :=
  FramePath.scanned_period comparisons winding rfl programs physical circle physicalView circleView
    (RefinementProgram.outputSum_equivalent_geometricSum physicalPrograms)
    (RefinementProgram.outputSum_equivalent_geometricSum circlePrograms)
    (RefinementProgram.geometricSum_map_sample programs (fun program => program.scale ⟨0, 2⟩))
    (RefinementProgram.geometricSum_map_sample programs (fun program => program.scale ⟨0, -1⟩))

namespace QuotientTrace

open Purelib.Geometry.Plane.Metric.Connection.Scaled (FrameChange)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap (FirstDerivatives)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

/-- Retain the actual sphere frame-coordinate formula independently of unused frame derivative fields. -/
@[expose] public def frameCoordinates := FrameChange.coordinateFormula Transition.pullback
  (density.compose (Point.environment Transition.map))

/-- The equatorial coefficients constructed from one original prepared quarter's source map. -/
@[expose] public def quarterForms (index : Quadrant) :=
  let source := (preparations.get index).rationalMap 0
  vectorOfFn (fun direction : Fin 2 => if direction = 0 then
    RationalFunction.mul (RationalFunction.constant 2) source.y
  else RationalFunction.mul (RationalFunction.constant (-2)) source.x)

/-- The compact quarter coefficients read the original frame forms on their genuine domains. -/
public theorem quarterForms_reading (index : Quadrant) (time : Rational)
    (defined : (boundaries.curve index 1).denominatorAt time ≠ 0) (direction : Fin 2)
    (_outer : (change.forms.get direction).Defined
      (Point.environment ((preparations.get index).chartPoint time))) :
    ((quarterForms index).get direction).Defined (Point.environment (⟨time, 0⟩ : Point Rational)) ∧
      ((quarterForms index).get direction).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
        (change.forms.get direction).eval (Point.environment ((preparations.get index).chartPoint time)) := by
  let source := (preparations.get index).rationalMap 0
  let point : Point Rational := ⟨time, 0⟩
  have sourceDefined : source.Defined point := (preparations.get index).rationalMap_defined 0 point defined
  have sourceValue : source.eval point = boundaries.point index 1 time :=
    (preparations.get index).rationalMap_eval 0 point defined
  let mapData := Transition.differential (boundaries.point index 1 time) (boundaries.arc_overlap index time)
  let metricData := Field.Differential.ofPoint metricPartials mapData.image (metric_admitted mapData.image)
  have original := Transition.frame_forms_on_circle mapData (densityFactor.frame metricData)
    (Connection.ofDifferential metricData) change (boundaries.arc_radius index time) direction
  have cases : ∀ direction : Fin 2, direction = 0 ∨ direction = 1 := by decide
  rcases cases direction with rfl | rfl
  · change (RationalFunction.mul (RationalFunction.constant 2) source.y).Defined (Point.environment point) ∧ _
    refine ⟨RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ 2) sourceDefined.2, ?_⟩
    change (RationalFunction.mul (RationalFunction.constant 2) source.y).eval (Point.environment point) = _
    rewrite [RationalFunction.eval_mul, RationalFunction.eval_constant]
    have value := congrArg Point.y sourceValue
    change source.y.eval (Point.environment point) = _ at value
    rewrite [value]
    change (change.forms.get 0).eval (Point.environment (boundaries.point index 1 time)) =
      2 * ((boundaries.point index 1 time).y * 1 - (boundaries.point index 1 time).x * 0) at original
    calc
      2 * (boundaries.point index 1 time).y =
          2 * ((boundaries.point index 1 time).y * 1 - (boundaries.point index 1 time).x * 0) := by ring1
      _ = _ := original.symm
  · change (RationalFunction.mul (RationalFunction.constant (-2)) source.x).Defined (Point.environment point) ∧ _
    refine ⟨RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ (-2)) sourceDefined.1, ?_⟩
    change (RationalFunction.mul (RationalFunction.constant (-2)) source.x).eval (Point.environment point) = _
    rewrite [RationalFunction.eval_mul, RationalFunction.eval_constant]
    have value := congrArg Point.x sourceValue
    change source.x.eval (Point.environment point) = _ at value
    rewrite [value]
    change (change.forms.get 1).eval (Point.environment (boundaries.point index 1 time)) =
      2 * ((boundaries.point index 1 time).y * 0 - (boundaries.point index 1 time).x * 1) at original
    calc
      -2 * (boundaries.point index 1 time).x =
          2 * ((boundaries.point index 1 time).y * 0 - (boundaries.point index 1 time).x * 1) := by ring1
      _ = _ := original.symm

/-- The compact phase map reads the original frame at the same original quarter point. -/
public theorem phase_coordinate_eval (index : Quadrant)
    (output : RationalCurve.Turning.Prepared (FramePath.Phase.curve boundaries index) 0 1)
    (time : Rational) :
    (output.rationalMap 0).eval (⟨time, 0⟩ : Point Rational) =
      change.coordinates.eval ((preparations.get index).chartPoint time) := by
  let mapData := Transition.differential (boundaries.point index 1 time) (boundaries.arc_overlap index time)
  let metricData := Field.Differential.ofPoint metricPartials mapData.image (metric_admitted mapData.image)
  have actual :
      (⟨((FramePath.Phase.curve boundaries index).point time).re,
        ((FramePath.Phase.curve boundaries index).point time).im⟩ : Point Rational) =
          change.coordinates.eval (boundaries.point index 1 time) :=
    FramePath.Phase.frame_point boundaries index time mapData (densityFactor.frame metricData) change
  have reading : (output.rationalMap 0).eval (⟨time, 0⟩ : Point Rational) =
      (⟨((FramePath.Phase.curve boundaries index).point time).re,
        ((FramePath.Phase.curve boundaries index).point time).im⟩ : Point Rational) :=
    output.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational) (FramePath.Phase.defined boundaries index time)
  change _ = change.coordinates.eval (boundaries.point index 1 time)
  exact reading.trans actual

/-- The compact phase map's actual first bank reads the original frame tangent. -/
public theorem phase_coordinate_first (index : Quadrant)
    (output : RationalCurve.Turning.Prepared (FramePath.Phase.curve boundaries index) 0 1)
    (same : output.differential = FramePath.Phase.differential boundaries index)
    (partials : FirstDerivatives) (equations : FirstDerivatives.Equations (output.rationalMap 0) partials)
    (time : Rational) :
    (⟨((partials.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
      ((partials.get 0).get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
      change.coordinateTangent ((preparations.get index).chartPoint time)
        ((preparations.get index).chartTangent time) := by
  let mapData := Transition.differential (boundaries.point index 1 time) (boundaries.arc_overlap index time)
  let metricData := Field.Differential.ofPoint metricPartials mapData.image (metric_admitted mapData.image)
  have actual := FramePath.Phase.frame_tangent boundaries index (preparations.get index) time mapData
    (densityFactor.frame metricData) (Connection.ofDifferential metricData) change
  have reading := output.rationalMap_first_of_partials 0 partials equations 0
    (⟨time, 0⟩ : Point Rational) (FramePath.Phase.defined boundaries index time)
  simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl)] at reading
  rewrite [same] at reading
  exact reading.trans actual

/-- Construct one original quarter trace using the actual compact phase coordinates.

The original source, frame and clearing remain retained. The compact map and
its derivatives read the original frame point and tangent at every admitted
source parameter, without constructing an unused whole-plane composition.
-/
@[expose] public def trace (index : Quadrant) : FrameChange.Trace change (preparations.get index) :=
  let prepared := preparations.get index
  let source := prepared.rationalMap 0
  let sourcePartials := FirstDerivatives.ofMap source
  let clearing := Source.ofCoordinates (Point.environment source)
  let output := RationalCurve.Turning.Prepared.ofDifferential
    (FramePath.Phase.differential boundaries index) 0 1
  let coordinates := output.rationalMap 0
  let partials := FirstDerivatives.ofMap coordinates
  let horizontal := RationalMap.Horizontal.ofMap coordinates 0
  let forms := quarterForms index
  let integrand := FrameChange.Trace.integrandFormula sourcePartials forms
  let expression := integrand.horizontal 0
  have coordinateDefined : ∀ time, (boundaries.curve index 1).denominatorAt time ≠ 0 →
      change.coordinates.Defined (prepared.chartPoint time) →
      coordinates.Defined (⟨time, 0⟩ : Point Rational) := by
    intro time _ _
    exact output.rationalMap_defined 0 _ (FramePath.Phase.defined boundaries index time)
  have coordinateEval : ∀ time, (boundaries.curve index 1).denominatorAt time ≠ 0 →
      change.coordinates.Defined (prepared.chartPoint time) →
      coordinates.eval (⟨time, 0⟩ : Point Rational) =
        change.coordinates.eval (prepared.chartPoint time) :=
    fun time _ _ => phase_coordinate_eval index output time
  have coordinateFirst : ∀ time, (boundaries.curve index 1).denominatorAt time ≠ 0 →
      change.coordinates.Defined (prepared.chartPoint time) →
      (⟨((partials.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
        ((partials.get 0).get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
        change.coordinateTangent (prepared.chartPoint time) (prepared.chartTangent time) :=
    fun time _ _ => phase_coordinate_first index output
      (RationalCurve.Turning.Prepared.ofDifferential_differential _ 0 1)
      partials (FirstDerivatives.ofMap_equations coordinates) time
  have outputDefined : ∀ time, coordinates.Defined (⟨time, 0⟩ : Point Rational) →
      (FramePath.Phase.curve boundaries index).denominatorAt time ≠ 0 :=
    fun time _ => FramePath.Phase.defined boundaries index time
  have outputPoint : ∀ time, coordinates.Defined (⟨time, 0⟩ : Point Rational) →
      (FramePath.Phase.curve boundaries index).point time =
        (⟨(coordinates.eval (⟨time, 0⟩ : Point Rational)).x,
          (coordinates.eval (⟨time, 0⟩ : Point Rational)).y⟩ : Canonical) := by
    intro time _
    have reading := output.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational)
      (FramePath.Phase.defined boundaries index time)
    apply Canonical.ext
    · exact (congrArg Point.x reading).symm
    · exact (congrArg Point.y reading).symm
  have outputTangent : ∀ time, coordinates.Defined (⟨time, 0⟩ : Point Rational) →
      output.differential.tangent time =
        (⟨((partials.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
          ((partials.get 0).get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Canonical) := by
    intro time _
    have reading := output.rationalMap_first_of_partials 0 partials
      (FirstDerivatives.ofMap_equations coordinates) 0 (⟨time, 0⟩ : Point Rational)
      (FramePath.Phase.defined boundaries index time)
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl)] at reading
    apply Canonical.ext
    · exact (congrArg Point.x reading).symm
    · exact (congrArg Point.y reading).symm
  FrameChange.Trace.ofSourceCaches change prepared source rfl sourcePartials
    (FirstDerivatives.ofMap_equations source) clearing coordinates none partials
    (FirstDerivatives.ofMap_equations coordinates) coordinateDefined coordinateEval coordinateFirst
    horizontal (FramePath.Phase.curve boundaries index) output outputDefined outputPoint outputTangent
    output.edge.derivatives rfl forms (quarterForms_reading index) integrand rfl expression rfl

/-- Retain each original quarter trace and its same compact phase preparation. -/
@[expose] public def traces := DependentVector.ofFn trace

/-- The selected compact output retains its original positive uniform denominator floor. -/
public theorem output_denominator_one_le (index : Quadrant) (time : Rational) :
    1 ≤ ((traces.get index).outputCurve.denominatorAt time).normSq := by
  rewrite [show traces.get index = trace index from DependentVector.ofFn_get _ index]
  exact FramePath.Phase.denominator_one_le boundaries index time

/-- Each actual new quotient edge constructs its own independent scanner from its derived uniform clearance. -/
@[expose] public def quotientComparisons := DependentVector.ofFn (fun index : Quadrant =>
  let saved := (traces.get index).outputPrepared
  have curveEq : (traces.get index).outputCurve = FramePath.Phase.curve boundaries index := by
    rewrite [show traces.get index = trace index from DependentVector.ofFn_get _ index]
    rfl
  let phase := saved.cast curveEq
  let comparison := FramePath.Phase.comparison (preparations.get index) phase
  comparison.cast (saved.cast_edge curveEq))

/-- Retain the actual original overlap differential at each same supplied quarter point. -/
@[expose] public def data (index : Quadrant) (time : Rational) :=
  Transition.differential (boundaries.point index 1 time) (boundaries.arc_overlap index time)

/-- Retain the original target metric differential at the same original overlap image. -/
@[expose] public def metrics (index : Quadrant) (time : Rational) :=
  Field.Differential.ofPoint metricPartials (data index time).image (metric_admitted (data index time).image)

/-- Retain the actual original positive-density frame for those same original metric caches. -/
@[expose] public def frames (index : Quadrant) (time : Rational) := densityFactor.frame (metrics index time)

section LiftedPhase

open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Plane.Metric (Gram)

/-- The original sampled sphere overlap walks from its first retained frame ray. -/
public def anchoredPhaseWalk :=
  FramePath.Traces.Comparisons.anchoredWalk quotientComparisons

/-- The whole sphere overlap returns to its original negative-real ray with minus two complete turns. -/
public theorem anchoredPhaseWalk_readings :
    anchoredPhaseWalk.final.direction = FramePath.axis 0 ∧ anchoredPhaseWalk.final.winding = -2 := by
  have source := congrArg Turn.Lifted.direction
    (FramePath.Traces.Comparisons.anchor_original quotientComparisons)
  have winding := anchoredPhaseWalk.final_winding
  rewrite [FramePath.Traces.Comparisons.wholeCrossings_eq quotientComparisons] at winding
  exact ⟨anchoredPhaseWalk.final_direction.trans source, winding.trans (Int.zero_add (-2))⟩

/-- The original sphere phase scan reads the physical chart multiplier at its retained terminal point.

The same original map datum, target metric and target frame determine the
phase readback. The supplied source metric differential and frame stay
indexed by that same sphere point and the genuine oriented overlap isometry.
-/
public def phaseTerminalFrame (index : Quadrant)
    {sourceAdmitted : metric.Admitted (boundaries.point index 1 (quotientComparisons.get index).interval.upper)}
    (sourceData : Field.Differential metric
      (boundaries.point index 1 (quotientComparisons.get index).interval.upper) sourceAdmitted)
    (sourceFrame : Gram.Frame sourceData.form (densityFactor.parameterMap sourceData)
      (⟨1, 0⟩ : Point Rational)) :
    let scan := quotientComparisons.get index
    let time := scan.interval.upper
    let datum := data index time
    let targetData := metrics index time
    let targetFrame := frames index time
    {isometry : Gram.Isometry sourceData.form targetData.form datum.invertible //
      scan.traversal.terminal.direction =
        Turn.Direction.ofPair (sourceFrame.mappedReexpression targetFrame datum.invertible)
          (sourceFrame.mappedReexpression_nonzero targetFrame datum.invertible isometry)} := by
  let scan := quotientComparisons.get index
  let time := scan.interval.upper
  let datum := data index time
  let targetData := metrics index time
  let targetFrame := frames index time
  have overlap := boundaries.arc_overlap index time
  have pulled : sourceData.form = targetData.form.pullback datum.jacobian :=
    sourceData.form_eq.trans ((Transition.metric_pullback datum overlap).trans
      (congrArg (fun form => form.pullback datum.jacobian) targetData.form_eq.symm))
  let isometry : Gram.Isometry sourceData.form targetData.form datum.invertible :=
    Gram.Isometry.ofPullback datum.factor datum.factor_eq
      (Transition.factor_positive datum overlap) sourceData.form pulled rfl
  exact ⟨isometry, (traces.get index).terminal_multiplier_direction scan (boundaries.defined index 1 time)
    datum targetFrame (densityFactor.density_defined datum.image (metric_admitted datum.image)) rfl
    sourceFrame isometry⟩

open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge) in
/-- Continue a retained word across the original sphere overlap at its selected quarter endpoint.

The phase branch inherits the genuine first overlap anchor and every preceding
quarter crossing. The original map datum and metric frames identify the
phase with the physical chart multiplier. The retained incoming word branch
and next scan then keep their full signed product at this original seam.
-/
public def continueAcrossPhase (index : Quadrant)
    {sourceAdmitted : metric.Admitted (boundaries.point index 1 (quotientComparisons.get index).interval.upper)}
    (sourceData : Field.Differential metric
      (boundaries.point index 1 (quotientComparisons.get index).interval.upper) sourceAdmitted)
    (sourceFrame : Gram.Frame sourceData.form (densityFactor.parameterMap sourceData)
      (⟨1, 0⟩ : Point Rational))
    {sourceEdge nextEdge : PolynomialEdge} {sourceScan : Turn.Path.Winding.Comparison sourceEdge 1}
    {sourceInitial : Turn.Lifted 1} (incoming : Turn.Path.Branch sourceScan.traversal sourceInitial)
    (nextScan : Turn.Path.Winding.Comparison nextEdge 1)
    (projected : nextScan.traversal.initial.direction = Turn.Direction.multiply (by decide : (0 : Rational) < 1)
      (quotientComparisons.get index).traversal.terminal.direction sourceScan.traversal.terminal.direction) :
    Turn.Path.Branch nextScan.traversal
      (Turn.Lifted.compose (anchoredPhaseWalk.get index).2.final incoming.final) := by
  let scan := quotientComparisons.get index
  let phaseBranch := anchoredPhaseWalk.get index
  let time := scan.interval.upper
  let datum := data index time
  let targetFrame := frames index time
  let terminal := phaseTerminalFrame index sourceData sourceFrame
  refine (traces.get index).continueBranch scan phaseBranch.2 (boundaries.defined index 1 time)
    datum targetFrame (densityFactor.density_defined datum.image (metric_admitted datum.image)) rfl
    sourceFrame terminal.val incoming nextScan ?_
  exact projected.trans (congrArg (fun phase => Turn.Direction.multiply scan.traversal.positive phase
    sourceScan.traversal.terminal.direction) terminal.property)

end LiftedPhase

/-- The original target differential supplies the same retained connection at every original quarter point. -/
@[expose] public def connections (index : Quadrant) (time : Rational) := Connection.ofDifferential (metrics index time)

/-- Each original scalar reduction adopts its same stored new-edge comparison and genuine differential pullback. -/
@[expose] public def quotientReductions := DependentVector.ofFn (fun index : Quadrant =>
  (traces.get index).reduction (interval := (quotientComparisons.get index).interval)
    (fun time _ => boundaries.defined index 1 time) (fun time _ => data index time)
    (fun time _ => frames index time) (quotientComparisons.get index) rfl)

/-- The new quotient-expression source bank scales each already stored real-circle program once. -/
@[expose] public def quotientPrograms := circlePrograms.map (fun program => program.scale (-2))

/-- The actual new quotient-expression source output is retained before constructing its sample view. -/
@[expose] public def quotientOutput := RefinementProgram.outputSum quotientPrograms

/-- The new geometric view consumes the same original stored quotient-expression program occurrences. -/
@[expose] public def quotientView := RefinementProgram.geometricSum quotientPrograms

/-- Every actual original loop program retains its singleton stage model. -/
public theorem source_singletons (program : RefinementProgram) (member : program ∈ programs) (stage : Nat) :
    ∃ cell, (program.model stage).cells = [cell] :=
  Circle.Logarithm.unitLoop_model_singletons seed program member stage

/-- The actual new source output has the derived operational minus-two original circle period. -/
@[expose] public def quotient_period : Equivalence.NamedEquivalent quotientOutput.name (intMultiple (-2) circle).name :=
  FramePath.quotient_source_period programs circlePrograms rfl quotientOutput physical circle
    quotientView physicalView circleView
    (RefinementProgram.outputSum_equivalent_geometricSum quotientPrograms)
    (RefinementProgram.outputSum_equivalent_geometricSum physicalPrograms)
    (RefinementProgram.outputSum_equivalent_geometricSum circlePrograms)
    (RefinementProgram.geometricSum_map_sample circlePrograms (fun program => program.scale (-2)))
    (RefinementProgram.geometricSum_map_sample programs (fun program => program.scale ⟨0, 2⟩))
    (RefinementProgram.geometricSum_map_sample programs (fun program => program.scale ⟨0, -1⟩))

section

open FramePath

/-- Retain the actual quotient scanner integer with the same completed original source-period controller. -/
@[expose] public def quotientReading :=
  Traces.Comparisons.sourceReading quotientComparisons quotientOutput circle quotient_period

end

/-- One quarter's source occurrences admit its retained quotient expression on the original restoring windows. -/
@[expose] public def QuarterAdmission (index : Quadrant) (originals : List RefinementProgram) : Prop :=
  List.Forall₂ (fun program (window : Rational × Rational) => program.Admits
    (FramePath.quotientCoefficient (traces.get index) (Circle.Parameter.restore window.1) window.2))
    ((originals.map (fun program => program.scale (⟨0, -1⟩ : Canonical))).map
      (fun program => program.scale (-2))) [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)]

/-- Same original quarter admission and membership supply all new source occurrences without changing their parents. -/
public theorem quarter_sources (index : Quadrant) (originals : List RefinementProgram)
    (admitted : List.Forall₂ (fun program (window : Rational × Rational) =>
      Circle.Logarithm.RestoredAdmission (canonicalDifferentials index) program window.1 window.2)
      originals [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)])
    (members : ∀ program, program ∈ originals → program ∈ programs) : QuarterAdmission index originals :=
  FramePath.quotient_nested_admissions edges partials index (traces.get index) (data index) (frames index)
    (connections index) (canonicalDifferentials index) rfl originals _ admitted Circle.Parameter.restore
    (fun _ _ => rfl) (fun program member => source_singletons program (members program member))

/-- The original frame and source derivative banks derive the actual scalar pullback on each original quarter. -/
public theorem checked (index : Quadrant) :
    RationalCurve.Turning.Pullback (traces.get index).outputPrepared
      (traces.get index).expression 1 ⟨0, 1, by decide⟩ :=
  (traces.get index).expression_pullback (fun time _ => boundaries.defined index 1 time)
    (fun time _ => data index time) (fun time _ => frames index time)

end QuotientTrace

end Purelib.Examples.Geometry.Sphere

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.List
open Purelib.Data.Rat.Geometric
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath (Traces)

namespace Sources

/-- Read the original independent quotient scanner's actual parameter interval. -/
@[expose] public def interval (quarter : Quadrant) := (quotientComparisons.get quarter).interval

/-- Retain the same independent quotient scanner's strict cover without traversing it again. -/
public def covers := DependentVector.ofFn (fun quarter : Quadrant =>
  (quotientComparisons.get quarter).traversal.cover)

/-- Materialize only the missing exhaustive source-leaf word of each saved quotient cover. -/
public def leaves := DependentVector.ofFn (fun quarter : Quadrant => (covers.get quarter).leaves)

/-- Every leaf word keeps its same original retained strict cover. -/
private theorem leaves_original (quarter : Quadrant) : leaves.get quarter = (covers.get quarter).leaves :=
  DependentVector.ofFn_get _ quarter

/-- Retain each actual quotient-cover leaf's physical source interval once. -/
public def physical := DependentVector.ofFn (fun quarter : Quadrant =>
  vectorOfFn (fun index : Fin (leaves.get quarter).length =>
    ((leaves.get quarter)[index.val]'index.isLt).interval))

/-- Every source interval reads its same original ordered strict leaf. -/
private theorem physical_original (quarter : Quadrant) (index : Fin (leaves.get quarter).length) :
    (physical.get quarter) index = ((leaves.get quarter)[index.val]'index.isLt).interval := by
  dsimp only [physical]
  rewrite [DependentVector.ofFn_get]
  exact vectorOfFn_apply _ index

/-- Bound the same cleared quotient real tables on each actual retained root interval once. -/
public def realBounds : VectorData Horner 4 := vectorOfFn fun quarter : Quadrant =>
  Lipschitz.denseHornerSqBounds (traces.get quarter).outputPrepared.edge.realPart (interval quarter)

/-- Bound the same cleared quotient imaginary tables on each retained root interval once. -/
public def imaginaryBounds : VectorData Horner 4 := vectorOfFn fun quarter : Quadrant =>
  Lipschitz.denseHornerSqBounds (traces.get quarter).outputPrepared.edge.imagPart (interval quarter)

/-- Bound the original supplied quotient real partial table without differentiating its curve again. -/
public def realDerivativeBounds : VectorData Horner 4 := vectorOfFn fun quarter : Quadrant =>
  Lipschitz.denseHornerSqBounds ((traces.get quarter).edgePartials.get 0) (interval quarter)

/-- Bound the original supplied quotient imaginary partial table without differentiating again. -/
public def imaginaryDerivativeBounds : VectorData Horner 4 := vectorOfFn fun quarter : Quadrant =>
  Lipschitz.denseHornerSqBounds ((traces.get quarter).edgePartials.get 1) (interval quarter)

/-- Retain the positive strict-coordinate floor inventory from those same cover leaves. -/
private def floorLists : VectorData (List Rational) 4 := vectorOfFn fun quarter : Quadrant =>
  (leaves.get quarter).map (fun leaf => leaf.2.pivotCertificate.squaredFloor)

/-- The floor inventory belongs to the original retained quotient cover. -/
private theorem floors_original (quarter : Quadrant) : floorLists.get quarter =
    (covers.get quarter).leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor) := by
  dsimp only [floorLists]
  rewrite [vectorOfFn_apply]
  exact congrArg (fun entries : List (Cover.Leaf (traces.get quarter).outputPrepared.edge) =>
    entries.map (fun leaf => leaf.2.pivotCertificate.squaredFloor)) (leaves_original quarter)

/-- Cache the actual positive whole-cover floor before any source-entry callback. -/
public def floors : VectorData Rational 4 := vectorOfFn fun quarter : Quadrant =>
  Minimum.positiveMinimum (floorLists.get quarter)

/-- Retain the actual raw angular expression using the same supplied quotient differential bank once. -/
public def raw : VectorData RationalPolynomial 4 := vectorOfFn fun quarter : Quadrant =>
  (traces.get quarter).outputPrepared.turningExpression (traces.get quarter).edgePartials 1

/-- Cache one norm-ceiling reciprocal outside each whole and leaf source producer. -/
private def reciprocals : VectorData Rational 4 := vectorOfFn fun quarter : Quadrant =>
  ((realBounds.get quarter).value + (imaginaryBounds.get quarter).value)⁻¹

/-- Cache the same positive-floor contraction block outside all leaf-producing callbacks. -/
private def blocks : VectorData Nat 4 := vectorOfFn fun quarter : Quadrant =>
  Contraction.block (floors.get quarter) ((realBounds.get quarter).value + (imaginaryBounds.get quarter).value)

/-- The original retained quotient scanner begins at its actual source parameter zero. -/
private theorem initial (quarter : Quadrant) : (interval quarter).Contains 0 := by
  have ends := FramePath.quotient_interval (preparations.get quarter) (traces.get quarter)
    (quotientComparisons.get quarter)
  constructor
  · rewrite [show (interval quarter).lower = 0 from ends.1]
    exact Basic.le_refl _
  · rewrite [show (interval quarter).upper = 1 from ends.2]
    decide

/-- The same original quotient scanner ends at source parameter one. -/
private theorem terminal (quarter : Quadrant) : (interval quarter).Contains 1 := by
  have ends := FramePath.quotient_interval (preparations.get quarter) (traces.get quarter)
    (quotientComparisons.get quarter)
  constructor
  · rewrite [show (interval quarter).lower = 0 from ends.1]
    decide
  · rewrite [show (interval quarter).upper = 1 from ends.2]
    exact Basic.le_refl _

/-- Actual positive quotient denominators exclude poles throughout every saved physical leaf. -/
public theorem defined (quarter : Quadrant) (time : Rational) :
    (traces.get quarter).outputCurve.denominatorAt time ≠ 0 := by
  rewrite [show traces.get quarter = trace quarter from DependentVector.ofFn_get _ quarter]
  exact FramePath.Phase.defined boundaries quarter time

/-- The exact source-bank type retains the same original quotient preparation and independent strict cover. -/
@[expose] public def Bank (quarter : Quadrant) : Type 1 :=
  CoverSources (traces.get quarter).outputPrepared (interval quarter) (covers.get quarter) (leaves.get quarter)
    (fun index => (physical.get quarter) index) (raw.get quarter) (floors.get quarter)
    ((realBounds.get quarter).value + (imaginaryBounds.get quarter).value)
    (((realBounds.get quarter).value + (imaginaryBounds.get quarter).value) *
      ((realDerivativeBounds.get quarter).value + (imaginaryDerivativeBounds.get quarter).value))

/-- Complete only missing whole and strict-leaf angular sources from the original quotient scan and bound caches. -/
public def prepare (quarter : Quadrant) : Bank quarter :=
  CoverSources.prepare (traces.get quarter).outputPrepared (interval quarter)
    (covers.get quarter) (leaves.get quarter) (leaves_original quarter)
    (fun index => (physical.get quarter) index) (physical_original quarter) (traces.get quarter).edgePartials
    (realBounds.get quarter) (imaginaryBounds.get quarter) (realDerivativeBounds.get quarter)
    (imaginaryDerivativeBounds.get quarter) (vectorOfFn_apply _ quarter) (vectorOfFn_apply _ quarter)
    (vectorOfFn_apply _ quarter) (vectorOfFn_apply _ quarter) (initial quarter) (terminal quarter)
    (floorLists.get quarter) (floors_original quarter) (floors.get quarter) (vectorOfFn_apply _ quarter)
    (raw.get quarter) (vectorOfFn_apply _ quarter) (reciprocals.get quarter) (vectorOfFn_apply _ quarter)
    (blocks.get quarter) (vectorOfFn_apply _ quarter)

/-- Retain all four genuine quotient whole/leaf source banks once, outside later comparisons and requests. -/
@[expose] public def banks : DependentVector Bank := .ofFn prepare

/-- Each whole source genuinely admits the original quotient preparation's angular coefficient. -/
public theorem whole_admitted (quarter : Quadrant) : (banks.get quarter).whole.program.Admits
    ((traces.get quarter).outputPrepared.turningCoefficient 1) :=
  (banks.get quarter).whole_admitted
    (positive := natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    (traces.get quarter).edgePartials (traces.get quarter).edgePartials_eq
    (vectorOfFn_apply _ quarter) (by
      intro time _ _
      rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
      exact defined quarter time)

/-- Every original strict-leaf source admits its actual retained physical quotient interval. -/
private theorem leaf_admitted (quarter : Quadrant) (index : Fin (leaves.get quarter).length) :
    ((banks.get quarter).sources.get index).program.Admits
      (((banks.get quarter).pieces.get index).turningCoefficient 1) :=
  (banks.get quarter).admitted
    (positive := natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    (traces.get quarter).edgePartials (traces.get quarter).edgePartials_eq
    (vectorOfFn_apply _ quarter) (fun _ _ _ _ => defined quarter _) index

/-- Complete missing shared physical cut points, endpoint chords and independent chord scans once. -/
public def chordRows := DependentVector.ofFn (fun quarter : Quadrant =>
  CoverSources.Chords.prepare (banks.get quarter) (fun _ time _ => defined quarter time))

/-- The exact saved quotient cover is the original root comparison's same strict-cover payload. -/
private theorem cover_original (quarter : Quadrant) : (covers.get quarter) =
    (quotientComparisons.get quarter).traversal.cover := DependentVector.ofFn_get _ quarter

/-- Actual retained source geometry derives the original quotient count from its independent chord rows. -/
private theorem chord_crossings (quarter : Quadrant) :
    ((chordRows.get quarter).positions.map
      (fun index => ((chordRows.get quarter).comparisons.get index).traversal.crossings)).foldr Int.add 0 =
        (quotientComparisons.get quarter).traversal.crossings :=
  (chordRows.get quarter).crossings (quotientComparisons.get quarter) rfl
    (cover_original quarter) (fun _ time _ => defined quarter time)

/-- Materialize the actual independent chord count once for each same retained quotient cover. -/
private def counts : VectorData Int 4 := vectorOfFn fun quarter : Quadrant =>
  ((chordRows.get quarter).positions.map
    (fun index => ((chordRows.get quarter).comparisons.get index).traversal.crossings)).foldr Int.add 0

/-- Every retained chord-count scalar comes from the same original quotient scanner. -/
private theorem counts_original (quarter : Quadrant) : counts.get quarter =
    (quotientComparisons.get quarter).traversal.crossings :=
  (vectorOfFn_apply _ quarter).trans (chord_crossings quarter)

/-- Retain the ordered whole signed count of those same four independently scanned chord banks. -/
private def wholeCount : Int := counts.get 0 + counts.get 1 + counts.get 2 + counts.get 3

/-- Actual quotient geometry derives the whole independently scanned chord count as minus two. -/
private theorem wholeCount_eq : wholeCount = -2 := by
  dsimp only [wholeCount]
  rewrite [counts_original 0, counts_original 1, counts_original 2, counts_original 3]
  rewrite [FramePath.quotient_crossings (preparations.get 0) (traces.get 0) (quotientComparisons.get 0),
    FramePath.quotient_crossings (preparations.get 1) (traces.get 1) (quotientComparisons.get 1),
    FramePath.quotient_crossings (preparations.get 2) (traces.get 2) (quotientComparisons.get 2),
    FramePath.quotient_crossings (preparations.get 3) (traces.get 3) (quotientComparisons.get 3)]
  decide

/-- Both actual independent signed inventories agree through their genuine quotient geometry. -/
private theorem wholeCount_original : wholeCount =
    Traces.Comparisons.wholeCrossings quotientComparisons :=
  wholeCount_eq.trans (Traces.Comparisons.wholeCrossings_eq quotientComparisons).symm

end Sources

end Purelib.Examples.Geometry.Sphere.QuotientTrace

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace.Windows

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration
open Purelib.Integration.Partition renaming Interval → PartitionInterval
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- The three original restoring anchors and relative endpoints remain in their actual quarter order. -/
@[expose] public def windows : VectorData (Rational × Rational) 3 := vectorOfFn fun slot =>
  if slot.val = 0 then (0, 1 / 3) else if slot.val = 1 then (1 / 3, 3 / 11) else (2 / 3, 1 / 5)

/-- Retain the actual three original restoring positions before any source comparison. -/
@[expose] public def slots : List (Fin 3) := List.ofFn (fun slot => slot)

/-- The same original restoring anchors and relative spans meet their genuine whole-window bounds. -/
public theorem window_bounds (slot : Fin 3) :
    0 ≤ (windows slot).1 ∧ (windows slot).1 ≤ 1 ∧
      0 ≤ (windows slot).2 ∧ (windows slot).2 ≤ 1 / 3 ∧
      ((windows slot).1 + (windows slot).2) / (1 - (windows slot).1 * (windows slot).2) ≤ 1 := by
  have actual : ∀ slot : Fin 3,
      0 ≤ (windows slot).1 ∧ (windows slot).1 ≤ 1 ∧
        0 ≤ (windows slot).2 ∧ (windows slot).2 ≤ 1 / 3 ∧
        ((windows slot).1 + (windows slot).2) / (1 - (windows slot).1 * (windows slot).2) ≤ 1 := by decide
  exact actual slot

/-- Read the genuine nonlinear scalar map of the same original restoring window. -/
@[expose] public def map (slot : Fin 3) := Circle.Parameter.windowValue (windows slot).1 (windows slot).2

/-- Read its genuine quotient-rule tangent including the original relative interval span. -/
@[expose] public def tangent (slot : Fin 3) := Circle.Parameter.windowTangent (windows slot).1 (windows slot).2

/-- The three actual nonlinear windows form the complete original unit-quarter endpoint chain. -/
public theorem chain : PartitionInterval.Chain 0 1
    (slots.map (fun slot => (⟨map slot 0, map slot 1⟩ : PartitionInterval))) := by
  have endpoints : slots.map (fun slot => (⟨map slot 0, map slot 1⟩ : PartitionInterval)) =
      [⟨0, 1 / 3⟩, ⟨1 / 3, 2 / 3⟩, ⟨2 / 3, 1⟩] := by decide
  rewrite [endpoints]
  exact .cons (.cons (.cons (.nil 1)))

/-- Every actual nonlinear restoring window stays in the same original whole-quarter parameter interval. -/
public theorem inside (slot : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ map slot time ∧ map slot time ≤ 1 :=
  Circle.Parameter.window_inside (window_bounds slot).1 (window_bounds slot).2.1
    (window_bounds slot).2.2.1 (window_bounds slot).2.2.2.1 (window_bounds slot).2.2.2.2 lower upper

/-- The genuine original unit-window tangent has its retained quantitative square bound. -/
public theorem tangent_bound (slot : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    tangent slot time ^ 2 ≤ 64 :=
  Circle.Parameter.window_tangent_bound (window_bounds slot).1 (window_bounds slot).2.1
    (window_bounds slot).2.2.1 (window_bounds slot).2.2.2.1 lower upper

/-- Both retained original window values satisfy the genuine quotient secant bound. -/
public theorem displacement (slot : Fin 3) (first last : Rational)
    (firstLower : 0 ≤ first) (firstUpper : first ≤ 1) (lastLower : 0 ≤ last) (lastUpper : last ≤ 1) :
    (map slot first - map slot last) ^ 2 ≤ 64 * (first - last) ^ 2 :=
  Circle.Parameter.window_displacement (window_bounds slot).1 (window_bounds slot).2.1
    (window_bounds slot).2.2.1 (window_bounds slot).2.2.2.1 firstLower firstUpper lastLower lastUpper

/-- The original quotient-rule tangent pays the actual second-order window remainder. -/
public theorem remainder (slot : Fin 3) (first last : Rational)
    (firstLower : 0 ≤ first) (firstUpper : first ≤ 1) (lastLower : 0 ≤ last) (lastUpper : last ≤ 1) :
    (map slot first - map slot last - tangent slot last * (first - last)) ^ 2 ≤ 256 * (first - last) ^ 4 :=
  Circle.Parameter.window_remainder (window_bounds slot).1 (window_bounds slot).2.1
    (window_bounds slot).2.2.1 (window_bounds slot).2.2.2.1 firstLower firstUpper lastLower lastUpper

/-- Each quarter slot refers to its same bounded original twelve-program occurrence. -/
@[expose] public def index (quarter : Quadrant) (slot : Fin 3) : Source.Occurrences.Occurrence :=
  ⟨3 * quarter.val + slot.val, by omega0⟩

/-- The bounded occurrence retains its actual original quarter owner. -/
private theorem index_quadrant (quarter : Quadrant) (slot : Fin 3) :
    Source.Occurrences.quadrant (index quarter slot) = quarter := by
  have actual : ∀ quarter : Quadrant, ∀ slot : Fin 3,
      Source.Occurrences.quadrant (index quarter slot) = quarter := by decide
  exact actual quarter slot

/-- The bounded occurrence retains its actual original restoring anchor and relative span. -/
private theorem index_window (quarter : Quadrant) (slot : Fin 3) :
    Source.Occurrences.window (index quarter slot) = windows slot := by
  have actual : ∀ quarter : Quadrant, ∀ slot : Fin 3,
      Source.Occurrences.window (index quarter slot) = windows slot := by decide
  exact actual quarter slot

/-- The actual original complete loop keeps its retained twelve-program length. -/
public theorem original_length : programs.length = 12 :=
  Source.Occurrences.loop_length seed loop rfl programs rfl

/-- Read the same original unscaled programme from its actual retained bounded source position. -/
@[expose] public def original (quarter : Quadrant) (slot : Fin 3) : RefinementProgram :=
  Source.Occurrences.programAt programs original_length (index quarter slot)

/-- Genuine original loop ownership gives admission on the actual retained quarter/window pair. -/
public theorem original_admitted (quarter : Quadrant) (slot : Fin 3) :
    Circle.Logarithm.RestoredAdmission (canonicalDifferentials quarter) (original quarter slot)
      (windows slot).1 (windows slot).2 := by
  have actual := Source.Occurrences.admission seed loop rfl programs rfl canonicalDifferentials
    original_length (index quarter slot)
  rewrite [index_quadrant, index_window] at actual
  exact actual

/-- Original whole-loop provenance retains the same singleton model for every actual source occurrence. -/
public theorem singleton (quarter : Quadrant) (slot : Fin 3) (stage : Nat) :
    ∃ cell, ((original quarter slot).model stage).cells = [cell] :=
  Source.Occurrences.singleton seed loop rfl programs rfl original_length (index quarter slot) stage

/-- The already retained quotient-program list keeps its actual original twelve scaled occurrences. -/
public theorem target_length : quotientPrograms.length = 12 := by
  dsimp only [quotientPrograms, circlePrograms]
  rewrite [Map.length_map, Map.length_map]
  exact original_length

/-- Read the actual retained quotient programme without scaling or rebuilding its original source. -/
@[expose] public def target (quarter : Quadrant) (slot : Fin 3) : RefinementProgram :=
  Source.Occurrences.programAt quotientPrograms target_length (index quarter slot)

/-- The retained quotient occurrence has the exact two original scalar actions on that same source programme. -/
private theorem target_original (quarter : Quadrant) (slot : Fin 3) : target quarter slot =
    ((original quarter slot).scale (⟨0, -1⟩ : Canonical)).scale (-2) := by
  have baseBound : (index quarter slot).val < programs.length := by
    rewrite [original_length]
    exact (index quarter slot).isLt
  have middleBound : (index quarter slot).val <
      (programs.map (fun program : RefinementProgram => program.scale (⟨0, -1⟩ : Canonical))).length := by
    rewrite [Map.length_map]
    exact baseBound
  have finalBound : (index quarter slot).val <
      ((programs.map (fun program : RefinementProgram => program.scale (⟨0, -1⟩ : Canonical))).map
        (fun program => program.scale (-2))).length := by
    rewrite [Map.length_map]
    exact middleBound
  dsimp only [target, original, Source.Occurrences.programAt, quotientPrograms, circlePrograms]
  exact (Map.getElem_map (fun program : RefinementProgram => program.scale (-2))
    (programs.map (fun program : RefinementProgram => program.scale (⟨0, -1⟩ : Canonical))) (index quarter slot).val
      middleBound finalBound).trans
        (congrArg (fun program : RefinementProgram => program.scale (-2))
          (Map.getElem_map (fun program : RefinementProgram => program.scale (⟨0, -1⟩ : Canonical))
            programs (index quarter slot).val baseBound middleBound))

/-- The actual saved quotient programme admits its genuine original restored expression and tangent bank. -/
private theorem quotient_admitted (quarter : Quadrant) (slot : Fin 3) :
    (target quarter slot).Admits (FramePath.quotientCoefficient (traces.get quarter)
      (Circle.Parameter.restore (windows slot).1) (windows slot).2) := by
  rewrite [target_original]
  exact FramePath.quotient_nested_admits edges partials quarter (traces.get quarter) (data quarter)
    (frames quarter) (connections quarter) (canonicalDifferentials quarter) rfl (original_admitted quarter slot)
    (Circle.Parameter.restore (windows slot).1) rfl (singleton quarter slot)

/-- The actual original whole-quarter coefficient remains on the same retained quotient preparation. -/
@[expose] public def coefficient (quarter : Quadrant) := (traces.get quarter).outputPrepared.turningCoefficient 1

/-- Original quotient scanner clearance excludes zero position at every actual retained unit parameter. -/
public theorem position_nonzero (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : (traces.get quarter).outputPrepared.position 1 time ≠ 0 := by
  intro zero
  have ends := FramePath.quotient_endpoints (preparations.get quarter) (traces.get quarter)
  have bounds : (traces.get quarter).outputPrepared.edge.start ≤ time ∧
      time ≤ (traces.get quarter).outputPrepared.edge.stop := by
    rewrite [ends.1, ends.2]
    exact ⟨lower, upper⟩
  have actual := (traces.get quarter).outputPrepared.value_eq 1 time (Sources.defined quarter time)
  rewrite [zero] at actual
  rcases (quotientComparisons.get quarter).eval_ne_zero bounds with first | second
  · apply first
    have real := congrArg Pair.re actual
    change (traces.get quarter).outputPrepared.edge.realPart.eval time =
      ((traces.get quarter).outputCurve.denominatorAt time).normSq * 0 at real
    exact real.trans (Fraction.Field.mul_zero_direct _)
  · apply second
    have imaginary := congrArg Pair.im actual
    change (traces.get quarter).outputPrepared.edge.imagPart.eval time =
      ((traces.get quarter).outputCurve.denominatorAt time).normSq * 0 at imaginary
    exact imaginary.trans (Fraction.Field.mul_zero_direct _)

/-- Scalar real-coordinate transport preserves the same coefficient and signed parameter factor. -/
private theorem coefficient_product (raw coefficient : Canonical) (span angular factor tangent : Rational)
    (rawOriginal : raw = ⟨span * (angular * factor), 0⟩)
    (coefficientOriginal : coefficient = ⟨angular, 0⟩) (tangentOriginal : factor * span = tangent) :
    raw = coefficient * (⟨tangent, 0⟩ : Canonical) := by
  rewrite [rawOriginal, coefficientOriginal, ← tangentOriginal]
  apply Basic.ext <;> simp only [Basic.mul_re, Basic.mul_im] <;> ring1

/-- The original restored quotient expression is the same full physical angular coefficient under its actual map. -/
private theorem coefficient_chain (quarter : Quadrant) (slot : Fin 3) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    FramePath.quotientCoefficient (traces.get quarter) (Circle.Parameter.restore (windows slot).1)
      (windows slot).2 time = coefficient quarter (map slot time) * (⟨tangent slot time, 0⟩ : Canonical) := by
  have floor := Circle.Parameter.restore_unit_denominator (window_bounds slot).1 (window_bounds slot).2.1
    (window_bounds slot).2.2.1 (window_bounds slot).2.2.2.1 lower upper
  have guard : 1 - (windows slot).1 * (time * (windows slot).2) ≠ 0 := by
    rewrite [Fraction.Field.mul_comm time (windows slot).2]
    exact ((by decide : (0 : Rational) < 1 / 2).trans_le floor).ne'
  have actual := FramePath.quotient_coefficient quarter (traces.get quarter) (data quarter) (frames quarter)
    (Circle.Parameter.restore (windows slot).1) (windows slot).1 (windows slot).2 time rfl guard
  have raw : FramePath.quotientCoefficient (traces.get quarter) (Circle.Parameter.restore (windows slot).1)
      (windows slot).2 time = (⟨(windows slot).2 *
        (Purelib.Geometry.Rational.Plane.Turn.Path.turning (traces.get quarter).outputPrepared.edge
          (traces.get quarter).edgePartials 1 (map slot time) *
          ((Circle.Parameter.restore (windows slot).1).derivativeEval
            (Cast.Path.ofCoordinate ((windows slot).2 * time))).re), 0⟩ : Canonical) :=
    actual.trans (congrArg (fun input : Rational =>
      (⟨(windows slot).2 * (Purelib.Geometry.Rational.Plane.Turn.Path.turning
        (traces.get quarter).outputPrepared.edge (traces.get quarter).edgePartials 1
        (((windows slot).1 + input) / (1 - (windows slot).1 * input)) *
        ((Circle.Parameter.restore (windows slot).1).derivativeEval
          (Cast.Path.ofCoordinate input)).re), 0⟩ : Canonical))
      (Fraction.Field.mul_comm time (windows slot).2))
  have turning := (traces.get quarter).outputPrepared.edge_turning (traces.get quarter).edgePartials
    (traces.get quarter).edgePartials_eq (map slot time) (Sources.defined quarter _)
    (position_nonzero quarter _ (inside slot time lower upper).1 (inside slot time lower upper).2)
  have prepared := (traces.get quarter).outputPrepared.turningCoefficient_unit 1 (map slot time)
  have coefficientOriginal : coefficient quarter (map slot time) = (⟨
      Purelib.Geometry.Rational.Plane.Turn.Path.turning (traces.get quarter).outputPrepared.edge
        (traces.get quarter).edgePartials 1 (map slot time), 0⟩ : Canonical) :=
    prepared.trans (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) turning.symm)
  have derivative := congrArg Basic.re (Circle.Parameter.window_derivative
    (window_bounds slot).1 (window_bounds slot).2.1 (window_bounds slot).2.2.1
    (window_bounds slot).2.2.2.1 lower upper)
  change ((Circle.Parameter.restore (windows slot).1).derivativeEval
      (Cast.Path.ofCoordinate ((windows slot).2 * time))).re * (windows slot).2 -
      ((Circle.Parameter.restore (windows slot).1).derivativeEval
        (Cast.Path.ofCoordinate ((windows slot).2 * time))).im * 0 = tangent slot time at derivative
  have derivativeScalar : ((Circle.Parameter.restore (windows slot).1).derivativeEval
      (Cast.Path.ofCoordinate ((windows slot).2 * time))).re * (windows slot).2 = tangent slot time :=
    (show _ = _ - _ * (0 : Rational) by ring1).trans derivative
  exact coefficient_product _ _ _ _ _ _ raw coefficientOriginal derivativeScalar

/-- The same retained original quotient programme admits the true nonlinear whole-quarter pullback coefficient. -/
public theorem admitted (quarter : Quadrant) (slot : Fin 3) :
    (target quarter slot).Admits (fun time => coefficient quarter (map slot time) *
      (⟨tangent slot time, 0⟩ : Canonical)) :=
  (quotient_admitted quarter slot).congr (coefficient_chain quarter slot)

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive

namespace Observations

/-- Read the same original quotient programme at its actual bounded source occurrence. -/
public def program (entry : Source.Occurrences.Occurrence) : RefinementProgram :=
  Source.Occurrences.programAt quotientPrograms target_length entry

/-- Complete the genuinely missing twelve output heads once from the same original programme pointers. -/
@[expose] public def heads : VectorData CoherentNamed 12 := vectorOfFn fun entry => (program entry).output

/-- Each new saved head belongs to its same actual original quotient programme. -/
public theorem heads_original (entry : Source.Occurrences.Occurrence) : heads.get entry = (program entry).output :=
  vectorOfFn_apply _ entry

/-- Retain the actual original four-quarter chronological order. -/
@[expose] public def quarters : List Quadrant := List.ofFn (fun quarter => quarter)

/-- Materialize only the missing original bounded-position rows, in the same three-window order. -/
@[expose] public def rows : VectorData (List Source.Occurrences.Occurrence) 4 :=
  vectorOfFn fun quarter => List.ofFn (index quarter)

/-- Every cached bounded-position row reads its original chronological quarter windows. -/
public theorem rows_original (quarter : Quadrant) : rows.get quarter = List.ofFn (index quarter) :=
  vectorOfFn_apply _ quarter

/-- The actual four original rows cover precisely the original twelve source occurrences in order. -/
public theorem rows_flatten : quarters.flatMap rows.get = Source.Occurrences.indices := by decide

/-- Retain the missing per-quarter programme spines without constructing any programme again. -/
public def words : VectorData (List RefinementProgram) 4 :=
  vectorOfFn fun quarter => List.ofFn (target quarter)

/-- Every retained row spine reads the same original three nonlinear programme occurrences. -/
private theorem words_original (quarter : Quadrant) : words.get quarter = slots.map (target quarter) :=
  (vectorOfFn_apply _ quarter).trans OfFn.Basic.map_ofFn.symm

/-- The same row spine also reads its exact bounded-position bank and original programme pointers. -/
public theorem words_rows (quarter : Quadrant) : words.get quarter = (rows.get quarter).map program := by
  rewrite [rows_original, OfFn.Basic.map_ofFn]
  exact vectorOfFn_apply _ quarter

/-- Fold the twelve new saved heads into four genuinely missing quarter outputs once. -/
@[expose] public def outputs : VectorData CoherentNamed 4 := vectorOfFn fun quarter =>
  Sum.sumList (List.ofFn (fun slot => heads.get (index quarter slot)))

/-- Every quarter output is the original ordered three-programme output fold. -/
public theorem outputs_original (quarter : Quadrant) :
    outputs.get quarter = RefinementProgram.outputSum (words.get quarter) :=
  (vectorOfFn_apply _ quarter).trans
    ((RefinementProgram.outputSum_ofFn_heads (target quarter)
      (fun slot => heads.get (index quarter slot)) (fun slot => heads_original (index quarter slot))).trans
        (congrArg RefinementProgram.outputSum
          (vectorOfFn_apply (fun quarter : Quadrant => List.ofFn (target quarter)) quarter).symm))

/-- Retain the missing geometric quarter folds of the same original nonlinear programme rows once. -/
private def geometries : VectorData GeometricApproximation 4 := vectorOfFn fun quarter =>
  RefinementProgram.geometricSum (words.get quarter)

/-- Retain the genuinely missing whole-source geometric streams on the same saved quarter sources. -/
@[expose] public def sourceGeometries : VectorData GeometricApproximation 4 := vectorOfFn fun quarter =>
  (Sources.banks.get quarter).whole.program.geometric

/-- Read the same actual original whole-quarter source programme without preparing it again. -/
@[expose] public def source (quarter : Quadrant) : RefinementProgram := (Sources.banks.get quarter).whole.program

/-- The exact quarter comparison retains the original source output and saved nonlinear row output. -/
@[expose] public def Meaning (quarter : Quadrant) : Type :=
  Equivalence.NamedEquivalent (Sources.banks.get quarter).output.name (outputs.get quarter).name

/-- Actual nonlinear coefficient admissions and endpoint chains derive each original saved quarter comparison. -/
private def prepare (quarter : Quadrant) : Meaning quarter :=
  RefinementProgram.Admits.chain_reparameterization_output_equivalent_ofObservations
    (source := source quarter) (coefficient := coefficient quarter) (Sources.whole_admitted quarter)
    (target quarter) slots map tangent chain
    (fun _ => 64) (fun _ => 64) (fun _ => 256) (admitted quarter) inside
    (fun _ => Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 64) (by decide))
    (fun _ => Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 256) (by decide))
    tangent_bound displacement remainder
    (words.get quarter) (words_original quarter) (fun slot => heads.get (index quarter slot))
    (fun slot => heads_original (index quarter slot))
    (Sources.banks.get quarter).output (outputs.get quarter) (Sources.banks.get quarter).output_original
    (outputs_original quarter) (sourceGeometries.get quarter) (geometries.get quarter)
    (vectorOfFn_apply _ quarter) (vectorOfFn_apply _ quarter)

/-- Retain all four genuine row controllers before any whole-fold comparison callback. -/
public def meanings : DependentVector Meaning := .ofFn prepare

/-- Fold the same four already saved whole-source outputs once in their actual quarter order. -/
@[expose] public def output : CoherentNamed := Sum.sumList (List.ofFn fun quarter => (Sources.banks.get quarter).output)

/-- The new whole-source fold retains the original ordered four whole-source programme pointers. -/
private theorem output_original : output = RefinementProgram.outputSum (quarters.map source) := by
  have actual := RefinementProgram.outputSum_ofFn_heads source
    (fun quarter => (Sources.banks.get quarter).output) (fun quarter => (Sources.banks.get quarter).output_original)
  exact actual.trans (congrArg RefinementProgram.outputSum
    (OfFn.Basic.map_ofFn (function := fun quarter : Quadrant => quarter) (transform := source)).symm)

/-- The flattened original bounded-position programme map is the unchanged original quotient-programme word. -/
private theorem programs_original : (quarters.flatMap rows.get).map program = quotientPrograms :=
  (congrArg (List.map program) rows_flatten).trans
    (Source.Occurrences.programs_readback quotientPrograms target_length)

/-- Adopt the unchanged original quotient output as the exact ordered flattened target fold. -/
public theorem quotient_original : quotientOutput =
    RefinementProgram.outputSum ((quarters.flatMap rows.get).map program) :=
  congrArg RefinementProgram.outputSum programs_original.symm

/-- Adopt both actual whole folds through the genuine saved quarter controllers and original twelve-row order. -/
private def compared := RefinementProgram.outputSum_flatMap_compare_ofObservations
  source rows.get program (fun quarter => (Sources.banks.get quarter).output) heads.get
  (fun quarter => (Sources.banks.get quarter).output_original) heads_original outputs.get
  (fun quarter => (outputs_original quarter).trans
    (congrArg RefinementProgram.outputSum (words_rows quarter)))
  meanings.get quarters output quotientOutput output_original quotient_original

/-- The whole comparison keeps both supplied original output objects literally. -/
private theorem compared_original : compared.first = output ∧ compared.last = quotientOutput :=
  RefinementProgram.outputSum_flatMap_compare_ofObservations_original
    source rows.get program (fun quarter => (Sources.banks.get quarter).output) heads.get
    (fun quarter => (Sources.banks.get quarter).output_original) heads_original outputs.get
    (fun quarter => (outputs_original quarter).trans
      (congrArg RefinementProgram.outputSum (words_rows quarter)))
    meanings.get quarters output quotientOutput output_original quotient_original

/-- Actual whole-interval source geometry identifies the two retained outputs without an integer premise. -/
public def source_meaning : Equivalence.NamedEquivalent output.name quotientOutput.name :=
  compared.onOutputs output quotientOutput compared_original.1 compared_original.2

/-- The unchanged geometric quotient fold has the same genuine original twelve-programme provenance. -/
private theorem quotient_geometric_original : quotientView =
    RefinementProgram.geometricSum (Source.Occurrences.indices.map program) :=
  congrArg RefinementProgram.geometricSum
    (Source.Occurrences.programs_readback quotientPrograms target_length).symm

/-- Adopt both original quotient whole observations using the same newly saved twelve heads. -/
private def quotient_meaning : Equivalence.NamedEquivalent quotientOutput.name quotientView.toApproximation.toNamed :=
  RefinementProgram.outputSum_equivalent_geometricSum_ofObservations program heads.get heads_original
    Source.Occurrences.indices quotientOutput quotientView
    (congrArg RefinementProgram.outputSum
      (Source.Occurrences.programs_readback quotientPrograms target_length).symm)
    quotient_geometric_original

/-- The same constructed quarter-source output also reads the unchanged original quotient geometric fold. -/
private def geometric_meaning : Equivalence.NamedEquivalent output.name quotientView.toApproximation.toNamed :=
  source_meaning.trans quotient_meaning

end Observations

section Assignments

open Purelib.Geometry.Projective
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space.Sphere.Stereographic

/-- Each retained original restoring span is strictly positive. -/
private theorem window_positive (slot : Fin 3) : 0 < (windows slot).2 := by
  have actual : ∀ slot : Fin 3, 0 < (windows slot).2 := by decide
  exact actual slot

/-- The earliest original window containing a quarter point has a genuine bounded inverse parameter.

The same retained interval chain selects the original occurrence. Its actual
restoring expression is defined and reads the supplied point on the original
sphere boundary, whose original overlap witness is preserved.
-/
public theorem located_readback (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let location := PartitionInterval.Chain.locate
      (fun slot : Fin 3 => (⟨map slot 0, map slot 1⟩ : PartitionInterval)) time slots 0 1 chain
      (by decide) lower upper
    let slot := location.entry
    let parameter := ((time - (windows slot).1) / (1 + (windows slot).1 * time)) / (windows slot).2
    location.Earliest ∧ 0 ≤ parameter ∧ parameter ≤ 1 ∧
      (Circle.Parameter.restore (windows slot).1).Defined
        (Cast.Path.ofCoordinate (parameter * (windows slot).2)) ∧
      map slot parameter = time ∧
      Source.point (Sector.base quarter) (windows slot).1 (parameter * (windows slot).2) =
        boundaries.point quarter 1 time ∧
      Transition.Overlap (Source.point (Sector.base quarter) (windows slot).1 (parameter * (windows slot).2)) := by
  let interval := fun slot : Fin 3 => (⟨map slot 0, map slot 1⟩ : PartitionInterval)
  let location := PartitionInterval.Chain.locate interval time slots 0 1 chain (by decide) lower upper
  let slot := location.entry
  let parameter := ((time - (windows slot).1) / (1 + (windows slot).1 * time)) / (windows slot).2
  let matrix : Matrix2 Rational :=
    ⟨(windows slot).2, (windows slot).1, -((windows slot).1 * (windows slot).2), 1⟩
  have valueOriginal (input : Rational) : Homography.Parameter.value matrix input = map slot input := by
    apply congrArg₂ (fun numerator denominator : Rational => numerator / denominator)
    · dsimp only [matrix, Homography.Parameter.numerator, map, Circle.Parameter.windowValue]
      ring1
    · dsimp only [matrix, Homography.Parameter.denominator, map, Circle.Parameter.windowValue]
      ring1
  have determinant : 0 < matrix.determinant := by
    have original : matrix.determinant = (1 + (windows slot).1 ^ 2) * (windows slot).2 := by
      dsimp only [matrix, Matrix2.determinant]
      ring1
    rewrite [original]
    exact Arithmetic.mul_pos_direct
      (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct (windows slot).1))
      (window_positive slot)
  have initialPositive : 0 < Homography.Parameter.denominator matrix 0 := by
    have original : Homography.Parameter.denominator matrix 0 = 1 := by
      dsimp only [matrix, Homography.Parameter.denominator]
      ring1
    rewrite [original]
    decide
  have terminalPositive : 0 < Homography.Parameter.denominator matrix 1 := by
    have original : Homography.Parameter.denominator matrix 1 = 1 - (windows slot).1 * (windows slot).2 := by
      dsimp only [matrix, Homography.Parameter.denominator]
      ring1
    rewrite [original]
    exact Circle.Parameter.restore_denominator_pos (window_bounds slot).1 (window_bounds slot).2.1
      (window_bounds slot).2.2.2.1
  have selected : Homography.Parameter.value matrix 0 ≤ time ∧ time ≤ Homography.Parameter.value matrix 1 := by
    rewrite [valueOriginal 0, valueOriginal 1]
    exact ⟨location.lower, location.upper⟩
  have inverse := Homography.Parameter.inverse_mem matrix 0 1 time determinant
    initialPositive terminalPositive selected
  have inverseOriginal : Homography.Parameter.value matrix.adjugate time = parameter := by
    calc
      _ = (time - (windows slot).1) / ((1 + (windows slot).1 * time) * (windows slot).2) := by
        apply congrArg₂ (fun numerator denominator : Rational => numerator / denominator)
        · dsimp only [matrix, Matrix2.adjugate, Homography.Parameter.numerator]
          ring1
        · dsimp only [matrix, Matrix2.adjugate, Homography.Parameter.denominator]
          ring1
      _ = parameter := by
        dsimp only [parameter]
        simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
        ring1
  rewrite [inverseOriginal] at inverse
  rcases inverse with ⟨_inversePositive, parameterLower, parameterUpper, inverseReading⟩
  have guard : 1 - (windows slot).1 * ((windows slot).2 * parameter) ≠ 0 := by
    have actual := Homography.Parameter.denominator_positive_between matrix 0 1 parameter
      initialPositive terminalPositive ⟨parameterLower, parameterUpper⟩
    have original : Homography.Parameter.denominator matrix parameter =
        1 - (windows slot).1 * ((windows slot).2 * parameter) := by
      dsimp only [matrix, Homography.Parameter.denominator]
      ring1
    exact original ▸ actual.ne'
  have reading : map slot parameter = time := (valueOriginal parameter).symm.trans inverseReading
  have originalGuard : 1 - (windows slot).1 * (parameter * (windows slot).2) ≠ 0 := by
    rewrite [Fraction.Field.mul_comm parameter (windows slot).2]
    exact guard
  have scalarReading : ((windows slot).1 + (windows slot).2 * parameter) /
      (1 - (windows slot).1 * ((windows slot).2 * parameter)) = time := reading
  have pointOriginal :
      Source.point (Sector.base quarter) (windows slot).1 (parameter * (windows slot).2) =
        boundaries.point quarter 1 time := by
    rewrite [boundaries.arc_point]
    change (⟨((Circle.circle (Sector.base quarter)).point
      (((windows slot).1 + parameter * (windows slot).2) /
        (1 - (windows slot).1 * (parameter * (windows slot).2)))).re,
      ((Circle.circle (Sector.base quarter)).point
        (((windows slot).1 + parameter * (windows slot).2) /
          (1 - (windows slot).1 * (parameter * (windows slot).2)))).im⟩ : Point Rational) = _
    rewrite [Fraction.Field.mul_comm parameter (windows slot).2, scalarReading]
    rfl
  exact ⟨PartitionInterval.Chain.locate_earliest interval time slots 0 1 chain (by decide) lower upper,
    parameterLower, parameterUpper, Circle.Parameter.restore_defined _ _ originalGuard, reading,
    pointOriginal, pointOriginal.symm ▸ boundaries.arc_overlap quarter time⟩

/-- The selected window reads the same original twelve-occurrence programme and its genuine pullback admissions. -/
public theorem located_admission (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let location := PartitionInterval.Chain.locate
      (fun slot : Fin 3 => (⟨map slot 0, map slot 1⟩ : PartitionInterval)) time slots 0 1 chain
      (by decide) lower upper
    let slot := location.entry
    Source.Occurrences.quadrant (index quarter slot) = quarter ∧
      Source.Occurrences.window (index quarter slot) = windows slot ∧
      Source.Occurrences.programAt programs original_length (index quarter slot) = original quarter slot ∧
      Circle.Logarithm.RestoredAdmission (canonicalDifferentials quarter) (original quarter slot)
        (windows slot).1 (windows slot).2 ∧
      (target quarter slot).Admits (fun parameter => coefficient quarter (map slot parameter) *
        (⟨tangent slot parameter, 0⟩ : Canonical)) :=
  ⟨index_quadrant _ _, index_window _ _, rfl, original_admitted _ _, admitted _ _⟩

/-- The earliest retained window supplies the actual two-chart image, signed tangent and original source admission.

The original closed interval chain selects the same occurrence at shared
cuts. Its computed inverse parameter retains its bounds, map readback and
original restoring programme. The actual original overlap differential
transports both stored arc tangents, including the nonlinear reversal sign.
-/
private theorem located_transition (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let location := PartitionInterval.Chain.locate
      (fun slot : Fin 3 => (⟨map slot 0, map slot 1⟩ : PartitionInterval)) time slots 0 1 chain
      (by decide) lower upper
    let slot := location.entry
    let parameter := ((time - (windows slot).1) / (1 + (windows slot).1 * time)) / (windows slot).2
    location.Earliest ∧ 0 ≤ parameter ∧ parameter ≤ 1 ∧ map slot parameter = time ∧
      Transition.map.eval (Source.point (Sector.base quarter) (windows slot).1 (parameter * (windows slot).2)) =
        boundaries.point (Quadrant.reflected quarter) 1 (Circle.reverseQuarter time) ∧
      (data quarter time).image =
        boundaries.point (Quadrant.reflected quarter) 1 (Circle.reverseQuarter time) ∧
      Point.Vector.transform (data quarter time).jacobian
          (⟨((preparations.get quarter).differential.tangent time).re,
            ((preparations.get quarter).differential.tangent time).im⟩ : Point Rational) =
        (let targetVelocity := (preparations.get (Quadrant.reflected quarter)).differential.tangent
          (Circle.reverseQuarter time) * (⟨-2 / (1 + time) ^ 2, 0⟩ : Canonical)
        (⟨targetVelocity.re, targetVelocity.im⟩ : Point Rational)) ∧
      Source.Occurrences.programAt programs original_length (index quarter slot) = original quarter slot ∧
      (target quarter slot).Admits (fun input => coefficient quarter (map slot input) *
        (⟨tangent slot input, 0⟩ : Canonical)) := by
  rcases located_readback quarter time lower upper with
    ⟨earliest, parameterLower, parameterUpper, _defined, reading, pointReading, _overlap⟩
  refine ⟨earliest, parameterLower, parameterUpper, reading, ?_, ?_⟩
  · rewrite [pointReading]
    exact boundaries.arc_transition quarter time lower
  · refine ⟨(data quarter time).image_eq.trans (boundaries.arc_transition quarter time lower),
      ?_, (located_admission quarter time lower upper).2.2.1,
      (located_admission quarter time lower upper).2.2.2.2⟩
    have actual := boundaries.arc_transition_tangent preparations quarter time (data quarter time) lower
    exact actual

/-- Genuine reversal complements the same selected parameter and uses its original reversed source admission.

This keeps the original forward location and its endpoint convention. The
reversed expression and programme use the original reversal operations;
no new selector in the oppositely ordered window list is asserted.
-/
private theorem located_reversed (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let location := PartitionInterval.Chain.locate
      (fun slot : Fin 3 => (⟨map slot 0, map slot 1⟩ : PartitionInterval)) time slots 0 1 chain
      (by decide) lower upper
    let slot := location.entry
    let parameter := ((time - (windows slot).1) / (1 + (windows slot).1 * time)) / (windows slot).2
    0 ≤ 1 - parameter ∧ 1 - parameter ≤ 1 ∧
      (Circle.Parameter.restoreReverse (windows slot).1 (windows slot).2).Defined
        (Cast.Path.ofCoordinate (1 - parameter)) ∧
      (Circle.Parameter.restoreReverse (windows slot).1 (windows slot).2).eval
        (Cast.Path.ofCoordinate (1 - parameter)) = Cast.Path.ofCoordinate time ∧
      Circle.Logarithm.ReversedRestoredAdmission (canonicalDifferentials quarter)
        (original quarter slot).reverseParameter (windows slot).1 (windows slot).2 := by
  let interval := fun slot : Fin 3 => (⟨map slot 0, map slot 1⟩ : PartitionInterval)
  let location := PartitionInterval.Chain.locate interval time slots 0 1 chain (by decide) lower upper
  let slot := location.entry
  let parameter := ((time - (windows slot).1) / (1 + (windows slot).1 * time)) / (windows slot).2
  rcases located_readback quarter time lower upper with
    ⟨_earliest, parameterLower, parameterUpper, domain, reading, _pointOriginal, _overlap⟩
  have reverseLower := Arithmetic.sub_nonneg_direct parameterUpper
  have reverseUpper : 1 - parameter ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct parameterLower 1).trans_eq (by ring1)
  have involution : 1 - (1 - parameter) = parameter := by ring1
  have guard : 1 - (windows slot).1 * ((1 - (1 - parameter)) * (windows slot).2) ≠ 0 := by
    rewrite [involution]
    intro zero
    apply domain
    rewrite [Circle.Parameter.restore_denominator, zero]
    rfl
  refine ⟨reverseLower, reverseUpper, Circle.Parameter.restoreReverse_defined _ _ _ guard, ?_,
    Circle.Logarithm.restored_admission_reversed (original_admitted quarter slot)⟩
  rewrite [Circle.Parameter.restoreReverse_eval _ _ _ guard, involution]
  have original := Circle.Parameter.window_value (window_bounds slot).1 (window_bounds slot).2.1
    (window_bounds slot).2.2.1 (window_bounds slot).2.2.2.1 parameterLower parameterUpper
  rewrite [Fraction.Field.mul_comm (windows slot).2 parameter] at original
  change (Circle.Parameter.restore (windows slot).1).eval
    (Cast.Path.ofCoordinate (parameter * (windows slot).2)) = Cast.Path.ofCoordinate (map slot parameter) at original
  exact original.trans (congrArg Cast.Path.ofCoordinate reading)

/-- Actual shared cut points select the earlier retained window, including the original interval endpoints. -/
private theorem located_cuts :
    (PartitionInterval.Chain.locate
      (fun slot : Fin 3 => (⟨map slot 0, map slot 1⟩ : PartitionInterval)) (1 / 3) slots 0 1 chain
      (by decide) (by decide) (by decide)).entry = 0 ∧
    (PartitionInterval.Chain.locate
      (fun slot : Fin 3 => (⟨map slot 0, map slot 1⟩ : PartitionInterval)) (2 / 3) slots 0 1 chain
      (by decide) (by decide) (by decide)).entry = 1 := by
  let interval := fun slot : Fin 3 => (⟨map slot 0, map slot 1⟩ : PartitionInterval)
  let first : PartitionInterval.Location slots interval (1 / 3) :=
    .ofIndex ⟨0, by decide⟩ (by decide) (by decide)
  let second : PartitionInterval.Location slots interval (2 / 3) :=
    .ofIndex ⟨1, by decide⟩ (by decide) (by decide)
  have firstEarliest : first.Earliest := by
    intro previous _bound before
    change previous < 0 at before
    nomatch before
  have secondEarliest : second.Earliest := by
    intro previous _bound before
    change previous < 1 at before
    cases previous with
    | zero =>
      change ¬(2 / 3 : Rational) ≤ map 0 1
      have endpoint : map 0 1 = 1 / 3 := by decide
      rewrite [endpoint]
      decide
    | succ previous =>
      have empty : previous < 0 := Nat.lt_of_succ_lt_succ before
      nomatch empty
  have firstIndex := PartitionInterval.Location.index_eq_of_earliest
    (PartitionInterval.Chain.locate_earliest interval (1 / 3) slots 0 1 chain
      (by decide) (by decide) (by decide)) firstEarliest
  have secondIndex := PartitionInterval.Location.index_eq_of_earliest
    (PartitionInterval.Chain.locate_earliest interval (2 / 3) slots 0 1 chain
      (by decide) (by decide) (by decide)) secondEarliest
  exact ⟨congrArg (fun index : Fin slots.length => slots[index.val]'index.isLt) firstIndex,
    congrArg (fun index : Fin slots.length => slots[index.val]'index.isLt) secondIndex⟩

end Assignments

section CompositeAdmissions

open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm (Parameterization Admission)

/-- The selected original nonlinear window admits its same programme's genuine reversed composition.

The supplied composite retains the original rational composition equation.
Its actual domain and signed formal derivative derive the reversal law;
the existing full logarithmic admission then transports the same original
programme, without rebuilding a source cell, head or observation.
-/
private theorem located_composite_admission (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) (composite : RationalPolynomial)
    (compositeOriginal :
      let location := PartitionInterval.Chain.locate
        (fun slot : Fin 3 => (⟨map slot 0, map slot 1⟩ : PartitionInterval)) time slots 0 1 chain
        (by decide) lower upper
      composite = RationalPolynomial.compose
        (Circle.Logarithm.sourceMap (windows location.entry).1 (windows location.entry).2)
        (RationalPolynomial.affine 1 (-1))) :
    let location := PartitionInterval.Chain.locate
      (fun slot : Fin 3 => (⟨map slot 0, map slot 1⟩ : PartitionInterval)) time slots 0 1 chain
      (by decide) lower upper
    let slot := location.entry
    location.Earliest ∧
      Parameterization.ReversalLaw (Circle.Logarithm.sourceMap (windows slot).1 (windows slot).2) composite ∧
      Admission (canonicalDifferentials quarter) (original quarter slot).reverseParameter composite := by
  let interval := fun slot : Fin 3 => (⟨map slot 0, map slot 1⟩ : PartitionInterval)
  let location := PartitionInterval.Chain.locate interval time slots 0 1 chain (by decide) lower upper
  let slot := location.entry
  let sourceMap := Circle.Logarithm.sourceMap (windows slot).1 (windows slot).2
  have construction : composite = RationalPolynomial.compose sourceMap (RationalPolynomial.affine 1 (-1)) :=
    compositeOriginal
  have parameterization := Circle.Logarithm.sourceMap_parameterization sourceMap
    (windows slot).1 (windows slot).2 rfl (window_bounds slot).1 (window_bounds slot).2.1
    (window_bounds slot).2.2.1 (window_bounds slot).2.2.2.1
  have relation : Parameterization.ReversalLaw sourceMap composite :=
    Parameterization.reversal_of_compose sourceMap (RationalPolynomial.affine 1 (-1)) composite
      parameterization.defined rfl construction
  rcases located_admission quarter time lower upper with
    ⟨_quadrantOriginal, _windowOriginal, _programOriginal, actual, _targetAdmitted⟩
  have forward := Circle.Logarithm.sourceMap_admission (Sector.base quarter)
    (Sector.Boundaries.base_nonzero quarter) (canonicalDifferentials quarter) (original quarter slot)
    (windows slot).1 (windows slot).2 actual sourceMap rfl (window_bounds slot).1 (window_bounds slot).2.1
    (window_bounds slot).2.2.1 (window_bounds slot).2.2.2.1
  exact ⟨PartitionInterval.Chain.locate_earliest interval time slots 0 1 chain (by decide) lower upper,
    relation, Admission.reverseParameter forward relation⟩

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

/-- The shared original affine map reverses the unit source parameter. -/
private def reversalParameter : RationalPolynomial := RationalPolynomial.affine 1 (-1)

/-- The retained shared parameter has its exact original affine construction. -/
private theorem reversalParameter_original : reversalParameter = RationalPolynomial.affine 1 (-1) := rfl

/-- Retain the three original nonlinear window composites once, sharing the same reversal parameter. -/
private def reversedParameters : VectorData RationalPolynomial 3 := vectorOfFn fun slot =>
  RationalPolynomial.compose (Circle.Logarithm.sourceMap (windows slot).1 (windows slot).2) reversalParameter

/-- Each stored composite retains its original window and the same shared reversal parameter. -/
private theorem reversedParameters_original (slot : Fin 3) : reversedParameters.get slot =
    RationalPolynomial.compose (Circle.Logarithm.sourceMap (windows slot).1 (windows slot).2) reversalParameter :=
  vectorOfFn_apply _ slot

/-- The actual retained composite supplies the original affine-composition equation needed by admission. -/
private theorem reversedParameters_factory (slot : Fin 3) : reversedParameters.get slot =
    RationalPolynomial.compose (Circle.Logarithm.sourceMap (windows slot).1 (windows slot).2)
      (RationalPolynomial.affine 1 (-1)) :=
  (reversedParameters_original slot).trans
    (congrArg (RationalPolynomial.compose (Circle.Logarithm.sourceMap (windows slot).1 (windows slot).2))
      reversalParameter_original)

/-- The same earliest source-window location consumes its retained composite without a supplied factory premise.

The original programme and genuine differential remain selected by the
same retained window. Its stored composition equation derives reversal
and full coefficient admission through the original checked adapter.
-/
private theorem reversedParameters_admission (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let location := PartitionInterval.Chain.locate
      (fun slot : Fin 3 => (⟨map slot 0, map slot 1⟩ : PartitionInterval)) time slots 0 1 chain
      (by decide) lower upper
    let slot := location.entry
    location.Earliest ∧
      Parameterization.ReversalLaw (Circle.Logarithm.sourceMap (windows slot).1 (windows slot).2)
        (reversedParameters.get slot) ∧
      Admission (canonicalDifferentials quarter) (original quarter slot).reverseParameter
        (reversedParameters.get slot) := by
  let location := PartitionInterval.Chain.locate
    (fun slot : Fin 3 => (⟨map slot 0, map slot 1⟩ : PartitionInterval)) time slots 0 1 chain
    (by decide) lower upper
  exact located_composite_admission quarter time lower upper (reversedParameters.get location.entry)
    (reversedParameters_factory location.entry)

/-- The same retained chain selects its actual first and last original occurrences at the unit endpoints. -/
private theorem located_endpoints :
    (PartitionInterval.Chain.locate
      (fun slot : Fin 3 => (⟨map slot 0, map slot 1⟩ : PartitionInterval)) 0 slots 0 1 chain
      (by decide) (by decide) (by decide)).entry = 0 ∧
    (PartitionInterval.Chain.locate
      (fun slot : Fin 3 => (⟨map slot 0, map slot 1⟩ : PartitionInterval)) 1 slots 0 1 chain
      (by decide) (by decide) (by decide)).entry = 2 := by
  let interval := fun slot : Fin 3 => (⟨map slot 0, map slot 1⟩ : PartitionInterval)
  let first : PartitionInterval.Location slots interval 0 :=
    .ofIndex ⟨0, by decide⟩ (by decide) (by decide)
  let last : PartitionInterval.Location slots interval 1 :=
    .ofIndex ⟨2, by decide⟩ (by decide) (by decide)
  have firstEarliest : first.Earliest := by
    intro previous _bound before
    change previous < 0 at before
    nomatch before
  have lastEarliest : last.Earliest := by
    intro previous _bound before
    change previous < 2 at before
    cases previous with
    | zero =>
      change ¬(1 : Rational) ≤ map 0 1
      have endpoint : map 0 1 = 1 / 3 := by decide
      rewrite [endpoint]
      decide
    | succ previous =>
      cases previous with
      | zero =>
        change ¬(1 : Rational) ≤ map 1 1
        have endpoint : map 1 1 = 2 / 3 := by decide
        rewrite [endpoint]
        decide
      | succ previous =>
        have empty : previous < 0 := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ before)
        nomatch empty
  have firstIndex := PartitionInterval.Location.index_eq_of_earliest
    (PartitionInterval.Chain.locate_earliest interval 0 slots 0 1 chain
      (by decide) (by decide) (by decide)) firstEarliest
  have lastIndex := PartitionInterval.Location.index_eq_of_earliest
    (PartitionInterval.Chain.locate_earliest interval 1 slots 0 1 chain
      (by decide) (by decide) (by decide)) lastEarliest
  exact ⟨congrArg (fun index : Fin slots.length => slots[index.val]'index.isLt) firstIndex,
    congrArg (fun index : Fin slots.length => slots[index.val]'index.isLt) lastIndex⟩

/-- All twelve original quadrant/window programmes admit their actual retained reversed maps. -/
private theorem reversedParameters_all_admitted (quarter : Quadrant) (slot : Fin 3) :
    Admission (canonicalDifferentials quarter) (original quarter slot).reverseParameter
      (reversedParameters.get slot) := by
  have first := (reversedParameters_admission quarter 0 (by decide) (by decide)).2.2
  have middle := (reversedParameters_admission quarter (2 / 3) (by decide) (by decide)).2.2
  have last := (reversedParameters_admission quarter 1 (by decide) (by decide)).2.2
  rewrite [located_endpoints.1] at first
  rewrite [located_cuts.2] at middle
  rewrite [located_endpoints.2] at last
  have cases : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide
  rcases cases slot with rfl | rfl | rfl
  · exact first
  · exact middle
  · exact last

/-- The exact endpoint and shared-cut selections retain complete original programme and map pointers. -/
private theorem reversedParameters_cuts (quarter : Quadrant) :
    let interval := fun slot : Fin 3 => (⟨map slot 0, map slot 1⟩ : PartitionInterval)
    let initial := PartitionInterval.Chain.locate interval 0 slots 0 1 chain
      (by decide) (by decide) (by decide)
    let firstCut := PartitionInterval.Chain.locate interval (1 / 3) slots 0 1 chain
      (by decide) (by decide) (by decide)
    let lastCut := PartitionInterval.Chain.locate interval (2 / 3) slots 0 1 chain
      (by decide) (by decide) (by decide)
    let terminal := PartitionInterval.Chain.locate interval 1 slots 0 1 chain
      (by decide) (by decide) (by decide)
    (original quarter initial.entry, reversedParameters.get initial.entry) =
        (original quarter 0, reversedParameters.get 0) ∧
      (original quarter firstCut.entry, reversedParameters.get firstCut.entry) =
        (original quarter 0, reversedParameters.get 0) ∧
      (original quarter lastCut.entry, reversedParameters.get lastCut.entry) =
        (original quarter 1, reversedParameters.get 1) ∧
      (original quarter terminal.entry, reversedParameters.get terminal.entry) =
        (original quarter 2, reversedParameters.get 2) :=
  ⟨congrArg (fun slot : Fin 3 => (original quarter slot, reversedParameters.get slot)) located_endpoints.1,
    congrArg (fun slot : Fin 3 => (original quarter slot, reversedParameters.get slot)) located_cuts.1,
    congrArg (fun slot : Fin 3 => (original quarter slot, reversedParameters.get slot)) located_cuts.2,
    congrArg (fun slot : Fin 3 => (original quarter slot, reversedParameters.get slot)) located_endpoints.2⟩

end CompositeAdmissions

end Purelib.Examples.Geometry.Sphere.QuotientTrace.Windows

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Polygon.Turning (Segment)
open Purelib.Geometry.Rational.Polygon
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

/-- The exact retained raw-chord bank is read without constructing another cover or comparison. -/
public abbrev geometry := chordRows

/-- Retain the genuinely missing bounded occurrence lists once for all count, realization and source readers. -/
@[expose] public def positions : DependentVector (fun quarter : Quadrant => List (Fin (leaves.get quarter).length)) :=
  .ofFn fun quarter => (geometry.get quarter).positions

/-- Every saved occurrence list retains the exact original chord-index enumeration. -/
private theorem positions_original (quarter : Quadrant) : positions.get quarter = (geometry.get quarter).positions :=
  DependentVector.ofFn_get _ quarter

/-- The same original chord preparation is adopted at its actual affine curve presentation. -/
@[expose] public def views (quarter : Quadrant) (index : Fin (leaves.get quarter).length) :
    Prepared (Line.segment ((geometry.get quarter).first index) ((geometry.get quarter).last index)) 0 1 :=
  ((geometry.get quarter).preparations.get index).cast ((geometry.get quarter).curves_original index)
/-- Affine curve adoption preserves the complete original cleared edge. -/
private theorem views_edge (quarter : Quadrant) (index : Fin (leaves.get quarter).length) :
    (views quarter index).edge = ((geometry.get quarter).preparations.get index).edge :=
  ((geometry.get quarter).preparations.get index).cast_edge ((geometry.get quarter).curves_original index)
/-- Each saved chord has its true affine real-coordinate expression at every parameter. -/
private theorem real (quarter : Quadrant) (index : Fin (leaves.get quarter).length) (time : Rational) :
    ((geometry.get quarter).preparations.get index).edge.realPart.eval time =
      ((geometry.get quarter).first index).re + time *
        (((geometry.get quarter).last index).re - ((geometry.get quarter).first index).re) :=
  (congrArg (fun edge : PolynomialEdge => edge.realPart.eval time) (views_edge quarter index)).symm.trans
    (Line.segment_edge_real _ _ (views quarter index) time)
/-- The same actual chord has its genuine affine imaginary-coordinate expression. -/
public theorem imaginary (quarter : Quadrant) (index : Fin (leaves.get quarter).length) (time : Rational) :
    ((geometry.get quarter).preparations.get index).edge.imagPart.eval time =
      ((geometry.get quarter).first index).im + time *
        (((geometry.get quarter).last index).im - ((geometry.get quarter).first index).im) :=
  (congrArg (fun edge : PolynomialEdge => edge.imagPart.eval time) (views_edge quarter index)).symm.trans
    (Line.segment_edge_imaginary _ _ (views quarter index) time)
/-- The original strict physical leaf certifies the same chosen endpoint coordinate product. -/
private theorem sameSign (quarter : Quadrant) (index : Fin (leaves.get quarter).length) :
    0 < (if ((geometry.get quarter).cell index).axis then ((geometry.get quarter).first index).im else
        ((geometry.get quarter).first index).re) *
      (if ((geometry.get quarter).cell index).axis then ((geometry.get quarter).last index).im else
        ((geometry.get quarter).last index).re) :=
  (((geometry.get quarter).source index).segment_endpoint_floor
    ((geometry.get quarter).cell index).axis ((geometry.get quarter).cell index).pivot
    ((geometry.get quarter).cell index).pivot_axis ((geometry.get quarter).cell index).pivotCertificate
    ((geometry.get quarter).first index) ((geometry.get quarter).last index)
    ((geometry.get quarter).first_point index) ((geometry.get quarter).last_point index)
    (defined quarter _) (defined quarter _) ((geometry.get quarter).minima index)
    ((geometry.get quarter).minima_source index)).2.2.2
/-- The same independent raw scan retains its strict whole-interval coordinate products. -/
public theorem products (quarter : Quadrant) (index : Fin (leaves.get quarter).length) :
    ((geometry.get quarter).comparisons.get index).CoordinateProducts ((geometry.get quarter).cell index).axis := by
  let compared := ((geometry.get quarter).comparisons.get index).cast (views_edge quarter index).symm
  have actual := (views quarter index).segment_coordinate_products
    ((geometry.get quarter).first index) ((geometry.get quarter).last index)
    compared ((geometry.get quarter).cell index).axis (sameSign quarter index)
  intro time inside
  have insideView : compared.interval.Contains time := by
    dsimp only [compared]
    rewrite [Comparison.cast_interval]
    exact inside
  have retained := actual time insideView
  dsimp only [compared] at retained
  rewrite [Comparison.cast_interval, views_edge quarter index] at retained
  exact retained
/-- Construct only missing normalized segments from the same independently scanned raw chord rows.
Each original comparison, strict leaf and cached physical endpoint remains
the source owner. The original normalization constructs its genuine edge
and independent comparison once, with the full signed turn retained.
-/
public def segments : DependentVector (fun quarter : Quadrant => DependentVector
    (fun index : Fin (leaves.get quarter).length => Segment
      ((geometry.get quarter).comparisons.get index).traversal.initial.direction
      ((geometry.get quarter).comparisons.get index).traversal.turn)) := .ofFn fun quarter => .ofFn fun index =>
  Segment.ofAffineComparison ((geometry.get quarter).comparisons.get index)
    ((geometry.get quarter).first index) ((geometry.get quarter).last index)
    (real quarter index) (imaginary quarter index)
    ((geometry.get quarter).preparations.get index).edge_start
    ((geometry.get quarter).preparations.get index).edge_stop
    ((geometry.get quarter).cell index).axis (products quarter index)
/-- Each retained normalized row has its same original raw-comparison constructor provenance. -/
private theorem segments_original (quarter : Quadrant) (index : Fin (leaves.get quarter).length) :
    (segments.get quarter).get index = Segment.ofAffineComparison ((geometry.get quarter).comparisons.get index)
      ((geometry.get quarter).first index) ((geometry.get quarter).last index)
      (real quarter index) (imaginary quarter index)
      ((geometry.get quarter).preparations.get index).edge_start
      ((geometry.get quarter).preparations.get index).edge_stop
      ((geometry.get quarter).cell index).axis (products quarter index) := by
  dsimp only [segments]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl
/-- Only the missing admitted radial programs and heads are constructed on the saved normalized segments. -/
public def sourceRows : DependentVector (fun quarter : Quadrant => DependentVector
    (fun index : Fin (leaves.get quarter).length => Segment.Sources ((segments.get quarter).get index))) :=
  .ofFn fun quarter => .ofFn fun index => Segment.sources ((segments.get quarter).get index)
/-- The same original raw terminal sample remains the realized normalized segment endpoint. -/
public theorem terminal (quarter : Quadrant) (index : Fin (leaves.get quarter).length) :
    ((segments.get quarter).get index).product =
      ((geometry.get quarter).comparisons.get index).traversal.terminal.direction := by
  have exact := Segment.ofAffineComparison_product ((geometry.get quarter).comparisons.get index)
    ((geometry.get quarter).first index) ((geometry.get quarter).last index)
    (real quarter index) (imaginary quarter index)
    ((geometry.get quarter).preparations.get index).edge_start
    ((geometry.get quarter).preparations.get index).edge_stop
    ((geometry.get quarter).cell index).axis (products quarter index)
  exact (congrArg Segment.product (segments_original quarter index)).trans exact

/-- Each new radial source scan retains the complete count of its same independently scanned raw chord. -/
public theorem crossings (quarter : Quadrant) (index : Fin (leaves.get quarter).length) :
    ((sourceRows.get quarter).get index).comparison.traversal.crossings =
      ((geometry.get quarter).comparisons.get index).traversal.crossings :=
  Segment.Sources.crossings_eq ((geometry.get quarter).comparisons.get index)
    ((segments.get quarter).get index) ((sourceRows.get quarter).get index)

/-- Cache the actual independent normalized-source counts once in the original physical chord order. -/
@[expose] public def counts : VectorData Int 4 := vectorOfFn fun quarter =>
  ((positions.get quarter).map (fun index =>
    ((sourceRows.get quarter).get index).comparison.traversal.crossings)).foldr Int.add 0

/-- Actual retained segment correspondence identifies every source-row count with the original root scanner. -/
private theorem counts_original (quarter : Quadrant) : counts.get quarter =
    (quotientComparisons.get quarter).traversal.crossings :=
  (vectorOfFn_apply _ quarter).trans
    ((congrArg (fun values : List Int => values.foldr Int.add 0)
      (Map.map_congr_left (fun index _ => crossings quarter index))).trans
        ((congrArg (fun entries => (entries.map (fun index =>
          ((geometry.get quarter).comparisons.get index).traversal.crossings)).foldr Int.add 0)
          (positions_original quarter)).trans (chord_crossings quarter)))

/-- The complete new source-row inventory retains the separately derived signed quotient count. -/
private theorem whole_count : counts.get 0 + counts.get 1 + counts.get 2 + counts.get 3 = -2 := by
  rewrite [counts_original 0, counts_original 1, counts_original 2, counts_original 3]
  rewrite [FramePath.quotient_crossings (preparations.get 0) (traces.get 0) (quotientComparisons.get 0),
    FramePath.quotient_crossings (preparations.get 1) (traces.get 1) (quotientComparisons.get 1),
    FramePath.quotient_crossings (preparations.get 2) (traces.get 2) (quotientComparisons.get 2),
    FramePath.quotient_crossings (preparations.get 3) (traces.get 3) (quotientComparisons.get 3)]
  decide

end Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial.Realized

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Polygon.Turning (Segment Realization)
open Purelib.Geometry.Rational.Polygon
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Topology.Chain
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

/-- The same raw affine chord curve is defined at every original rational parameter. -/
private theorem raw_defined (quarter : Quadrant) (index : Fin (leaves.get quarter).length) (time : Rational) :
    ((geometry.get quarter).curves index).denominatorAt time ≠ 0 :=
  Eq.mpr (congrArg (fun curve : RationalCurve => curve.denominatorAt time ≠ 0)
    ((geometry.get quarter).curves_original index))
    (Line.segment_defined ((geometry.get quarter).first index) ((geometry.get quarter).last index) time)

/-- The actual raw initial sample is the same retained physical first point of its original chord. -/
private theorem first_point (quarter : Quadrant) (index : Fin (leaves.get quarter).length) :
    ((geometry.get quarter).curves index).point
      ((geometry.get quarter).comparisons.get index).interval.lower = (geometry.get quarter).first index :=
  (congrArg (fun time => ((geometry.get quarter).curves index).point time)
    (((geometry.get quarter).comparisons.get index).start_eq.trans
      ((geometry.get quarter).preparations.get index).edge_start)).trans
    ((congrArg (fun curve : RationalCurve => curve.point 0) ((geometry.get quarter).curves_original index)).trans
      (Line.segment_endpoints ((geometry.get quarter).first index) ((geometry.get quarter).last index)).1)

/-- The actual raw terminal sample reads its same retained physical last point. -/
private theorem last_point (quarter : Quadrant) (index : Fin (leaves.get quarter).length) :
    ((geometry.get quarter).curves index).point
      ((geometry.get quarter).comparisons.get index).interval.upper = (geometry.get quarter).last index :=
  (congrArg (fun time => ((geometry.get quarter).curves index).point time)
    (((geometry.get quarter).comparisons.get index).stop_eq.trans
      ((geometry.get quarter).preparations.get index).edge_stop)).trans
    ((congrArg (fun curve : RationalCurve => curve.point 1) ((geometry.get quarter).curves_original index)).trans
      (Line.segment_endpoints ((geometry.get quarter).first index) ((geometry.get quarter).last index)).2)

/-- Positive original denominator clearing identifies the same raw initial sample with its physical point. -/
private theorem first_phase (quarter : Quadrant) (index : Fin (leaves.get quarter).length) :
    ((geometry.get quarter).comparisons.get index).traversal.initial.direction.value =
      Direction.normalizedPair (⟨((geometry.get quarter).first index).re,
        ((geometry.get quarter).first index).im⟩ : Pair Rational 1) := by
  have phase := congrArg Direction.value ((geometry.get quarter).comparisons.get index).traversal.initial.direction_eq
  have position : ((geometry.get quarter).preparations.get index).position 1
      ((geometry.get quarter).comparisons.get index).interval.lower =
      (⟨((geometry.get quarter).first index).re, ((geometry.get quarter).first index).im⟩ : Pair Rational 1) :=
    Pair.ext (congrArg Canonical.re (first_point quarter index)) (congrArg Canonical.im (first_point quarter index))
  exact phase.symm.trans ((((geometry.get quarter).preparations.get index).normalized_sample 1 _
    ((geometry.get quarter).comparisons.get index).traversal.initial (raw_defined quarter index _)).trans
      (congrArg Direction.normalizedPair position))

/-- The independent original terminal sample has its own same physical-point normalization. -/
private theorem last_phase (quarter : Quadrant) (index : Fin (leaves.get quarter).length) :
    ((geometry.get quarter).comparisons.get index).traversal.terminal.direction.value =
      Direction.normalizedPair (⟨((geometry.get quarter).last index).re,
        ((geometry.get quarter).last index).im⟩ : Pair Rational 1) := by
  have phase := congrArg Direction.value ((geometry.get quarter).comparisons.get index).traversal.terminal.direction_eq
  have position : ((geometry.get quarter).preparations.get index).position 1
      ((geometry.get quarter).comparisons.get index).interval.upper =
      (⟨((geometry.get quarter).last index).re, ((geometry.get quarter).last index).im⟩ : Pair Rational 1) :=
    Pair.ext (congrArg Canonical.re (last_point quarter index)) (congrArg Canonical.im (last_point quarter index))
  exact phase.symm.trans ((((geometry.get quarter).preparations.get index).normalized_sample 1 _
    ((geometry.get quarter).comparisons.get index).traversal.terminal (raw_defined quarter index _)).trans
      (congrArg Direction.normalizedPair position))

/-- The actual supplied raw scanner initial direction remains the source endpoint of each occurrence. -/
private def initial (quarter : Quadrant) (index : Fin (leaves.get quarter).length) :=
  ((geometry.get quarter).comparisons.get index).traversal.initial.direction

/-- The actual supplied raw scanner terminal direction remains its independent retained endpoint. -/
private def finish (quarter : Quadrant) (index : Fin (leaves.get quarter).length) :=
  ((geometry.get quarter).comparisons.get index).traversal.terminal.direction

/-- Read the same original complete signed turn without normalizing or rescanning it. -/
public def turns (quarter : Quadrant) (index : Fin (leaves.get quarter).length) :=
  ((geometry.get quarter).comparisons.get index).traversal.turn

/-- The actual physical-cut path transports to the original cached sample directions by true point incidence. -/
private theorem direction_path (quarter : Quadrant)
    {word : List (Fin (leaves.get quarter).length)} {first last : Canonical}
    (path : PathBoundary.PathEndpoints (geometry.get quarter).first (geometry.get quarter).last word first last) :
    ∀ firstDirection lastDirection : Direction 1,
      firstDirection.value = Direction.normalizedPair (⟨first.re, first.im⟩ : Pair Rational 1) →
      lastDirection.value = Direction.normalizedPair (⟨last.re, last.im⟩ : Pair Rational 1) →
      PathBoundary.PathEndpoints (initial quarter) (finish quarter) word firstDirection lastDirection := by
  induction path with
  | nil point =>
      intro firstDirection lastDirection firstOriginal lastOriginal
      exact (PathBoundary.PathEndpoints.nil firstDirection).castFinish
        (Direction.ext (firstOriginal.trans lastOriginal.symm))
  | @cons entry remaining last tail induction =>
      intro firstDirection lastDirection firstOriginal lastOriginal
      exact (PathBoundary.PathEndpoints.cons
        (induction (finish quarter entry) lastDirection (last_phase quarter entry) lastOriginal)).castStart
          (Direction.ext ((first_phase quarter entry).trans firstOriginal.symm))

/-- The same original root initial phase is anchored at its retained first physical cut. -/
private theorem root_first (quarter : Quadrant) :
    (quotientComparisons.get quarter).traversal.initial.direction.value =
      Direction.normalizedPair (⟨((geometry.get quarter).points 0).re,
        ((geometry.get quarter).points 0).im⟩ : Pair Rational 1) :=
  (geometry.get quarter).first_phase (quotientComparisons.get quarter) rfl _ rfl (defined quarter _)

/-- The same original root terminal phase keeps its distinct actual final physical cut. -/
private theorem root_last (quarter : Quadrant) :
    (quotientComparisons.get quarter).traversal.terminal.direction.value =
      Direction.normalizedPair (⟨((geometry.get quarter).points (Fin.last (geometry.get quarter).word.length)).re,
        ((geometry.get quarter).points (Fin.last (geometry.get quarter).word.length)).im⟩ : Pair Rational 1) :=
  (geometry.get quarter).last_phase (quotientComparisons.get quarter) rfl _ rfl (defined quarter _)

/-- Actual physical endpoint order yields the raw-scanner path at both original root anchors. -/
private theorem raw_path (quarter : Quadrant) : PathBoundary.PathEndpoints (initial quarter) (finish quarter)
    (positions.get quarter) (quotientComparisons.get quarter).traversal.initial.direction
      (quotientComparisons.get quarter).traversal.terminal.direction :=
  direction_path quarter ((geometry.get quarter).saved_path _ _ rfl rfl _ (positions_original quarter)) _ _
    (root_first quarter) (root_last quarter)

/-- The same cached normalized segment products adopt the original raw endpoint path. -/
private theorem path (quarter : Quadrant) : PathBoundary.PathEndpoints (initial quarter)
    (fun index => ((segments.get quarter).get index).product) (positions.get quarter)
    (quotientComparisons.get quarter).traversal.initial.direction
      (quotientComparisons.get quarter).traversal.terminal.direction := by
  have adopt {word : List (Fin (leaves.get quarter).length)} {first last : Direction 1}
      (actual : PathBoundary.PathEndpoints (initial quarter) (finish quarter) word first last) :
      PathBoundary.PathEndpoints (initial quarter) (fun index => ((segments.get quarter).get index).product)
        word first last := by
    induction actual with
    | nil point => exact .nil point
    | @cons entry remaining last tail induction =>
        exact .cons (induction.castStart (terminal quarter entry).symm)
  exact adopt (raw_path quarter)

/-- The exact original realization family retains the actual signed turns, raw initial rays and occurrence word. -/
@[expose] public def Original (quarter : Quadrant) := Realization (by decide : (0 : Rational) < 1)
  (turns quarter) (quotientComparisons.get quarter).traversal.initial.direction (positions.get quarter)

/-- Construct the missing original polygonal realization by adopting every same normalized segment. -/
public def prepare (quarter : Quadrant) : Original quarter := Realization.ofSegments (by decide)
  (turns quarter) (initial quarter) (fun index => (segments.get quarter).get index)
  (positions.get quarter) (path quarter)

/-- Retain all four original realizations before source observation consumers read their same source rows. -/
public def originals : DependentVector Original := .ofFn prepare

/-- Read the precise original realization constructor equation without replaying its branch. -/
private theorem originals_original (quarter : Quadrant) : originals.get quarter = prepare quarter :=
  DependentVector.ofFn_get _ quarter

/-- The original source family remains indexed by that same retained realization. -/
@[expose] public def SourceFamily (quarter : Quadrant) := Realization.Sources (originals.get quarter)

/-- Adopt the same complete radial-source cache per occurrence into the original recursive source family. -/
private def adopt (quarter : Quadrant) : SourceFamily quarter :=
  Eq.ndrec (motive := fun original : Original quarter => Realization.Sources original)
    (Realization.Sources.ofSegments (by decide) (turns quarter) (initial quarter)
      (fun index => (segments.get quarter).get index) (fun index => (sourceRows.get quarter).get index)
      (positions.get quarter) (path quarter)) (originals_original quarter).symm

/-- Retain all four same-owner source trees once, with their exact original supplied radial row caches. -/
public def sources : DependentVector SourceFamily := .ofFn adopt

end Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial.Realized

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial.Realized.Canonical

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Polygon.Turning (Realization)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Line.Radial
open Line.Radial.Diamond.Source
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive

/-- The original realized terminal is the exact separately retained root scanner terminal. -/
private theorem terminal_original (quarter : Quadrant) : (originals.get quarter).terminal =
    (quotientComparisons.get quarter).traversal.terminal.direction :=
  (congrArg Realization.terminal (originals_original quarter)).trans
    (Realization.ofSegments_terminal (by decide) (turns quarter) (initial quarter)
      (fun index => (segments.get quarter).get index) (positions.get quarter) (path quarter))

/-- The actual realized chain count is derived from the same retained raw scans and true endpoint incidence. -/
private theorem chain_crossings (quarter : Quadrant) : (originals.get quarter).chain.crossings =
    (quotientComparisons.get quarter).traversal.crossings := by
  have raw := Comparison.sum_initial_compose_turn
    (fun index => (geometry.get quarter).comparisons.get index) (by decide : (0 : Rational) < 1)
    (positions.get quarter) (raw_path quarter)
  have realized := (originals.get quarter).chain.initial_compose_turn
  rewrite [(originals.get quarter).chain_initial, (originals.get quarter).chain_turn,
    (originals.get quarter).chain_terminal, terminal_original quarter] at realized
  have lifts := Lifted.compose_left_cancel _ _ _ (realized.symm.trans raw)
  have counted := congrArg Lifted.winding lifts
  change (originals.get quarter).chain.crossings =
    (((positions.get quarter).map (fun index =>
      ((geometry.get quarter).comparisons.get index).traversal.crossings)).foldl Int.add 0) at counted
  have ordered := Fold.int_foldl_add ((positions.get quarter).map (fun index =>
    ((geometry.get quarter).comparisons.get index).traversal.crossings)) 0
  have fold : (((positions.get quarter).map (fun index =>
      ((geometry.get quarter).comparisons.get index).traversal.crossings)).foldl Int.add 0) =
      (((positions.get quarter).map (fun index =>
        ((geometry.get quarter).comparisons.get index).traversal.crossings)).foldr Int.add 0) := by omega0
  exact counted.trans (fold.trans
    ((congrArg (fun entries => (entries.map (fun index =>
      ((geometry.get quarter).comparisons.get index).traversal.crossings)).foldr Int.add 0)
      (positions_original quarter)).trans (chord_crossings quarter)))

/-- Build the four missing canonical diamond curves once for the original parameter-one period. -/
@[expose] public def canonicalCurves := vectorOfFn Line.Radial.diamondSide

/-- Retain each new canonical differential and preparation once, shared by every quotient root. -/
public def canonicalPreparations := DependentVector.ofFn fun quarter : Quadrant =>
  Prepared.ofCurve (canonicalCurves quarter) 0 1

/-- The one genuine canonical source bank shares those same four original curve preparations. -/
@[expose] public def canonical := Diamond.Source.ofPrepared 1 (by decide) canonicalCurves (vectorOfFn_apply _)
  canonicalPreparations

/-- Complete each missing canonical quarter head once for all whole and endpoint folds. -/
@[expose] public def canonicalHeads : VectorData CoherentNamed 4 :=
  vectorOfFn fun quarter => (canonical.programs quarter).output

/-- Fold the same original quarter heads once in the genuine canonical period order. -/
@[expose] public def canonicalOutput := Sum.sumList
  [canonicalHeads 0, canonicalHeads 1, canonicalHeads 2, canonicalHeads 3]

/-- The shared whole canonical output retains its exact original source-word provenance. -/
public theorem canonicalOutput_original : canonicalOutput = RefinementProgram.outputSum canonical.word := by
  have heads : [canonicalHeads 0, canonicalHeads 1, canonicalHeads 2, canonicalHeads 3] =
      [(canonical.programs 0).output, (canonical.programs 1).output,
        (canonical.programs 2).output, (canonical.programs 3).output] := by
    rewrite [show canonicalHeads 0 = _ from vectorOfFn_apply _ _,
      show canonicalHeads 1 = _ from vectorOfFn_apply _ _, show canonicalHeads 2 = _ from vectorOfFn_apply _ _,
      show canonicalHeads 3 = _ from vectorOfFn_apply _ _]
    rfl
  exact (congrArg Sum.sumList heads).trans (RefinementProgram.outputSum_eq_sumList canonical.word).symm

/-- Retain the same genuine canonical whole geometric fold once beside its original output. -/
@[expose] public def canonicalFolds : CoherentNamed × GeometricApproximation :=
  (canonicalOutput, RefinementProgram.geometricSum canonical.word)

/-- Every original source tree determines its actual missing observation table family. -/
@[expose] public def Observed (quarter : Quadrant) := Realization.Sources.Observation (originals.get quarter)
  (sources.get quarter) (positions.get quarter).length rfl

/-- Complete only the missing fourteen-table views and whole folds of the same original radial source tree. -/
@[expose] public def observations : DependentVector Observed := .ofFn fun quarter =>
  Realization.Sources.Observation.prepare (originals.get quarter) (sources.get quarter)
    (positions.get quarter).length rfl

/-- Retain the genuinely missing initial endpoint observations at the same original root samples. -/
@[expose] public def initials := DependentVector.ofFn fun quarter : Quadrant =>
  Endpoint.Observation.prepare canonical canonicalFolds canonicalHeads (vectorOfFn_apply _)
    (quotientComparisons.get quarter).traversal.initial.direction

/-- Retain the terminal endpoint observations independently at their same actual root scanner samples. -/
@[expose] public def terminals := DependentVector.ofFn fun quarter : Quadrant =>
  Endpoint.Observation.prepare canonical canonicalFolds canonicalHeads (vectorOfFn_apply _)
    (quotientComparisons.get quarter).traversal.terminal.direction

/-- The same source-table scans derive their actual original quotient count without a count premise. -/
private theorem count_original (quarter : Quadrant) :
    Primitive.wordCrossings (observations.get quarter).comparisons (originals.get quarter).positions =
      (quotientComparisons.get quarter).traversal.crossings :=
  (Realization.Sources.Observation.crossings_eq (observations.get quarter)).trans (chain_crossings quarter)

/-- Materialize only the missing coordinate target words from the same retained original realizations. -/
public def vertices := DependentVector.ofFn fun quarter : Quadrant => (originals.get quarter).points

/-- Each target-word cache retains its exact original realization. -/
public theorem vertices_original (quarter : Quadrant) : vertices.get quarter = (originals.get quarter).points :=
  DependentVector.ofFn_get _ quarter

/-- The original forward refinement keeps the same realization and supplied target-word cache. -/
@[expose] public def refine (quarter : Quadrant) := Refinement.forward (originals.get quarter)
  (vertices.get quarter) (vertices_original quarter)

/-- Retain the four original forward refinement nodes once, without copying a nominal path owner. -/
private def paths := DependentVector.ofFn refine

/-- The retained refinement has its genuine original forward constructor equation. -/
private theorem paths_original (quarter : Quadrant) : paths.get quarter = refine quarter :=
  DependentVector.ofFn_get _ quarter

/-- Actual refinement counts retain the independently proved complete original root counts. -/
private theorem paths_crossings (quarter : Quadrant) : (paths.get quarter).crossings =
    (quotientComparisons.get quarter).traversal.crossings :=
  (congrArg Refinement.crossings (paths_original quarter)).trans (chain_crossings quarter)

/-- Adopt each completed fourteen-table source observation into its same original forward source tuple. -/
@[expose] public def forward := DependentVector.ofFn fun quarter : Quadrant =>
  Refinement.Sources.Original.forward (sources.get quarter) ⟨(positions.get quarter).length, rfl⟩
    (observations.get quarter)

/-- Transport only the terminal index of the same complete original endpoint tuple. -/
private def lastAnchors := DependentVector.ofFn fun quarter : Quadrant =>
  (terminals.get quarter).cast (terminal_original quarter).symm

/-- Each endpoint index transport retains both original complete normalized source folds. -/
private theorem lastAnchors_fold (quarter : Quadrant) :
    (lastAnchors.get quarter).fold = (terminals.get quarter).fold :=
  (congrArg Endpoint.Observation.fold (DependentVector.ofFn_get _ quarter)).trans
    (Endpoint.Observation.cast_fold (terminal_original quarter).symm (terminals.get quarter))

/-- The exact original refinement source family retains both same complete anchors and forward programme tuple. -/
private def ForwardSources (quarter : Quadrant) := Refinement.Sources canonical canonicalFolds false
  (paths.get quarter) (initials.get quarter) (lastAnchors.get quarter)

/-- Adopt the genuine supplied forward source tuple beside the same cached refinement node. -/
private def adoptForward (quarter : Quadrant) : ForwardSources quarter :=
  Eq.ndrec (motive := fun actual => Refinement.Sources canonical canonicalFolds false actual
    (initials.get quarter) (lastAnchors.get quarter))
    (Refinement.Sources.ofForward (originals.get quarter) (vertices.get quarter) (vertices_original quarter)
      (initials.get quarter) (lastAnchors.get quarter) (forward.get quarter)) (paths_original quarter).symm

/-- Retain the actual original forward source parents once for all geometric and programme readers. -/
private def forwardSources : DependentVector ForwardSources := .ofFn adoptForward

/-- The original complete refinement observation retains its same source/anchor parents. -/
private def Completed (quarter : Quadrant) := Refinement.Sources.Observation
  (canonical := canonical) (period := canonicalFolds) (negative := false)
  (paths.get quarter) (forwardSources.get quarter)

/-- Cache each genuine complete source controller once inside the existing original refinement observation. -/
private def completed : DependentVector Completed := .ofFn fun quarter =>
  Refinement.Sources.prepare canonical canonicalFolds canonicalOutput_original rfl
    canonicalHeads (vectorOfFn_apply _) (paths.get quarter) (forwardSources.get quarter)

/-- The same original cached controller reads both complete endpoint folds and the independent quotient count. -/
private def readings := DependentVector.ofFn fun quarter : Quadrant =>
  (completed.get quarter).reading_ofFolds (completed.get quarter).output
    (initials.get quarter).fold.1 (terminals.get quarter).fold.1
    (quotientComparisons.get quarter).traversal.crossings rfl rfl
    (congrArg Prod.fst (lastAnchors_fold quarter)) (paths_crossings quarter)

end Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial.Realized.Canonical

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- Adopt the same existing quotient chord geometry; no curve/preparation/scan bank is reconstructed. -/
public abbrev geometry := chordRows

/-- Genuine original quotient denominators remain nonzero throughout every same physical leaf. -/
public theorem domains (quarter : Quadrant) (index : Fin (leaves.get quarter).length) (time : Rational)
    (_inside : ((leaves.get quarter)[index.val]'index.isLt).1.Contains time) :
    (traces.get quarter).outputCurve.denominatorAt time ≠ 0 := defined quarter time

/-- Compute only the missing source coefficient arrays from the same shared geometric endpoint and floor caches. -/
public def coefficients : DependentVector (fun side => SegmentSources.Coefficients
    (geometry.get side).first (geometry.get side).last (geometry.get side).minima) := .ofFn fun side =>
  let actual := geometry.get side
  SegmentSources.Coefficients.prepare actual.first actual.last actual.minima
/-- The raw chord source bank retains its same original physical source cells and exact quotient-cache indices. -/
@[expose] public def Bank (side : Fin 4) : Type 1 := SegmentSources
  (fun _ => (traces.get side).outputCurve)
  (fun index => ((leaves.get side)[index.val]'index.isLt).1)
  (geometry.get side).source (geometry.get side).cell (geometry.get side).first (geometry.get side).last
  (geometry.get side).first_point (geometry.get side).last_point (domains side)
  (geometry.get side).curves (geometry.get side).curves_original
  (fun index => (geometry.get side).preparations.get index)
  (geometry.get side).pivots (geometry.get side).pivots_source (geometry.get side).minima
  (coefficients.get side).ceilings (geometry.get side).minima_source (coefficients.get side).ceiling_original
  (coefficients.get side).expressions (coefficients.get side).expression_original
  (coefficients.get side).numeratorBounds (coefficients.get side).numerator_original
  (coefficients.get side).reciprocals (coefficients.get side).reciprocal_original
  (coefficients.get side).scaledNumerators (coefficients.get side).residuals
  (coefficients.get side).scaled_original (coefficients.get side).residual_original
  (coefficients.get side).blocks (coefficients.get side).block_original
/-- Genuine retained physical geometry derives only the missing original raw-chord programs, views and heads. -/
private def prepare (side : Fin 4) : Bank side := SegmentSources.ofCoefficients
  (fun _ => (traces.get side).outputCurve)
  (fun index => ((leaves.get side)[index.val]'index.isLt).1)
  (geometry.get side).source (geometry.get side).cell (geometry.get side).first (geometry.get side).last
  (geometry.get side).first_point (geometry.get side).last_point (domains side)
  (geometry.get side).curves (geometry.get side).curves_original
  (fun index => (geometry.get side).preparations.get index)
  (geometry.get side).pivots (geometry.get side).pivots_source (geometry.get side).minima
  (geometry.get side).minima_source (coefficients.get side)
/-- Retain all four missing original raw-chord source banks outside later comparison and observation callbacks. -/
public def chordSources : DependentVector Bank := .ofFn prepare
/-- Every retained original raw chord program has its genuine actual physical angular admission. -/
public theorem admitted (side : Fin 4) (index : Fin (leaves.get side).length) :
    ((chordSources.get side).programs index).Admits
      (((geometry.get side).preparations.get index).turningCoefficient 1) :=
  (chordSources.get side).admitted index
namespace Slope
open Purelib.Polynomial
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
variable (root : Fin 4)
/-- The same original source and chord curves retain their actual pair positions. -/
@[expose] public def pairedCurves (index : Fin (leaves.get root).length) (side : Fin 2) :=
  if side = 0 then (traces.get root).outputCurve else (geometry.get root).curves index
/-- The genuine physical leaf and unit chord intervals remain distinct. -/
@[expose] public def pairedIntervals (index : Fin (leaves.get root).length) (side : Fin 2) : Interval.Bounds :=
  if side = 0 then ((leaves.get root)[index.val]'index.isLt).1 else ⟨0, 1, by decide⟩
/-- Both paired preparations are exact views of the already retained original geometric objects. -/
@[expose] public def pairedPrepared (index : Fin (leaves.get root).length) (side : Fin 2) :
    Prepared (pairedCurves root index side)
      (pairedIntervals root index side).lower (pairedIntervals root index side).upper :=
  if zero : side = 0 then by
    subst side
    exact (geometry.get root).source index
  else by
    have one : side = 1 := ((by decide : ∀ value : Fin 2, value = 0 ∨ value = 1) side).resolve_left zero
    subst side
    exact (geometry.get root).preparations.get index
/-- Retain only the missing actual chord derivative banks outside later quotient and sample callbacks. -/
private def targetPartials : DependentVector (fun root : Fin 4 =>
    VectorData (VectorData CoordinatePolynomial 2) (leaves.get root).length) :=
  .ofFn fun root => vectorOfFn fun index => ((geometry.get root).preparations.get index).edge.derivatives
/-- Each source leaf retains the same original physical Trace derivative tables. -/
private theorem sourcePartials_original (index : Fin (leaves.get root).length) :
    (traces.get root).edgePartials = ((geometry.get root).source index).edge.derivatives := by
  have viewed := congrArg (fun edge => edge.derivatives) ((geometry.get root).source_edge index)
  have restricted := congrArg (fun value : Prepared
      (traces.get root).outputCurve ((physical.get root) index).start ((physical.get root) index).finish =>
    value.edge.derivatives) ((banks.get root).pieces_original index)
  exact (traces.get root).edgePartials_eq.trans (viewed.trans restricted).symm
/-- Paired derivative rows retain the original Trace table and the saved missing chord table. -/
private def partials : DependentVector (fun root : Fin 4 =>
    VectorData (VectorData (VectorData CoordinatePolynomial 2) 2) (leaves.get root).length) :=
  .ofFn fun root => vectorOfFn fun index => vectorOfFn fun side : Fin 2 =>
    if side = 0 then (traces.get root).edgePartials else (targetPartials.get root) index
/-- Both paired derivative rows have their exact original preparation equations. -/
private theorem partials_original (index : Fin (leaves.get root).length) (side : Fin 2) :
    (partials.get root index) side = (pairedPrepared root index side).edge.derivatives := by
  by_cases zero : side = 0
  · subst side
    dsimp only [partials]
    rewrite [DependentVector.ofFn_get, vectorOfFn_apply, vectorOfFn_apply]
    exact sourcePartials_original root index
  · have one : side = 1 := ((by decide : ∀ value : Fin 2, value = 0 ∨ value = 1) side).resolve_left zero
    subst side
    dsimp only [partials]
    rewrite [DependentVector.ofFn_get, vectorOfFn_apply, vectorOfFn_apply]
    change (targetPartials.get root).get index = ((geometry.get root).preparations.get index).edge.derivatives
    dsimp only [targetPartials]
    rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
    rfl
/-- The exact supplied real-coordinate partial reads its original formal derivative. -/
private theorem realPartial_original (index : Fin (leaves.get root).length) (side : Fin 2) :
    ((partials.get root index) side).get 0 = Dense.Derivative.derivative
      (pairedPrepared root index side).edge.realPart := by
  rewrite [partials_original]
  dsimp only [Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge.derivatives]
  rewrite [vectorOfFn_apply, ite_eq_left (by decide)]
  rfl
/-- The exact supplied imaginary-coordinate partial reads its original formal derivative. -/
private theorem imaginaryPartial_original (index : Fin (leaves.get root).length) (side : Fin 2) :
    ((partials.get root index) side).get 1 = Dense.Derivative.derivative
      (pairedPrepared root index side).edge.imagPart := by
  rewrite [partials_original]
  dsimp only [Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge.derivatives]
  rewrite [vectorOfFn_apply, ite_eq_right (by decide)]
  rfl
/-- Original successful source cells retain their same coordinate selection in one finite array. -/
public def axes : DependentVector (fun root : Fin 4 => VectorData Bool (leaves.get root).length) :=
  .ofFn fun root => vectorOfFn fun index => ((geometry.get root).cell index).axis
/-- Each retained axis row belongs to the same original strict source cell. -/
private theorem axes_original (index : Fin (leaves.get root).length) :
    (axes.get root) index = ((geometry.get root).cell index).axis := by
  dsimp only [axes]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl
/-- Both original selected pivot coefficient rows are retained once. -/
public def pivots : DependentVector (fun root : Fin 4 =>
    VectorData (VectorData CoordinatePolynomial 2) (leaves.get root).length) := .ofFn fun root =>
  vectorOfFn fun index => vectorOfFn fun side : Fin 2 =>
  if (axes.get root) index then (pairedPrepared root index side).edge.imagPart else
    (pairedPrepared root index side).edge.realPart
/-- Both oriented transverse coefficient rows retain their genuine chosen sign. -/
public def transverses : DependentVector (fun root : Fin 4 =>
    VectorData (VectorData CoordinatePolynomial 2) (leaves.get root).length) := .ofFn fun root =>
  vectorOfFn fun index => vectorOfFn fun side : Fin 2 =>
  if (axes.get root) index then -(pairedPrepared root index side).edge.realPart else
    (pairedPrepared root index side).edge.imagPart
/-- The selected pivot rows keep their original preparation readbacks. -/
private theorem pivots_original (index : Fin (leaves.get root).length) (side : Fin 2) :
    (pivots.get root index) side = if (axes.get root) index then (pairedPrepared root index side).edge.imagPart else
      (pairedPrepared root index side).edge.realPart := by
  dsimp only [pivots]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply, vectorOfFn_apply]
  rfl
/-- The oriented transverse rows keep their original preparation readbacks. -/
private theorem transverses_original (index : Fin (leaves.get root).length) (side : Fin 2) :
    (transverses.get root index) side = if (axes.get root) index then
      -(pairedPrepared root index side).edge.realPart else
      (pairedPrepared root index side).edge.imagPart := by
  dsimp only [transverses]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply, vectorOfFn_apply]
  rfl
/-- The source selected pivot is the same original strict-cell coefficient table. -/
private theorem sourcePivot_original (index : Fin (leaves.get root).length) :
    (pivots.get root index) 0 = ((geometry.get root).cell index).pivot := by
  rewrite [pivots_original,
    show (axes.get root) index = ((geometry.get root).cell index).axis from axes_original root index]
  exact ((geometry.get root).cell index).pivot_axis.symm
/-- The source oriented transverse is the same original strict-cell coefficient table. -/
private theorem sourceTransverse_original (index : Fin (leaves.get root).length) :
    (transverses.get root index) 0 = ((geometry.get root).cell index).transverse := by
  rewrite [transverses_original,
    show (axes.get root) index = ((geometry.get root).cell index).axis from axes_original root index]
  exact ((geometry.get root).cell index).transverse_axis.symm
/-- Share the one missing formally negated-coordinate derivative for each original Trace across every leaf. -/
private def negativeSourceDerivatives : VectorData CoordinatePolynomial 4 := vectorOfFn fun root =>
  Dense.Derivative.derivative (-(traces.get root).outputPrepared.edge.realPart)
/-- Retain each missing formally negated chord-coordinate derivative outside the sample callbacks. -/
private def negativeTargetDerivatives : DependentVector (fun root : Fin 4 =>
    VectorData CoordinatePolynomial (leaves.get root).length) := .ofFn fun root => vectorOfFn fun index =>
  Dense.Derivative.derivative (-((geometry.get root).preparations.get index).edge.realPart)
/-- Every source leaf reads the same cached formally negated-coordinate derivative. -/
private theorem negativeSource_original (index : Fin (leaves.get root).length) :
    negativeSourceDerivatives.get root = Dense.Derivative.derivative
      (-((geometry.get root).source index).edge.realPart) := by
  have viewed := congrArg (fun edge => Dense.Derivative.derivative (-edge.realPart))
    ((geometry.get root).source_edge index)
  have restricted := congrArg (fun value : Prepared
      (traces.get root).outputCurve ((physical.get root) index).start ((physical.get root) index).finish =>
    Dense.Derivative.derivative (-value.edge.realPart)) ((banks.get root).pieces_original index)
  exact (vectorOfFn_apply _ root).trans (viewed.trans restricted).symm
/-- Pivot derivatives read the same supplied original positive-coordinate partials. -/
public def pivotDerivatives : DependentVector (fun root : Fin 4 =>
    VectorData (VectorData CoordinatePolynomial 2) (leaves.get root).length) := .ofFn fun root =>
  vectorOfFn fun index => vectorOfFn fun side : Fin 2 => if (axes.get root) index then
    ((partials.get root index) side).get 1 else
    ((partials.get root index) side).get 0
/-- Oriented transverse derivatives read only retained positive or formally negated-coordinate tables. -/
public def transverseDerivatives : DependentVector (fun root : Fin 4 =>
    VectorData (VectorData CoordinatePolynomial 2) (leaves.get root).length) := .ofFn fun root =>
  vectorOfFn fun index => vectorOfFn fun side : Fin 2 => if (axes.get root) index then
    (if side = 0 then negativeSourceDerivatives.get root else (negativeTargetDerivatives.get root) index)
  else ((partials.get root index) side).get 1
/-- Every pivot derivative retains its genuine formal table equation without recomputation. -/
private theorem pivotDerivatives_original (index : Fin (leaves.get root).length) (side : Fin 2) :
    (pivotDerivatives.get root index) side = Dense.Derivative.derivative ((pivots.get root index) side) := by
  dsimp only [pivotDerivatives]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply, vectorOfFn_apply, pivots_original]
  cases chosen : (axes.get root) index
  · exact realPartial_original root index side
  · exact imaginaryPartial_original root index side
/-- Every oriented transverse derivative retains its genuine formal table equation. -/
private theorem transverseDerivatives_original (index : Fin (leaves.get root).length) (side : Fin 2) :
    (transverseDerivatives.get root index) side = Dense.Derivative.derivative ((transverses.get root index) side) := by
  dsimp only [transverseDerivatives]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply, vectorOfFn_apply, transverses_original]
  cases chosen : (axes.get root) index
  · exact imaginaryPartial_original root index side
  · by_cases zero : side = 0
    · subst side
      exact negativeSource_original root index
    · have one : side = 1 := ((by decide : ∀ value : Fin 2, value = 0 ∨ value = 1) side).resolve_left zero
      subst side
      change (negativeTargetDerivatives.get root).get index = Dense.Derivative.derivative
        (-((geometry.get root).preparations.get index).edge.realPart)
      dsimp only [negativeTargetDerivatives]
      rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
      rfl
open Purelib.Data.List
/-- The original cached source-floor list has the exact same retained leaf occurrence length. -/
private theorem sourceFloors_length : (floorLists.get root).length = (leaves.get root).length := by
  dsimp only [floorLists]
  rewrite [vectorOfFn_apply]
  exact Map.length_map _ _
/-- Read one already retained original source floor without reevaluating a sign certificate or Horner bound. -/
private def sourceFloor (index : Fin (leaves.get root).length) : Rational :=
  (floorLists.get root)[index.val]'((sourceFloors_length root).symm ▸ index.isLt)
/-- Each saved floor belongs to the same original strict source-cell view. -/
private theorem sourceFloor_original (index : Fin (leaves.get root).length) :
    sourceFloor root index = ((geometry.get root).cell index).pivotCertificate.squaredFloor := by
  have original : floorLists.get root = (leaves.get root).map
      (fun leaf => leaf.2.pivotCertificate.squaredFloor) := vectorOfFn_apply _ root
  have actual : sourceFloor root index =
      ((leaves.get root)[index.val]'index.isLt).2.pivotCertificate.squaredFloor := by
    have read (values : List Rational)
        (same : values = (leaves.get root).map (fun leaf => leaf.2.pivotCertificate.squaredFloor))
        (bound : index.val < values.length) : values[index.val]'bound =
          ((leaves.get root)[index.val]'index.isLt).2.pivotCertificate.squaredFloor := by
      cases same
      exact Map.getElem_map _ _ index.val index.isLt bound
    exact read (floorLists.get root) original ((sourceFloors_length root).symm ▸ index.isLt)
  exact actual.trans (((geometry.get root).cell_squaredFloor index).trans
    ((banks.get root).cell_squaredFloor index)).symm
/-- The original slope-source owner remains indexed by the same actual retained paired coefficient rows. -/
public abbrev SlopeBank (root : Fin 4) := SlopeSources (pairedCurves root) (pairedIntervals root)
  (pairedPrepared root) (geometry.get root).cell (geometry.get root).first (geometry.get root).last
  (axes.get root) (pivots.get root) (transverses.get root) (pivotDerivatives.get root)
  (transverseDerivatives.get root)
/-- Construct only the missing original slope stages on the same retained paired rows. -/
private def prepareSlopes : SlopeBank root := SlopeSources.ofCaches
  (pairedCurves root) (pairedIntervals root) (pairedPrepared root)
  (geometry.get root).cell (geometry.get root).first (geometry.get root).last
  (axes.get root) (pivots.get root) (transverses.get root)
  (pivotDerivatives.get root) (transverseDerivatives.get root) (axes_original root) (pivots_original root)
  (transverses_original root) (pivotDerivatives_original root) (transverseDerivatives_original root)
  (sourceFloor root) (geometry.get root).minima (sourceFloor_original root) (by
    intro index
    rewrite [show (axes.get root) index = ((geometry.get root).cell index).axis from axes_original root index]
    exact (geometry.get root).minima_source index)
/-- Retain all four actual common-primitive slope banks before any comparison callback reads their fields. -/
public def slopes : DependentVector SlopeBank := .ofFn prepareSlopes
open Purelib.Data.List.OfFn.Basic (map_ofFn ofFn_congr)
open Purelib.Approximation.Gaussian.Coherent.Additive
/-- Paired program rows retain the original physical-leaf and raw-chord program pointers. -/
private def programs : DependentVector (fun root : Fin 4 =>
    VectorData (VectorData RefinementProgram 2) (leaves.get root).length) := .ofFn fun root =>
  vectorOfFn fun index => vectorOfFn fun side : Fin 2 =>
    if side = 0 then ((banks.get root).sources.get index).program else (chordSources.get root).programs index
/-- Every paired program position reads its same original physical or chord source cache. -/
private theorem programs_original (index : Fin (leaves.get root).length) (side : Fin 2) :
    ((programs.get root) index) side = if side = 0 then ((banks.get root).sources.get index).program else
      (chordSources.get root).programs index := by
  dsimp only [programs]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply, vectorOfFn_apply]
  rfl
/-- Equal interval adoption preserves each same original affine-source tuple and program pointer. -/
private def sourceViews (index : Fin (leaves.get root).length) :=
  ((banks.get root).sources.get index).cast (target := raw.get root) rfl (physical_original root index)
/-- The adopted affine source is the same retained original physical-leaf program. -/
private theorem sourceViews_program (index : Fin (leaves.get root).length) :
    (sourceViews root index).program = ((banks.get root).sources.get index).program :=
  ((banks.get root).sources.get index).cast_program rfl (physical_original root index)
/-- Same-edge and endpoint-index laws identify the retained physical source's original raw expression. -/
private theorem sourceRaw_original (index : Fin (leaves.get root).length) :
    raw.get root = (pairedPrepared root index 0).turningExpression ((partials.get root index) 0) 1 := by
  have partialsSame : (partials.get root index) 0 = (traces.get root).edgePartials :=
    (partials_original root index 0).trans (sourcePartials_original root index).symm
  have viewed := ((geometry.get root).source index).turningExpression_eq_of_edge
    ((banks.get root).pieces.get index) ((geometry.get root).source_edge index) (traces.get root).edgePartials 1
  have restricted := congrArg (fun value : Prepared (traces.get root).outputCurve
      ((physical.get root) index).start ((physical.get root) index).finish =>
    value.turningExpression (traces.get root).edgePartials 1) ((banks.get root).pieces_original index)
  have original : ((geometry.get root).source index).turningExpression (traces.get root).edgePartials 1 =
      (traces.get root).outputPrepared.turningExpression (traces.get root).edgePartials 1 :=
    viewed.trans (restricted.trans ((traces.get root).outputPrepared.turningExpression_restrict
      (traces.get root).edgePartials 1 ((physical.get root) index).start ((physical.get root) index).finish))
  exact (vectorOfFn_apply _ root).trans (original.symm.trans
    (congrArg (fun bank => ((geometry.get root).source index).turningExpression bank 1) partialsSame.symm))
/-- The common primitive programs scale only the same retained symmetric kernel source programs. -/
private def common : DependentVector (fun root : Fin 4 =>
    VectorData RefinementProgram (leaves.get root).length) := .ofFn fun root => vectorOfFn fun index =>
  ((slopes.get root).sources.get index).program.scale (⟨1 / 2, 0⟩ : Canonical)
/-- Reuse the same already retained original bounded position bank. -/
public abbrev positions := Radial.positions
/-- Retain each original physical source program word once. -/
private def sourceWord : VectorData (List RefinementProgram) 4 := vectorOfFn fun root => (banks.get root).word
/-- Retain each same ordered original raw-chord program word once. -/
public def targetWord : VectorData (List RefinementProgram) 4 := vectorOfFn fun root =>
  List.ofFn (chordSources.get root).programs
/-- Fold the original already saved physical source heads once. -/
public def sourceOutput : VectorData CoherentNamed 4 := vectorOfFn fun root => (banks.get root).outputSum
/-- Fold the original already saved chord heads once, without calling any output factory. -/
public def targetOutput : VectorData CoherentNamed 4 := vectorOfFn fun root =>
  Sum.sumList (List.ofFn (chordSources.get root).heads)
/-- Retain each missing complete physical source-word geometry once. -/
private def sourceGeometric : VectorData GeometricApproximation 4 := vectorOfFn fun root =>
  RefinementProgram.geometricSum (sourceWord.get root)
/-- Retain each missing complete chord-word geometry once. -/
public def targetGeometric : VectorData GeometricApproximation 4 := vectorOfFn fun root =>
  RefinementProgram.geometricSum (targetWord.get root)
/-- The saved physical head fold belongs to its same original retained source-program word. -/
private theorem sourceOutput_original : sourceOutput.get root =
    RefinementProgram.outputSum (sourceWord.get root) := by
  have original : sourceWord.get root = (banks.get root).word := vectorOfFn_apply _ root
  exact (vectorOfFn_apply _ root).trans ((banks.get root).outputSum_original.trans
    (congrArg RefinementProgram.outputSum original.symm))
/-- The saved chord head fold belongs to its same original retained chord-program word. -/
public theorem targetOutput_original : targetOutput.get root =
    RefinementProgram.outputSum (targetWord.get root) := by
  rewrite [show targetOutput.get root = Sum.sumList (List.ofFn (chordSources.get root).heads) from
      vectorOfFn_apply _ root,
    show targetWord.get root = List.ofFn (chordSources.get root).programs from vectorOfFn_apply _ root,
    RefinementProgram.outputSum_eq_sumList, map_ofFn]
  exact congrArg Sum.sumList (ofFn_congr (fun index => (chordSources.get root).head_original index))
/-- The same actual positions select exactly the saved physical source word. -/
private theorem sourceWord_original : (positions.get root).map
    (fun index => ((programs.get root) index) 0) = sourceWord.get root := by
  rewrite [show positions.get root = List.ofFn (fun index : Fin (leaves.get root).length => index) from
      (Radial.positions_original root).trans (geometry.get root).positions_original,
    show sourceWord.get root = (banks.get root).word from vectorOfFn_apply _ root,
    (banks.get root).word_original, map_ofFn]
  exact ofFn_congr (fun index => programs_original root index 0)
/-- The same actual positions select exactly the saved raw-chord source word. -/
private theorem targetWord_original : (positions.get root).map
    (fun index => ((programs.get root) index) 1) = targetWord.get root := by
  rewrite [show positions.get root = List.ofFn (fun index : Fin (leaves.get root).length => index) from
      (Radial.positions_original root).trans (geometry.get root).positions_original,
    show targetWord.get root = List.ofFn (chordSources.get root).programs from vectorOfFn_apply _ root, map_ofFn]
  exact ofFn_congr (fun index => programs_original root index 1)
/-- The retained common program reads the same symmetric kernel source and its genuine half factor. -/
private theorem common_original (index : Fin (leaves.get root).length) :
    (common.get root) index = ((slopes.get root).sources.get index).program.scale (⟨1 / 2, 0⟩ : Canonical) := by
  dsimp only [common]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl
/-- Genuine actual source, chord and common-primitive caches derive both saved whole output comparisons. -/
private def comparison := segment_word_compare_ofSourcesAndWholeObservations
  (pairedCurves root) (pairedIntervals root) (pairedPrepared root) (axes.get root)
  (fun index side => (partials.get root index) side) (partials_original root)
  (fun index side => (pivots.get root index) side) (fun index side => (transverses.get root index) side)
  (fun index side => (pivotDerivatives.get root index) side)
  (fun index side => (transverseDerivatives.get root index) side)
  (pivots_original root) (transverses_original root) (pivotDerivatives_original root)
  (transverseDerivatives_original root) (slopes.get root).radii (slopes.get root).factors
  (slopes.get root).factor_original (geometry.get root).cell
  (sourcePivot_original root) (sourceTransverse_original root)
  (geometry.get root).first (geometry.get root).last (geometry.get root).first_point (geometry.get root).last_point
  (domains root) (geometry.get root).curves_original (fun _ => rfl)
  (fun index side => ((slopes.get root).values.get index).get side)
  (fun index side => (slopes.get root).floors index side)
  (slopes.get root).sourceFloor_original (slopes.get root).targetFloor_original
  (fun index => ((slopes.get root).radius_original index).symm.le)
  (fun index side => (programs.get root index) side) (common.get root)
  (banks.get root).heads (chordSources.get root).heads
  (fun index => ((banks.get root).heads_original index).trans
    (congrArg RefinementProgram.output (programs_original root index 0).symm))
  (fun index => ((chordSources.get root).head_original index).trans
    (congrArg RefinementProgram.output (programs_original root index 1).symm))
  (fun _ => raw.get root) (sourceRaw_original root) (fun _ => floors.get root)
  (fun _ => (realBounds.get root).value + (imaginaryBounds.get root).value)
  (fun index => (((physical.get root) index).finish - ((physical.get root) index).start) ^ 2 *
    (((realBounds.get root).value + (imaginaryBounds.get root).value) *
      ((realDerivativeBounds.get root).value + (imaginaryDerivativeBounds.get root).value)))
  (sourceViews root) (fun index => (programs_original root index 0).trans (sourceViews_program root index).symm)
  (fun index => (geometry.get root).preparations.get index) (geometry.get root).pivots
  (geometry.get root).pivots_source (geometry.get root).minima (coefficients.get root).ceilings
  (geometry.get root).minima_source (coefficients.get root).ceiling_original
  (coefficients.get root).expressions (coefficients.get root).expression_original
  (coefficients.get root).numeratorBounds (coefficients.get root).numerator_original
  (coefficients.get root).reciprocals (coefficients.get root).reciprocal_original
  (coefficients.get root).scaledNumerators (coefficients.get root).residuals
  (coefficients.get root).scaled_original (coefficients.get root).residual_original
  (coefficients.get root).blocks (coefficients.get root).block_original
  (fun index => (programs_original root index 1).trans ((chordSources.get root).program_original index))
  (fun _ => 1) (fun index => 1 + 2 * ((-(slopes.get root).radii index) ^ 2 +
    ((slopes.get root).radii index - -(slopes.get root).radii index) ^ 2))
  (fun index => 4 * ((slopes.get root).radii index - -(slopes.get root).radii index) ^ 2)
  (fun index => (slopes.get root).sources.get index) (common_original root)
  (positions.get root) (sourceOutput.get root) (targetOutput.get root)
  ((sourceOutput_original root).trans (congrArg RefinementProgram.outputSum (sourceWord_original root).symm))
  ((targetOutput_original root).trans (congrArg RefinementProgram.outputSum (targetWord_original root).symm))
  (sourceGeometric.get root) (targetGeometric.get root)
  ((show sourceGeometric.get root = RefinementProgram.geometricSum (sourceWord.get root) from
    vectorOfFn_apply _ root).trans (congrArg RefinementProgram.geometricSum (sourceWord_original root).symm))
  ((show targetGeometric.get root = RefinementProgram.geometricSum (targetWord.get root) from
    vectorOfFn_apply _ root).trans (congrArg RefinementProgram.geometricSum (targetWord_original root).symm))
/-- The source-specific comparison retains both supplied actual output folds. -/
private theorem comparison_original : (comparison root).first = sourceOutput.get root ∧
    (comparison root).last = targetOutput.get root :=
  segment_word_compare_ofSourcesAndWholeObservations_original
  (pairedCurves root) (pairedIntervals root) (pairedPrepared root) (axes.get root)
  (fun index side => (partials.get root index) side) (partials_original root)
  (fun index side => (pivots.get root index) side) (fun index side => (transverses.get root index) side)
  (fun index side => (pivotDerivatives.get root index) side)
  (fun index side => (transverseDerivatives.get root index) side)
  (pivots_original root) (transverses_original root) (pivotDerivatives_original root)
  (transverseDerivatives_original root) (slopes.get root).radii (slopes.get root).factors
  (slopes.get root).factor_original (geometry.get root).cell
  (sourcePivot_original root) (sourceTransverse_original root)
  (geometry.get root).first (geometry.get root).last (geometry.get root).first_point (geometry.get root).last_point
  (domains root) (geometry.get root).curves_original (fun _ => rfl)
  (fun index side => ((slopes.get root).values.get index).get side)
  (fun index side => (slopes.get root).floors index side)
  (slopes.get root).sourceFloor_original (slopes.get root).targetFloor_original
  (fun index => ((slopes.get root).radius_original index).symm.le)
  (fun index side => (programs.get root index) side) (common.get root)
  (banks.get root).heads (chordSources.get root).heads
  (fun index => ((banks.get root).heads_original index).trans
    (congrArg RefinementProgram.output (programs_original root index 0).symm))
  (fun index => ((chordSources.get root).head_original index).trans
    (congrArg RefinementProgram.output (programs_original root index 1).symm))
  (fun _ => raw.get root) (sourceRaw_original root) (fun _ => floors.get root)
  (fun _ => (realBounds.get root).value + (imaginaryBounds.get root).value)
  (fun index => (((physical.get root) index).finish - ((physical.get root) index).start) ^ 2 *
    (((realBounds.get root).value + (imaginaryBounds.get root).value) *
      ((realDerivativeBounds.get root).value + (imaginaryDerivativeBounds.get root).value)))
  (sourceViews root) (fun index => (programs_original root index 0).trans (sourceViews_program root index).symm)
  (fun index => (geometry.get root).preparations.get index) (geometry.get root).pivots
  (geometry.get root).pivots_source (geometry.get root).minima (coefficients.get root).ceilings
  (geometry.get root).minima_source (coefficients.get root).ceiling_original
  (coefficients.get root).expressions (coefficients.get root).expression_original
  (coefficients.get root).numeratorBounds (coefficients.get root).numerator_original
  (coefficients.get root).reciprocals (coefficients.get root).reciprocal_original
  (coefficients.get root).scaledNumerators (coefficients.get root).residuals
  (coefficients.get root).scaled_original (coefficients.get root).residual_original
  (coefficients.get root).blocks (coefficients.get root).block_original
  (fun index => (programs_original root index 1).trans ((chordSources.get root).program_original index))
  (fun _ => 1) (fun index => 1 + 2 * ((-(slopes.get root).radii index) ^ 2 +
    ((slopes.get root).radii index - -(slopes.get root).radii index) ^ 2))
  (fun index => 4 * ((slopes.get root).radii index - -(slopes.get root).radii index) ^ 2)
  (fun index => (slopes.get root).sources.get index) (common_original root)
  (positions.get root) (sourceOutput.get root) (targetOutput.get root)
  ((sourceOutput_original root).trans (congrArg RefinementProgram.outputSum (sourceWord_original root).symm))
  ((targetOutput_original root).trans (congrArg RefinementProgram.outputSum (targetWord_original root).symm))
  (sourceGeometric.get root) (targetGeometric.get root)
  ((show sourceGeometric.get root = RefinementProgram.geometricSum (sourceWord.get root) from
    vectorOfFn_apply _ root).trans (congrArg RefinementProgram.geometricSum (sourceWord_original root).symm))
  ((show targetGeometric.get root = RefinementProgram.geometricSum (targetWord.get root) from
    vectorOfFn_apply _ root).trans (congrArg RefinementProgram.geometricSum (targetWord_original root).symm))
/-- Retain every derived physical-leaf to chord whole comparison before operational observations consume it. -/
private def comparisons : DependentVector (fun root : Fin 4 => RefinementProgram.OutputSumComparison
    ((positions.get root).map (fun index => (programs.get root index) 0))
    ((positions.get root).map (fun index => (programs.get root index) 1))) := .ofFn comparison
/-- Both displayed outputs are the same original cached source and chord head folds. -/
private theorem comparisons_original : (comparisons.get root).first = sourceOutput.get root ∧
    (comparisons.get root).last = targetOutput.get root := by
  rewrite [show comparisons.get root = comparison root from DependentVector.ofFn_get _ root]
  exact comparison_original root
/-- The actual whole-fold adopter reuses the derived comparison and both saved original output objects. -/
public def meanings : DependentVector (fun root : Fin 4 => Equivalence.NamedEquivalent
    (sourceOutput.get root).name (targetOutput.get root).name) := .ofFn fun root =>
  (comparisons.get root).onOutputs (sourceOutput.get root) (targetOutput.get root)
    (comparisons_original root).1 (comparisons_original root).2
end Slope

end Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Whole

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (length_ofFn getElem_ofFn map_ofFn ofFn_congr)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive

/-- The actual saved head pair and its completed cover controller retain their exact original identities. -/
private def CoverComparison (quarter : Quadrant) : Type 1 :=
  (first : CoherentNamed) × (last : CoherentNamed) ×
    {_reading : Equivalence.NamedEquivalent first.name last.name //
      first = (banks.get quarter).output ∧ last = Slope.sourceOutput.get quarter}

/-- The original retained quotient cover supplies each whole-to-leaf source comparison.

Both existing source geometric streams and the saved strict-leaf head fold
remain operands. The normalized interval list is only the finite erased
partition witness; the source or observation banks are never replayed.
The existing dependent tuple forces the completed controller to be retained
before request callbacks consume it.
-/
private def prepareCover (quarter : Quadrant) : CoverComparison quarter :=
  let compared : Equivalence.NamedEquivalent (banks.get quarter).output.name
      (Slope.sourceOutput.get quarter).name :=
    let reciprocal : Rational := ((1 : Rational) - 0)⁻¹
    let normalized := List.ofFn fun index : Fin (leaves.get quarter).length =>
      Partition.Affine.normalize ⟨0, 1⟩ reciprocal rfl ((physical.get quarter) index)
    let ends := FramePath.quotient_interval (preparations.get quarter) (traces.get quarter)
      (quotientComparisons.get quarter)
    (banks.get quarter).output_equivalent_ofObservations
      (positive := natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
      (traces.get quarter).edgePartials
      (traces.get quarter).edgePartials_eq (vectorOfFn_apply _ quarter) ends.1 ends.2 (by decide)
      (fun time _ _ => by
        rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
        exact defined quarter time)
      reciprocal rfl normalized length_ofFn
      (fun index => getElem_ofFn _ (Fin.cast (show normalized.length = (leaves.get quarter).length from
        length_ofFn) index) index.isLt)
      (Slope.sourceWord.get quarter) (vectorOfFn_apply _ quarter)
      (Slope.sourceOutput.get quarter) (Slope.sourceOutput_original quarter)
      (Windows.Observations.sourceGeometries.get quarter) (Slope.sourceGeometric.get quarter)
      (vectorOfFn_apply _ quarter) (vectorOfFn_apply _ quarter)
  ⟨(banks.get quarter).output, Slope.sourceOutput.get quarter, ⟨compared, rfl, rfl⟩⟩

/-- Complete each same original cover comparison once outside all operational request callbacks. -/
private def coverComparisons : DependentVector CoverComparison := .ofFn prepareCover

/-- Read only the same saved cover controller through its exact original head equations. -/
private def coverMeanings : DependentVector (fun quarter : Quadrant => Equivalence.NamedEquivalent
    (banks.get quarter).output.name (Slope.sourceOutput.get quarter).name) := .ofFn fun quarter => by
  let actual := coverComparisons.get quarter
  let first : CoherentNamed := actual.1
  let last : CoherentNamed := actual.2.1
  have compared : Equivalence.NamedEquivalent first.name last.name := actual.2.2.val
  exact Eq.mp (congrArg₂ (fun before after : CoherentNamed =>
    Equivalence.NamedEquivalent before.name after.name)
    actual.2.2.property.1 actual.2.2.property.2) compared

/-- Retain the genuine whole-quotient source to raw-chord fold controllers once in their original quarter order. -/
public def meanings : DependentVector (fun quarter : Quadrant => Equivalence.NamedEquivalent
    (banks.get quarter).output.name (Slope.targetOutput.get quarter).name) := .ofFn fun quarter =>
  (coverMeanings.get quarter).trans (Slope.meanings.get quarter)

/-- The same actual chord rows supply the bounded heterogeneous source occurrence family. -/
private abbrev Occurrence := (quarter : Quadrant) × Fin (leaves.get quarter).length

/-- Read each original raw-chord programme at its actual source occurrence without rebuilding it. -/
private def program (entry : Occurrence) : RefinementProgram :=
  (chordSources.get entry.1).programs entry.2

/-- Read the corresponding complete saved raw-chord head. -/
private def head (entry : Occurrence) : CoherentNamed :=
  (chordSources.get entry.1).heads entry.2

/-- Each adopted head belongs to the same actual raw-chord programme. -/
private theorem head_original (entry : Occurrence) : head entry = (program entry).output :=
  (chordSources.get entry.1).head_original entry.2

/-- Retain only the missing quarter-to-occurrence spines on the same saved chord positions. -/
private def rows : VectorData (List Occurrence) 4 := vectorOfFn fun quarter =>
  (Radial.positions.get quarter).map (fun index => ⟨quarter, index⟩)

/-- Each new spine reads its same original retained chord position order. -/
private theorem rows_original (quarter : Quadrant) : rows.get quarter =
    (Radial.positions.get quarter).map (fun index => ⟨quarter, index⟩) := vectorOfFn_apply _ quarter

/-- The retained raw-chord word reads the exact same heterogeneous source row. -/
private theorem word_original (quarter : Quadrant) :
    Slope.targetWord.get quarter = (rows.get quarter).map program := by
  rewrite [rows_original, Map.map_map,
    show Radial.positions.get quarter = List.ofFn (fun index : Fin (leaves.get quarter).length => index) from
      (Radial.positions_original quarter).trans (chordRows.get quarter).positions_original,
    map_ofFn]
  exact vectorOfFn_apply _ quarter

/-- Materialize only the missing complete chronological raw-chord occurrence spine. -/
private def positions : List Occurrence := Windows.Observations.quarters.flatMap rows.get

/-- Fold the same saved raw-chord heads once in their actual complete chronological order. -/
public def output : CoherentNamed := Sum.sumList (positions.map head)

/-- The supplied complete raw-chord fold has its exact original programme-word provenance. -/
private theorem output_original : output = RefinementProgram.outputSum (positions.map program) := by
  have mapped : positions.map head = positions.map (fun entry => (program entry).output) :=
    Map.map_congr_left (fun entry _ => head_original entry)
  exact (congrArg Sum.sumList mapped).trans
    ((congrArg Sum.sumList (Map.map_map (fun value : RefinementProgram => value.output)
      program positions).symm).trans (RefinementProgram.outputSum_eq_sumList _).symm)

/-- Adopt both saved complete folds using the actual quarter controllers and original chronological rows. -/
private def comparison := RefinementProgram.outputSum_flatMap_compare_ofObservations
  Windows.Observations.source rows.get program (fun quarter => (banks.get quarter).output) head
  (fun quarter => (banks.get quarter).output_original) head_original Slope.targetOutput.get
  (fun quarter => (Slope.targetOutput_original quarter).trans
    (congrArg RefinementProgram.outputSum (word_original quarter))) meanings.get
  Windows.Observations.quarters Windows.Observations.output output
  Windows.Observations.output_original output_original

/-- The actual comparison retains both supplied complete output objects literally. -/
private theorem comparison_original : comparison.first = Windows.Observations.output ∧ comparison.last = output :=
  RefinementProgram.outputSum_flatMap_compare_ofObservations_original
    Windows.Observations.source rows.get program (fun quarter => (banks.get quarter).output) head
    (fun quarter => (banks.get quarter).output_original) head_original Slope.targetOutput.get
    (fun quarter => (Slope.targetOutput_original quarter).trans
      (congrArg RefinementProgram.outputSum (word_original quarter))) meanings.get
    Windows.Observations.quarters Windows.Observations.output output
    Windows.Observations.output_original output_original

/-- The original twelve nonlinear quotient programmes have the genuine saved raw-chord whole output meaning. -/
private def quotient_meaning : Equivalence.NamedEquivalent quotientOutput.name output.name :=
  Windows.Observations.source_meaning.symm.trans
    (comparison.onOutputs Windows.Observations.output output comparison_original.1 comparison_original.2)

end Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Whole

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (ofFn_congr map_ofFn)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Polygon
open Purelib.Geometry.Rational.Polygon.Turning (Segment)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial (CellPrograms)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- Read each same saved normalized partition without reconstructing its geometry or program bank. -/
@[expose] public def partition (root : Fin 4) (index : Fin (leaves.get root).length) :=
  ((sourceRows.get root).get index).partition
/-- Save both true inverse endpoint weights from the same raw scan's original positive sample lengths. -/
private def weights := DependentVector.ofFn fun root : Fin 4 => vectorOfFn fun index : Fin (leaves.get root).length =>
  (((geometry.get root).comparisons.get index).traversal.initial.length⁻¹,
    ((geometry.get root).comparisons.get index).traversal.terminal.length⁻¹)
/-- Both cached inverse sample lengths are positive by the original two retained samples. -/
private theorem weights_positive (root : Fin 4) (index : Fin (leaves.get root).length) :
    0 < ((weights.get root) index).1 ∧ 0 < ((weights.get root) index).2 := by
  dsimp only [weights]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  exact ⟨Field.inv_pos_direct ((geometry.get root).comparisons.get index).traversal.initial.positive,
    Field.inv_pos_direct ((geometry.get root).comparisons.get index).traversal.terminal.positive⟩
/-- Retain the genuine endpoint-weight matrix once for each same raw chord outside all radial cell callbacks. -/
private def matrices := DependentVector.ofFn fun root : Fin 4 => vectorOfFn fun index : Fin (leaves.get root).length =>
  Parameter.endpointWeights ((weights.get root) index).1 ((weights.get root) index).2
/-- Each cached matrix retains its original same-weight constructor identity. -/
private theorem matrix_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (matrices.get root) index =
      Parameter.endpointWeights ((weights.get root) index).1 ((weights.get root) index).2 := by
  dsimp only [matrices]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl
/-- Every stored inverse weight belongs to its same retained original raw endpoint sample. -/
private theorem weights_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (weights.get root) index =
      (((geometry.get root).comparisons.get index).traversal.initial.length⁻¹,
        ((geometry.get root).comparisons.get index).traversal.terminal.length⁻¹) := by
  dsimp only [weights]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl
/-- The normalized endpoints are the genuine positive inverse-length images of the same raw endpoints. -/
private theorem weighted_endpoints (root : Fin 4) (index : Fin (leaves.get root).length) :
    Turning.point ((geometry.get root).comparisons.get index).traversal.initial.direction =
        (⟨((weights.get root) index).1 * ((geometry.get root).first index).re,
          ((weights.get root) index).1 * ((geometry.get root).first index).im⟩ : Canonical) ∧
      Turning.point ((segments.get root).get index).product =
        (⟨((weights.get root) index).2 * ((geometry.get root).last index).re,
          ((weights.get root) index).2 * ((geometry.get root).last index).im⟩ : Canonical) := by
  have actual := Segment.ofAffineComparison_weighted_endpoints ((geometry.get root).comparisons.get index)
    ((geometry.get root).first index) ((geometry.get root).last index)
    (real root index) (imaginary root index)
    ((geometry.get root).preparations.get index).edge_start
    ((geometry.get root).preparations.get index).edge_stop
    ((geometry.get root).cell index).axis (products root index)
  have product := congrArg (fun segment : Segment
      ((geometry.get root).comparisons.get index).traversal.initial.direction
      ((geometry.get root).comparisons.get index).traversal.turn => Turning.point segment.product)
    (segments_original root index)
  exact ⟨actual.1.trans (congrArg (fun weight : Rational × Rational =>
      (⟨weight.1 * ((geometry.get root).first index).re,
        weight.1 * ((geometry.get root).first index).im⟩ : Canonical)) (weights_original root index).symm),
    product.trans (actual.2.trans (congrArg (fun weight : Rational × Rational =>
      (⟨weight.2 * ((geometry.get root).last index).re,
        weight.2 * ((geometry.get root).last index).im⟩ : Canonical)) (weights_original root index).symm))⟩
/-- The same chord positions read the original raw program word without identifying unrelated stage views. -/
public theorem rawWord_original (root : Fin 4) : Slope.targetWord.get root =
    (Slope.positions.get root).map (chordSources.get root).programs := by
  rewrite [show Slope.targetWord.get root = List.ofFn (chordSources.get root).programs from
    vectorOfFn_apply _ root,
    show Slope.positions.get root = List.ofFn (fun index : Fin (leaves.get root).length => index) from
    (Radial.positions_original root).trans (geometry.get root).positions_original, map_ofFn]
  rfl
/-- The actual normalized cell count determines the same original raw interval row type. -/
private abbrev IntervalRow (root : Fin 4) (index : Fin (leaves.get root).length) : Type :=
  VectorData Partition.Interval (partition root index).count
/-- The same original physical leaf indices retain their genuine unequal radial row dimensions. -/
private def IntervalRows (root : Fin 4) : Type 1 :=
  DependentVector (IntervalRow root)
/-- Build one missing raw image row from its same cached homography and original radial cells. -/
private def physicalIntervalRow (root : Fin 4) (index : Fin (leaves.get root).length) : IntervalRow root index :=
  let actual := partition root index
  let matrix := (matrices.get root) index
  vectorOfFn fun cell : Fin actual.count =>
    (⟨Parameter.value matrix (Line.Radial.cellAt actual cell).lower,
      Parameter.value matrix (Line.Radial.cellAt actual cell).upper⟩ : Partition.Interval)
/-- Build one whole original physical leaf bank of raw image rows without recomputing any normalized source. -/
private def physicalIntervalRows (root : Fin 4) : IntervalRows root := .ofFn (physicalIntervalRow root)
/-- Retain every actual inverse-weight image interval before source construction or request callbacks. -/
private def physicalIntervals : DependentVector IntervalRows := .ofFn physicalIntervalRows
/-- Each retained interval reads its same scalar homography and actual original normalized endpoints. -/
private theorem physicalInterval_original (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : ((physicalIntervals.get root).get index) cell =
      (⟨Parameter.value ((matrices.get root) index) (Line.Radial.cellAt (partition root index) cell).lower,
        Parameter.value ((matrices.get root) index) (Line.Radial.cellAt (partition root index) cell).upper⟩ :
        Partition.Interval) := by
  have first : physicalIntervals.get root = physicalIntervalRows root := DependentVector.ofFn_get _ root
  have last : (physicalIntervalRows root).get index = physicalIntervalRow root index :=
    DependentVector.ofFn_get _ index
  exact (congrArg (fun rows : IntervalRows root => (rows.get index) cell) first).trans
    ((congrArg (fun row : IntervalRow root index => row cell) last).trans (vectorOfFn_apply _ cell))
/-- True positive endpoint weights place every actual radial image interval inside the same raw chord. -/
private theorem physicalInterval_within (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : (((physicalIntervals.get root).get index) cell).Within 0 1 := by
  have bounds := (partition root index).interval_bounds (Line.Radial.cellAt_mem (partition root index) cell)
  have ordered := (Line.Radial.cellAt (partition root index) cell).ordered
  have firstInside := And.intro bounds.1 (ordered.le.trans bounds.2)
  have lastInside := And.intro (bounds.1.trans ordered.le) bounds.2
  have positive := weights_positive root index
  have first := Parameter.endpointWeights_inside ((weights.get root) index).1 ((weights.get root) index).2 _
    positive.1 positive.2 firstInside
  have last := Parameter.endpointWeights_inside ((weights.get root) index).1 ((weights.get root) index).2 _
    positive.1 positive.2 lastInside
  have increasing := Parameter.endpointWeights_increasing
    ((weights.get root) index).1 ((weights.get root) index).2 _ _
    positive.1 positive.2 firstInside lastInside ordered
  have initial := (congrArg Partition.Interval.start (physicalInterval_original root index cell)).trans
    (congrArg (fun matrix => Parameter.value matrix (Line.Radial.cellAt (partition root index) cell).lower)
      (matrix_original root index))
  have terminal := (congrArg Partition.Interval.finish (physicalInterval_original root index cell)).trans
    (congrArg (fun matrix => Parameter.value matrix (Line.Radial.cellAt (partition root index) cell).upper)
      (matrix_original root index))
  exact ⟨first.1.trans_eq initial.symm,
    initial.trans_le (increasing.le.trans_eq terminal.symm), terminal.trans_le last.2⟩
/-- Genuine whole raw bounds and each actual interval determine the original retained affine-source row. -/
private def IntervalSourceRow (root : Fin 4) (index : Fin (leaves.get root).length) : Type 1 :=
  DependentVector fun cell : Fin (partition root index).count =>
    let span := ((physicalIntervals.get root).get index) cell
    RefinementProgram.AffineSource ((coefficients.get root).expressions index) span
      ((geometry.get root).minima index) ((coefficients.get root).ceilings index)
      (((span.finish - span.start) * (span.finish - span.start)) * ((coefficients.get root).numeratorBounds index))
/-- Same original physical leaf indices retain every actual source row and its unequal cell count. -/
private def IntervalSourceRows (root : Fin 4) : Type 2 := DependentVector (IntervalSourceRow root)
/-- Construct one missing interval source row with the same retained whole reciprocal and contraction block. -/
private def intervalSourceRow (root : Fin 4) (index : Fin (leaves.get root).length) : IntervalSourceRow root index :=
  ((chordSources.get root).sources.get index).intervalSources
    ((physicalIntervals.get root).get index) (physicalInterval_within root index)
/-- Construct each same original physical bank's missing interval source rows once. -/
private def intervalSourceRows (root : Fin 4) : IntervalSourceRows root := .ofFn (intervalSourceRow root)
/-- Retain all actual interval sources before program, head or comparison callbacks read them. -/
private def intervalSources : DependentVector IntervalSourceRows := .ofFn intervalSourceRows
/-- Every stored source row retains its exact original shared-cache whole-source constructor. -/
private theorem intervalSourceRow_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (intervalSources.get root).get index =
      ((chordSources.get root).sources.get index).intervalSources
        ((physicalIntervals.get root).get index) (physicalInterval_within root index) := by
  have first : intervalSources.get root = intervalSourceRows root := DependentVector.ofFn_get _ root
  have last : (intervalSourceRows root).get index = intervalSourceRow root index :=
    DependentVector.ofFn_get _ index
  exact (congrArg (fun rows : IntervalSourceRows root => rows.get index) first).trans last
/-- The same actual radial images form the genuine complete raw endpoint chain. -/
private theorem intervalChain (root : Fin 4) (index : Fin (leaves.get root).length) :
    Partition.Interval.Chain 0 1 (List.ofFn ((physicalIntervals.get root).get index)) :=
  Line.weighted_partition_chain ((weights.get root) index).1 ((weights.get root) index).2
    ((matrices.get root) index) (matrix_original root index)
    (weights_positive root index).1 (weights_positive root index).2 (partition root index)
    (Line.Radial.cellAt (partition root index)) (fun _ => rfl)
    ((physicalIntervals.get root).get index) (physicalInterval_original root index)
/-- Same original radial counts determine each retained interval-program vector type. -/
public abbrev ProgramRow (root : Fin 4) (index : Fin (leaves.get root).length) :=
  VectorData RefinementProgram (partition root index).count
/-- The same physical leaf family retains its exact original heterogeneous program row dimensions. -/
@[expose] public def ProgramRows (root : Fin 4) : Type 1 := DependentVector (ProgramRow root)
/-- Read one missing program row from only the same actually retained affine-source entries. -/
private def intervalProgramRow (root : Fin 4) (index : Fin (leaves.get root).length) : ProgramRow root index :=
  let actual := (intervalSources.get root).get index
  vectorOfFn fun cell : Fin (partition root index).count => (actual.get cell).program
/-- Construct one original physical bank of saved interval program pointers without source-factory replay. -/
private def intervalProgramRows (root : Fin 4) : ProgramRows root := .ofFn (intervalProgramRow root)
/-- Retain every actual interval program pointer before output or request callbacks. -/
public def intervalPrograms : DependentVector ProgramRows := .ofFn intervalProgramRows
/-- The saved scalar interval program belongs to its same actual original source cache. -/
private theorem intervalProgram_original (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : ((intervalPrograms.get root).get index) cell =
      (((intervalSources.get root).get index).get cell).program := by
  have first : intervalPrograms.get root = intervalProgramRows root := DependentVector.ofFn_get _ root
  have last : (intervalProgramRows root).get index = intervalProgramRow root index :=
    DependentVector.ofFn_get _ index
  exact (congrArg (fun rows : ProgramRows root => (rows.get index) cell) first).trans
    ((congrArg (fun row : ProgramRow root index => row cell) last).trans (vectorOfFn_apply _ cell))
/-- Retain each original row word once, with the same actual radial-cell multiplicities. -/
public def intervalRows := DependentVector.ofFn fun root : Fin 4 => vectorOfFn
  fun index : Fin (leaves.get root).length => List.ofFn ((intervalPrograms.get root).get index)
/-- Every retained row is the original finite enumeration of its same interval programs. -/
private theorem intervalRow_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (intervalRows.get root) index = List.ofFn ((intervalPrograms.get root).get index) := by
  have original : intervalRows.get root = vectorOfFn
      (fun index : Fin (leaves.get root).length => List.ofFn ((intervalPrograms.get root).get index)) :=
    DependentVector.ofFn_get _ root
  exact (congrArg (fun row : VectorData (List RefinementProgram) (leaves.get root).length => row index)
    original).trans (vectorOfFn_apply _ index)
/-- The original finite primitive row payment has its exact retained scalar program/word proposition. -/
@[expose] public def RowPayment (program : RefinementProgram) (word : List RefinementProgram) (stage : Nat) : Prop :=
  Norm.Basic.normSq ((program.model stage).integralSample -
    (RefinementProgram.geometricSum word).sample stage) ≤
      quarterRadius (RefinementProgram.Admits.restrictionScale program.errorScale word) stage
/-- Actual saved interval admissions and the inverse-weight chain pay each genuine whole-raw primitive row. -/
public theorem interval_row_samples (root : Fin 4) (stage : Nat) (index : Fin (leaves.get root).length) :
    RowPayment ((chordSources.get root).programs index) ((intervalRows.get root) index) stage := by
  have paid := RefinementProgram.RationalSource.interval_sample_le ((chordSources.get root).sources.get index)
    ((physicalIntervals.get root).get index) (physicalInterval_within root index) (intervalChain root index)
    ((intervalSources.get root).get index) stage
  have table : List.ofFn (fun cell : Fin (partition root index).count =>
      (((intervalSources.get root).get index).get cell).program) = (intervalRows.get root) index :=
    (ofFn_congr fun cell => (intervalProgram_original root index cell).symm).trans
      (intervalRow_original root index).symm
  have program := congrArg (fun actual : RefinementProgram => RowPayment actual
      (List.ofFn (fun cell : Fin (partition root index).count =>
        (((intervalSources.get root).get index).get cell).program)) stage)
    ((chordSources.get root).source_program index)
  exact Eq.mp (congrArg (fun word => RowPayment ((chordSources.get root).programs index) word stage) table)
    (Eq.mp program paid)
/-- Original radial counts determine the same exact saved interval head vector type. -/
public abbrev HeadRow (root : Fin 4) (index : Fin (leaves.get root).length) :=
  VectorData CoherentNamed (partition root index).count
/-- The same physical leaf family retains every unequal original head row dimension. -/
@[expose] public def HeadRows (root : Fin 4) : Type 2 := DependentVector (HeadRow root)
/-- Construct one missing head row from only the same actually retained interval program pointers. -/
private def intervalHeadRow (root : Fin 4) (index : Fin (leaves.get root).length) : HeadRow root index :=
  let actual := (intervalPrograms.get root).get index
  vectorOfFn fun cell : Fin (partition root index).count => (actual cell).output
/-- Construct the same original physical bank's missing output head rows once. -/
private def intervalHeadRows (root : Fin 4) : HeadRows root := .ofFn (intervalHeadRow root)
/-- Retain every original interval head before whole folds and request callbacks consume it. -/
public def intervalHeads : DependentVector HeadRows := .ofFn intervalHeadRows
/-- Each saved head belongs to its same actually retained interval program. -/
public theorem intervalHead_original (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : ((intervalHeads.get root).get index) cell =
      (((intervalPrograms.get root).get index) cell).output := by
  have first : intervalHeads.get root = intervalHeadRows root := DependentVector.ofFn_get _ root
  have last : (intervalHeadRows root).get index = intervalHeadRow root index :=
    DependentVector.ofFn_get _ index
  exact (congrArg (fun rows : HeadRows root => (rows.get index) cell) first).trans
    ((congrArg (fun row : HeadRow root index => row cell) last).trans (vectorOfFn_apply _ cell))
/-- Retain complete original chord order and every actual bounded radial interval occurrence. -/
public def intervalOccurrences := DependentVector.ofFn fun root : Fin 4 =>
  (Slope.positions.get root).flatMap fun index => List.ofFn fun cell : Fin (partition root index).count =>
    (⟨index, cell⟩ : (index : Fin (leaves.get root).length) × Fin (partition root index).count)
/-- Read the same saved raw interval programs in their actual flattened source occurrence order. -/
public def intervalWord := vectorOfFn fun root : Fin 4 => (intervalOccurrences.get root).map
  fun entry => ((intervalPrograms.get root).get entry.1) entry.2
/-- The saved interval word reads the same exact flattened original program occurrence list. -/
public theorem intervalWord_mapping (root : Fin 4) : intervalWord root =
    (intervalOccurrences.get root).map (fun entry => ((intervalPrograms.get root).get entry.1) entry.2) :=
  vectorOfFn_apply _ root
/-- The retained complete interval word is exactly the ordered concatenation of those same saved rows. -/
public theorem intervalWord_original (root : Fin 4) : intervalWord root =
    (Slope.positions.get root).flatMap fun index => (intervalRows.get root) index := by
  rewrite [show intervalWord root = (intervalOccurrences.get root).map
    (fun entry => ((intervalPrograms.get root).get entry.1) entry.2) from vectorOfFn_apply _ root]
  exact Prepared.partition_word_inventory (fun index => (partition root index).count)
    (intervalPrograms.get root) (intervalRows.get root) (intervalRow_original root)
    (Slope.positions.get root) (intervalOccurrences.get root) (DependentVector.ofFn_get _ root)
/-- Fold the missing complete interval observation once from the same saved original output heads. -/
public def intervalOutput := vectorOfFn fun root : Fin 4 => Sum.sumList ((intervalOccurrences.get root).map
  fun entry => ((intervalHeads.get root).get entry.1) entry.2)
/-- The saved whole interval output belongs to exactly that same complete original interval word. -/
public theorem intervalOutput_original (root : Fin 4) : intervalOutput root =
    RefinementProgram.outputSum (intervalWord root) := by
  let programs := fun entry : (index : Fin (leaves.get root).length) × Fin (partition root index).count =>
    ((intervalPrograms.get root).get entry.1) entry.2
  let heads := fun entry : (index : Fin (leaves.get root).length) × Fin (partition root index).count =>
    ((intervalHeads.get root).get entry.1) entry.2
  have same : (intervalOccurrences.get root).map heads =
      (intervalOccurrences.get root).map (fun entry => (programs entry).output) :=
    Map.map_congr_left fun entry _ => intervalHead_original root entry.1 entry.2
  exact (show intervalOutput root = Sum.sumList ((intervalOccurrences.get root).map heads) from
    vectorOfFn_apply _ root).trans ((congrArg Sum.sumList same).trans
      ((congrArg Sum.sumList (Map.map_map (fun program : RefinementProgram => program.output)
        programs (intervalOccurrences.get root)).symm).trans
          ((RefinementProgram.outputSum_eq_sumList _).symm.trans
            (congrArg RefinementProgram.outputSum (intervalWord_mapping root).symm))))
/-- Retain only the missing complete interval geometric fold on the same original saved program word. -/
public def intervalGeometric := vectorOfFn fun root : Fin 4 => RefinementProgram.geometricSum (intervalWord root)
/-- The original finite primitive bound compares both saved whole words and genuine interval rows. -/
public def intervalComparisonAt (root : Fin 4) := Prepared.partition_word_compare_ofBounds
  (chordSources.get root).programs (intervalRows.get root) (Slope.positions.get root)
  (fun entry : (index : Fin (leaves.get root).length) × Fin (partition root index).count =>
    ((intervalPrograms.get root).get entry.1) entry.2)
  (intervalOccurrences.get root) ((intervalWord_mapping root).symm.trans (intervalWord_original root))
  (chordSources.get root).heads (fun entry => ((intervalHeads.get root).get entry.1) entry.2)
  (chordSources.get root).head_original (fun entry => intervalHead_original root entry.1 entry.2)
  (Slope.targetOutput.get root) (intervalOutput root) (Slope.targetGeometric.get root) (intervalGeometric root)
  ((Slope.targetOutput_original root).trans (congrArg RefinementProgram.outputSum (rawWord_original root)))
  ((intervalOutput_original root).trans (congrArg RefinementProgram.outputSum (intervalWord_mapping root)))
  ((show Slope.targetGeometric.get root = RefinementProgram.geometricSum (Slope.targetWord.get root) from
    vectorOfFn_apply _ root).trans (congrArg RefinementProgram.geometricSum (rawWord_original root)))
  ((show intervalGeometric root = RefinementProgram.geometricSum (intervalWord root) from
    vectorOfFn_apply _ root).trans (congrArg RefinementProgram.geometricSum (intervalWord_mapping root)))
  (interval_row_samples root)
/-- Retain all four genuinely derived raw-word/interval-word comparisons before later request callbacks. -/
public def intervalComparisons := DependentVector.ofFn intervalComparisonAt
/-- The actual whole-fold adopter consumes the same two saved outputs and completed comparison. -/
public def intervalMeanings := DependentVector.ofFn fun root : Fin 4 =>
  let actual := intervalComparisons.get root
  actual.onOutputs (Slope.targetOutput.get root) (intervalOutput root)
    (actual.source_eq.trans ((Slope.targetOutput_original root).trans
      (congrArg RefinementProgram.outputSum (rawWord_original root))).symm)
    (actual.target_eq.trans ((intervalOutput_original root).trans
      (congrArg RefinementProgram.outputSum (intervalWord_mapping root))).symm)
/-- The same original physical angular output reaches the actual complete inverse-weight interval source fold. -/
public def physicalIntervalMeanings := DependentVector.ofFn fun root : Fin 4 =>
  (Whole.meanings.get root).trans (intervalMeanings.get root)
/-- The same saved normalized source curve is the actual positive endpoint-weighted raw chord. -/
private theorem weighted_curve (root : Fin 4) (index : Fin (leaves.get root).length) :
    ((sourceRows.get root).get index).curve = Line.segment
      ⟨((weights.get root) index).1 * ((geometry.get root).first index).re,
        ((weights.get root) index).1 * ((geometry.get root).first index).im⟩
      ⟨((weights.get root) index).2 * ((geometry.get root).last index).re,
        ((weights.get root) index).2 * ((geometry.get root).last index).im⟩ :=
  ((sourceRows.get root).get index).curve_original.trans
    (congrArg₂ Line.segment (weighted_endpoints root index).1 (weighted_endpoints root index).2)
/-- The same complete normalized preparation is adopted at its genuine weighted-curve presentation. -/
private def weightedWhole (root : Fin 4) (index : Fin (leaves.get root).length) :=
  ((sourceRows.get root).get index).prepared.cast (weighted_curve root index)
/-- The same saved radial cell preparation is adopted at that exact weighted whole-curve index. -/
private def weightedCell (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) :=
  (CellPrograms.physical ((sourceRows.get root).get index).cells cell).cast (weighted_curve root index)
/-- Each actual normalized radial program admits its same transported physical coefficient. -/
private theorem weighted_admitted (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) :
    (CellPrograms.program ((sourceRows.get root).get index).cells cell).Admits
      ((weightedCell root index cell).turningCoefficient 1) :=
  (((sourceRows.get root).get index).admitted cell).congr fun time _ _ =>
    (CellPrograms.physical ((sourceRows.get root).get index).cells cell).turningCoefficient_congr
      (weightedCell root index cell) (weighted_curve root index) rfl rfl 1 time
/-- The original saved raw program admits the same preparation at its genuine affine presentation. -/
private theorem raw_admitted (root : Fin 4) (index : Fin (leaves.get root).length) :
    ((chordSources.get root).programs index).Admits ((views root index).turningCoefficient 1) :=
  (admitted root index).congr fun time _ _ =>
    ((geometry.get root).preparations.get index).turningCoefficient_congr
      (views root index) ((geometry.get root).curves_original index) rfl rfl 1 time
/-- Nonzero readback of a canonical point also excludes zero in its same parameter-one pair. -/
private theorem pair_ne_zero_of_point_ne_zero {point : Canonical} (nonzero : point ≠ 0) :
    (⟨point.re, point.im⟩ : Pair Rational 1) ≠ 0 := by
  intro zero
  have re := congrArg (fun value : Pair Rational 1 => value.re) zero
  have im := congrArg (fun value : Pair Rational 1 => value.im) zero
  exact nonzero (Canonical.ext re im)

/-- A saved comparison of an affine chord excludes zero in the original prepared coordinates. -/
private theorem chord_position_nonzero {first last : Canonical}
    (prepared : Prepared (Line.segment first last) 0 1)
    (comparison : Comparison prepared.edge 1) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : prepared.position 1 time ≠ 0 := by
  have domain : (Line.segment first last).denominatorAt time ≠ 0 := by
    rewrite [Line.segment_denominator]
    exact one_ne_zero
  have inside : prepared.edge.start ≤ time ∧ time ≤ prepared.edge.stop := by
    rewrite [prepared.edge_start, prepared.edge_stop]
    exact ⟨lower, upper⟩
  have point : (Line.segment first last).point time ≠ 0 :=
    prepared.point_nonzero_of_comparison 1 comparison time inside domain
  exact pair_ne_zero_of_point_ne_zero point

/-- The actual independent raw comparison excludes zero on every same whole-chord parameter. -/
private theorem raw_nonzero (root : Fin 4) (index : Fin (leaves.get root).length)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : (views root index).position 1 time ≠ 0 :=
  chord_position_nonzero (views root index)
    (((geometry.get root).comparisons.get index).cast (views_edge root index).symm) time lower upper
/-- Read each same raw image interval as a restriction of its original whole preparation. -/
private def rawInterval (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) :=
  (views root index).restrict (((physicalIntervals.get root).get index) cell).start
    (((physicalIntervals.get root).get index) cell).finish
/-- Each same saved interval program admits its genuine original restricted raw coefficient. -/
private theorem raw_interval_admitted (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) :
    (((intervalPrograms.get root).get index) cell).Admits ((rawInterval root index cell).turningCoefficient 1) := by
  have supplied := RefinementProgram.RationalSource.intervalSources_admitted
    ((chordSources.get root).sources.get index) ((physicalIntervals.get root).get index)
    (physicalInterval_within root index) cell
  have sourceProgram := congrArg (fun row : IntervalSourceRow root index => (row.get cell).program)
    (intervalSourceRow_original root index)
  have programOriginal := (intervalProgram_original root index cell).trans sourceProgram
  have admitted : (((intervalPrograms.get root).get index) cell).Admits (fun time =>
      let physical := ((physicalIntervals.get root).get index) cell
      (⟨physical.finish - physical.start, 0⟩ : Canonical) *
        ((coefficients.get root).expressions index).eval ⟨Partition.Affine.sourceParameter physical time, 0⟩) :=
    Eq.mpr (congrArg (fun program : RefinementProgram => program.Admits (fun time =>
      let physical := ((physicalIntervals.get root).get index) cell
      (⟨physical.finish - physical.start, 0⟩ : Canonical) *
        ((coefficients.get root).expressions index).eval ⟨Partition.Affine.sourceParameter physical time, 0⟩))
      programOriginal) supplied
  apply admitted.congr
  intro time lower upper
  let physical := ((physicalIntervals.get root).get index) cell
  let actual := Partition.Affine.sourceParameter physical time
  have inside := (physicalInterval_within root index cell).sourceParameter_bounds time lower upper
  have unit (value : Rational) : (0 : Rational) + (1 - 0) * value = value := by ring1
  have nonzero : ((views root index).position 1 (0 + (1 - 0) * actual)).norm ≠ 0 := by
    rewrite [unit]
    exact (Pair.norm_pos (by decide) _ (raw_nonzero root index actual
      ((physicalInterval_within root index cell).1.trans inside.1)
      (inside.2.trans (physicalInterval_within root index cell).2.2))).ne'
  have coefficient := Line.turningExpression_coefficient
    (Line.segment ((geometry.get root).first index) ((geometry.get root).last index))
      ((geometry.get root).first index) ((geometry.get root).last index) rfl (views root index) 1
      ((coefficients.get root).expressions index) ((coefficients.get root).expression_original index)
      actual nonzero
  have restricted := (views root index).turningCoefficient_restrict physical.start physical.finish 1 time
  rewrite [unit, unit] at restricted
  change (⟨physical.finish - physical.start, 0⟩ : Canonical) *
    ((coefficients.get root).expressions index).eval ⟨actual, 0⟩ = _
  exact (congrArg (fun value : Canonical => (⟨physical.finish - physical.start, 0⟩ : Canonical) * value)
    coefficient).trans ((Canonical.mul_comm _ _).trans restricted.symm)
/-- Retain the true positive endpoint-weight denominator floor once per same original chord. -/
private def weightFloors := DependentVector.ofFn fun root : Fin 4 =>
  let actual := weights.get root
  vectorOfFn fun index : Fin (leaves.get root).length => min (actual index).1 (actual index).2
/-- Share both actual floor powers outside every radial cell and future request callback. -/
private def weightFloorPowers := DependentVector.ofFn fun root : Fin 4 =>
  let actual := weightFloors.get root
  vectorOfFn fun index : Fin (leaves.get root).length => ((actual index) ^ 4, (actual index) ^ 6)
/-- Original radial counts determine the same retained matrix restriction vector type. -/
private abbrev RestrictionRow (root : Fin 4) (index : Fin (leaves.get root).length) :=
  VectorData (Matrix Rational) (partition root index).count
/-- The same physical leaf indices retain every original heterogeneous matrix row dimension. -/
private def RestrictionRows (root : Fin 4) : Type 1 := DependentVector (RestrictionRow root)
/-- Construct each missing matrix row from only its same original saved endpoint weights and radial cells. -/
private def restrictionRow (root : Fin 4) (index : Fin (leaves.get root).length) : RestrictionRow root index :=
  let matrix := (matrices.get root) index
  vectorOfFn fun cell : Fin (partition root index).count =>
    Parameter.restrict matrix (Line.Radial.cellAt (partition root index) cell).lower
      (Line.Radial.cellAt (partition root index) cell).upper
/-- Construct the original physical bank of matrix restrictions without recreating endpoint weights. -/
private def restrictionRows (root : Fin 4) : RestrictionRows root := .ofFn (restrictionRow root)
/-- Retain every same original matrix restriction before derivative-bound or request callbacks. -/
private def weightedRestrictions : DependentVector RestrictionRows := .ofFn restrictionRows
/-- Every stored restricted matrix belongs to its same actual normalized interval and endpoint weights. -/
private theorem weightedRestriction_original (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : ((weightedRestrictions.get root).get index) cell =
      Parameter.restrict ((matrices.get root) index) (Line.Radial.cellAt (partition root index) cell).lower
        (Line.Radial.cellAt (partition root index) cell).upper := by
  have first : weightedRestrictions.get root = restrictionRows root := DependentVector.ofFn_get _ root
  have last : (restrictionRows root).get index = restrictionRow root index := DependentVector.ofFn_get _ index
  exact (congrArg (fun rows : RestrictionRows root => (rows.get index) cell) first).trans
    ((congrArg (fun row : RestrictionRow root index => row cell) last).trans (vectorOfFn_apply _ cell))
/-- Each saved pair contains the genuine original fourth and sixth floor powers. -/
private theorem weightFloorPowers_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (weightFloorPowers.get root) index = (((weightFloors.get root) index) ^ 4,
      ((weightFloors.get root) index) ^ 6) := by
  have original : weightFloorPowers.get root = vectorOfFn (fun index : Fin (leaves.get root).length =>
      (((weightFloors.get root) index) ^ 4, ((weightFloors.get root) index) ^ 6)) :=
    DependentVector.ofFn_get _ root
  exact (congrArg (fun row : VectorData (Rational × Rational) (leaves.get root).length => row index) original).trans
    (vectorOfFn_apply _ index)
/-- Original radial dimensions retain each separate tangent and remainder allowance pair. -/
private abbrev BudgetRow (root : Fin 4) (index : Fin (leaves.get root).length) :=
  VectorData (Rational × Rational) (partition root index).count
/-- The actual physical leaf family retains the same original heterogeneous budget row dimensions. -/
private def BudgetRows (root : Fin 4) : Type 1 := DependentVector (BudgetRow root)
/-- Compute one missing derivative allowance row from only its retained restrictions and shared floor powers. -/
private def weightedBoundRow (root : Fin 4) (index : Fin (leaves.get root).length) : BudgetRow root index :=
  let powers := (weightFloorPowers.get root) index
  let restricted := (weightedRestrictions.get root).get index
  vectorOfFn fun cell : Fin (partition root index).count =>
    let matrix := restricted cell
    (matrix.determinant ^ 2 / powers.1, (matrix.determinant * matrix.c) ^ 2 / powers.2)
/-- Compute the same original physical bank's missing paid derivative rows once. -/
private def weightedBoundRows (root : Fin 4) : BudgetRows root := .ofFn (weightedBoundRow root)
/-- Retain every actual tangent and remainder payment before the comparison callbacks. -/
private def weightedBounds : DependentVector BudgetRows := .ofFn weightedBoundRows
/-- Each stored pair reads its same restricted matrix and original genuine floor powers. -/
private theorem weightedBound_value (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : ((weightedBounds.get root).get index) cell =
      ((((weightedRestrictions.get root).get index) cell).determinant ^ 2 / ((weightFloors.get root) index) ^ 4,
        ((((weightedRestrictions.get root).get index) cell).determinant *
          (((weightedRestrictions.get root).get index) cell).c) ^ 2 / ((weightFloors.get root) index) ^ 6) := by
  have first : weightedBounds.get root = weightedBoundRows root := DependentVector.ofFn_get _ root
  have last : (weightedBoundRows root).get index = weightedBoundRow root index := DependentVector.ofFn_get _ index
  have entry : (weightedBoundRow root index) cell =
      ((((weightedRestrictions.get root).get index) cell).determinant ^ 2 /
          ((weightFloorPowers.get root) index).1,
        ((((weightedRestrictions.get root).get index) cell).determinant *
          (((weightedRestrictions.get root).get index) cell).c) ^ 2 /
            ((weightFloorPowers.get root) index).2) := vectorOfFn_apply _ cell
  have scalar : ((weightedBounds.get root).get index) cell =
      ((((weightedRestrictions.get root).get index) cell).determinant ^ 2 /
          ((weightFloorPowers.get root) index).1,
        ((((weightedRestrictions.get root).get index) cell).determinant *
          (((weightedRestrictions.get root).get index) cell).c) ^ 2 /
            ((weightFloorPowers.get root) index).2) :=
    (congrArg (fun rows : BudgetRows root => (rows.get index) cell) first).trans
      ((congrArg (fun row : BudgetRow root index => row cell) last).trans entry)
  have transport (left right : Rational) (before after : Rational × Rational) (same : before = after) :
      (left / before.1, right / before.2) = (left / after.1, right / after.2) :=
    congrArg (fun powers : Rational × Rational => (left / powers.1, right / powers.2)) same
  exact scalar.trans (transport
    ((((weightedRestrictions.get root).get index) cell).determinant ^ 2)
    (((((weightedRestrictions.get root).get index) cell).determinant *
      (((weightedRestrictions.get root).get index) cell).c) ^ 2)
    ((weightFloorPowers.get root) index)
    (((weightFloors.get root) index) ^ 4, ((weightFloors.get root) index) ^ 6)
    (weightFloorPowers_original root index))
/-- Both separate derivative allowances have their same true original matrix/floor equations. -/
private theorem weightedBound_original (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) :
    (((weightedBounds.get root).get index) cell).1 =
        (((weightedRestrictions.get root).get index) cell).determinant ^ 2 / ((weightFloors.get root) index) ^ 4 ∧
      (((weightedBounds.get root).get index) cell).2 =
        ((((weightedRestrictions.get root).get index) cell).determinant *
          (((weightedRestrictions.get root).get index) cell).c) ^ 2 / ((weightFloors.get root) index) ^ 6 := by
  have separate {first last : Rational × Rational} (same : first = last) :
      first.1 = last.1 ∧ first.2 = last.2 :=
    ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩
  exact separate (weightedBound_value root index cell)
/-- The same saved inverse-weight source and radial head pair retains its completed controller and exact identities. -/
private def CellComparison (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : Type 1 :=
  (first : CoherentNamed) × (last : CoherentNamed) ×
    {_reading : Equivalence.NamedEquivalent first.name last.name //
      first = ((intervalHeads.get root).get index) cell ∧
      last = CellPrograms.head ((sourceRows.get root).get index).cells cell}

/-- True inverse-weight geometry derives and retains both same saved interval and normalized radial heads. -/
private def prepareCell (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : CellComparison root index cell := by
  have compared : Equivalence.NamedEquivalent (((intervalHeads.get root).get index) cell).name
      (CellPrograms.head ((sourceRows.get root).get index).cells cell).name := by
    have bounds := (partition root index).interval_bounds (Line.Radial.cellAt_mem (partition root index) cell)
    have ordered := (Line.Radial.cellAt (partition root index) cell).ordered
    have floorOriginal : (weightFloors.get root) index =
        min ((weights.get root) index).1 ((weights.get root) index).2 := by
      have original : weightFloors.get root = vectorOfFn (fun index : Fin (leaves.get root).length =>
          min ((weights.get root) index).1 ((weights.get root) index).2) := DependentVector.ofFn_get _ root
      exact (congrArg (fun row : VectorData Rational (leaves.get root).length => row index) original).trans
        (vectorOfFn_apply _ index)
    exact Line.weighted_interval_output_equivalent
      ((geometry.get root).first index) ((geometry.get root).last index)
      ((weights.get root) index).1 ((weights.get root) index).2 (views root index) (weightedWhole root index)
      ((matrices.get root) index) (matrix_original root index) (by decide)
      (weights_positive root index).1 (weights_positive root index).2
      ((weightFloors.get root) index) floorOriginal ((chordSources.get root).programs index)
      (CellPrograms.program ((sourceRows.get root).get index).cells cell)
      (Line.Radial.cellAt (partition root index) cell).lower (Line.Radial.cellAt (partition root index) cell).upper
      ⟨bounds.1, ordered.le.trans bounds.2⟩ ⟨bounds.1.trans ordered.le, bounds.2⟩
      (((physicalIntervals.get root).get index) cell).start (((physicalIntervals.get root).get index) cell).finish
      (congrArg Partition.Interval.start (physicalInterval_original root index cell))
      (congrArg Partition.Interval.finish (physicalInterval_original root index cell))
      (rawInterval root index cell) (weightedCell root index cell)
      (((weightedRestrictions.get root).get index) cell) (weightedRestriction_original root index cell)
      (((weightedBounds.get root).get index) cell).1 (((weightedBounds.get root).get index) cell).2
      (weightedBound_original root index cell).1 (weightedBound_original root index cell).2
      (((intervalPrograms.get root).get index) cell) (raw_admitted root index) (raw_interval_admitted root index cell)
      (weighted_admitted root index cell) (raw_nonzero root index)
      (((intervalHeads.get root).get index) cell) (CellPrograms.head ((sourceRows.get root).get index).cells cell)
      (intervalHead_original root index cell) (CellPrograms.head_original _ _)
  exact ⟨((intervalHeads.get root).get index) cell,
    CellPrograms.head ((sourceRows.get root).get index).cells cell, ⟨compared, rfl, rfl⟩⟩

/-- The exact original radial dimensions retain each completed inverse-weight comparison row. -/
private def CellComparisons (root : Fin 4) := DependentVector fun index : Fin (leaves.get root).length =>
  DependentVector fun cell : Fin (partition root index).count => CellComparison root index cell

/-- Complete only the missing actual inverse-weight comparisons once, before per-occurrence request callbacks. -/
private def cellComparisons : DependentVector CellComparisons := .ofFn fun root =>
  .ofFn fun index => .ofFn fun cell => prepareCell root index cell

/-- Read the exact retained controller on its two same original supplied head owners. -/
public def interval_radial_compared (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : Equivalence.NamedEquivalent
    (((intervalHeads.get root).get index) cell).name
      (CellPrograms.head ((sourceRows.get root).get index).cells cell).name := by
  let actual := ((cellComparisons.get root).get index).get cell
  let first : CoherentNamed := actual.1
  let last : CoherentNamed := actual.2.1
  have compared : Equivalence.NamedEquivalent first.name last.name := actual.2.2.val
  exact Eq.mp (congrArg₂ (fun before after : CoherentNamed =>
    Equivalence.NamedEquivalent before.name after.name) actual.2.2.property.1 actual.2.2.property.2) compared

end Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (ofFn_congr map_ofFn)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Polygon.Turning (Realization)
open Purelib.Geometry.Rational.Polygon
open Purelib.RationalFunctions.Curve.Canonical
open Line.Radial
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- The same retained original realization and its supplied source tree keep their complete constructor identity. -/
private theorem original_pair (quarter : Quadrant) :
    (⟨Realized.originals.get quarter, Realized.sources.get quarter⟩ :
      PSigma fun original : Realized.Original quarter => Realization.Sources original) =
    ⟨Realized.prepare quarter,
      Realization.Sources.ofSegments (by decide) (Realized.turns quarter) (Realized.initial quarter)
        (fun index => (segments.get quarter).get index) (fun index => (sourceRows.get quarter).get index)
        (Radial.positions.get quarter) (Realized.path quarter)⟩ := by
  have retained {first last : Realized.Original quarter} (same : first = last)
      (value : Realization.Sources last) :
      (⟨first, Eq.ndrec (motive := fun original : Realized.Original quarter =>
        Realization.Sources original) value same.symm⟩ :
          PSigma fun original : Realized.Original quarter => Realization.Sources original) = ⟨last, value⟩ := by
    cases same
    rfl
  rewrite [show Realized.sources.get quarter = Realized.adopt quarter from DependentVector.ofFn_get _ quarter]
  dsimp only [Realized.adopt]
  exact retained (Realized.originals_original quarter) _

/-- Every original source-tree cell word is the same supplied radial row in its actual retained raw-chord position. -/
private theorem source_word (quarter : Quadrant) :
    ((Realized.Canonical.observations.get quarter).occurrences.map fun occurrence =>
      ((Realized.Canonical.observations.get quarter).programs.get occurrence.1) occurrence.2) =
    (Radial.positions.get quarter).flatMap (fun index => List.ofFn
      (fun cell : Fin (partition quarter index).count => CellPrograms.program
        ((sourceRows.get quarter).get index).cells cell)) := by
  let word := Radial.positions.get quarter
  let rows (index : Fin (leaves.get quarter).length) := List.ofFn
    (fun cell : Fin (partition quarter index).count => CellPrograms.program
      ((sourceRows.get quarter).get index).cells cell)
  have same := congrArg (fun actual : PSigma fun original : Realized.Original quarter =>
      Realization.Sources original => actual.1.positions.flatMap (fun entry => List.ofFn
        (fun cell : Fin (Realization.Sources.partition actual.1 actual.2 entry).count =>
          CellPrograms.program (Realization.Sources.cells actual.1 actual.2 entry) cell))) (original_pair quarter)
  have rowRead (index : Fin word.length) :
      List.ofFn (fun cell : Fin (Realization.Sources.partition (Realized.prepare quarter)
        (Realization.Sources.ofSegments (by decide) (Realized.turns quarter) (Realized.initial quarter)
          (fun index => (segments.get quarter).get index) (fun index => (sourceRows.get quarter).get index)
          word (Realized.path quarter)) index).count =>
        CellPrograms.program (Realization.Sources.cells (Realized.prepare quarter)
          (Realization.Sources.ofSegments (by decide) (Realized.turns quarter) (Realized.initial quarter)
            (fun index => (segments.get quarter).get index) (fun index => (sourceRows.get quarter).get index)
            word (Realized.path quarter)) index) cell) = rows (word[index.val]'index.isLt) :=
    Realization.Sources.ofSegments_cell_word (by decide) (Realized.turns quarter) (Realized.initial quarter)
      (fun index => (segments.get quarter).get index) (fun index => (sourceRows.get quarter).get index)
      word (Realized.path quarter) index
  have reordered :
      (Realized.prepare quarter).positions.flatMap (fun entry => List.ofFn
        (fun cell : Fin (Realization.Sources.partition (Realized.prepare quarter)
          (Realization.Sources.ofSegments (by decide) (Realized.turns quarter) (Realized.initial quarter)
            (fun index => (segments.get quarter).get index) (fun index => (sourceRows.get quarter).get index)
            word (Realized.path quarter)) entry).count =>
          CellPrograms.program (Realization.Sources.cells (Realized.prepare quarter)
            (Realization.Sources.ofSegments (by decide) (Realized.turns quarter) (Realized.initial quarter)
              (fun index => (segments.get quarter).get index) (fun index => (sourceRows.get quarter).get index)
              word (Realized.path quarter)) entry) cell)) = word.flatMap rows := by
    let actualRows (entry : Fin word.length) := List.ofFn
      (fun cell : Fin (Realization.Sources.partition (Realized.prepare quarter)
        (Realization.Sources.ofSegments (by decide) (Realized.turns quarter) (Realized.initial quarter)
          (fun index => (segments.get quarter).get index) (fun index => (sourceRows.get quarter).get index)
          word (Realized.path quarter)) entry).count =>
        CellPrograms.program (Realization.Sources.cells (Realized.prepare quarter)
          (Realization.Sources.ofSegments (by decide) (Realized.turns quarter) (Realized.initial quarter)
            (fun index => (segments.get quarter).get index) (fun index => (sourceRows.get quarter).get index)
            word (Realized.path quarter)) entry) cell)
    have positionRead : (Realized.prepare quarter).positions =
        List.ofFn (fun index : Fin word.length => index) := (Realized.prepare quarter).positions_eq
    have positioned := congrArg (fun positions : List (Fin word.length) => positions.flatMap actualRows) positionRead
    have rowMap := Flatten.flatMap_congr_direct actualRows
      (fun index : Fin word.length => rows (word[index.val]'index.isLt))
      (List.ofFn (fun index : Fin word.length => index)) (fun index _ => rowRead index)
    have enumerated : (List.ofFn (fun index : Fin word.length => index)).flatMap
        (fun index => rows (word[index.val]'index.isLt)) = word.flatMap rows := by
      rewrite [Flatten.flatMap_eq, map_ofFn]
      exact (congrArg List.flatten (OfFn.Basic.ofFn_map_cast word rfl rows)).trans
        (Flatten.flatMap_eq word rows).symm
    exact positioned.trans (rowMap.trans enumerated)
  exact (Realization.Sources.Observation.word_original (Realized.Canonical.observations.get quarter)).trans
    (same.trans reordered)

/-- The exact weighted interval occurrence order reads the same original fourteen-table programme word. -/
private theorem target_word (quarter : Quadrant) :
    (intervalOccurrences.get quarter).map
      (fun entry => CellPrograms.program ((sourceRows.get quarter).get entry.1).cells entry.2) =
    ((Realized.Canonical.observations.get quarter).occurrences.map fun occurrence =>
      ((Realized.Canonical.observations.get quarter).programs.get occurrence.1) occurrence.2) := by
  let sizes (index : Fin (leaves.get quarter).length) := (partition quarter index).count
  let programs : DependentVector fun index => VectorData RefinementProgram (sizes index) :=
    .ofFn fun index => CellPrograms.programs ((sourceRows.get quarter).get index).cells
  let rows : VectorData (List RefinementProgram) (leaves.get quarter).length := vectorOfFn fun index =>
    List.ofFn fun cell : Fin (sizes index) => CellPrograms.program ((sourceRows.get quarter).get index).cells cell
  have programRead (index : Fin (leaves.get quarter).length) (cell : Fin (sizes index)) :
      (programs.get index) cell = CellPrograms.program ((sourceRows.get quarter).get index).cells cell :=
    (congrArg (fun values : VectorData RefinementProgram (sizes index) => values cell)
      (DependentVector.ofFn_get _ index)).trans (CellPrograms.programs_get _ cell)
  have rowRead (index : Fin (leaves.get quarter).length) : rows index = List.ofFn
      (fun cell => (programs.get index) cell) :=
    (vectorOfFn_apply _ index).trans (ofFn_congr fun cell => (programRead index cell).symm)
  have inventory : intervalOccurrences.get quarter = (Radial.positions.get quarter).flatMap
      (fun index => List.ofFn fun cell : Fin (sizes index) =>
        (⟨index, cell⟩ : (index : Fin (leaves.get quarter).length) × Fin (sizes index))) :=
    DependentVector.ofFn_get _ quarter
  have mapped := Prepared.partition_word_inventory sizes programs rows rowRead (Radial.positions.get quarter)
    (intervalOccurrences.get quarter) inventory
  have pointers := Map.map_congr_left (values := intervalOccurrences.get quarter)
    (fun entry _ => (programRead entry.1 entry.2).symm)
  have rowsRead := Flatten.flatMap_congr_direct rows
    (fun index => List.ofFn fun cell : Fin (sizes index) =>
      CellPrograms.program ((sourceRows.get quarter).get index).cells cell)
    (Radial.positions.get quarter) (fun index _ => vectorOfFn_apply _ index)
  exact pointers.trans (mapped.trans (rowsRead.trans (source_word quarter).symm))

/-- The old complete normalized output is the exact same programme fold of these retained weighted occurrences. -/
public theorem target_output (quarter : Quadrant) :
    (Realized.Canonical.observations.get quarter).folds.1 = RefinementProgram.outputSum
      ((intervalOccurrences.get quarter).map
        (fun entry => CellPrograms.program ((sourceRows.get quarter).get entry.1).cells entry.2)) :=
  (Realized.Canonical.observations.get quarter).folds_output.trans
    (congrArg RefinementProgram.outputSum (target_word quarter).symm)

/-- Genuine saved per-cell controllers compare both supplied interval and original fourteen-table whole outputs. -/
public def comparisonAt (quarter : Quadrant) := RefinementProgram.outputSum_map_compare_ofObservations
  (fun entry : (index : Fin (leaves.get quarter).length) × Fin (partition quarter index).count =>
    ((intervalPrograms.get quarter).get entry.1) entry.2)
  (fun entry => CellPrograms.program ((sourceRows.get quarter).get entry.1).cells entry.2)
  (fun entry => ((intervalHeads.get quarter).get entry.1) entry.2)
  (fun entry => CellPrograms.head ((sourceRows.get quarter).get entry.1).cells entry.2)
  (fun entry => intervalHead_original quarter entry.1 entry.2)
  (fun _ => CellPrograms.head_original _ _)
  (fun entry => interval_radial_compared quarter entry.1 entry.2)
  (intervalOccurrences.get quarter) (intervalOutput quarter) (Realized.Canonical.observations.get quarter).folds.1
  ((intervalOutput_original quarter).trans (congrArg RefinementProgram.outputSum (intervalWord_mapping quarter)))
  (target_output quarter)

/-- Retain the same actual observed whole-output comparisons before operational requests read their controllers. -/
public def comparisons := DependentVector.ofFn comparisonAt

/-- Only the same completed whole comparison and original supplied wholefolds are read by each request callback. -/
public def meanings := DependentVector.ofFn fun quarter : Quadrant =>
  let actual := comparisons.get quarter
  actual.onOutputs (intervalOutput quarter) (Realized.Canonical.observations.get quarter).folds.1
    (actual.source_eq.trans ((intervalOutput_original quarter).trans
      (congrArg RefinementProgram.outputSum (intervalWord_mapping quarter))).symm)
    (actual.target_eq.trans (target_output quarter).symm)

/-- The same original quotient source reaches the old complete normalized fourteen-table observation. -/
public def source_meanings := DependentVector.ofFn fun quarter : Quadrant =>
  (physicalIntervalMeanings.get quarter).trans (meanings.get quarter)

end Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings.Anchored

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Polygon.Turning (Realization)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- The exact original refinement path type retains its complete endpoint and vertex indices. -/
private def StoredPath (quarter : Quadrant) := Refinement (by decide : (0 : Rational) < 1)
  (quotientComparisons.get quarter).traversal.initial.direction (Realized.originals.get quarter).terminal
    (Realized.Canonical.vertices.get quarter)

/-- The original path and supplied forward source tuple retain their complete constructor identity together. -/
private theorem forward_pair (quarter : Quadrant) :
    (⟨Realized.Canonical.paths.get quarter, Realized.Canonical.forwardSources.get quarter⟩ :
      PSigma fun path : StoredPath quarter => Refinement.Sources Realized.Canonical.canonical
        Realized.Canonical.canonicalFolds false path (Realized.Canonical.initials.get quarter)
          (Realized.Canonical.lastAnchors.get quarter)) =
    ⟨Realized.Canonical.refine quarter,
      Refinement.Sources.ofForward (Realized.originals.get quarter)
        (Realized.Canonical.vertices.get quarter) (Realized.Canonical.vertices_original quarter)
        (Realized.Canonical.initials.get quarter) (Realized.Canonical.lastAnchors.get quarter)
        (Realized.Canonical.forward.get quarter)⟩ := by
  have retained {first last : StoredPath quarter} (same : first = last)
      (value : Refinement.Sources Realized.Canonical.canonical Realized.Canonical.canonicalFolds false last
        (Realized.Canonical.initials.get quarter) (Realized.Canonical.lastAnchors.get quarter)) :
      (⟨first, Eq.ndrec (motive := fun path : StoredPath quarter => Refinement.Sources
        Realized.Canonical.canonical Realized.Canonical.canonicalFolds false path
          (Realized.Canonical.initials.get quarter) (Realized.Canonical.lastAnchors.get quarter))
            value same.symm⟩ : PSigma fun path : StoredPath quarter => Refinement.Sources
              Realized.Canonical.canonical Realized.Canonical.canonicalFolds false path
                (Realized.Canonical.initials.get quarter) (Realized.Canonical.lastAnchors.get quarter)) =
      ⟨last, value⟩ := by
    cases same
    rfl
  rewrite [show Realized.Canonical.forwardSources.get quarter = Realized.Canonical.adoptForward quarter from
    DependentVector.ofFn_get _ quarter]
  dsimp only [Realized.Canonical.adoptForward]
  exact retained (Realized.Canonical.paths_original quarter) _

/-- The original complete tuple equation reads its same supplied fold without expanding any actual source bank. -/
private theorem forward_fold_readback {parameter : Rational} {positive : 0 < parameter}
    {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter} {entries : List Item}
    {original : Realization positive turns base entries} (sources : Realization.Sources original)
    (count : {value : Nat // value = entries.length})
    (observed : Realization.Sources.Observation original sources count.val count.property) :
    (Refinement.Sources.Original.forward sources count observed).folds.1 = observed.folds.1 := by
  rewrite [Refinement.Sources.Original.forward_original]
  rfl

/-- The retained original forward leaf has its exact original dependent type. -/
private def Leaf (quarter : Quadrant) := Refinement.Sources.Original false (Realized.originals.get quarter)

/-- Read only the supplied original leaf output while keeping the complete dependent source tuple opaque. -/
private def leafOutput (quarter : Quadrant) (value : Leaf quarter) : CoherentNamed :=
  (Refinement.Sources.Original.folds value).1

/-- The saved forward leaf reads its exact supplied fourteen-table output through the original complete tuple law. -/
private theorem forward_output (quarter : Quadrant) :
    (Realized.Canonical.forward.get quarter).folds.1 = (Realized.Canonical.observations.get quarter).folds.1 := by
  have selected : Realized.Canonical.forward.get quarter = Refinement.Sources.Original.forward
      (Realized.sources.get quarter) ⟨(Radial.positions.get quarter).length, rfl⟩
        (Realized.Canonical.observations.get quarter) := DependentVector.ofFn_get _ quarter
  have mapped := congrArg (leafOutput quarter) selected
  exact mapped.trans (forward_fold_readback (Realized.sources.get quarter)
    ⟨(Radial.positions.get quarter).length, rfl⟩ (Realized.Canonical.observations.get quarter))

/-- The completed original refinement observation retains the same old fourteen-table whole output. -/
private theorem completed_output (quarter : Quadrant) :
    (Realized.Canonical.completed.get quarter).output = (Realized.Canonical.observations.get quarter).folds.1 := by
  have selected := congrArg (fun value : Realized.Canonical.Completed quarter => value.output)
    (show Realized.Canonical.completed.get quarter = _ from DependentVector.ofFn_get _ quarter)
  have mapped := congrArg (fun value : PSigma fun path : StoredPath quarter => Refinement.Sources
      Realized.Canonical.canonical Realized.Canonical.canonicalFolds false path
        (Realized.Canonical.initials.get quarter) (Realized.Canonical.lastAnchors.get quarter) =>
    (Refinement.Sources.prepare Realized.Canonical.canonical Realized.Canonical.canonicalFolds
      Realized.Canonical.canonicalOutput_original rfl Realized.Canonical.canonicalHeads
        (Purelib.Data.Vector.Basic.vectorOfFn_apply _) value.1 value.2).output) (forward_pair quarter)
  exact selected.trans (mapped.trans
    ((Refinement.Sources.Observation.prepare_forward_output (Realized.originals.get quarter)
      (Realized.Canonical.vertices.get quarter) (Realized.Canonical.vertices_original quarter)
      (Realized.Canonical.initials.get quarter) (Realized.Canonical.lastAnchors.get quarter)
      (Realized.Canonical.forward.get quarter) Realized.Canonical.canonicalOutput_original rfl
      Realized.Canonical.canonicalHeads (Purelib.Data.Vector.Basic.vectorOfFn_apply _)).trans
        (forward_output quarter)))

/-- The same retained normalized wholefold has its already completed original independent-scan endpoint reading. -/
private def normalized (quarter : Quadrant) : Endpoint.Reading
    (Realized.Canonical.observations.get quarter).folds.1
    (Realized.Canonical.initials.get quarter).fold.1 (Realized.Canonical.terminals.get quarter).fold.1
    Realized.Canonical.canonicalFolds.1 (quotientComparisons.get quarter).traversal.crossings :=
  Eq.ndrec (motive := fun output => Endpoint.Reading output
    (Realized.Canonical.initials.get quarter).fold.1 (Realized.Canonical.terminals.get quarter).fold.1
      Realized.Canonical.canonicalFolds.1 (quotientComparisons.get quarter).traversal.crossings)
    (Realized.Canonical.readings.get quarter) (completed_output quarter)

/-- The same quotient source output reads both original endpoint observations and its own independent scanner count. -/
public def prepare (quarter : Quadrant) : Endpoint.Reading (banks.get quarter).output
    (Realized.Canonical.initials.get quarter).fold.1 (Realized.Canonical.terminals.get quarter).fold.1
    Realized.Canonical.canonicalFolds.1 (quotientComparisons.get quarter).traversal.crossings :=
  (source_meanings.get quarter).trans (normalized quarter)

/-- Retain the four original source-to-endpoint controllers once without preparing any observer or programme again. -/
@[expose] public def readings := DependentVector.ofFn prepare

end Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings.Anchored

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings.Closed

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List.OfFn.Basic (ofFn_congr)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath (Traces)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- Retain the one missing original certified diamond period programme shared by every independent endpoint pair. -/
@[expose] public def canonicalPeriod := Realized.Canonical.canonical.periodProgram

/-- The same canonical saved heads and wholefolds have their genuine programme-to-geometry controller once. -/
@[expose] public def periodCompared := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
  Realized.Canonical.canonical.programs Realized.Canonical.canonicalHeads (vectorOfFn_apply _) [0, 1, 2, 3]
  Realized.Canonical.canonicalFolds.1 Realized.Canonical.canonicalFolds.2
  Realized.Canonical.canonicalOutput_original rfl

/-- Normalize only the supplied original endpoint's saved raw folds through its same canonical period controller. -/
public def endpointCompared {phase : Direction (1 : Rational)}
    (actual : Endpoint.Observation Realized.Canonical.canonical Realized.Canonical.canonicalFolds phase) :=
  Endpoint.equivalent actual.initial.quadrant actual.initial.time actual.raw
    Realized.Canonical.canonicalFolds actual.fold actual.fold_eq
    (Endpoint.folds_equivalent Realized.Canonical.canonical actual.initial.quadrant actual.initial.program
      Realized.Canonical.canonicalHeads actual.head (vectorOfFn_apply _) actual.head_eq actual.raw
        actual.raw_output actual.raw_geometric) periodCompared

/-- A supplied original endpoint head retains its already derived own normalized-output controller together. -/
@[expose] public def ComparedEndpoint {phase : Direction (1 : Rational)}
    (actual : Endpoint.Observation Realized.Canonical.canonical Realized.Canonical.canonicalFolds phase) :=
  {head : CoherentNamed // head = actual.fold.1} × Equivalence.NamedEquivalent actual.fold.1.name
    (Purelib.Riemann.Periods.PeriodMatrix.geometricNamed actual.fold.2).name

/-- Complete the missing endpoint controller before retaining it beside its exact original saved head. -/
public def compareEndpoint {phase : Direction (1 : Rational)}
    (actual : Endpoint.Observation Realized.Canonical.canonical Realized.Canonical.canonicalFolds phase) :
    ComparedEndpoint actual := ⟨⟨actual.fold.1, rfl⟩, endpointCompared actual⟩

/-- Cache four eager original-head/controller tuples on the same complete initial endpoint observations. -/
@[expose] public def initialCompared := DependentVector.ofFn fun quarter : Quadrant =>
  compareEndpoint (Realized.Canonical.initials.get quarter)

/-- Cache four eager independent terminal-head/controller tuples while retaining both original endpoint folds. -/
@[expose] public def terminalCompared := DependentVector.ofFn fun quarter : Quadrant =>
  compareEndpoint (Realized.Canonical.terminals.get quarter)

/-- Actual quotient-curve endpoint incidence compares the two independently retained adjacent anchor folds. -/
public def meeting (quarter : Quadrant) := Endpoint.Observation.equivalent_ofComparisons
  Realized.Canonical.canonical canonicalPeriod rfl Realized.Canonical.canonicalFolds rfl
  (quotientComparisons.get quarter).traversal.terminal.direction
  (quotientComparisons.get (Quadrant.next quarter)).traversal.initial.direction
  (Traces.Comparisons.meeting quotientComparisons quarter)
  (Realized.Canonical.terminals.get quarter) (Realized.Canonical.initials.get (Quadrant.next quarter))
  (terminalCompared.get quarter).2 (initialCompared.get (Quadrant.next quarter)).2

/-- Retain the four genuine inter-occurrence controllers before endpoint-reading callbacks use them. -/
@[expose] public def meetings := DependentVector.ofFn meeting

/-- Only the original quotient scanner initial direction is read at each retained quarter. -/
@[expose] public def initial (quarter : Quadrant) := (quotientComparisons.get quarter).traversal.initial.direction

/-- Only the original quotient scanner terminal direction is read at the same quarter. -/
@[expose] public def terminal (quarter : Quadrant) := (quotientComparisons.get quarter).traversal.terminal.direction

/-- A certified original quarter index views its actual source and target phases without copying a scan. -/
@[expose] public def Step (first last : Direction (1 : Rational)) :=
  {quarter : Quadrant // first = initial quarter ∧ last = terminal quarter}

/-- The genuine four-quarter closed path retains the exact source order and independently proved endpoint incidence. -/
public def path : Purelib.Data.List.Path Step (fun _ => True) (initial 0)
    [initial 1, initial 2, initial 3, initial 0] :=
  .cons ⟨0, rfl, (Traces.Comparisons.meeting quotientComparisons 0).symm⟩
    (.cons ⟨1, rfl, (Traces.Comparisons.meeting quotientComparisons 1).symm⟩
      (.cons ⟨2, rfl, (Traces.Comparisons.meeting quotientComparisons 2).symm⟩
        (.cons ⟨3, rfl, (Traces.Comparisons.meeting quotientComparisons 3).symm⟩ (.nil _ True.intro))))

/-- Each bounded path occurrence is exactly its same original chronological quarter index. -/
private theorem step_index : ∀ index : Quadrant, (path.step index).val = index := by decide

/-- Read the genuine bounded quarter index of each endpoint occurrence, including the closed first index. -/
private def anchorIndex (index : Fin 5) : Quadrant := ⟨index.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Each endpoint occurrence reads only its same original complete initial output. -/
private def anchorHead (index : Fin 5) := (Realized.Canonical.initials.get (anchorIndex index)).fold.1

/-- Cache the five genuine occurrence anchors before the whole-path fold reads them. -/
public def anchors : VectorData CoherentNamed 5 := vectorOfFn anchorHead

/-- The original initial occurrence reads its same completed endpoint fold. -/
private theorem anchor_initial (quarter : Quadrant) :
    anchors quarter.castSucc = (Realized.Canonical.initials.get quarter).fold.1 :=
  (vectorOfFn_apply _ _).trans (congrArg (fun index : Quadrant =>
    (Realized.Canonical.initials.get index).fold.1) (Fin.ext (Nat.mod_eq_of_lt quarter.isLt)))

/-- The genuine next occurrence reads the next original complete initial anchor, with the closing cut kept explicit. -/
private theorem anchor_terminal (quarter : Quadrant) :
    anchors quarter.succ = (Realized.Canonical.initials.get (Quadrant.next quarter)).fold.1 :=
  (vectorOfFn_apply _ _).trans (congrArg (fun index : Quadrant =>
    (Realized.Canonical.initials.get index).fold.1) (show
      (anchorIndex quarter.succ) = Quadrant.next quarter from
        (show ∀ entry : Quadrant, anchorIndex entry.succ = Quadrant.next entry from by decide) quarter))

/-- Every actual path step reads only its same saved original whole-source output. -/
public def output {first last : Direction (1 : Rational)} (actual : Step first last) :=
  (banks.get actual.val).output

/-- Each actual occurrence retains the signed count of its own original quotient scanner. -/
@[expose] public def counts (quarter : Quadrant) := (quotientComparisons.get quarter).traversal.crossings

/-- Genuine adjacent anchor comparison transports the same completed source reading without changing its count. -/
private def adjacent (quarter : Quadrant) : Endpoint.Reading (banks.get quarter).output
    (Realized.Canonical.initials.get quarter).fold.1
    (Realized.Canonical.initials.get (Quadrant.next quarter)).fold.1
    Realized.Canonical.canonicalFolds.1 (counts quarter) := by
  let increment := CoherentNamed.mul (CoherentNamed.Coherence.exact (counts quarter : Canonical))
    Realized.Canonical.canonicalFolds.1
  let before := subtractName (Realized.Canonical.terminals.get quarter).fold.1
    (Realized.Canonical.initials.get quarter).fold.1
  let after := subtractName (Realized.Canonical.initials.get (Quadrant.next quarter)).fold.1
    (Realized.Canonical.initials.get quarter).fold.1
  have changed := Congruence.coherentAdd_respects
    (Realized.Canonical.terminals.get quarter).fold.1
    (Realized.Canonical.initials.get (Quadrant.next quarter)).fold.1
    (CoherentNamed.neg (Realized.Canonical.initials.get quarter).fold.1)
    (CoherentNamed.neg (Realized.Canonical.initials.get quarter).fold.1)
    (meetings.get quarter) (Equivalence.NamedEquivalent.refl _)
  exact (Anchored.readings.get quarter).trans
    (Congruence.coherentAdd_respects before after increment increment changed (Equivalence.NamedEquivalent.refl _))

/-- Retain all four same-source adjacent-anchor readings before the chronological whole-path fold is constructed. -/
private def adjacentReadings := DependentVector.ofFn adjacent

/-- Each retained path occurrence uses its same saved output, count and both cached occurrence anchors. -/
public def readingAt (quarter : Quadrant) : Endpoint.Reading (output (path.step quarter))
    (anchors quarter.castSucc) (anchors quarter.succ) Realized.Canonical.canonicalFolds.1 (counts quarter) := by
  have sameOutput : output (path.step quarter) = (banks.get quarter).output :=
    congrArg (fun index : Quadrant => (banks.get index).output) (step_index quarter)
  rewrite [sameOutput, anchor_initial, anchor_terminal]
  exact adjacentReadings.get quarter

/-- The original saved four-source fold retains the exact same chronological path output order. -/
public theorem output_original : Windows.Observations.output = Sum.sumList (path.readSteps output) := by
  have order : path.readSteps output = List.ofFn (fun quarter : Quadrant => (banks.get quarter).output) :=
    (path.readSteps_eq_ofFn output).trans (ofFn_congr fun quarter =>
      congrArg (fun index : Quadrant => (banks.get index).output) (step_index quarter))
  exact congrArg Sum.sumList order.symm

/-- Fold the completed same-source readings on their genuine original path and saved whole output. -/
@[expose] public def whole := Endpoint.Reading.path_ofIndexedObservations Realized.Canonical.canonicalFolds.1
  output path anchors counts readingAt Windows.Observations.output output_original

/-- Each original quarter supplies its own genuine included-cut crossing formula. -/
private theorem counts_original (quarter : Quadrant) :
    counts quarter = if quarter.val = 0 ∨ quarter.val = 2 then 0 else -1 :=
  FramePath.quotient_crossings (preparations.get quarter) (traces.get quarter) (quotientComparisons.get quarter)

/-- The four actual original scanner formulas derive the whole coefficient without any source reading premise. -/
private theorem count_value : whole.2.1.val = -2 := by
  have ordered := congrArg (fun values : List Int => values.foldr Int.add 0) (ofFn_congr counts_original)
  exact whole.2.1.property.1.trans (ordered.trans (by decide))

/-- Genuine cyclic source endpoint incidence removes only the endpoint discrepancy, preserving the computed count. -/
private def close_phase_reading (count : Int)
    (original : Endpoint.Reading Windows.Observations.output (anchors 0) (anchors (Fin.last 4))
      Realized.Canonical.canonicalFolds.1 count) :
    Equivalence.NamedEquivalent Windows.Observations.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical))
      Realized.Canonical.canonicalFolds.1).name := by
  have closed : anchors (Fin.last 4) = anchors 0 := by
    have same : anchorIndex (Fin.last 4) = anchorIndex 0 := rfl
    exact (vectorOfFn_apply anchorHead (Fin.last 4)).trans
      ((congrArg (fun index : Quadrant => (Realized.Canonical.initials.get index).fold.1) same).trans
        (vectorOfFn_apply anchorHead (0 : Fin 5)).symm)
  have reading := original
  rewrite [closed] at reading
  let increment := CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical))
    Realized.Canonical.canonicalFolds.1
  let zero := CoherentNamed.Coherence.exact 0
  have cancel : Equivalence.NamedEquivalent (subtractName (anchors 0) (anchors 0)).name zero.name :=
    Arithmetic.Neg.coherentAdd_neg_right (anchors 0)
  have reduced := Congruence.coherentAdd_respects (subtractName (anchors 0) (anchors 0)) zero
    increment increment cancel (Equivalence.NamedEquivalent.refl increment.name)
  exact reading.trans (reduced.trans (Arithmetic.Add.coherentAdd_zero_left increment))

/-- The original frame-window observation reads its exact anchored transition phase at the selected seam.

The two endpoint heads are both retained operands of the independently
scanned phase. The branch inherited from the prior quarters supplies the
signed winding change of this same transition occurrence.
-/
public def branch_reading (quarter : Quadrant) :
    Endpoint.Reading (Windows.Observations.outputs.get quarter)
      (Realized.Canonical.initials.get quarter).fold.1 (Realized.Canonical.terminals.get quarter).fold.1
      Realized.Canonical.canonicalFolds.1
      ((anchoredPhaseWalk.get quarter).2.final.winding - (anchoredPhaseWalk.get quarter).1.winding) := by
  let branch := anchoredPhaseWalk.get quarter
  let read := (Windows.Observations.meanings.get quarter).symm.trans (Anchored.readings.get quarter)
  have count : (quotientComparisons.get quarter).traversal.crossings =
      branch.2.final.winding - branch.1.winding := by
    rewrite [branch.2.winding_eq, Int.add_comm branch.1.winding, Int.add_sub_cancel]
    rfl
  exact Eq.ndrec (motive := fun winding : Int => Endpoint.Reading (Windows.Observations.outputs.get quarter)
    (Realized.Canonical.initials.get quarter).fold.1 (Realized.Canonical.terminals.get quarter).fold.1
    Realized.Canonical.canonicalFolds.1 winding) read count

/-- The same anchored sphere branches, viewed on the exact dependent source path. -/
private def sequentialPhases :
    Purelib.Geometry.Rational.Plane.Turn.Path.Branch.Sequential
      (fun quarter : Quadrant => quotientComparisons.get quarter)
      (path.readSteps (fun step => step.val)) (Traces.Comparisons.anchor quotientComparisons) :=
  .cons anchoredPhaseWalk.first (.cons anchoredPhaseWalk.second
    (.cons anchoredPhaseWalk.third (.cons anchoredPhaseWalk.fourth (.nil anchoredPhaseWalk.final))))

/-- The original four phase branches read their saved output with the actual total winding change. -/
public def anchored_reading : Endpoint.Reading Windows.Observations.output (anchors 0)
    (anchors (Fin.last 4)) Realized.Canonical.canonicalFolds.1
    (anchoredPhaseWalk.final.winding - (Traces.Comparisons.anchor quotientComparisons).winding) :=
  let read := fun index : Quadrant => (quotientComparisons.get (path.step index).val).traversal.crossings
  have ordered : path.positions.map counts = path.positions.map read :=
    Purelib.Data.List.Map.map_congr_left (fun index _ => (congrArg counts (step_index index)).symm)
  let countOriginal := whole.2.1.property.2.trans (congrArg (fun values => values.foldr Int.add 0) ordered)
  Endpoint.Reading.ofSequential (fun quarter : Quadrant => quotientComparisons.get quarter) path
    (fun step => step.val) sequentialPhases Windows.Observations.output (anchors 0) (anchors (Fin.last 4))
    Realized.Canonical.canonicalFolds.1 whole.2.1.val countOriginal whole.2.2

/-- The saved transition source reads the signed winding change of the original anchored phase walk.

The original ordered source folds and canonical period remain operands.
The geometric closure identifies the endpoint anchors, and the actual
anchored walk supplies the retained signed coefficient.
-/
public def anchored_source : Equivalence.NamedEquivalent Windows.Observations.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      ((anchoredPhaseWalk.final.winding - (Traces.Comparisons.anchor quotientComparisons).winding : Int) : Canonical))
      Realized.Canonical.canonicalFolds.1).name :=
  close_phase_reading _ anchored_reading

/-- The unchanged original twelve programmes have the canonical period reading derived from their genuine geometry. -/
public def quotient_period : Equivalence.NamedEquivalent quotientOutput.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact ((-2 : Int) : Canonical))
      Realized.Canonical.canonicalFolds.1).name :=
  Eq.ndrec (motive := fun count : Int => Equivalence.NamedEquivalent quotientOutput.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical))
      Realized.Canonical.canonicalFolds.1).name)
    (Windows.Observations.source_meaning.symm.trans (close_phase_reading _ whole.2.2)) count_value

end Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings.Closed

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings.Period

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- Retain the same exact signed integer factor used by both independently proved original source readings. -/
private def factor : Canonical := ((-2 : Int) : Canonical)

/-- Retain the exact rational inverse of that displayed signed factor without any source or period observation. -/
private def inverse : Canonical := ⟨-1 / 2, 0⟩

/-- The actual displayed rational factors multiply to the original unit by closed finite coefficient calculation. -/
private theorem inverse_factor : inverse * factor = 1 := by
  change (⟨-1 / 2, 0⟩ : Canonical) * ⟨-2, 0⟩ = ⟨1, 0⟩
  decide

/-- The exact factor name is shared by both original period observations. -/
private def factorHead := CoherentNamed.Coherence.exact factor

/-- The exact inverse name is retained once outside every period comparison callback. -/
private def inverseHead := CoherentNamed.Coherence.exact inverse

/-- The two original source meanings compare the same nonzero signed multiples of the distinct retained periods. -/
private def scaled : Equivalence.NamedEquivalent (CoherentNamed.mul factorHead circle).name
    (CoherentNamed.mul factorHead Realized.Canonical.canonicalFolds.1).name :=
  (intMultiple_mul circle (-2)).symm.trans (quotient_period.symm.trans Closed.quotient_period)

/-- The actual retained exact factors have their finite productive multiplication reading. -/
private def factorMeaning : Equivalence.NamedEquivalent (CoherentNamed.mul inverseHead factorHead).name
    (CoherentNamed.Coherence.exact 1).name :=
  Eq.ndrec (motive := fun value : Canonical => Equivalence.NamedEquivalent
    (CoherentNamed.mul inverseHead factorHead).name (CoherentNamed.Coherence.exact value).name)
    (Name.Coherent.Exact.Arithmetic.exact_mul inverse factor) inverse_factor

/-- Applying the exact inverse reads the same supplied original period without selecting a completed value. -/
private def undo (value : CoherentNamed) : Equivalence.NamedEquivalent
    (CoherentNamed.mul inverseHead (CoherentNamed.mul factorHead value)).name value.name :=
  (Product.Laws.coherentMul_assoc inverseHead factorHead value).symm.trans
    ((Product.Congruence.coherentMul_respects (CoherentNamed.mul inverseHead factorHead)
      (CoherentNamed.Coherence.exact 1) value value factorMeaning (Equivalence.NamedEquivalent.refl _)).trans
        (Arithmetic.Mul.coherentMul_one_left value))

/-- Retain the actual inverse-factor controller on the unchanged original sphere circle output. -/
private def circleUndo := undo circle

/-- Retain the independent inverse-factor controller on the old canonical diamond wholefold. -/
private def diamondUndo := undo Realized.Canonical.canonicalFolds.1

/-- The same retained signed-source comparison is transported by the same actual exact inverse name. -/
private def inverselyScaled := Product.Congruence.coherentMul_respects inverseHead inverseHead
  (CoherentNamed.mul factorHead circle) (CoherentNamed.mul factorHead Realized.Canonical.canonicalFolds.1)
  (Equivalence.NamedEquivalent.refl inverseHead.name) scaled

/-- The independently retained sphere circle and canonical diamond outputs have the same derived period units.

Both original owners remain distinct. Genuine whole-interval source
comparisons give their same minus-two multiple first; only the exact
finite rational factor is cancelled, with no exponential or integer premise.
-/
public def identification : Equivalence.NamedEquivalent circle.name Realized.Canonical.canonicalFolds.1.name :=
  circleUndo.symm.trans (inverselyScaled.trans diamondUndo)

/-- The original physical frame source retains its own scanner coefficient in those now-compared period units. -/
public def physical_reading : Equivalence.NamedEquivalent Purelib.Examples.Geometry.Sphere.physical.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (winding : Canonical))
      Realized.Canonical.canonicalFolds.1).name :=
  scanned_period.trans ((intMultiple_respects circle Realized.Canonical.canonicalFolds.1 identification winding).trans
    (intMultiple_mul Realized.Canonical.canonicalFolds.1 winding))

end Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings.Period
