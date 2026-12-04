module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.ConnectorSources

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.SidesRadialProgramme

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative

import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.Integration.Program.Comparison
public import Purelib.Polynomial.Bounds.Horner
public import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
public import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.RationalFunctions.Curve.Turning.Expression
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Rational.Affine
import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Integration.Program.Gaussian.Reversal
public import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.Polynomial.Dense.Basic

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

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.SurfaceReference.Triangle

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

namespace Raw

namespace Sides

/-- Read the same complete retained raw-side parents at the actual original three side positions. -/
@[expose] public def wholeSides : DependentVector fun position : Fin 3 =>
    Grid.WholeSides ((sides.get position).coordinates 0) ((sides.get position).coordinates 1) Box.unit :=
  .cons (whole.get 0) (.cons (whole.get 2) (.cons (whole.get 4) .nil))

/-- Retain each same original source clearing square on the forward base edge. -/
@[expose] public def square (position : Fin 3) (time : Rational) : Rational :=
  (sides.get position).source.denominator.eval (Point.environment (⟨0, time⟩ : Point Rational)) ^ 2

/-- Original base-domain evidence makes every actual raw-side clearing square strictly positive. -/
public theorem square_positive (position : Fin 3) (time : Rational) : 0 < square position time := by
  apply (sides.get position).scale_positive (⟨0, time⟩ : Canonical)
  rewrite [Point.RationalMap.Contraction.initial]
  exact slope_defined ⟨0, 0⟩

/-- Every whole raw side retains the actual fixed base-frame ray and its original varying clearing square. -/
public theorem value (position : Fin 3) (time : Rational) :
    Path.value ((wholeSides.get position).edges 3) (1 : Rational) time =
      let ray := Point.Vector.transform baseMatrix
        (JacobianTriangle.ray (realization := reference.realization) 1 position)
      Pair.scale (square position time) (⟨ray.x, ray.y⟩ : Pair Rational 1) := by
  have parameters := Grid.WholeSides.unit_parameters
  have actual := (wholeSides.get position).value 3 time
  rewrite [parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2, Jacobian.Cycle.raw_parameter] at actual
  have base := Grid.Jacobian.base_image slopeExpressions (⟨0, 0⟩ : Canonical)
    (JacobianTriangle.point (inputs := reference.inputs) 1 position)
    (JacobianTriangle.point (inputs := reference.inputs) 1 (Corner.nextPosition position))
    (JacobianTriangle.ray (realization := reference.realization) 1 position)
    (sides.get position).direction (sides.get position).points (sides.get position).composition.1
    (sides.get position).direction_original (sides.get position).points_original
    (sides.get position).parameterSource (sides.get position).composition.2
    (sides.get position).source (sides.get position).coordinates (sides.get position).coordinates_original
    baseMatrix rfl (slope_defined ⟨0, 0⟩) time
  exact actual.trans (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) base)

/-- The original independent comparison excludes zero throughout each same retained raw-side interval. -/
private theorem nonzero (position : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value ((wholeSides.get position).edges 3) (1 : Rational) time ≠ 0 := by
  let comparison := (wholeSides.get position).comparisons.get 3
  have contained : comparison.interval.Contains time := by
    change comparison.interval.lower ≤ time ∧ time ≤ comparison.interval.upper
    rewrite [comparison.start_eq.trans ((wholeSides.get position).unit 3).1,
      comparison.stop_eq.trans ((wholeSides.get position).unit 3).2]
    exact ⟨lower, upper⟩
  exact Path.value_ne_zero comparison.traversal.cover 1 contained

/-- The original raw-side coefficient vanishes by its whole cleared ray and actual formal polynomial jets.

The cross-cleared affine-jet law is used at zero speed on the same
original edge. Both clearing factors and source/target zero-exclusion
come from its actual caches; endpoint directions alone are insufficient.
-/
public theorem coefficient_zero (position : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.turning ((wholeSides.get position).edges 3) ((wholeSides.get position).edges 3).derivatives 1 time = 0 := by
  let denominator := (sides.get position).source.denominator
  let polynomial := (Grid.segment (denominator * denominator) (denominator * denominator) ⟨0, 0⟩ ⟨0, 1⟩).realPart
  have polynomial_value (amount : Rational) : polynomial.eval amount = square position amount := by
    have actual := congrArg (fun value : Pair Rational 1 => value.re)
      (Grid.segment_value (denominator * denominator) (denominator * denominator) ⟨0, 0⟩ ⟨0, 1⟩ amount)
    rewrite [Jacobian.Cycle.raw_parameter] at actual
    exact actual.trans ((Sparse.eval_mul _ _ _).trans (by
      change _ * _ = _ ^ 2
      ring1))
  have cross (amount : Rational) (_lower : (0 : Rational) < amount) (_upper : amount < 1) :
      Pair.scale ((DensePolynomial.constant (square position 0)).eval amount)
          (Path.value ((wholeSides.get position).edges 3) 1 amount) =
        Pair.scale (polynomial.eval amount)
          (Path.value ((wholeSides.get position).edges 3) 1 (0 + 0 * amount)) := by
    rewrite [DensePolynomial.eval_constant, polynomial_value,
      show (0 : Rational) + 0 * amount = 0 by ring1, value, value]
    apply Pair.ext <;> dsimp only [Pair.scale] <;> ring1
  have sourceNonzero : Path.value ((wholeSides.get position).edges 3) 1 (0 + 0 * time) ≠ 0 := by
    rewrite [show (0 : Rational) + 0 * time = 0 by ring1]
    exact nonzero position 0 (by decide) (by decide)
  have sourceFactorNonzero : polynomial.eval time ≠ 0 := by
    rewrite [polynomial_value]
    exact (square_positive position time).ne'
  have targetFactorNonzero : (DensePolynomial.constant (square position 0)).eval time ≠ 0 := by
    rewrite [DensePolynomial.eval_constant]
    exact (square_positive position 0).ne'
  have signed := Path.turning_affine_of_cross_scaled_values
    ((wholeSides.get position).edges 3) ((wholeSides.get position).edges 3)
    polynomial (DensePolynomial.constant (square position 0)) _ _ rfl rfl 1 (by decide)
    0 0 0 1 (by decide) cross time sourceNonzero (nonzero position time lower upper)
    sourceFactorNonzero targetFactorNonzero
  exact signed.trans (by ring1)

/-- The existing stationary physical programme is retained as the actual zero-angular source owner. -/
public abbrev program := (PhysicalSources.source false 2).program

/-- Its complete saved observation is adopted without replaying any source, head, geometry or controller factory. -/
public abbrev observation : program.Observation := PhysicalSources.Relative.physicalObservations.get 2

/-- Genuine jet identities admit each raw-side coefficient through the same saved stationary programme. -/
public theorem admitted (position : Fin 3) : program.Admits
    (fun time => (⟨Path.turning ((wholeSides.get position).edges 3)
      ((wholeSides.get position).edges 3).derivatives 1 time, 0⟩ : Canonical)) := by
  have original := (PhysicalSources.Side.admitted 2).congr fun time _ _ =>
    NativeFrame.Sides.Radial.Programme.stationary_original_zero time
  apply original.congr
  intro time lower upper
  apply Canonical.ext
  · exact (coefficient_zero position time lower upper).symm
  · rfl

end Sides

namespace Corners

/-- The three missing raw corner sources retain their original triangle boundary occurrence codes. -/
@[expose] public def codes : VectorData (Fin 6) 3 := .cons 1 (.cons 3 (.cons 5 .nil))

/-- Each missing source retains its exact original whole raw corner edge, without a replacement scan. -/
@[expose] public def edges : VectorData PolynomialEdge 3 :=
  vectorOfFn fun index => (whole.get (codes.get index)).edges 3

/-- Every selected missing raw edge is the complete original whole-side operand. -/
public theorem edge_original (index : Fin 3) :
    edges.get index = (whole.get (codes.get index)).edges 3 :=
  vectorOfFn_apply _ index

/-- The source floors retain the original occurrence's true side-ray or affine-ray image payment. -/
@[expose] public def floors : VectorData Rational 3 :=
  vectorOfFn fun index =>
    JacobianTriangle.floor (realization := reference.realization) 1 1 4 Jacobian.ceiling (codes.get index)

/-- The selected source floor reads the same actual retained original triangle occurrence. -/
private theorem floor_original (index : Fin 3) : floors.get index =
    JacobianTriangle.floor (realization := reference.realization) 1 1 4 Jacobian.ceiling (codes.get index) :=
  vectorOfFn_apply _ index

/-- Original independent rays and denominator/Jacobian bounds derive every missing source's strict floor. -/
public theorem floor_positive (index : Fin 3) : 0 < floors.get index := by
  rewrite [floor_original]
  exact JacobianTriangle.floor_positive (realization := reference.realization) 1 1 4 Jacobian.ceiling
    (by decide) (by decide) Jacobian.ceiling_positive (codes.get index)

/-- The original triangle fields and retained denominators bound every same whole raw corner edge. -/
private theorem norm_original (index : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    floors.get index ≤ (Path.value (edges.get index) (1 : Rational) time).norm := by
  rewrite [edge_original, floor_original]
  exact ConnectorSources.whole_norm_lower (whole.get (codes.get index)) 3 _
    (JacobianTriangle.image_floor 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners 1 4 Jacobian.ceiling
      Box.unit (by decide) vertices_inside (by decide) (by decide) Jacobian.ceiling_positive
      Jacobian.bounds denominator_lower (codes.get index)) time lower upper

/-- Only the genuinely missing Gaussian polynomial views of these three retained edges are constructed. -/
@[expose] public def curves : VectorData RationalCurve 3 :=
  vectorOfFn fun index => CurvePrepared.polynomialCurve (edges.get index)

/-- Each view retains its same original whole polynomial edge constructor. -/
public theorem curve_original (index : Fin 3) :
    curves.get index = CurvePrepared.polynomialCurve (edges.get index) :=
  vectorOfFn_apply _ index

/-- Cache each missing original curve preparation once, outside every source and observation producer. -/
@[expose] public def preparations : DependentVector fun index : Fin 3 => CurvePrepared (curves.get index) 0 1 :=
  .ofFn fun index => CurvePrepared.ofCurve (curves.get index) 0 1

/-- The same retained Gaussian polynomial view is defined at every actual original parameter. -/
public theorem defined (index : Fin 3) (time : Rational) : (curves.get index).denominatorAt time ≠ 0 := by
  rewrite [curve_original]
  exact CurvePrepared.polynomialCurve_defined _ _

/-- The new source preparation reads the same complete original raw corner occurrence value. -/
public theorem value (index : Fin 3) (time : Rational) :
    Path.value (preparations.get index).edge (1 : Rational) time = Path.value (edges.get index) 1 time := by
  have original := CurvePrepared.polynomialCurve_value (edges.get index)
    ((preparations.get index).cast (curve_original index)) 1 time
  rewrite [CurvePrepared.cast_edge] at original
  exact original

/-- The new source position retains the same original whole raw corner occurrence. -/
public theorem position (index : Fin 3) (time : Rational) :
    (preparations.get index).position (1 : Rational) time = Path.value (edges.get index) 1 time := by
  have original := CurvePrepared.polynomialCurve_position (edges.get index)
    ((preparations.get index).cast (curve_original index)) 1 time
  rewrite [CurvePrepared.cast_position] at original
  exact original

/-- Each source preparation retains the same original normalized formal derivatives. -/
private theorem derivatives (index : Fin 3) :
    (preparations.get index).edge.derivatives = (edges.get index).derivatives := by
  have original := CurvePrepared.polynomialCurve_derivatives (edges.get index)
    ((preparations.get index).cast (curve_original index))
  rewrite [CurvePrepared.cast_edge] at original
  exact original

/-- The original dense derivative bank type is retained without replacing its coordinate owners. -/
public abbrev PartialBank := VectorData (DensePolynomial Rational) 2

/-- Materialize only the three absent original whole-edge derivative banks, once outside source callbacks. -/
@[expose] public def partials : VectorData PartialBank 3 :=
  vectorOfFn fun index => (edges.get index).derivatives

/-- The supplied derivative bank is the genuine derivative of the same retained source view. -/
public theorem partials_original (index : Fin 3) :
    partials.get index = (preparations.get index).edge.derivatives :=
  (vectorOfFn_apply _ index).trans (derivatives index).symm

/-- The original grid floor applies to the entire same retained prepared source path. -/
public theorem norm_lower (index : Fin 3) (time : Rational)
    (inside : Interval.Bounds.Contains ⟨0, 1, by decide⟩ time) :
    floors.get index ≤ (Path.value (preparations.get index).edge 1 time).norm := by
  rewrite [value]
  exact norm_original index time inside.1 inside.2

/-- Construct the four required coordinate/derivative Horner bounds for one missing raw corner source. -/
@[expose] public def boundRow (index : Fin 3) : VectorData Horner 4 :=
  .cons (Lipschitz.denseHornerSqBounds (preparations.get index).edge.realPart ⟨0, 1, by decide⟩)
    (.cons (Lipschitz.denseHornerSqBounds (preparations.get index).edge.imagPart ⟨0, 1, by decide⟩)
      (.cons (Lipschitz.denseHornerSqBounds ((partials.get index).get 0) ⟨0, 1, by decide⟩)
        (.cons (Lipschitz.denseHornerSqBounds ((partials.get index).get 1) ⟨0, 1, by decide⟩) .nil)))

/-- Retain all twelve missing Horner caches once before any source programme is constructed. -/
@[expose] public def bounds : VectorData (VectorData Horner 4) 3 :=
  vectorOfFn boundRow

/-- Read the exact original bound-row factory without recomputing it in the source producer. -/
public theorem bounds_original (index : Fin 3) : bounds.get index = boundRow index :=
  vectorOfFn_apply _ index

/-- Construct the missing genuine angular rational expressions from the same prepared edges and retained partials. -/
@[expose] public def expressions : VectorData RationalPolynomial 3 :=
  vectorOfFn fun index =>
    (preparations.get index).turningExpression (partials.get index) 1

/-- Each saved angular expression retains the complete original turning-expression factory. -/
public theorem expression_original (index : Fin 3) : expressions.get index =
    (preparations.get index).turningExpression (partials.get index) 1 :=
  vectorOfFn_apply _ index

/-- The exact source type retains the original expression, interval, grid floor and all genuine Horner budgets. -/
@[expose] public def Source (index : Fin 3) :=
  RefinementProgram.AffineSource (expressions.get index) ⟨0, 1⟩ (floors.get index)
    (((bounds.get index).get 0).value + ((bounds.get index).get 1).value)
    ((1 - 0 : Rational) ^ 2 *
      ((((bounds.get index).get 0).value + ((bounds.get index).get 1).value) *
        (((bounds.get index).get 2).value + ((bounds.get index).get 3).value)))

/-- Construct one genuinely missing affine source using only its already retained preparations, partials and budgets. -/
public def sourceAt (index : Fin 3) : Source index :=
  (preparations.get index).horner_source ⟨0, 1, by decide⟩ (partials.get index)
    ((bounds.get index).get 0) ((bounds.get index).get 1)
    ((bounds.get index).get 2) ((bounds.get index).get 3)
    (by rewrite [bounds_original]; rfl) (by rewrite [bounds_original]; rfl)
    (by rewrite [bounds_original]; rfl) (by rewrite [bounds_original]; rfl)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (floors.get index) (floor_positive index) (norm_lower index)
    (expressions.get index) (expression_original index)

/-- Retain each newly required source tuple once, before observations or cancellation comparisons. -/
@[expose] public def sources : DependentVector Source := .ofFn sourceAt

/-- Every source entry keeps the same original genuine affine-source constructor. -/
private theorem source_original (index : Fin 3) : sources.get index = sourceAt index :=
  DependentVector.ofFn_get _ index

/-- The actual new programme admits the genuine original prepared raw corner occurrence angular coefficient. -/
public theorem admitted (index : Fin 3) :
    (sources.get index).program.Admits ((preparations.get index).turningCoefficient 1) :=
  (preparations.get index).turningExpression_affineSource_admitted_of_domain
    (positive := by decide) (partials.get index) (partials_original index)
    (expressions.get index) (expression_original index) _ _ _ (sources.get index)
    (fun time _ _ => defined index (0 + (1 - 0) * time))

/-- Each new curve preparation retains its complete original constructor and already selected curve parent. -/
private theorem preparation_original (index : Fin 3) :
    preparations.get index = CurvePrepared.ofCurve (curves.get index) 0 1 :=
  DependentVector.ofFn_get _ index

/-- Each original raw corner occurrence keeps both actual unit endpoint parameters. -/
public theorem edge_unit (index : Fin 3) : (edges.get index).start = 0 ∧ (edges.get index).stop = 1 := by
  rewrite [edge_original]
  exact (whole.get (codes.get index)).unit 3

/-- Each new preparation preserves the original whole edge's independently normalized raw winding. -/
private theorem raw (index : Fin 3) :
    (preparations.get index).edge.doubledWinding = (edges.get index).doubledWinding := by
  have original := CurvePrepared.polynomialCurve_raw (edges.get index)
    ((preparations.get index).cast (curve_original index)) (edge_unit index).1.symm (edge_unit index).2.symm
  rewrite [CurvePrepared.cast_edge] at original
  exact original

/-- The genuine source coefficient is the angular differential of the same independently scanned original edge. -/
private theorem coefficient_original (index : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (preparations.get index).turningCoefficient 1 time =
      (⟨Path.turning (edges.get index) (edges.get index).derivatives 1 time, 0⟩ : Canonical) := by
  have nonzero : (preparations.get index).position 1 time ≠ 0 := by
    rewrite [position]
    intro zero
    have positive := (floor_positive index).trans_le (norm_original index time lower upper)
    rewrite [zero] at positive
    have zeroNorm : (0 : Pair Rational 1).norm = 0 := by
      change (0 : Rational) * 0 + 1 * 0 * 0 = 0
      ring1
    rewrite [zeroNorm] at positive
    exact (by decide : ¬(0 : Rational) < 0) positive
  have actual := (preparations.get index).edge_turning_parameter (by decide)
    (preparations.get index).edge.derivatives rfl time (defined index time) nonzero
  have same : Path.turning (preparations.get index).edge (preparations.get index).edge.derivatives 1 time =
      Path.turning (edges.get index) (edges.get index).derivatives 1 time := by
    dsimp only [Path.turning]
    rewrite [value, derivatives]
    rfl
  dsimp only [CurvePrepared.turningCoefficient]
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
  apply Canonical.ext
  · change (1 - 0 : Rational) * _ = _
    rewrite [show (1 - 0 : Rational) = 1 by decide]
    exact (show (1 : Rational) * _ = _ by ring1).trans (actual.symm.trans same)
  · rfl

/-- The same retained raw corner occurrence programme admits its original polynomial angular coefficient. -/
private theorem original_admitted (index : Fin 3) :
    (sources.get index).program.Admits
      (fun time => (⟨Path.turning (edges.get index) (edges.get index).derivatives 1 time, 0⟩ : Canonical)) :=
  (admitted index).congr (fun time lower upper => coefficient_original index time lower upper)

/-- Construct only the three absent complete programme observations before any paid cancellation producer. -/
@[expose] public def observations : DependentVector fun index : Fin 3 => (sources.get index).program.Observation :=
  .ofFn fun index => RefinementProgram.Observation.prepare (sources.get index).program

/-- Every entry retains the complete original head, geometric stream and controller factory. -/
private theorem observation_original (index : Fin 3) :
    observations.get index = RefinementProgram.Observation.prepare (sources.get index).program :=
  DependentVector.ofFn_get _ index

end Corners

namespace Perimeter

/-- The raw source word retains the exact original alternating triangle occurrences.

All three raw side coefficients genuinely vanish by their original jets,
so those entries adopt one existing stationary programme. The three raw
corner programmes are their own genuine source caches, with original
codes one, three and five.
-/
@[expose] public def programs : VectorData RefinementProgram 6 :=
  .cons Sides.program (.cons (Corners.sources.get 0).program
    (.cons Sides.program (.cons (Corners.sources.get 1).program
      (.cons Sides.program (.cons (Corners.sources.get 2).program .nil)))))

/-- The whole raw observation bank adopts complete saved entries before any later comparison callback. -/
@[expose] public def observations : DependentVector fun index : Fin 6 => (programs.get index).Observation :=
  .cons Sides.observation (.cons (Corners.observations.get 0)
    (.cons Sides.observation (.cons (Corners.observations.get 1)
      (.cons Sides.observation (.cons (Corners.observations.get 2) .nil)))))

/-- Every raw side uses the same complete original stationary observation without identifying its distinct path. -/
private theorem sides_original :
    HEq (observations.get 0) (PhysicalSources.Relative.physicalObservations.get 2) ∧
    HEq (observations.get 2) (PhysicalSources.Relative.physicalObservations.get 2) ∧
    HEq (observations.get 4) (PhysicalSources.Relative.physicalObservations.get 2) := by
  exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- All raw corner observations retain their exact new source programmes and original occurrence codes. -/
private theorem corners_original : Corners.codes.get 0 = (1 : Fin 6) ∧
    Corners.codes.get 1 = (3 : Fin 6) ∧ Corners.codes.get 2 = (5 : Fin 6) ∧
    HEq (observations.get 1) (Corners.observations.get 0) ∧
    HEq (observations.get 3) (Corners.observations.get 1) ∧
    HEq (observations.get 5) (Corners.observations.get 2) := by
  exact ⟨rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- All six actual forward raw-edge coefficients are admitted by their retained programmes from true jet geometry. -/
private theorem admitted (index : Fin 6) : (programs.get index).Admits
    (fun time => (⟨Path.turning ((whole.get index).edges 3)
      ((whole.get index).edges 3).derivatives 1 time, 0⟩ : Canonical)) := by
  refine Fin.cases ?_ (fun second => Fin.cases ?_ (fun third => Fin.cases ?_
    (fun fourth => Fin.cases ?_ (fun fifth => Fin.cases ?_
      (fun sixth => Fin.cases ?_ (fun empty => Fin.elim0 empty) sixth) fifth) fourth) third) second) index
  · exact (Sides.admitted 0).congr fun _ _ _ => rfl
  · exact (Corners.original_admitted 0).congr fun time _ _ =>
      congrArg (fun edge : PolynomialEdge => (⟨Path.turning edge edge.derivatives 1 time, 0⟩ : Canonical))
        (Corners.edge_original 0)
  · exact (Sides.admitted 1).congr fun _ _ _ => rfl
  · exact (Corners.original_admitted 1).congr fun time _ _ =>
      congrArg (fun edge : PolynomialEdge => (⟨Path.turning edge edge.derivatives 1 time, 0⟩ : Canonical))
        (Corners.edge_original 1)
  · exact (Sides.admitted 2).congr fun _ _ _ => rfl
  · exact (Corners.original_admitted 2).congr fun time _ _ =>
      congrArg (fun edge : PolynomialEdge => (⟨Path.turning edge edge.derivatives 1 time, 0⟩ : Canonical))
        (Corners.edge_original 2)

/-- The existing reversed-programme operation admits the actual negative-speed raw boundary coefficient.

The forward raw path has parameters zero to one. Its same coordinate
polynomials are retained by the original reversed edge, traversed at
one minus time with derivative minus one. This is coefficient transport,
not an identification of the two source programmes or their outputs.
-/
private theorem backward_admitted (index : Fin 6) : (programs.get index).reverseParameter.Admits
    (fun time => (⟨-Path.turning ((whole.get index).edges 3).reverse
      ((whole.get index).edges 3).reverse.derivatives 1 (1 - time), 0⟩ : Canonical)) := by
  apply (admitted index).reverseParameter.congr
  intro time _ _
  apply Canonical.ext
  · rfl
  · change -(0 : Rational) = 0
    ring1

end Perimeter

end Raw

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
