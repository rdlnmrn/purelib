module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Tangent
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Affine

public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.Polynomial.Multivariate.Rational.Dense
import Purelib.Polynomial.Dense.Rational.Substitution.Affine
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Polynomial.Bounds.Horner
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
public import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
public import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition
public import Purelib.Polynomial.Dense.Basic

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
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
namespace Jacobian.Boundary.PhysicalSources
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational
open Traces.Sources.Chords.Anchors
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
namespace Side

open Purelib.Polynomial.Dense.Rational

/-- The preceding actual corner is read through the original retained cyclic incidence table. -/
@[expose] public def previous (side : Fin 4) : Fin 4 := Sewing.following (Sewing.following (Sewing.following side))
/-- Reuse the old actual corner endpoint pairs for each physical side's two Jacobian rays. -/
@[expose] public def endpoints : VectorData (Canonical × Canonical) 4 := vectorOfFn fun side =>
  ((PhysicalSources.Affine.endpoints.get (previous side)).2, (PhysicalSources.Affine.endpoints.get side).1)
/-- Both side endpoints retain the same complete supplied corner ray owners. -/
public theorem endpoints_original (side : Fin 4) : endpoints.get side =
    ((PhysicalSources.Affine.endpoints.get (previous side)).2, (PhysicalSources.Affine.endpoints.get side).1) :=
  vectorOfFn_apply _ side
/-- The actual same-parameter Jacobian side velocity is affine between those true shared vertex rays. -/
public theorem tangent_affine (side : Fin 4) (time : Rational) :
    let point := Point.Vector.transform
      (Matrix.RationalFunctions.eval
        (Point.environment ((sourcePreparations.get side).chartPoint time)) slopeExpressions.jacobian)
      ((sourcePreparations.get side).chartTangent time)
    (⟨point.x, point.y⟩ : Pair Rational 1) =
      ⟨(endpoints.get side).1.re + time * ((endpoints.get side).2.re - (endpoints.get side).1.re),
        (endpoints.get side).1.im + time * ((endpoints.get side).2.im - (endpoints.get side).1.im)⟩ := by
  rewrite [endpoints_original, PhysicalSources.Affine.endpoints_original,
    PhysicalSources.Affine.endpoints_original]
  dsimp only [PhysicalSources.Affine.endpointsAt]
  rewrite [Jacobian.jacobian_value, Jacobian.jacobian_value, Jacobian.jacobian_value,
    source_point, source_point, source_point, source_tangent]
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals
    apply Pair.ext
    all_goals
      dsimp only [previous, Sewing.following, sourcePoints, sourceVelocities,
        VectorData.get, Point.Vector.transform]
      ring1
/-- Retain the shared scalar substitution coordinates for the true terminal grid restriction. -/
public def coordinates : VectorData (DensePolynomial Rational) 2 :=
  .cons (DensePolynomial.constant 1) (.cons (Substitution.Affine.linear 0 1) .nil)
/-- Each scalar substitution coordinate is exactly the same original terminal grid parameter. -/
private theorem coordinate_value (time : Rational) (index : Fin 2) :
    (coordinates.get index).eval time = Point.environment (⟨1, time⟩ : Point Rational) index := by
  refine Fin.cases ?_ (fun remaining => Fin.cases ?_ (fun empty => Fin.elim0 empty) remaining) index
  · change (DensePolynomial.constant (1 : Rational)).eval time = 1
    exact DensePolynomial.eval_constant _ _
  · change (Substitution.Affine.linear (0 : Rational) 1).eval time = time
    rewrite [Substitution.Affine.linear_eval]
    ring1
/-- Restrict each SAME retained clearing denominator and square it once outside source callbacks. -/
@[expose] public def factors : VectorData (DensePolynomial Rational) 4 := vectorOfFn fun side =>
  let denominator := (Jacobian.Tangent.contractions.get side).source.denominator.toDense coordinates.get
  denominator * denominator
/-- The retained polynomial is the genuine whole squared clearing factor, with no unit assumption. -/
private theorem factor_value (side : Fin 4) (time : Rational) :
    (factors.get side).eval time = (Jacobian.Tangent.contractions.get side).source.denominator.eval
      (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2 := by
  have reading := ((Jacobian.Tangent.contractions.get side).source.denominator.toDense_eval coordinates.get time).trans
    (Sparse.eval_congr _ _ _ (coordinate_value time))
  dsimp only [factors]
  rewrite [vectorOfFn_apply, DensePolynomial.eval_mul, reading]
  ring1
/-- Each actual clearing factor keeps its genuine positive original whole-domain lower bound. -/
public theorem factor_positive (side : Fin 4) (time : Rational) : 0 < (factors.get side).eval time :=
  (show (0 : Rational) < 1 by decide).trans_le
    ((Jacobian.Tangent.denominator_squared side (⟨1, time⟩ : Canonical)).trans_eq (factor_value side time).symm)
/-- Construct each missing actual rational line from the SAME physical side endpoint ray pair. -/
@[expose] public def curves : VectorData Purelib.RationalFunctions.Curve.RationalCurve 4 := vectorOfFn fun side =>
  Line.segment (endpoints.get side).1 (endpoints.get side).2
/-- The retained side curve has its exact original rational-line constructor. -/
public theorem curve_original (side : Fin 4) : curves.get side =
    Line.segment (endpoints.get side).1 (endpoints.get side).2 := vectorOfFn_apply _ side
/-- Retain each original side line preparation once. -/
@[expose] public def preparations : DependentVector fun side : Fin 4 => CurvePrepared (curves.get side) 0 1 :=
  .ofFn fun side => CurvePrepared.ofCurve (curves.get side) 0 1
/-- Adopt the exact whole retained line preparation under its original curve equation. -/
@[expose] public def prepared (side : Fin 4) : CurvePrepared
    (Line.segment (endpoints.get side).1 (endpoints.get side).2) 0 1 :=
  (preparations.get side).cast (curve_original side)
/-- Read the same source-line edge without a second polynomial factory. -/
public abbrev edge (side : Fin 4) := (prepared side).edge
/-- The actual line preparation has its original entire affine value. -/
public theorem edge_value (side : Fin 4) (time : Rational) : Path.value (edge side) (1 : Rational) time =
    (⟨(endpoints.get side).1.re + time * ((endpoints.get side).2.re - (endpoints.get side).1.re),
      (endpoints.get side).1.im + time * ((endpoints.get side).2.im - (endpoints.get side).1.im)⟩ : Pair Rational 1) :=
  congrArg₂ (fun real imaginary : Rational => (⟨real, imaginary⟩ : Pair Rational 1))
    (Line.segment_edge_real _ _ (prepared side) time) (Line.segment_edge_imaginary _ _ (prepared side) time)
/-- The old independently scanned physical tangent retains the whole genuine positive polynomial clearing relation. -/
public theorem values (side : Fin 4) (time : Rational) :
    Path.value (PhysicalSources.edge false side) (1 : Rational) time =
      Pair.scale ((factors.get side).eval time) (Path.value (edge side) 1 time) := by
  have actual := PhysicalSources.tangent_value side time
  rewrite [PhysicalSources.value] at actual
  rewrite [factor_value, edge_value]
  have tangent := tangent_affine side time
  dsimp only at actual tangent
  exact actual.trans (congrArg (Pair.scale _) tangent)
/-- Retain the genuine formal derivative arrays of the same actual side line preparations. -/
private def partials : VectorData (VectorData (DensePolynomial Rational) 2) 4 :=
  vectorOfFn fun side => (edge side).derivatives
/-- Each saved derivative pair is its original actual line constructor. -/
private theorem partials_original (side : Fin 4) : partials.get side = (edge side).derivatives :=
  vectorOfFn_apply _ side
/-- The true original independent side scan excludes zero on the same physical interval. -/
public theorem nonzero (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value (edge side) (1 : Rational) time ≠ 0 := by
  have inside : ((Connectors.whole false side).comparisons.get 1).interval.Contains time := by
    change _ ≤ time ∧ time ≤ _
    rewrite [(Connectors.interval_unit false side 1).1,
      (Connectors.interval_unit false side 1).2]
    exact ⟨lower, upper⟩
  have oldNonzero := Path.value_ne_zero
    ((Connectors.whole false side).comparisons.get 1).traversal.cover 1 inside
  intro zero
  have originalZero := values side time
  rewrite [zero] at originalZero
  apply oldNonzero
  exact originalZero.trans (by
    apply Pair.ext
    all_goals
      change (factors.get side).eval time * 0 = 0
      exact Fraction.Field.mul_zero_direct _)
/-- Finite coefficient and derivative identities cancel the complete genuine polynomial clearing factor. -/
private theorem coefficient (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.turning (PhysicalSources.edge false side) (PhysicalSources.edge false side).derivatives 1 time =
      Path.turning (edge side) (partials.get side) 1 time := by
  have factorNonzero : (factors.get side).eval time ≠ 0 := by
    intro zero
    have positive := factor_positive side time
    rewrite [zero] at positive
    exact (show ¬ (0 : Rational) < 0 by decide) positive
  exact Path.turning_scale_of_values (edge side) (PhysicalSources.edge false side)
    (factors.get side) (partials.get side) (PhysicalSources.edge false side).derivatives
    (partials_original side) rfl 1 (by decide) (values side) time (nonzero side time lower upper) factorNonzero
/-- The same retained side line's position equals its actual cleared polynomial value. -/
public theorem position (side : Fin 4) (time : Rational) :
    (prepared side).position 1 time = Path.value (edge side) 1 time := by
  rewrite [edge_value]
  apply Pair.ext
  · change ((Line.segment (endpoints.get side).1 (endpoints.get side).2).point time).re = _
    rewrite [Line.segment_point]
    rfl
  · change ((Line.segment (endpoints.get side).1 (endpoints.get side).2).point time).im = _
    rewrite [Line.segment_point]
    rfl
/-- Original quotient differentials and the same line parameters identify the actual admitted coefficient. -/
private theorem line_coefficient (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (prepared side).turningCoefficient 1 time =
      (⟨Path.turning (edge side) (partials.get side) 1 time, 0⟩ : Canonical) := by
  have pointNonzero : (prepared side).position 1 time ≠ 0 := by
    rewrite [position]
    exact nonzero side time lower upper
  have actual := (prepared side).edge_turning_parameter (by decide)
    (partials.get side) (partials_original side) time (Line.segment_defined _ _ time) pointNonzero
  dsimp only [CurvePrepared.turningCoefficient]
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
  apply Purelib.Data.Gaussian.Basic.ext
  · change (1 - 0 : Rational) * _ = _
    rewrite [show (1 - 0 : Rational) = 1 by decide, one_mul]
    exact actual.symm
  · rfl
/-- The SAME saved physical side source program admits its genuine affine-line angular coefficient. -/
public theorem admitted (side : Fin 4) :
    (PhysicalSources.source false side).program.Admits ((prepared side).turningCoefficient 1) :=
  (PhysicalSources.original_admitted false side).congr fun time lower upper =>
    (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
      (coefficient side time lower upper)).trans (line_coefficient side time lower upper).symm

end Side

end Jacobian.Boundary.PhysicalSources

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
