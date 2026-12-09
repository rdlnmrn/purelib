module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative
import Purelib.RationalFunctions.Curve.Differential

public import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning.Scale
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Scale
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
public import Purelib.RationalFunctions.Curve.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Clearance.Pair.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.RationalFunctions.Curve.Turning.Clearance
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
public import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic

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
namespace Jacobian.Boundary.PhysicalSources.Relative.Scans

open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Polygon.Turning (Segment Realization Chain)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Traces.Sources.Chords
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange (Trace)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Guarded)

/-- Read the same retained frame Trace without rebuilding any source or partial cache. -/
public abbrev frameSide (side : Fin 4) := Traces.retained.get side

/-- Read the same retained complete Relative tuple and its original Prepared owner. -/
public abbrev relativeSide (side : Fin 4) : Trace.Relative (frameSide side) sourceDensity := retained.get side

/-- One exact environment names the original horizontal source point. -/
private def environment (time : Rational) : Fin 2 → Rational := Point.environment (⟨time, 0⟩ : Point Rational)

/-- The actual four retained source restrictions have unit denominator everywhere. -/
private theorem source_denominator (side : Fin 4) (time : Rational) :
    (sourceSides.get side).curve.denominatorAt time = 1 := by
  rewrite [(sourceSides.get side).denominator_coordinates time]
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals change (⟨(Sparse.constant (arity := 2) (1 : Rational)).eval (environment time) *
    (Sparse.constant (arity := 2) (1 : Rational)).eval (environment time), 0⟩ : Canonical) = 1
  all_goals rewrite [Sparse.eval_constant]
  all_goals rfl

/-- Every coordinate of the actual saved source map has the same true unit denominator reading. -/
private theorem coordinate_denominator (side : Fin 4) (time : Rational) (axis : Fin 2) :
    (Point.environment (frameSide side).coordinate.source axis).denominator.eval (environment time) = 1 := by
  rewrite [(frameSide side).coordinate.source_eq]
  apply ((sourcePreparations.get side).rationalMap_denominator 0 (⟨time, 0⟩ : Point Rational) axis).trans
  rewrite [Point.environment_zero, source_denominator]
  rfl

/-- The common clearing consumes those two exact source denominator readings. -/
private theorem clearing_denominator (side : Fin 4) (time : Rational) :
    (frameSide side).coordinate.clearing.denominator.eval (environment time) = 1 := by
  rewrite [(frameSide side).coordinate.clearing.denominator_eq, Sparse.eval_mul,
    coordinate_denominator side time 0, coordinate_denominator side time 1]
  rfl

/-- A guarded scalar retains a unit result denominator on these same actual shared clearing caches. -/
private theorem scalar_denominator (side : Fin 4) (time : Rational) {input : RationalFunction 2}
    (value : Guarded input (frameSide side).coordinate.clearing)
    (inputUnit : input.denominator.eval
      (fun axis => (Point.environment (frameSide side).coordinate.source axis).eval (environment time)) = 1) :
    value.result.denominator.eval (environment time) = 1 := by
  have sourceDefined := (frameSide side).clearing_defined time
    ((sourceSides.get side).defined time (parameter_defined side time))
  have power (degree : Nat) : (1 : Rational) ^ degree = 1 := by
    induction degree with
    | zero => rfl
    | succ degree previous =>
      rewrite [pow_succ, previous]
      exact Fraction.Field.one_mul _
  have denominator := value.denominator_eval (environment time) sourceDefined
  rewrite [clearing_denominator side time, inputUnit, power] at denominator
  rewrite [value.result_denominator, Sparse.eval_mul, clearing_denominator side time, denominator]
  rfl

/-- The first metric scalar's unit input denominator is retained through its same Guarded object. -/
private theorem first_denominator (side : Fin 4) (time : Rational) :
    (relativeSide side).first.result.denominator.eval (environment time) = 1 := by
  apply scalar_denominator side time
  rewrite [source_first]
  exact Sparse.eval_constant _ _

/-- The mixed metric scalar keeps its same original polynomial denominator guard. -/
private theorem mixed_denominator (side : Fin 4) (time : Rational) :
    (relativeSide side).mixed.result.denominator.eval (environment time) = 1 := by
  apply scalar_denominator side time
  rewrite [source_mixed]
  exact Sparse.eval_constant _ _

/-- The signed density scalar keeps its own original polynomial denominator guard. -/
private theorem density_denominator (side : Fin 4) (time : Rational) :
    (relativeSide side).volume.result.denominator.eval (environment time) = 1 := by
  apply scalar_denominator side time
  rewrite [source_density]
  exact Sparse.eval_constant _ _

/-- Original source partial equations retain the square of the same source denominator. -/
private theorem partial_denominator (side : Fin 4) (time : Rational) (direction component : Fin 2) :
    (((frameSide side).coordinate.sourcePartials.get direction).get component).denominator.eval
      (environment time) = 1 := by
  rewrite [(frameSide side).coordinate.sourcePartials_eq direction component]
  change (Sparse.mul (Point.environment (frameSide side).coordinate.source component).denominator
    (Point.environment (frameSide side).coordinate.source component).denominator).eval (environment time) = 1
  rewrite [Sparse.eval_mul, coordinate_denominator side time component]
  rfl

/-- Both actual Relative coordinate denominators read one on the same retained scalar and partial banks. -/
private theorem coordinate_units (side : Fin 4) (time : Rational) :
    (relativeSide side).coordinates.x.denominator.eval (environment time) = 1 ∧
      (relativeSide side).coordinates.y.denominator.eval (environment time) = 1 := by
  rewrite [(relativeSide side).coordinates_original]
  exact Trace.relativeFormula_denominators (frameSide side).coordinate.sourcePartials (relativeSide side).first.result
    (relativeSide side).mixed.result (relativeSide side).volume.result (environment time)
    (first_denominator side time) (mixed_denominator side time) (density_denominator side time)
    (partial_denominator side time 0 0) (partial_denominator side time 0 1)

/-- The same original Relative quotient curve has genuine unit denominator, rather than merely a domain witness. -/
public theorem relative_denominator (side : Fin 4) (time : Rational) :
    (relativeSide side).horizontal.curve.denominatorAt time = 1 := by
  apply ((relativeSide side).horizontal.denominator_coordinates time).trans
  have units := coordinate_units side time
  exact (congrArg₂ (fun first last : Rational => (⟨first * last, 0⟩ : Canonical)) units.1 units.2).trans rfl

/-- The exact actual source-frame point formula names only the retained physical source point and velocity. -/
private def pointFormula (side : Fin 4) (time : Rational) : Pair Rational 1 :=
  let point := (sourcePoints time).get side
  let velocity := sourceVelocities.get side
  ⟨(1 + point.y ^ 2) ^ 2 * velocity.x +
      2 * (1 + point.x) * point.y * (1 + point.y ^ 2) * velocity.y,
    2 * (1 + point.x) * (1 + point.y ^ 2) * velocity.y⟩

/-- The same original Relative preparation reads its previously derived whole-interval physical frame value. -/
private theorem point_original (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (relativeSide side).preparation.position 1 time = pointFormula side time := relative_position side time lower upper

/-- The complete actual side-frame points have a uniform positive squared-norm floor. -/
private theorem point_formula_lower (side : Fin 4) (time : Rational) :
    1 ≤ (pointFormula side time).re ^ 2 + (pointFormula side time).im ^ 2 := by
  have circle (value : Rational) : 1 ≤ (1 + value ^ 2) ^ 2 := by
    have lower : 1 ≤ 1 + value ^ 2 :=
      (show (1 : Rational) = 1 + 0 by decide).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl 1) (Arithmetic.sq_nonneg_direct value))
    exact Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) lower 2
  have scaled (coefficient value : Rational) (coefficientLower : 1 ≤ coefficient) :
      1 ≤ coefficient * (1 + value ^ 2) ^ 2 := by
    have nonnegative : 0 ≤ coefficient := (by decide : (0 : Rational) ≤ 1).trans coefficientLower
    exact coefficientLower.trans
      ((show coefficient = coefficient * 1 by ring1).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (circle value) nonnegative))
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals dsimp only [pointFormula, sourcePoints, sourceVelocities, VectorData.get]
  · exact (by decide : (1 : Rational) ≤ 1).trans_eq (by ring1)
  · have extra := Arithmetic.sq_nonneg_direct (4 * time * (1 + time ^ 2))
    exact ((scaled 16 time (by decide)).trans
      ((show 16 * (1 + time ^ 2) ^ 2 = 0 + 16 * (1 + time ^ 2) ^ 2 by ring1).trans_le
        (Arithmetic.add_le_add_direct extra (Basic.le_refl _)))).trans_eq (by ring1)
  · exact (by decide : (1 : Rational) ≤ 16).trans_eq (by ring1)
  · have extra := Arithmetic.sq_nonneg_direct (-2 * (1 - time) * (1 + (1 - time) ^ 2))
    exact ((scaled 4 (1 - time) (by decide)).trans
      ((show 4 * (1 + (1 - time) ^ 2) ^ 2 = 0 + 4 * (1 + (1 - time) ^ 2) ^ 2 by ring1).trans_le
        (Arithmetic.add_le_add_direct extra (Basic.le_refl _)))).trans_eq (by ring1)

/-- The original Relative curve inherits that true uniform point floor through its own saved preparation. -/
private theorem point_lower (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    1 ≤ ((relativeSide side).horizontal.curve.point time).normSq := by
  have original := congrArg (fun point : Pair Rational 1 => point.re ^ 2 + point.im ^ 2)
    (point_original side time lower upper)
  apply (point_formula_lower side time).trans_eq
  apply original.symm.trans
  dsimp only [Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.position,
    Trace.Relative.horizontal, Canonical.normSq]
  ring1

/-- The same retained Relative cleared edge has the genuine original unit parameter orientation. -/
public theorem proper (side : Fin 4) :
    (relativeSide side).preparation.edge.start < (relativeSide side).preparation.edge.stop := by
  exact ((relativeSide side).preparation.edge_start).trans_lt
    ((by decide : (0 : Rational) < 1).trans_eq (relativeSide side).preparation.edge_stop.symm)

/-- The exact original clearance family keeps each supplied Relative edge and interval as indices. -/
@[expose] public def Clearance (side : Fin 4) (interval : Interval.Bounds) : Type :=
  Certificate (relativeSide side).preparation.edge.realPart (relativeSide side).preparation.edge.imagPart interval

/-- Derive and retain only missing whole-interval polynomial clearances of the original Relative edges. -/
private def clearances : DependentVector fun side : Fin 4 => Clearance side ⟨0, 1, by decide⟩ := .ofFn fun side =>
  (relativeSide side).preparation.clearance ⟨0, 1, by decide⟩ 1 1 (by decide) (by decide)
    (fun time _ => by
      have original := relative_denominator side time
      intro zero
      exact (by decide : (1 : Canonical) ≠ 0) (original.symm.trans zero))
    (fun time _ => by
      have original := (congrArg Canonical.normSq (relative_denominator side time)).trans
        (by decide : (1 : Canonical).normSq = 1)
      exact (Basic.le_refl 1).trans_eq original.symm)
    (fun time inside => point_lower side time inside.1 inside.2)

/-- Erased endpoint transport retains the same already computed original Relative clearance bound. -/
public def edgeClearance (side : Fin 4) : Clearance side
    ⟨(relativeSide side).preparation.edge.start, (relativeSide side).preparation.edge.stop, (proper side).le⟩ := by
  have same := Traces.Sources.interval_original (proper side).le
    (relativeSide side).preparation.edge_start (relativeSide side).preparation.edge_stop
  exact Eq.ndrec (motive := Clearance side) (clearances.get side) same.symm

/-- Scan each original Relative edge once from its own true quantitative clearance and original normalization. -/
@[expose] public def scans : DependentVector fun side : Fin 4 =>
    Winding.Comparison (relativeSide side).preparation.edge 1 := .ofFn fun side =>
  Winding.Comparison.scan (relativeSide side).preparation.edge (by decide) (proper side) (edgeClearance side)

/-- Each saved Relative comparison is the complete original scan and traversal procedure on its actual edge. -/
private theorem scan_original (side : Fin 4) : scans.get side =
    Winding.Comparison.scan (relativeSide side).preparation.edge (by decide) (proper side) (edgeClearance side) :=
  DependentVector.ofFn_get _ side

/-- The independent Relative scan keeps the same actual original whole unit interval. -/
public theorem scan_interval (side : Fin 4) : (scans.get side).interval = ⟨0, 1, by decide⟩ := by
  apply (congrArg Winding.Comparison.interval (scan_original side)).trans
  change (⟨(relativeSide side).preparation.edge.start, (relativeSide side).preparation.edge.stop,
    (proper side).le⟩ : Interval.Bounds) = ⟨0, 1, by decide⟩
  exact Traces.Sources.interval_original (proper side).le
    (relativeSide side).preparation.edge_start (relativeSide side).preparation.edge_stop

/-- The four reference lines retain their actual signed initial rays in the same original cut convention. -/
@[expose] public def starts : VectorData Canonical 4 :=
  .cons ⟨1, 0⟩ (.cons ⟨0, 1⟩ (.cons ⟨-1, 0⟩ (.cons ⟨-1, -1⟩ .nil)))

/-- The actual terminal rays preserve descending and stationary original side orientations. -/
@[expose] public def finishes : VectorData Canonical 4 :=
  .cons ⟨1, 0⟩ (.cons ⟨1, 1⟩ (.cons ⟨-1, 0⟩ (.cons ⟨0, -1⟩ .nil)))

/-- Construct only the missing original affine reference curves once from those signed endpoint pairs. -/
@[expose] public def lineCurves : VectorData RationalCurve 4 := vectorOfFn fun side =>
  Line.segment (starts.get side) (finishes.get side)

/-- Each reference curve is the exact original line procedure on its same retained endpoints. -/
public theorem line_curve_original (side : Fin 4) : lineCurves.get side =
    Line.segment (starts.get side) (finishes.get side) := vectorOfFn_apply _ side

/-- Retain the complete original derivative and cleared-edge preparation of every reference line once. -/
@[expose] public def linePreparations : DependentVector fun side : Fin 4 =>
    RationalCurve.Turning.Prepared (lineCurves.get side) 0 1 :=
  .ofFn fun side => .ofCurve (lineCurves.get side) 0 1

/-- The same actual reference lines retain their true unit denominator at each original time. -/
public theorem line_denominator (side : Fin 4) (time : Rational) :
    (lineCurves.get side).denominatorAt time = 1 :=
  (congrArg (fun curve : RationalCurve => curve.denominatorAt time) (line_curve_original side)).trans
    (Line.segment_denominator (starts.get side) (finishes.get side) time)

/-- The exact reference position names only its two retained original line endpoints. -/
@[expose] public def linePoint (side : Fin 4) (time : Rational) : Pair Rational 1 :=
  let first := starts.get side
  let last := finishes.get side
  ⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩

/-- The complete original line preparation reads its same actual affine quotient position. -/
public theorem line_position (side : Fin 4) (time : Rational) :
    (linePreparations.get side).position 1 time = linePoint side time := by
  have actual := (congrArg (fun curve : RationalCurve => curve.point time) (line_curve_original side)).trans
    (Line.segment_point (starts.get side) (finishes.get side) time)
  exact congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1)) actual

/-- The positive whole-time factors retain the actual source-frame radius and signed-side geometry. -/
private def factors (time : Rational) : VectorData Rational 4 :=
  .cons 1 (.cons (4 * (1 + time ^ 2)) (.cons 4 (.cons (2 * (1 + (1 - time) ^ 2)) .nil)))

/-- All four genuine source-frame factors are positive, including the two stationary rays. -/
private theorem factor_positive (side : Fin 4) (time : Rational) : 0 < (factors time).get side := by
  have circle (value : Rational) : 0 < 1 + value ^ 2 :=
    (by decide : (0 : Rational) < 1).trans_le
      ((show (1 : Rational) = 1 + 0 by decide).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl 1) (Arithmetic.sq_nonneg_direct value)))
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact (by decide : (0 : Rational) < 1)
  · exact Arithmetic.mul_pos_direct (by decide) (circle time)
  · exact (by decide : (0 : Rational) < 4)
  · exact Arithmetic.mul_pos_direct (by decide) (circle (1 - time))

/-- Full actual Relative positions are positive multiples of those same original reference-line positions. -/
private theorem position_scale (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (relativeSide side).preparation.position 1 time =
      Pair.scale ((factors time).get side) ((linePreparations.get side).position 1 time) := by
  apply (point_original side time lower upper).trans
  apply Eq.trans ?_ (congrArg (Pair.scale ((factors time).get side)) (line_position side time).symm)
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals apply Pair.ext
  all_goals dsimp only [pointFormula, linePoint, factors, starts, finishes, sourcePoints,
    sourceVelocities, VectorData.get, Pair.scale]
  all_goals ring1

/-- The true affine reference curves have a uniform point floor independently of the Relative scans. -/
private theorem line_point_lower (side : Fin 4) (time : Rational) :
    1 ≤ ((lineCurves.get side).point time).normSq := by
  have lower : 1 ≤ (linePoint side time).re ^ 2 + (linePoint side time).im ^ 2 := by
    rcases side_cases side with rfl | rfl | rfl | rfl
    all_goals dsimp only [linePoint, starts, finishes, VectorData.get]
    · exact (Basic.le_refl 1).trans_eq (by ring1)
    · exact ((show (1 : Rational) = 0 + 1 by decide).trans_le
        (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct time) (Basic.le_refl 1))).trans_eq (by ring1)
    · exact (Basic.le_refl 1).trans_eq (by ring1)
    · exact ((show (1 : Rational) = 0 + 1 by decide).trans_le
        (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct (time - 1)) (Basic.le_refl 1))).trans_eq (by ring1)
  have actual := congrArg (fun value : Pair Rational 1 => value.re ^ 2 + value.im ^ 2) (line_position side time)
  apply lower.trans_eq
  apply actual.symm.trans
  dsimp only [RationalCurve.Turning.Prepared.position, Canonical.normSq]
  ring1

/-- Each reference line retains the same original forward unit interval. -/
public theorem line_proper (side : Fin 4) :
    (linePreparations.get side).edge.start < (linePreparations.get side).edge.stop :=
  ((linePreparations.get side).edge_start).trans_lt
    ((by decide : (0 : Rational) < 1).trans_eq (linePreparations.get side).edge_stop.symm)

/-- The exact reference-line clearance family keeps its independent path owner. -/
@[expose] public def LineClearance (side : Fin 4) (interval : Interval.Bounds) : Type :=
  Certificate (linePreparations.get side).edge.realPart (linePreparations.get side).edge.imagPart interval

/-- Derive the independently constructed line clearances from their own denominator and point floors. -/
private def lineClearances : DependentVector fun side : Fin 4 =>
    LineClearance side ⟨0, 1, by decide⟩ := .ofFn fun side =>
  (linePreparations.get side).clearance ⟨0, 1, by decide⟩ 1 1 (by decide) (by decide)
    (fun time _ => by
      intro zero
      exact (by decide : (1 : Canonical) ≠ 0) ((line_denominator side time).symm.trans zero))
    (fun time _ => by
      have original := (congrArg Canonical.normSq (line_denominator side time)).trans
        (by decide : (1 : Canonical).normSq = 1)
      exact (Basic.le_refl 1).trans_eq original.symm)
    (fun time _ => line_point_lower side time)

/-- The reference interval transport retains the same independent line certificate and bound. -/
public def lineEdgeClearance (side : Fin 4) : LineClearance side
    ⟨(linePreparations.get side).edge.start, (linePreparations.get side).edge.stop, (line_proper side).le⟩ := by
  have same := Traces.Sources.interval_original (line_proper side).le
    (linePreparations.get side).edge_start (linePreparations.get side).edge_stop
  exact Eq.ndrec (motive := LineClearance side) (lineClearances.get side) same.symm

/-- Independently scan the same four original reference-line preparations once. -/
@[expose] public def lineScans : DependentVector fun side : Fin 4 =>
    Winding.Comparison (linePreparations.get side).edge 1 := .ofFn fun side =>
  Winding.Comparison.scan (linePreparations.get side).edge (by decide) (line_proper side) (lineEdgeClearance side)

/-- The reference scan retains the complete original procedure and all its actual normalization caches. -/
private theorem line_scan_original (side : Fin 4) : lineScans.get side =
    Winding.Comparison.scan (linePreparations.get side).edge (by decide) (line_proper side) (lineEdgeClearance side) :=
  DependentVector.ofFn_get _ side

/-- Each reference scanner has the same genuine whole unit bounds. -/
public theorem line_scan_interval (side : Fin 4) : (lineScans.get side).interval = ⟨0, 1, by decide⟩ := by
  apply (congrArg Winding.Comparison.interval (line_scan_original side)).trans
  change (⟨(linePreparations.get side).edge.start, (linePreparations.get side).edge.stop,
    (line_proper side).le⟩ : Interval.Bounds) = ⟨0, 1, by decide⟩
  exact Traces.Sources.interval_original (line_proper side).le
    (linePreparations.get side).edge_start (linePreparations.get side).edge_stop

/-- The actual reference scan bounds give the original physical unit-time premises by erased interval transport. -/
private theorem line_inside (side : Fin 4) (time : Rational)
    (inside : (lineScans.get side).interval.Contains time) : 0 ≤ time ∧ time ≤ 1 :=
  Eq.ndrec (motive := fun interval : Interval.Bounds => interval.Contains time) inside (line_scan_interval side)

/-- The original line's cleared edge reads the same original unit-denominator position. -/
public theorem line_value (side : Fin 4) (time : Rational) :
    Turn.Path.value (linePreparations.get side).edge 1 time = (linePreparations.get side).position 1 time := by
  have defined : (lineCurves.get side).denominatorAt time ≠ 0 := by
    intro zero
    exact (by decide : (1 : Canonical) ≠ 0) ((line_denominator side time).symm.trans zero)
  have original := (linePreparations.get side).value_eq 1 time defined
  have norm := (congrArg Canonical.normSq (line_denominator side time)).trans
    (by decide : (1 : Canonical).normSq = 1)
  exact original.trans
    ((congrArg (fun factor : Rational => Pair.scale factor ((linePreparations.get side).position 1 time)) norm).trans
      (Pair.scale_one _))

/-- Whole Relative positions are positive multiples of the independent original reference polynomial path. -/
private theorem position_scale_edge (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (relativeSide side).preparation.position 1 time =
      Pair.scale ((factors time).get side) (Turn.Path.value (linePreparations.get side).edge 1 time) :=
  (position_scale side time lower upper).trans
    (congrArg (Pair.scale ((factors time).get side)) (line_value side time).symm)

/-- The two actual independent scanners agree on their complete original signed crossing counts. -/
public theorem crossings (side : Fin 4) :
    (scans.get side).traversal.crossings = (lineScans.get side).traversal.crossings := by
  apply (relativeSide side).preparation.crossings_eq_of_position_scale (lineScans.get side) (scans.get side)
    ((line_scan_interval side).trans (scan_interval side).symm) (fun time => (factors time).get side)
  · intro time _ zero
    exact (by decide : (1 : Canonical) ≠ 0) ((relative_denominator side time).symm.trans zero)
  · intro time _
    exact factor_positive side time
  · intro time inside
    exact position_scale_edge side time (line_inside side time inside).1 (line_inside side time inside).2

/-- The genuine Relative and reference scans retain the same original initial and terminal directions. -/
public theorem directions (side : Fin 4) :
    (scans.get side).traversal.initial.direction = (lineScans.get side).traversal.initial.direction ∧
    (scans.get side).traversal.terminal.direction = (lineScans.get side).traversal.terminal.direction := by
  apply (relativeSide side).preparation.directions_eq_of_position_scale (lineScans.get side) (scans.get side)
    ((line_scan_interval side).trans (scan_interval side).symm) (fun time => (factors time).get side)
  · intro time _ zero
    exact (by decide : (1 : Canonical) ≠ 0) ((relative_denominator side time).symm.trans zero)
  · intro time _
    exact factor_positive side time
  · intro time inside
    exact position_scale_edge side time (line_inside side time inside).1 (line_inside side time inside).2

/-- Both original independently scanned paths have the same complete signed lifted turn. -/
private theorem turn (side : Fin 4) :
    (scans.get side).traversal.turn = (lineScans.get side).traversal.turn := by
  apply (relativeSide side).preparation.turn_eq_of_position_scale (lineScans.get side) (scans.get side)
    ((line_scan_interval side).trans (scan_interval side).symm) (fun time => (factors time).get side)
  · intro time _ zero
    exact (by decide : (1 : Canonical) ≠ 0) ((relative_denominator side time).symm.trans zero)
  · intro time _
    exact factor_positive side time
  · intro time inside
    exact position_scale_edge side time (line_inside side time inside).1 (line_inside side time inside).2

/-- The genuine original raw readings agree with the same cut and endpoint conventions. -/
private theorem raw (side : Fin 4) :
    (relativeSide side).preparation.edge.doubledWinding = (linePreparations.get side).edge.doubledWinding := by
  apply (relativeSide side).preparation.raw_eq_of_position_scale (lineScans.get side) (scans.get side)
    ((line_scan_interval side).trans (scan_interval side).symm) (fun time => (factors time).get side)
  · intro time _ zero
    exact (by decide : (1 : Canonical) ≠ 0) ((relative_denominator side time).symm.trans zero)
  · intro time _
    exact factor_positive side time
  · intro time inside
    exact position_scale_edge side time (line_inside side time inside).1 (line_inside side time inside).2

/-- The original reference polynomial reads its retained affine real coordinate. -/
public theorem line_real (side : Fin 4) (time : Rational) :
    (linePreparations.get side).edge.realPart.eval time =
      (starts.get side).re + time * ((finishes.get side).re - (starts.get side).re) :=
  congrArg Pair.re ((line_value side time).trans (line_position side time))

/-- The same reference polynomial reads its retained affine imaginary coordinate. -/
public theorem line_imaginary (side : Fin 4) (time : Rational) :
    (linePreparations.get side).edge.imagPart.eval time =
      (starts.get side).im + time * ((finishes.get side).im - (starts.get side).im) :=
  congrArg Pair.im ((line_value side time).trans (line_position side time))

/-- Each signed or stationary reference side selects its genuinely nonzero constant coordinate. -/
@[expose] public def pivots : VectorData Bool 4 :=
  .cons false (.cons true (.cons false (.cons true .nil)))

/-- The selected actual reference coordinate has a positive product throughout the whole retained interval. -/
public theorem products (side : Fin 4) : (lineScans.get side).CoordinateProducts (pivots.get side) := by
  intro time _inside
  have first := (lineScans.get side).start_eq.trans (linePreparations.get side).edge_start
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals
    change 0 < _
    rewrite [first]
  · change 0 < (linePreparations.get 0).edge.realPart.eval 0 * (linePreparations.get 0).edge.realPart.eval time
    rewrite [line_real, line_real]
    have value : (1 + 0 * (1 - 1) : Rational) * (1 + time * (1 - 1)) = 1 := by ring1
    exact (by decide : (0 : Rational) < 1).trans_eq value.symm
  · change 0 < (linePreparations.get 1).edge.imagPart.eval 0 * (linePreparations.get 1).edge.imagPart.eval time
    rewrite [line_imaginary, line_imaginary]
    have value : (1 + 0 * (1 - 1) : Rational) * (1 + time * (1 - 1)) = 1 := by ring1
    exact (by decide : (0 : Rational) < 1).trans_eq value.symm
  · change 0 < (linePreparations.get 2).edge.realPart.eval 0 * (linePreparations.get 2).edge.realPart.eval time
    rewrite [line_real, line_real]
    have value : (-1 + 0 * (-1 - -1) : Rational) * (-1 + time * (-1 - -1)) = 1 := by ring1
    exact (by decide : (0 : Rational) < 1).trans_eq value.symm
  · change 0 < (linePreparations.get 3).edge.imagPart.eval 0 * (linePreparations.get 3).edge.imagPart.eval time
    rewrite [line_imaginary, line_imaginary]
    have value : (-1 + 0 * (-1 - -1) : Rational) * (-1 + time * (-1 - -1)) = 1 := by ring1
    exact (by decide : (0 : Rational) < 1).trans_eq value.symm

/-- Normalize each same independently scanned signed reference line once, including its stationary cases. -/
@[expose] public def segments : DependentVector fun side : Fin 4 =>
    Segment (lineScans.get side).traversal.initial.direction (lineScans.get side).traversal.turn :=
  .ofFn fun side => Segment.ofAffineComparison (lineScans.get side) (starts.get side) (finishes.get side)
    (line_real side) (line_imaginary side) (linePreparations.get side).edge_start
    (linePreparations.get side).edge_stop (pivots.get side) (products side)

/-- Every new normalized segment retains its actual original terminal scan direction. -/
private theorem segment_product (side : Fin 4) :
    (segments.get side).product = (lineScans.get side).traversal.terminal.direction := by
  dsimp only [segments]
  rewrite [DependentVector.ofFn_get]
  exact Segment.ofAffineComparison_product _ _ _ _ _ _ _ _ _

/-- The normalized segment preserves the complete raw winding of its same independently scanned line. -/
private theorem segment_raw (side : Fin 4) :
    (segments.get side).edge.doubledWinding = (linePreparations.get side).edge.doubledWinding := by
  dsimp only [segments]
  rewrite [DependentVector.ofFn_get]
  exact Segment.ofAffineComparison_raw _ _ _ _ _ _ _ _ _

/-- Construct only the missing original radial source bank for each retained normalized segment. -/
@[expose] public def sources : DependentVector fun side : Fin 4 => Segment.Sources (segments.get side) :=
  .ofFn fun side => Segment.sources (segments.get side)

/-- The independent radial sources read the same actual Relative crossing, full turn and raw winding. -/
private theorem source_readings (side : Fin 4) :
    (sources.get side).comparison.traversal.crossings = (scans.get side).traversal.crossings ∧
    (sources.get side).comparison.traversal.turn = (scans.get side).traversal.turn ∧
    (sources.get side).raw = (relativeSide side).preparation.edge.doubledWinding := by
  exact ⟨(Segment.Sources.crossings_eq (lineScans.get side) (segments.get side) (sources.get side)).trans
      (crossings side).symm,
    (((sources.get side).readings.2.1).trans (segments.get side).turn_eq).trans (turn side).symm,
    ((((sources.get side).raw_original.trans (sources.get side).readings.2.2).trans
      (segment_raw side)).trans (raw side).symm)⟩

/-- The same saved reference differential reads its actual formal endpoint displacement. -/
private theorem line_tangent (side : Fin 4) (time : Rational) :
    (linePreparations.get side).tangent 1 time =
      (⟨(finishes.get side).re - (starts.get side).re,
        (finishes.get side).im - (starts.get side).im⟩ : Pair Rational 1) := by
  have original := (linePreparations.get side).differential.cast_tangent (line_curve_original side) time
  have actual := Line.segment_tangent (starts.get side) (finishes.get side)
    ((linePreparations.get side).differential.cast (line_curve_original side)) time
  exact congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1)) (original.symm.trans actual)

/-- The genuine reference-line differential has the same signed source kernel as the actual Relative path. -/
private theorem line_rate (side : Fin 4) (time : Rational) :
    Turn.Differential.eta ((linePreparations.get side).position 1 time)
        ((linePreparations.get side).tangent 1 time) =
      -(sourceVelocities.get side).y / (1 + ((sourcePoints time).get side).y ^ 2) := by
  rewrite [line_position, line_tangent]
  have numerator : (linePoint side time).re * ((finishes.get side).im - (starts.get side).im) -
      (linePoint side time).im * ((finishes.get side).re - (starts.get side).re) =
      -(sourceVelocities.get side).y := by
    rcases side_cases side with rfl | rfl | rfl | rfl
    all_goals dsimp only [linePoint, starts, finishes, sourceVelocities, VectorData.get]
    all_goals ring1
  dsimp only [Turn.Differential.eta]
  rewrite [numerator]
  rcases side_cases side with rfl | rfl | rfl | rfl
  · change -(0 : Rational) / _ = -(0 : Rational) / _
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · have denominator : (linePoint 1 time).norm = 1 + ((sourcePoints time).get 1).y ^ 2 := by
      dsimp only [linePoint, starts, finishes, sourcePoints, VectorData.get, Pair.norm]
      ring1
    rewrite [denominator]
    rfl
  · change -(0 : Rational) / _ = -(0 : Rational) / _
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · have denominator : (linePoint 3 time).norm = 1 + ((sourcePoints time).get 3).y ^ 2 := by
      dsimp only [linePoint, starts, finishes, sourcePoints, VectorData.get, Pair.norm]
      ring1
    rewrite [denominator]
    rfl

/-- The Relative and reference coefficients agree through both retained formal derivative banks. -/
private theorem coefficient_line (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    coefficient side time = (linePreparations.get side).turningCoefficient 1 time := by
  apply ((relativeSide side).preparation.turningCoefficient_unit 1 time).trans
  apply (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
    ((relative_rate side time lower upper).trans (line_rate side time).symm)).trans
  exact ((linePreparations.get side).turningCoefficient_unit 1 time).symm

/-- Admit the same retained Relative programme on the actual reference line. -/
public theorem line_admitted (side : Fin 4) : (programs.get side).Admits
    ((linePreparations.get side).turningCoefficient 1) :=
  (program_admitted side).congr fun time lower upper => coefficient_line side time lower upper

/-- Each original one-segment realization retains the same independent signed reference turn. -/
@[expose] public def original (side : Fin 4) : Realization (by decide : (0 : Rational) < 1)
    (fun _ : Unit => (lineScans.get side).traversal.turn)
    (lineScans.get side).traversal.initial.direction [()] :=
  .cons (segments.get side) (.nil (segments.get side).product)

/-- Adopt the same complete radial source tuple into its original one-segment source spine. -/
@[expose] public def sourceSpine (side : Fin 4) : Realization.Sources (original side) :=
  ⟨sources.get side, PUnit.unit⟩

/-- The original one-segment realization ends at the same independently scanned terminal direction. -/
private theorem original_terminal (side : Fin 4) :
    (original side).terminal = (lineScans.get side).traversal.terminal.direction := segment_product side

/-- Its original chain count is the independently computed count of the actual Relative path. -/
private theorem original_crossings (side : Fin 4) :
    (original side).chain.crossings = (scans.get side).traversal.crossings := by
  have clause {base : Direction (1 : Rational)} {lift : Lifted (1 : Rational)}
      (segment : Segment base lift) :
      (@Realization.cons (1 : Rational) Unit (by decide) (fun _ => lift) base () []
        segment (.nil segment.product)).chain.crossings = segment.comparison.traversal.crossings := by
    dsimp only [Realization.chain, Chain.crossings, Segment.compared]
    exact (Int.add_zero _).trans (Winding.Comparison.cast_crossings segment.comparison segment.edge_eq)
  exact (clause (segments.get side)).trans
    ((sources.get side).readings.1.symm.trans (source_readings side).1)

/-- Construct each missing genuine initial endpoint tuple once on the same shared canonical quarter and period banks. -/
@[expose] public def firstAnchors : DependentVector fun side : Fin 4 => Endpoint.Observation Anchors.canonical
    Anchors.canonicalFolds (lineScans.get side).traversal.initial.direction := .ofFn fun side =>
  Endpoint.Observation.prepare Anchors.canonical Anchors.canonicalFolds Anchors.canonicalHeads
    Anchors.canonicalHead_original (lineScans.get side).traversal.initial.direction

/-- The two moving reference sides alone require additional terminal prefix tuples. -/
private def moving : VectorData (Fin 4) 2 := .cons 1 (.cons 3 .nil)

/-- Compute only the missing moving-side terminal endpoint observations once. -/
private def movingAnchors : DependentVector fun entry : Fin 2 => Endpoint.Observation Anchors.canonical
    Anchors.canonicalFolds (lineScans.get (moving.get entry)).traversal.terminal.direction := .ofFn fun entry =>
  Endpoint.Observation.prepare Anchors.canonical Anchors.canonicalFolds Anchors.canonicalHeads
    Anchors.canonicalHead_original (lineScans.get (moving.get entry)).traversal.terminal.direction

/-- An actual stationary reference line has the same initial and terminal direction by its retained points. -/
private theorem stationary (side : Fin 4) (same : starts.get side = finishes.get side) :
    (lineScans.get side).traversal.initial.direction = (lineScans.get side).traversal.terminal.direction := by
  have first := congrArg Interval.Bounds.lower (line_scan_interval side)
  have last := congrArg Interval.Bounds.upper (line_scan_interval side)
  have defined (time : Rational) : (lineCurves.get side).denominatorAt time ≠ 0 := by
    intro zero
    exact (by decide : (1 : Canonical) ≠ 0) ((line_denominator side time).symm.trans zero)
  apply (linePreparations.get side).sample_direction_eq_of_point_eq (linePreparations.get side) 1 _ _
    (lineScans.get side).traversal.initial (lineScans.get side).traversal.terminal
    (defined _) (defined _)
  rewrite [first, last]
  have start := (congrArg (fun curve : RationalCurve => curve.point 0) (line_curve_original side)).trans
    (Line.segment_endpoints (starts.get side) (finishes.get side)).1
  have finish := (congrArg (fun curve : RationalCurve => curve.point 1) (line_curve_original side)).trans
    (Line.segment_endpoints (starts.get side) (finishes.get side)).2
  exact start.trans (same.trans finish.symm)

/-- Reuse stationary complete anchors by phase transport and read only the two retained moving terminal tuples. -/
public def lastAnchors : DependentVector fun side : Fin 4 => Endpoint.Observation Anchors.canonical
    Anchors.canonicalFolds (lineScans.get side).traversal.terminal.direction :=
  .cons ((firstAnchors.get 0).cast (stationary 0 rfl))
    (.cons (movingAnchors.get 0) (.cons ((firstAnchors.get 2).cast (stationary 2 rfl))
      (.cons (movingAnchors.get 1) .nil)))

/-- Read the same retained terminal tuple without constructing any prefix or fold. -/
@[expose] public def lastAnchor (side : Fin 4) : Endpoint.Observation Anchors.canonical Anchors.canonicalFolds
    (lineScans.get side).traversal.terminal.direction := lastAnchors.get side

/-- The final endpoint view retains that same complete terminal tuple at the original realization index. -/
private def terminalAnchor (side : Fin 4) : Endpoint.Observation Anchors.canonical Anchors.canonicalFolds
    (original side).terminal := (lastAnchor side).cast (original_terminal side).symm

/-- The actual terminal type transport preserves every supplied endpoint fold. -/
private theorem terminal_fold (side : Fin 4) :
    (terminalAnchor side).fold = (lastAnchor side).fold :=
  Endpoint.Observation.cast_fold (original_terminal side).symm (lastAnchor side)

/-- The exact radial observation family retains every original path, source and count index. -/
public abbrev RadialObservation (side : Fin 4) :=
  Realization.Sources.Observation (original side) (sourceSpine side) 1 rfl

/-- A completed radial reading names those same two saved anchors and the original Relative count. -/
public abbrev RadialReading (side : Fin 4) (actual : RadialObservation side) :=
  Endpoint.Reading actual.summary.folds.1 (firstAnchors.get side).fold.1 (lastAnchor side).fold.1
    Anchors.canonicalFolds.1 (scans.get side).traversal.crossings

/-- Cache each complete radial observation and its genuine canonical reading together once.

The same original realization and source spine feed the fourteen-table
observation and its completed controller. The dependent tuple retains that
very observation beside the reading that consumes it, outside all requests.
-/
public def radialResults : DependentVector fun side : Fin 4 =>
    (actual : RadialObservation side) × RadialReading side actual := .ofFn fun side =>
  let originalValue := original side
  let sourceValue := sourceSpine side
  let actual : RadialObservation side :=
    Realization.Sources.Observation.prepare originalValue sourceValue 1 rfl
  let reading : RadialReading side actual := actual.reading_ofFolds Anchors.canonical
    Anchors.canonicalFolds Anchors.canonicalOutput_original rfl
    Anchors.canonicalHeads Anchors.canonicalHead_original
    (firstAnchors.get side) (terminalAnchor side) actual.summary.folds.1
    (firstAnchors.get side).fold.1 (lastAnchor side).fold.1 (scans.get side).traversal.crossings
    rfl rfl (congrArg Prod.fst (terminal_fold side)) (actual.crossings_eq.trans (original_crossings side))
  ⟨actual, reading⟩

/-- Read only the already-retained complete radial observation from its original result tuple. -/
@[expose] public def radialObservations (side : Fin 4) : RadialObservation side := (radialResults.get side).1

/-- The cached radial observation is the complete original factory on the same supplied source bank. -/
private theorem radial_observation_original (side : Fin 4) : radialObservations side =
    Realization.Sources.Observation.prepare (original side) (sourceSpine side) 1 rfl := by
  dsimp only [radialObservations, radialResults]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- The same source-table fold reads exactly the original independent Relative scan count. -/
private theorem radial_crossings (side : Fin 4) :
    Primitive.wordCrossings (radialObservations side).chords.comparisons (original side).positions =
      (scans.get side).traversal.crossings :=
  (radialObservations side).crossings_eq.trans (original_crossings side)

/-- Read the already-completed two-anchor canonical controller without replaying any source or endpoint factory. -/
@[expose] public def radial_reading (side : Fin 4) : RadialReading side (radialObservations side) :=
  (radialResults.get side).2

end Jacobian.Boundary.PhysicalSources.Relative.Scans

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
