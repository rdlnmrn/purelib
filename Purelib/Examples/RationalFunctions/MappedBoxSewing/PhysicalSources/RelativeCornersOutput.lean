module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Corner
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Affine
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedOutput
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScans
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCorners
import Purelib.RationalFunctions.Curve.Differential

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Geometry.Rational.Polygon.Turning.Realization
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Weights.Program
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.Integration.Program.Comparison
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.List.Minimum
import Purelib.Polynomial.Bounds.Horner
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.OfFn.Basic
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Field.Pullback
public import Purelib.Geometry.Plane.Metric.Field
public import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence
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
namespace Jacobian.Boundary.PhysicalSources.Relative.Corners.Output

open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Polygon.Turning (Segment Realization)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Sources)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.Integration.Program
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Data.Rat.List
open Purelib.Geometry.Projective.Homography
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Traces.Sources.Chords
open Traces.Sources.Chords.Anchors

/-- Read the same complete physical corner line preparation without rebuilding its curve or formal differential. -/
public abbrev physical (side : Fin 4) := PhysicalSources.Affine.prepared side

/-- Read the same independently scanned source-frame corner preparation. -/
public abbrev sourcePrepared (side : Fin 4) := Corners.preparations.get side

/-- Read the original retained corner ray map on the same terminal source vertex. -/
@[expose] public def ray (side : Fin 4) (time : Rational) : Point Rational :=
  (Jacobian.Corner.fields.get side).vectors.eval (⟨1, time⟩ : Point Rational)

/-- The actual fixed chart matrix retains its original source vertex and all four signed entries. -/
@[expose] public def jacobian (side : Fin 4) : Matrix Rational :=
  Matrix.RationalFunctions.eval (Point.environment (Corners.vertex side)) slopeExpressions.jacobian

/-- The actual physical corner is the whole original Jacobian image of its retained source ray path. -/
public theorem physical_position (side : Fin 4) (time : Rational) :
    (physical side).position 1 time =
      let actual := Point.Vector.transform (jacobian side) (ray side time)
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  apply ((PhysicalSources.Affine.position side time).trans (PhysicalSources.Affine.edge_value side time)).trans
  rewrite [PhysicalSources.Affine.endpoints_original]
  dsimp only [PhysicalSources.Affine.endpointsAt, jacobian, Corners.vertex, ray]
  rewrite [(Jacobian.Corner.fields.get side).vectors_original, RationalMap.Contraction.rays_eval]
  apply Pair.ext
  all_goals dsimp only [Point.Vector.transform]
  all_goals ring1

/-- The source-frame corner retains the full transform of that SAME original ray map. -/
private theorem source_position (side : Fin 4) (time : Rational) :
    (sourcePrepared side).position 1 time =
      let actual := Point.Vector.transform (Corners.frames.get side).map.matrix (ray side time)
      (⟨actual.x, actual.y⟩ : Pair Rational 1) :=
  congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1))
    (Corners.point_original side time)

/-- The true original affine ray differential is the ordered displacement of its two saved velocities. -/
private def velocity (side : Fin 4) : Point Rational :=
  Point.Vector.displacement (sourceVelocities.get side) (sourceVelocities.get (Sewing.following.get side))

/-- The physical corner's formal quotient derivative is its fixed Jacobian applied to the original displacement. -/
private theorem physical_tangent (side : Fin 4) (time : Rational) :
    (physical side).tangent 1 time =
      let actual := Point.Vector.transform (jacobian side) (velocity side)
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  have actual := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1))
    (Line.segment_tangent _ _ (physical side).differential time)
  apply actual.trans
  rewrite [PhysicalSources.Affine.endpoints_original]
  apply Pair.ext
  all_goals dsimp only [PhysicalSources.Affine.endpointsAt, jacobian, Corners.vertex,
    velocity, Point.Vector.transform, Point.Vector.displacement, Basic.sub_re, Basic.sub_im]
  all_goals ring1

/-- The source-frame formal differential retains its same original frame and velocity displacement. -/
private theorem source_tangent (side : Fin 4) (time : Rational) :
    (sourcePrepared side).tangent 1 time =
      let actual := Point.Vector.transform (Corners.frames.get side).map.matrix (velocity side)
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := Corners.tangent_original side time

/-- Read the genuine original first-axis frame curve at this same physical source vertex. -/
@[expose] public def factor (side : Fin 4) : Pair Rational 1 :=
  (Traces.retained.get side).output.outputPrepared.position 1 1

/-- The original full frame-coordinate readback gives both coordinates of the actual fixed corner factor. -/
private theorem factor_value (side : Fin 4) : factor side =
    ⟨1 - (Corners.vertex side).y ^ 2, 2 * (Corners.vertex side).y⟩ := by
  change (⟨((Traces.retained.get side).output.outputCurve.point 1).re,
    ((Traces.retained.get side).output.outputCurve.point 1).im⟩ : Pair Rational 1) = _
  rewrite [Traces.output_curve_original side]
  have actual := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1))
    (Traces.point_value side 1 (by decide) (by decide))
  apply actual.trans
  exact congrArg (fun point : Point Rational =>
    (⟨1 - point.y ^ 2, 2 * point.y⟩ : Pair Rational 1)) (source_point side 1).symm

/-- The same original source Gram first coefficient supplies the positive whole-vector product factor. -/
@[expose] public def clearing (side : Fin 4) : Rational := (Corners.data.get side).form.matrix.a

/-- The retained source Gram cache reads its actual squared circle denominator at the original vertex. -/
private theorem clearing_value (side : Fin 4) : clearing side = (1 + (Corners.vertex side).y ^ 2) ^ 2 :=
  (congrArg (fun form : Metric.Gram Rational => form.matrix.a) (Corners.data.get side).form_eq).trans
    (Relative.first_value (Corners.vertex side))

/-- The retained positive source metric supplies nonvanishing of the same genuine clearing coefficient. -/
public theorem clearing_positive (side : Fin 4) : 0 < clearing side := (Corners.data.get side).positive.1

/-- The actual signed Jacobian and original source frame satisfy the complete product on every vector. -/
private theorem vector_product (side : Fin 4) (vector : Point Rational) :
    factor side *
        (⟨(Point.Vector.transform (Corners.frames.get side).map.matrix vector).x,
          (Point.Vector.transform (Corners.frames.get side).map.matrix vector).y⟩ : Pair Rational 1) =
      Pair.scale (clearing side)
        ⟨(Point.Vector.transform (jacobian side) vector).x,
          (Point.Vector.transform (jacobian side) vector).y⟩ := by
  rewrite [factor_value, Corners.frame_matrix, clearing_value]
  dsimp only [jacobian]
  rewrite [Jacobian.jacobian_value]
  dsimp only [Point.Vector.transform]
  have actual := Relative.product_position_scalar (Corners.vertex side).x (Corners.vertex side).y vector.x vector.y
  convert actual using 1 <;> apply Pair.ext
  all_goals try dsimp only [Pair.scale]
  all_goals try simp only [-eq_self, -iff_self, Pair.mul_re, Pair.mul_im]
  all_goals ring1

/-- Both whole original corner positions satisfy the genuine fixed-frame product, with the full source Gram factor. -/
public theorem product_position (side : Fin 4) (time : Rational) :
    factor side * (sourcePrepared side).position 1 time =
      Pair.scale (clearing side) ((physical side).position 1 time) := by
  apply (congrArg (fun value : Pair Rational 1 => factor side * value) (source_position side time)).trans
  exact (vector_product side (ray side time)).trans
    (congrArg (Pair.scale (clearing side)) (physical_position side time).symm)

/-- Both original formal derivative banks satisfy the same fixed-frame product on the true ray displacement. -/
private theorem product_tangent (side : Fin 4) (time : Rational) :
    factor side * (sourcePrepared side).tangent 1 time =
      Pair.scale (clearing side) ((physical side).tangent 1 time) := by
  apply (congrArg (fun value : Pair Rational 1 => factor side * value) (source_tangent side time)).trans
  exact (vector_product side (velocity side)).trans
    (congrArg (Pair.scale (clearing side)) (physical_tangent side time).symm)

/-- The source-frame corner's own complete independent comparison excludes zero on its actual whole unit interval. -/
private theorem source_nonzero (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (sourcePrepared side).position 1 time ≠ 0 := by
  have inside := And.intro ((sourcePrepared side).edge_start.trans_le lower)
    (upper.trans_eq (sourcePrepared side).edge_stop.symm)
  have defined : (Corners.curves.get side).denominatorAt time ≠ 0 := by
    intro zero
    exact (by decide : (1 : Canonical) ≠ 0) ((Corners.denominator side time).symm.trans zero)
  have actual := (sourcePrepared side).point_nonzero_of_comparison 1 (Corners.scans.get side) time inside defined
  intro zero
  exact actual (congrArg (fun value : Pair Rational 1 => (⟨value.re, value.im⟩ : Canonical)) zero)

/-- The original two-preparation angular proposition keeps the physical and source-frame corners separate. -/
private def AngularReading (side : Fin 4) (time : Rational) : Prop :=
  Turn.Differential.eta ((physical side).position 1 time) ((physical side).tangent 1 time) =
    Turn.Differential.eta ((sourcePrepared side).position 1 time) ((sourcePrepared side).tangent 1 time)

/-- The genuine full vector and formal derivative products derive equal angular coefficients on both original curves. -/
private theorem angular (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    AngularReading side time := by
  let image : Pair Rational 1 := (physical side).position 1 time
  let imageDerivative : Pair Rational 1 := (physical side).tangent 1 time
  let original : Pair Rational 1 := (sourcePrepared side).position 1 time
  let originalDerivative : Pair Rational 1 := (sourcePrepared side).tangent 1 time
  have imageNonzero : image ≠ 0 := Normalized.Output.raw_nonzero true side time lower upper
  have originalNonzero : original ≠ 0 := source_nonzero side time lower upper
  have factorNonzero : factor side ≠ 0 := Traces.nonzero side 1 (by decide) (by decide)
  have scaleNonzero := (clearing_positive side).ne'
  have radial : Pair.scale (clearing side) imageDerivative + Pair.scale 0 image =
      Pair.scale (clearing side) imageDerivative := by
    apply Pair.ext
    all_goals dsimp only [Pair.scale, Pair.add_re, Pair.add_im]
    all_goals ring1
  have scaled := Turn.Differential.scale_radial (by decide) image imageDerivative imageNonzero
    (clearing side) 0 scaleNonzero
  have scaleReading := (congrArg
    (fun tangent : Pair Rational 1 =>
      Turn.Differential.eta (Pair.scale (clearing side) image) tangent) radial).symm.trans scaled
  have multiplied := Turn.Differential.multiply (by decide) (factor side) original originalDerivative
    factorNonzero originalNonzero
  have transported := congrArg₂ (fun position tangent : Pair Rational 1 => Turn.Differential.eta position tangent)
    (product_position side time).symm (product_tangent side time).symm
  exact scaleReading.symm.trans (transported.trans multiplied)

/-- The original physical and source-frame preparations have the same actual unit-interval angular coefficient. -/
private theorem coefficient (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (physical side).turningCoefficient 1 time = (sourcePrepared side).turningCoefficient 1 time :=
  ((physical side).turningCoefficient_unit 1 time).trans
    ((congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) (angular side time lower upper)).trans
      ((sourcePrepared side).turningCoefficient_unit 1 time).symm)

/-- Admit the same original physical-corner programme on its retained source-frame corner. -/
public theorem program_admitted (side : Fin 4) :
    (PhysicalSources.source true side).program.Admits ((sourcePrepared side).turningCoefficient 1) :=
  (PhysicalSources.Affine.line_admitted side).congr fun time lower upper => coefficient side time lower upper

/-- Read the same signed normalized radial source bank and all its original payloads. -/
public abbrev actual (side : Fin 4) := Corners.sources.get side

/-- Read the same retained normalized curve preparation without rebuilding derivatives. -/
public abbrev prepared (side : Fin 4) := (actual side).prepared

/-- The normalized source scanner retains its original whole unit interval. -/
public theorem interval_unit (side : Fin 4) : (actual side).comparison.interval = ⟨0, 1, by decide⟩ :=
  (Rat.Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    ⟨(actual side).comparison.start_eq.trans (prepared side).edge_start,
      (actual side).comparison.stop_eq.trans (prepared side).edge_stop⟩

/-- Retain the genuine strict leaf floors of each same normalized independent scan once. -/
private def floorLists : VectorData (List Rational) 4 := vectorOfFn fun side =>
  (actual side).comparison.traversal.cover.leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor)

/-- Every retained floor list has its same actual original scan leaves as parents. -/
private theorem floorList_original (side : Fin 4) : floorLists.get side =
    (actual side).comparison.traversal.cover.leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor) :=
  vectorOfFn_apply _ side

/-- Aggregate only the missing genuine positive normalized whole-source floors once. -/
public def floors : VectorData Rational 4 := vectorOfFn fun side =>
  Minimum.positiveMinimum (floorLists.get side)

/-- Each saved floor is the exact positive-minimum procedure on the same retained list. -/
private theorem floor_original (side : Fin 4) : floors.get side =
    Minimum.positiveMinimum (floorLists.get side) := vectorOfFn_apply _ side

/-- The actual strict scan leaves derive positivity of the same cached whole-source floor. -/
private theorem floor_positive (side : Fin 4) : 0 < floors.get side :=
  ((actual side).comparison.traversal.cover.leaves_floor_positive
    (floorLists.get side) (floorList_original side)).trans_eq (floor_original side).symm

/-- The same retained leaf certificates pay the actual normalized whole-source norm bound. -/
private theorem norm_lower (side : Fin 4) (time : Rational)
    (inside : Rat.Interval.Bounds.Contains ⟨0, 1, by decide⟩ time) :
    floors.get side ≤ (Path.value (prepared side).edge 1 time).norm := by
  have contained : (actual side).comparison.interval.Contains time :=
    Eq.ndrec (motive := fun interval : Rat.Interval.Bounds => interval.Contains time) inside
      (interval_unit side).symm
  exact (floor_original side).trans_le ((actual side).comparison.traversal.cover.norm_one_lower
    (floorLists.get side) (floorList_original side) contained)

/-- The exact scalar derivative family retains both original cleared-coordinate polynomial owners. -/
private abbrev PartialBank := VectorData (DensePolynomial Rational) 2

/-- Cache only missing scalar derivative tables once before every programme and request. -/
private def partialRows : VectorData PartialBank 4 := vectorOfFn fun side => (prepared side).edge.derivatives

/-- Each derivative row reads the original formal polynomial procedure on its same retained edge. -/
private theorem partials_original (side : Fin 4) : partialRows.get side = (prepared side).edge.derivatives :=
  vectorOfFn_apply _ side

/-- Bound all four true scalar coordinate/derivative tables on the original whole interval. -/
private def boundRow (side : Fin 4) : VectorData Horner 4 :=
  .cons (Lipschitz.denseHornerSqBounds (prepared side).edge.realPart ⟨0, 1, by decide⟩)
    (.cons (Lipschitz.denseHornerSqBounds (prepared side).edge.imagPart ⟨0, 1, by decide⟩)
      (.cons (Lipschitz.denseHornerSqBounds ((partialRows.get side).get 0) ⟨0, 1, by decide⟩)
        (.cons (Lipschitz.denseHornerSqBounds ((partialRows.get side).get 1) ⟨0, 1, by decide⟩) .nil)))

/-- Retain the missing four-Horner tuples once in the same original corner order. -/
public def boundRows : VectorData (VectorData Horner 4) 4 := vectorOfFn boundRow

/-- Each retained bound tuple is its exact original four-table procedure. -/
private theorem bounds_original (side : Fin 4) : boundRows.get side = boundRow side := vectorOfFn_apply _ side

/-- Construct only the missing normalized whole-source angular quotient from its saved tables. -/
public def rawRows : VectorData RationalPolynomial 4 := vectorOfFn fun side =>
  (prepared side).turningExpression (partialRows.get side) 1

/-- Every actual quotient keeps its full original edge and derivative constructor inputs. -/
private theorem raw_original (side : Fin 4) : rawRows.get side =
    (prepared side).turningExpression (partialRows.get side) 1 := vectorOfFn_apply _ side

/-- The genuine affine-source type retains its actual floor and all four scalar budget indices. -/
public abbrev Source (side : Fin 4) := RefinementProgram.AffineSource (rawRows.get side) ⟨0, 1⟩
  (floors.get side) (((boundRows.get side).get 0).value + ((boundRows.get side).get 1).value)
  ((1 - 0 : Rational) ^ 2 *
    ((((boundRows.get side).get 0).value + ((boundRows.get side).get 1).value) *
      (((boundRows.get side).get 2).value + ((boundRows.get side).get 3).value)))

/-- Build only the missing whole angular programme from those same genuine saved bounds. -/
private def sourceRow (side : Fin 4) : Source side :=
  (prepared side).horner_source ⟨0, 1, by decide⟩ (partialRows.get side)
    ((boundRows.get side).get 0) ((boundRows.get side).get 1)
    ((boundRows.get side).get 2) ((boundRows.get side).get 3)
    (by rewrite [bounds_original]; rfl) (by rewrite [bounds_original]; rfl)
    (by rewrite [bounds_original]; rfl) (by rewrite [bounds_original]; rfl)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (floors.get side) (floor_positive side)
    (norm_lower side) (rawRows.get side) (raw_original side)

/-- Cache each new complete affine source once outside all observations and requests. -/
public def sources : DependentVector Source := .ofFn sourceRow

/-- The same normalized source curve has its genuine unit denominator domain. -/
private theorem defined (side : Fin 4) (time : Rational) : (actual side).curve.denominatorAt time ≠ 0 := by
  have same := (congrArg (fun curve => curve.denominatorAt time) (actual side).curve_original).trans
    (Line.segment_denominator _ _ time)
  intro zero
  exact (by decide : (1 : Canonical) ≠ 0) (same.symm.trans zero)

/-- Derive the actual normalized whole-programme admission from its same retained formal tables and domain. -/
private theorem admitted (side : Fin 4) :
    (sources.get side).program.Admits ((prepared side).turningCoefficient 1) :=
  (prepared side).turningExpression_affineSource_admitted_of_domain
    (positive := natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    (partialRows.get side) (partials_original side) (rawRows.get side) (raw_original side)
    _ _ _ (sources.get side) (fun time _ _ => defined side (0 + (1 - 0) * time))

/-- Materialize only the genuinely missing complete normalized whole-programme observations once. -/
public def observations : DependentVector fun side : Fin 4 =>
    RefinementProgram.Observation (sources.get side).program :=
  .ofFn fun side => RefinementProgram.Observation.prepare (sources.get side).program

/-- Adopt the original physical-corner heads and geometries, deriving only missing controllers once. -/
@[expose] public def originalObservations : DependentVector fun side : Fin 4 =>
    RefinementProgram.Observation (PhysicalSources.source true side).program := .ofFn fun side =>
  let program := (PhysicalSources.source true side).program
  let head := Normalized.Output.physicalHead true side
  let view := Normalized.Output.physicalGeometric true side
  let headOriginal := Normalized.Output.physicalHead_original true side
  let viewOriginal := Normalized.Output.physicalGeometric_original true side
  let compared := Comparison.output_equivalent_geometric_ofObservations program head view headOriginal viewOriginal
  RefinementProgram.Observation.ofCaches program head view headOriginal viewOriginal compared rfl

/-- Read the same whole physical-corner observation without rebuilding its programme, head or geometry. -/
public abbrev originalObservation (side : Fin 4) := originalObservations.get side

/-- Read the same independent raw reference line through its exact original curve equation. -/
private def originalPrepared (side : Fin 4) : CurvePrepared
    (Line.segment (Corners.starts.get side) (Corners.finishes.get side)) 0 1 :=
  (Corners.preparations.get side).cast (Corners.curve_original side)

/-- The true curve-index view admits the same original physical-corner programme without another preparation. -/
private theorem original_admitted (side : Fin 4) : (PhysicalSources.source true side).program.Admits
    ((originalPrepared side).turningCoefficient 1) :=
  (program_admitted side).congr fun time _ _ =>
    CurvePrepared.turningCoefficient_heq (Corners.curve_original side) (Corners.preparations.get side)
      (originalPrepared side) ((Corners.preparations.get side).cast_original _).symm 1 time

/-- Actual scanner sample lengths provide the two missing positive normalization weights once. -/
private def weightRows : VectorData (Rational × Rational) 4 := vectorOfFn fun side =>
  ((Corners.scans.get side).traversal.initial.length⁻¹, (Corners.scans.get side).traversal.terminal.length⁻¹)

/-- Each saved endpoint weight retains its original independent normalized sample parent. -/
private theorem weights_original (side : Fin 4) : weightRows.get side =
    ((Corners.scans.get side).traversal.initial.length⁻¹,
      (Corners.scans.get side).traversal.terminal.length⁻¹) := vectorOfFn_apply _ side

/-- Both genuine endpoint weights are positive by their retained sample certificates. -/
private theorem weights_positive (side : Fin 4) :
    0 < (weightRows.get side).1 ∧ 0 < (weightRows.get side).2 := by
  rewrite [weights_original]
  exact ⟨Field.inv_pos_direct (Corners.scans.get side).traversal.initial.positive,
    Field.inv_pos_direct (Corners.scans.get side).traversal.terminal.positive⟩

/-- The actual normalized endpoints are the same retained raw endpoints with those positive sample weights. -/
private theorem weighted_endpoints (side : Fin 4) :
    Purelib.Geometry.Rational.Polygon.Turning.point (Corners.scans.get side).traversal.initial.direction =
      (⟨(weightRows.get side).1 * (Corners.starts.get side).re,
        (weightRows.get side).1 * (Corners.starts.get side).im⟩ : Canonical) ∧
    Purelib.Geometry.Rational.Polygon.Turning.point (Corners.segments.get side).product =
      (⟨(weightRows.get side).2 * (Corners.finishes.get side).re,
        (weightRows.get side).2 * (Corners.finishes.get side).im⟩ : Canonical) := by
  rewrite [weights_original]
  dsimp only [Corners.segments]
  rewrite [DependentVector.ofFn_get]
  exact Segment.ofNoncollinearComparison_weighted_endpoints (Corners.scans.get side)
    (Corners.starts.get side) (Corners.finishes.get side) (Corners.edge_real side) (Corners.edge_imaginary side)
    (Corners.preparations.get side).edge_start (Corners.preparations.get side).edge_stop (Corners.noncollinear side)

/-- The normalized source curve retains the whole genuinely weighted affine line, not only its endpoints. -/
private theorem weighted_curve (side : Fin 4) : (actual side).curve =
    Line.segment
      (⟨(weightRows.get side).1 * (Corners.starts.get side).re,
        (weightRows.get side).1 * (Corners.starts.get side).im⟩ : Canonical)
      (⟨(weightRows.get side).2 * (Corners.finishes.get side).re,
        (weightRows.get side).2 * (Corners.finishes.get side).im⟩ : Canonical) :=
  (actual side).curve_original.trans
    (congrArg₂ Line.segment (weighted_endpoints side).1 (weighted_endpoints side).2)

/-- Adopt the complete saved normalized preparation under only that true weighted-curve equation. -/
private def weightedPrepared (side : Fin 4) : CurvePrepared
    (Line.segment
      (⟨(weightRows.get side).1 * (Corners.starts.get side).re,
        (weightRows.get side).1 * (Corners.starts.get side).im⟩ : Canonical)
      (⟨(weightRows.get side).2 * (Corners.finishes.get side).re,
        (weightRows.get side).2 * (Corners.finishes.get side).im⟩ : Canonical)) 0 1 :=
  (prepared side).cast (weighted_curve side)

/-- Genuine source admission transports through that same complete retained preparation view. -/
private theorem weighted_admitted (side : Fin 4) : (sources.get side).program.Admits
    ((weightedPrepared side).turningCoefficient 1) :=
  (admitted side).congr fun time _ _ =>
    CurvePrepared.turningCoefficient_heq (weighted_curve side) (prepared side) (weightedPrepared side)
      ((prepared side).cast_original _).symm 1 time

/-- Retain each missing genuine endpoint-weight homography matrix outside all requests. -/
private def matrixRows : VectorData (Matrix Rational) 4 := vectorOfFn fun side =>
  Parameter.endpointWeights (weightRows.get side).1 (weightRows.get side).2

/-- Every retained matrix is the exact original endpoint-weight constructor. -/
private theorem matrix_original (side : Fin 4) : matrixRows.get side =
    Parameter.endpointWeights (weightRows.get side).1 (weightRows.get side).2 := vectorOfFn_apply _ side

/-- Save the genuine positive whole-parameter floor from those same two retained endpoint weights. -/
private def weightFloors : VectorData Rational 4 := vectorOfFn fun side =>
  min (weightRows.get side).1 (weightRows.get side).2

/-- The cached homography denominator floor is the same actual endpoint minimum. -/
private theorem weightFloor_original (side : Fin 4) : weightFloors.get side =
    min (weightRows.get side).1 (weightRows.get side).2 := vectorOfFn_apply _ side

/-- Compute only the missing genuine tangent and remainder bounds on each same retained matrix/floor. -/
private def budgetRows : VectorData (Rational × Rational) 4 := vectorOfFn fun side =>
  let matrix := matrixRows.get side
  let floor := weightFloors.get side
  (matrix.determinant ^ 2 / floor ^ 4, (matrix.determinant * matrix.c) ^ 2 / floor ^ 6)

/-- Both saved payments retain the exact original scalar expressions and their genuine parents. -/
private theorem budget_original (side : Fin 4) :
    (budgetRows.get side).1 = (matrixRows.get side).determinant ^ 2 / (weightFloors.get side) ^ 4 ∧
    (budgetRows.get side).2 =
      ((matrixRows.get side).determinant * (matrixRows.get side).c) ^ 2 / (weightFloors.get side) ^ 6 := by
  have same := vectorOfFn_apply (fun side : Fin 4 =>
    let matrix := matrixRows.get side
    let floor := weightFloors.get side
    (matrix.determinant ^ 2 / floor ^ 4, (matrix.determinant * matrix.c) ^ 2 / floor ^ 6)) side
  exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩

/-- Genuine whole source-frame corner clearance stays attached to the same preparation view. -/
private theorem original_nonzero (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (originalPrepared side).position 1 time ≠ 0 := by
  intro zero
  exact source_nonzero side time lower upper
    (((sourcePrepared side).cast_position (Corners.curve_original side) 1 time).symm.trans zero)

/-- Genuine finite endpoint weighting compares the SAME saved physical-corner and normalized whole observations. -/
private def compared (side : Fin 4) : NamedEquivalent
    (originalObservation side).output.name (observations.get side).output.name :=
  Line.weighted_output_equivalent_ofObservations (Corners.starts.get side) (Corners.finishes.get side)
    (weightRows.get side).1 (weightRows.get side).2 (originalPrepared side) (weightedPrepared side)
    (matrixRows.get side) (matrix_original side) (by decide)
    (weights_positive side).1 (weights_positive side).2
    (weightFloors.get side) (budgetRows.get side).1 (budgetRows.get side).2
    (weightFloor_original side) (budget_original side).1 (budget_original side).2
    (PhysicalSources.source true side).program (sources.get side).program
    (original_admitted side) (weighted_admitted side) (original_nonzero side)
    (originalObservation side).output (observations.get side).output
    (originalObservation side).geometric (observations.get side).geometric
    (originalObservation side).output_original (observations.get side).output_original
    (originalObservation side).geometric_original (observations.get side).geometric_original

/-- Keep the same complete normalized observation beside its once-completed weighted controller. -/
private def comparisons : DependentVector fun side : Fin 4 =>
    RefinementProgram.Observation (sources.get side).program ×
      NamedEquivalent (originalObservation side).output.name (observations.get side).output.name :=
  .ofFn fun side => (observations.get side, compared side)

/-- The retained comparison row preserves that very original complete normalized observation. -/
private theorem comparison_observation (side : Fin 4) :
    (comparisons.get side).1 = observations.get side := by
  dsimp only [comparisons]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Read the completed genuine physical-corner-to-normalized whole-output comparison without rebuilding any cache. -/
public def whole_meaning (side : Fin 4) : NamedEquivalent
    (originalObservation side).output.name (observations.get side).output.name := (comparisons.get side).2

/-- Read the same completed fourteen-table radial observation and its saved folds. -/
public abbrev observed (side : Fin 4) := Corners.radialObservations side

/-- Its sole whole-curve row is the same original supplied normalized source curve. -/
private theorem observed_curve (side : Fin 4) : (observed side).chords.curves 0 = (actual side).curve := by
  have clause {base : Direction (1 : Rational)} {lift : Lifted (1 : Rational)}
      (segment : Segment base lift) (source : Segment.Sources segment) :
      Realization.Sources.curve
        (@Realization.cons (1 : Rational) Unit (by decide) (fun _ => lift) base () []
          segment (.nil segment.product))
          (show Realization.Sources (@Realization.cons (1 : Rational) Unit (by decide) (fun _ => lift)
            base () [] segment (.nil segment.product)) from by
            dsimp only [Realization.Sources]
            exact ⟨source, PUnit.unit⟩) (0 : Fin 1) = source.curve := rfl
  exact ((observed side).chords.curves_eq 0).trans (clause (Corners.segments.get side) (actual side))

/-- The sole table preparation is the complete same supplied preparation under erased curve transport. -/
private theorem observed_prepared (side : Fin 4) : HEq ((observed side).chords.whole.get 0) (prepared side) := by
  have clause {base : Direction (1 : Rational)} {lift : Lifted (1 : Rational)}
      (segment : Segment base lift) (source : Segment.Sources segment) :
      HEq (Realization.Sources.prepared
        (@Realization.cons (1 : Rational) Unit (by decide) (fun _ => lift) base () []
          segment (.nil segment.product))
          (show Realization.Sources (@Realization.cons (1 : Rational) Unit (by decide) (fun _ => lift)
            base () [] segment (.nil segment.product)) from by
            dsimp only [Realization.Sources]
            exact ⟨source, PUnit.unit⟩) (0 : Fin 1)) source.prepared := HEq.rfl
  exact (heq_of_eq ((observed side).chords.whole_eq 0)).trans
    ((CurvePrepared.cast_original _ _).trans (clause (Corners.segments.get side) (actual side)))

/-- Actual source admission concerns that same retained table preparation, not another curve factory. -/
private theorem observed_admitted (side : Fin 4) : (sources.get side).program.Admits
    (((observed side).chords.whole.get 0).turningCoefficient 1) :=
  (admitted side).congr fun time _ _ =>
    (CurvePrepared.turningCoefficient_heq (observed_curve side) ((observed side).chords.whole.get 0)
      (prepared side) (observed_prepared side) 1 time).symm

/-- Only the missing one-row programme spine is built from the same already-retained cell programmes. -/
private def rowWords : VectorData (List RefinementProgram) 4 := vectorOfFn fun side =>
  List.ofFn ((observed side).programRows.programs.get 0)

/-- The row word retains the same actual cell programmes in original bounded order. -/
private theorem rowWord_original (side : Fin 4) : rowWords.get side =
    List.ofFn ((observed side).programRows.programs.get 0) := vectorOfFn_apply _ side

/-- The exact original radial cell-occurrence type retains the sole row and its genuine cell indices. -/
private abbrev Cell (side : Fin 4) := (entry : Fin 1) × Fin ((observed side).chords.partitions.get entry).count

/-- The original one-segment realization has exactly its sole bounded row occurrence. -/
private theorem positions (side : Fin 4) : (Corners.original side).positions = [0] :=
  (Corners.original side).positions_eq.trans rfl

/-- The same complete original radial word is exactly the retained sole row's cell word. -/
private theorem cell_word (side : Fin 4) :
    (observed side).summary.occurrences.map (fun cell => ((observed side).programRows.programs.get cell.1) cell.2) =
      rowWords.get side := by
  let rows (entry : Fin 1) : List (Cell side) := List.ofFn fun cell => ⟨entry, cell⟩
  let program (cell : Cell side) := ((observed side).programRows.programs.get cell.1) cell.2
  have cells : (observed side).summary.occurrences = (Corners.original side).positions.flatMap rows :=
    (observed side).summary.occurrences_eq.trans
      (Primitive.wordCells_eq (observed side).chords.partitions (Corners.original side).positions)
  have single {Item : Type} (row : Fin 1 → List Item) : ([0] : List (Fin 1)).flatMap row = row 0 := by
    change row 0 ++ [] = row 0
    exact List.append_nil _
  have ordered : (observed side).summary.occurrences = rows 0 := cells.trans
    ((congrArg (fun word : List (Fin 1) => word.flatMap rows) (positions side)).trans (single rows))
  exact (congrArg (List.map program) ordered).trans
    (Purelib.Data.List.OfFn.Basic.map_ofFn.trans (rowWord_original side).symm)

/-- The supplied whole radial output is that same row's actual programme fold. -/
private theorem radial_output_original (side : Fin 4) : (observed side).summary.folds.1 =
    RefinementProgram.outputSum (rowWords.get side) :=
  (observed side).summary.folds_output.trans
    (congrArg RefinementProgram.outputSum (cell_word side))

/-- The supplied whole radial geometry is the same row's actual geometric fold. -/
private theorem radial_geometric_original (side : Fin 4) : (observed side).summary.folds.2 =
    RefinementProgram.geometricSum (rowWords.get side) :=
  (observed side).summary.folds_geometric.trans
    (congrArg RefinementProgram.geometricSum (cell_word side))

/-- The genuine original partition telescope compares both supplied complete whole/radial observations. -/
private def rowCompared (side : Fin 4) : NamedEquivalent
    (observations.get side).output.name (observed side).summary.folds.1.name :=
  ((observed side).chords.whole.get 0).partition_output_equivalent_ofObservations 1
    ((observed side).chords.partitions.get 0)
    (Line.Radial.cellAt ((observed side).chords.partitions.get 0)) (fun _ => rfl)
    ((observed side).programRows.physical.get 0) (sources.get side).program (observed_admitted side)
    ((observed side).programRows.programs.get 0) (fun cell => (observed side).admitted 0 cell)
    (rowWords.get side) (rowWord_original side) ((observed side).programRows.heads.get 0)
    (fun cell => (observed side).heads_original 0 cell)
    (observations.get side).output (observed side).summary.folds.1
    (observations.get side).output_original (radial_output_original side)
    (observations.get side).geometric (observed side).summary.folds.2
    (observations.get side).geometric_original (radial_geometric_original side)

/-- Cache the same supplied target folds beside their once-completed partition controller. -/
public def rowComparisons : DependentVector fun side : Fin 4 =>
    (CoherentNamed ×
      Geometric.GeometricApproximation) ×
      NamedEquivalent (observations.get side).output.name (observed side).summary.folds.1.name :=
  .ofFn fun side => ((observed side).summary.folds, rowCompared side)

/-- The physical-corner canonical reading retains both original adjacent side anchors and its own corner count. -/
public abbrev SourceReading (side : Fin 4) := Endpoint.Reading (Normalized.Output.physicalHead true side)
    (Scans.lastAnchor side).fold.1 (Scans.firstAnchors.get (Sewing.following.get side)).fold.1
    Anchors.canonicalFolds.1 (Corners.scans.get side).traversal.crossings

/-- The supplied original observation head remains the same already retained physical-corner head. -/
public theorem original_observation_head (side : Fin 4) :
    (originalObservation side).output = Normalized.Output.physicalHead true side :=
  (originalObservation side).output_original.trans (Normalized.Output.physicalHead_original true side).symm

/-- Complete the genuine physical-corner canonical reading once beside the same full original observation. -/
@[expose] public def sourceReadings : DependentVector fun side : Fin 4 =>
    RefinementProgram.Observation (PhysicalSources.source true side).program × SourceReading side := .ofFn fun side =>
  let actual := originalObservation side
  let reading := (whole_meaning side).trans ((rowComparisons.get side).2.trans (Corners.radial_reading side))
  let withOutput := Eq.ndrec (motive := fun output : CoherentNamed => Endpoint.Reading output
      (Corners.firstAnchors.get side).fold.1 (Corners.lastAnchors.get side).fold.1
      Anchors.canonicalFolds.1 (Corners.scans.get side).traversal.crossings)
    reading (original_observation_head side)
  let withFirst := Eq.ndrec (motive := fun first : CoherentNamed =>
      Endpoint.Reading (Normalized.Output.physicalHead true side) first (Corners.lastAnchors.get side).fold.1
        Anchors.canonicalFolds.1 (Corners.scans.get side).traversal.crossings)
    withOutput (congrArg Prod.fst (Corners.first_fold side))
  let result : SourceReading side := Eq.ndrec (motive := fun last : CoherentNamed =>
      Endpoint.Reading (Normalized.Output.physicalHead true side) (Scans.lastAnchor side).fold.1 last
        Anchors.canonicalFolds.1 (Corners.scans.get side).traversal.crossings)
    withFirst (congrArg Prod.fst (Corners.last_fold side))
  (actual, result)

/-- The completed corner result retains the same entire original programme observation payload. -/
private theorem source_observation_original (side : Fin 4) :
    (sourceReadings.get side).1 = originalObservation side := by
  dsimp only [sourceReadings]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Read only the completed physical-corner two-anchor period controller without any programme or fold factory. -/
@[expose] public def source_reading (side : Fin 4) : SourceReading side := (sourceReadings.get side).2

end Jacobian.Boundary.PhysicalSources.Relative.Corners.Output

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
