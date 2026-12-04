module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.ConnectorSources

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Corner
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCornersOutput

import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.RationalFunctions.Curve.Basic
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
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
public import Purelib.Data.Gaussian.Basic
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
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational (Box)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian
namespace Physical

/-- The first three physical triangle occurrences retain the original side0, corner0 and side1 programme owners. -/
@[expose] public def programs : VectorData RefinementProgram 3 :=
  .cons (PhysicalSources.source false 0).program (.cons (PhysicalSources.source true 0).program
    (.cons (PhysicalSources.source false 1).program .nil))

/-- Adopt the three complete existing physical observations in original triangle occurrence order.

The actual old programmes, heads, geometric streams, completed
controllers and their factory certificates remain the same values. This
prefix covers only occurrences zero through two; the diagonal side and
two remaining corners require genuinely missing source data separately.
-/
@[expose] public def observations : DependentVector fun index : Fin 3 => (programs.get index).Observation :=
  .cons (PhysicalSources.Relative.physicalObservations.get 0)
    (.cons (PhysicalSources.Relative.Corners.Output.originalObservation 0)
      (.cons (PhysicalSources.Relative.physicalObservations.get 1) .nil))

/-- The complete first source observation is the actual old side0 cache, including its saved controller. -/
private theorem first_original : HEq (observations.get 0)
    (PhysicalSources.Relative.physicalObservations.get 0) := by rfl

/-- The complete second source observation is the actual old corner0 cache, with its original programme index. -/
private theorem corner_original : HEq (observations.get 1)
    (PhysicalSources.Relative.Corners.Output.originalObservation 0) := by rfl

/-- The complete third source observation is the actual old side1 cache and every same retained field. -/
private theorem second_original : HEq (observations.get 2)
    (PhysicalSources.Relative.physicalObservations.get 1) := by rfl

section CompleteBoundary

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Topology.Surface.Triangulation (Corner)

/-- The exact same-field prepared/filling parent used by the original side occurrence. -/
private def SideBoundary {first last : Canonical} {vector : Point Rational}
    (field : Grid.Jacobian.Contraction slopeExpressions (⟨0, 0⟩ : Canonical) first last vector)
    (lower : Rational) : Type _ :=
  (prepared : {actual : Grid.Prepared Box.unit (field.coordinates 0) (field.coordinates 1)
    field.horizontalBounds field.verticalBounds lower // Grid.CanonicalVertices actual}) ×
  Grid.FilledBoundary prepared.val Normalization.unit_proper prepared.property

/-- Reindexing a supplied same-field preparation leaves its complete original polynomial edge unchanged. -/
private theorem side_boundary_edge {first last : Canonical} {vector : Point Rational}
    {field newField : Grid.Jacobian.Contraction slopeExpressions (⟨0, 0⟩ : Canonical) first last vector}
    (lower : Rational) (same : newField = field) (actual : SideBoundary field lower) (boundary : Fin 4) :
    (Eq.mpr (congrArg (fun selected => SideBoundary selected lower) same) actual).2.whole.edges boundary =
      actual.2.whole.edges boundary := by
  cases same
  rfl

/-- The genuine first entry's proof-only field cast retains the complete old physical edge. -/
private theorem firstEntry_edge (boundary : Fin 4) :
    firstEntry.2.whole.edges boundary = first.2.2.whole.edges boundary := by
  dsimp only [firstEntry]
  exact side_boundary_edge _ first_field first.2 boundary

/-- The retained second entry's proof-only field cast keeps its same whole polynomial edge. -/
private theorem secondEntry_edge (boundary : Fin 4) :
    secondEntry.2.whole.edges boundary = second.2.2.whole.edges boundary := by
  dsimp only [secondEntry]
  exact side_boundary_edge _ second_field second.2 boundary

/-- The exact same-field prepared/filling parent used by the original exterior occurrence. -/
private def CornerBoundary {vertex : Canonical} {left right : Point Rational}
    (field : Grid.Jacobian.Corner slopeExpressions (⟨0, 0⟩ : Canonical) vertex left right)
    (lower : Rational) : Type _ :=
  (prepared : {actual : Grid.Prepared Box.unit (field.coordinates 0) (field.coordinates 1)
    field.horizontalBounds field.verticalBounds lower // Grid.CanonicalVertices actual}) ×
  Grid.FilledBoundary prepared.val Normalization.unit_proper prepared.property

/-- Reindexing a supplied exterior preparation preserves its complete original polynomial edge. -/
private theorem corner_boundary_edge {vertex : Canonical} {left right : Point Rational}
    {field newField : Grid.Jacobian.Corner slopeExpressions (⟨0, 0⟩ : Canonical) vertex left right}
    (lower : Rational) (same : newField = field) (actual : CornerBoundary field lower) (boundary : Fin 4) :
    (Eq.mpr (congrArg (fun selected => CornerBoundary selected lower) same) actual).2.whole.edges boundary =
      actual.2.whole.edges boundary := by
  cases same
  rfl

/-- The original exterior entry's field cast retains its same whole polynomial edge. -/
private theorem cornerEntry_edge (boundary : Fin 4) :
    cornerEntry.2.whole.edges boundary = corner.2.2.whole.edges boundary := by
  dsimp only [cornerEntry]
  exact corner_boundary_edge _ corner_field corner.2 boundary

/-- Geometric side reindexing preserves every original whole polynomial edge in the supplied cache. -/
private theorem sideView_edge {first last newFirst newLast : Canonical} {vector newVector : Point Rational}
    {lower newLower : Rational} (actual : SideCaches first last vector lower)
    (firstSame : newFirst = first) (lastSame : newLast = last) (vectorSame : newVector = vector)
    (floorSame : newLower = lower) (boundary : Fin 4) :
    (sideView actual firstSame lastSame vectorSame floorSame).2.2.whole.edges boundary =
      actual.2.2.whole.edges boundary := by
  cases firstSame
  cases lastSame
  cases vectorSame
  cases floorSame
  rfl

/-- Geometric corner reindexing preserves every original whole polynomial edge in the supplied cache. -/
private theorem cornerView_edge {vertex newVertex : Canonical} {left right newLeft newRight : Point Rational}
    {lower newLower : Rational} (actual : CornerCaches vertex left right lower)
    (vertexSame : newVertex = vertex) (leftSame : newLeft = left) (rightSame : newRight = right)
    (floorSame : newLower = lower) (boundary : Fin 4) :
    (cornerView actual vertexSame leftSame rightSame floorSame).2.2.whole.edges boundary =
      actual.2.2.whole.edges boundary := by
  cases vertexSame
  cases leftSame
  cases rightSame
  cases floorSame
  rfl

/-- The first actual triangle whole edge is the identical retained physical source operand. -/
public theorem first_edge : (whole.get 0).edges 1 = PhysicalSources.edge false 0 := by
  have selected := congrArg (fun entry => entry.2.whole.edges 1) actual_first
  have reindexed := sideView_edge firstOriginal point_zero
    ((congrArg (JacobianTriangle.point (inputs := reference.inputs) 1)
      (show Corner.nextPosition (0 : Fin 3) = 1 by decide)).trans point_one) ray_zero first_floor 1
  exact (congrArg (fun actual => actual.edges 1) (retained_whole 0)).trans
    (selected.trans ((firstEntry_edge 1).trans reindexed))

/-- The actual first triangle exterior edge retains its identical original physical source operand. -/
public theorem corner_edge : (whole.get 1).edges 1 = PhysicalSources.edge true 0 := by
  have selected := congrArg (fun entry => entry.2.whole.edges 1) actual_corner
  have reindexed : corner.2.2.whole.edges 1 = cornerOriginal.2.2.whole.edges 1 := by
    dsimp only [corner]
    exact cornerView_edge cornerOriginal
      ((congrArg (JacobianTriangle.point (inputs := reference.inputs) 1)
        (show Corner.nextPosition (0 : Fin 3) = 1 by decide)).trans point_one) ray_zero
      ((congrArg (JacobianTriangle.ray (realization := reference.realization) 1)
        (show Corner.nextPosition (0 : Fin 3) = 1 by decide)).trans ray_one) (by
          rewrite [show Corner.nextPosition (0 : Fin 3) = 1 by decide]
          exact exterior_floor) 1
  exact (congrArg (fun actual => actual.edges 1) (retained_whole 1)).trans
    (selected.trans ((cornerEntry_edge 1).trans reindexed))

/-- The second actual triangle side keeps the same independently retained physical source edge. -/
public theorem second_edge : (whole.get 2).edges 1 = PhysicalSources.edge false 1 := by
  have selected := congrArg (fun entry => entry.2.whole.edges 1) actual_second
  have reindexed := sideView_edge secondOriginal (point_one.trans (by apply Canonical.ext <;> decide))
    ((congrArg (JacobianTriangle.point (inputs := reference.inputs) 1)
      (show Corner.nextPosition (1 : Fin 3) = 2 by decide)).trans point_two) ray_one second_floor 1
  exact (congrArg (fun actual => actual.edges 1) (retained_whole 2)).trans
    (selected.trans ((secondEntry_edge 1).trans reindexed))

namespace Missing

/-- The three genuinely absent physical source entries retain their original triangle boundary occurrence codes. -/
@[expose] public def codes : VectorData (Fin 6) 3 := .cons 3 (.cons 4 (.cons 5 .nil))

/-- Each missing source uses its exact retained triangle whole physical edge, without a replacement scan. -/
@[expose] public def edges : VectorData PolynomialEdge 3 :=
  vectorOfFn fun index => (whole.get (codes.get index)).edges 1

/-- Every selected missing physical edge is the complete original whole-side operand. -/
public theorem edge_original (index : Fin 3) :
    edges.get index = (whole.get (codes.get index)).edges 1 :=
  vectorOfFn_apply _ index

/-- The source floors retain the original occurrence's true side-ray or affine-ray image payment. -/
@[expose] public def floors : VectorData Rational 3 :=
  vectorOfFn fun index =>
    JacobianTriangle.floor (realization := reference.realization) 1 1 4 Jacobian.ceiling (codes.get index)

/-- The selected source floor reads the same actual retained original triangle occurrence. -/
private theorem floor_original (index : Fin 3) : floors.get index =
    JacobianTriangle.floor (realization := reference.realization) 1 1 4 Jacobian.ceiling (codes.get index) :=
  vectorOfFn_apply _ index

/-- Original ray independence and positive denominator/Jacobian bounds derive every missing source's strict floor. -/
public theorem floor_positive (index : Fin 3) : 0 < floors.get index := by
  rewrite [floor_original]
  exact JacobianTriangle.floor_positive (realization := reference.realization) 1 1 4 Jacobian.ceiling
    (by decide) (by decide) Jacobian.ceiling_positive (codes.get index)

/-- The actual triangle fields and their retained denominators bound each same whole physical source edge. -/
private theorem norm_original (index : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    floors.get index ≤ (Path.value (edges.get index) (1 : Rational) time).norm := by
  rewrite [edge_original, floor_original]
  exact ConnectorSources.whole_norm_lower (whole.get (codes.get index)) 1 _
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

/-- The new source preparation reads the same complete original physical occurrence value. -/
private theorem value (index : Fin 3) (time : Rational) :
    Path.value (preparations.get index).edge (1 : Rational) time = Path.value (edges.get index) 1 time := by
  have original := CurvePrepared.polynomialCurve_value (edges.get index)
    ((preparations.get index).cast (curve_original index)) 1 time
  rewrite [CurvePrepared.cast_edge] at original
  exact original

/-- The new source position retains the same original whole physical occurrence. -/
public theorem position (index : Fin 3) (time : Rational) :
    (preparations.get index).position (1 : Rational) time = Path.value (edges.get index) 1 time := by
  have original := CurvePrepared.polynomialCurve_position (edges.get index)
    ((preparations.get index).cast (curve_original index)) 1 time
  rewrite [CurvePrepared.cast_position] at original
  exact original

/-- Each source preparation retains the same original normalized formal derivatives. -/
public theorem derivatives (index : Fin 3) :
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
    (inside : Purelib.Data.Rat.Interval.Bounds.Contains ⟨0, 1, by decide⟩ time) :
    floors.get index ≤ (Path.value (preparations.get index).edge 1 time).norm := by
  rewrite [value]
  exact norm_original index time inside.1 inside.2

/-- Construct only the four required coordinate/derivative Horner bounds for one missing physical occurrence source. -/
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

/-- The actual new programme admits the genuine original prepared physical occurrence angular coefficient. -/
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

/-- Each original physical occurrence keeps both actual unit endpoint parameters. -/
public theorem edge_unit (index : Fin 3) : (edges.get index).start = 0 ∧ (edges.get index).stop = 1 := by
  rewrite [edge_original]
  exact (whole.get (codes.get index)).unit 1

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

/-- The same retained physical occurrence programme admits its original polynomial angular coefficient. -/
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

end Missing

namespace Perimeter

/-- The six actual physical source programmes keep the original alternating triangle occurrence order.

The existing first side, first corner and second side retain their
original programme values. Only the final corner, diagonal and corner
entries select the three genuinely missing source caches.
-/
@[expose] public def programs : VectorData RefinementProgram 6 :=
  .cons (Physical.programs.get 0) (.cons (Physical.programs.get 1) (.cons (Physical.programs.get 2)
    (.cons (Missing.sources.get 0).program (.cons (Missing.sources.get 1).program
      (.cons (Missing.sources.get 2).program .nil)))))

/-- Adopt all six completed source observations without replaying any programme, head or controller factory. -/
@[expose] public def observations : DependentVector fun index : Fin 6 => (programs.get index).Observation :=
  .cons (Physical.observations.get 0) (.cons (Physical.observations.get 1) (.cons (Physical.observations.get 2)
    (.cons (Missing.observations.get 0) (.cons (Missing.observations.get 1)
      (.cons (Missing.observations.get 2) .nil)))))

/-- The complete first occurrence is the identical original side source programme and whole observation. -/
private theorem first_original : programs.get 0 = (PhysicalSources.source false 0).program ∧
    HEq (observations.get 0) (PhysicalSources.Relative.physicalObservations.get 0) := by
  exact ⟨rfl, Physical.first_original⟩

/-- The complete first exterior occurrence retains its identical original programme and saved observation. -/
private theorem corner_original : programs.get 1 = (PhysicalSources.source true 0).program ∧
    HEq (observations.get 1) (PhysicalSources.Relative.Corners.Output.originalObservation 0) := by
  exact ⟨rfl, Physical.corner_original⟩

/-- The complete second side occurrence retains its independently saved programme, head, geometry and controller. -/
private theorem second_original : programs.get 2 = (PhysicalSources.source false 1).program ∧
    HEq (observations.get 2) (PhysicalSources.Relative.physicalObservations.get 1) := by
  exact ⟨rfl, Physical.second_original⟩

/-- The missing corner at position one keeps its original triangle occurrence code and complete source observation. -/
private theorem corner_one_original : Missing.codes.get 0 = (3 : Fin 6) ∧
    programs.get 3 = (Missing.sources.get 0).program ∧ HEq (observations.get 3) (Missing.observations.get 0) := by
  exact ⟨rfl, rfl, HEq.rfl⟩

/-- The true diagonal keeps its original side-position occurrence code and complete new source observation. -/
private theorem diagonal_original : Missing.codes.get 1 = (4 : Fin 6) ∧
    programs.get 4 = (Missing.sources.get 1).program ∧ HEq (observations.get 4) (Missing.observations.get 1) := by
  exact ⟨rfl, rfl, HEq.rfl⟩

/-- The final exterior corner keeps its original position code and complete newly required source observation. -/
private theorem corner_two_original : Missing.codes.get 2 = (5 : Fin 6) ∧
    programs.get 5 = (Missing.sources.get 2).program ∧ HEq (observations.get 5) (Missing.observations.get 2) := by
  exact ⟨rfl, rfl, HEq.rfl⟩

/-- Every actual ordered boundary programme admits the angular differential of its same retained whole physical edge.

The original first three admissions are transported only through exact
whole-edge cache identity. The remaining three use their true retained
image floors and coordinate derivative caches. No total turn, period or
frame/Trace calibration is assumed.
-/
public theorem admitted (index : Fin 6) : (programs.get index).Admits
    (fun time => (⟨Path.turning ((whole.get index).edges 1)
      ((whole.get index).edges 1).derivatives 1 time, 0⟩ : Canonical)) := by
  refine Fin.cases ?_ (fun second => Fin.cases ?_ (fun third => Fin.cases ?_
    (fun fourth => Fin.cases ?_ (fun fifth => Fin.cases ?_
      (fun sixth => Fin.cases ?_ (fun empty => Fin.elim0 empty) sixth) fifth) fourth) third) second) index
  · exact (PhysicalSources.original_admitted false 0).congr fun time _ _ =>
      congrArg (fun edge : PolynomialEdge => (⟨Path.turning edge edge.derivatives 1 time, 0⟩ : Canonical))
        Physical.first_edge.symm
  · exact (PhysicalSources.original_admitted true 0).congr fun time _ _ =>
      congrArg (fun edge : PolynomialEdge => (⟨Path.turning edge edge.derivatives 1 time, 0⟩ : Canonical))
        Physical.corner_edge.symm
  · exact (PhysicalSources.original_admitted false 1).congr fun time _ _ =>
      congrArg (fun edge : PolynomialEdge => (⟨Path.turning edge edge.derivatives 1 time, 0⟩ : Canonical))
        Physical.second_edge.symm
  · exact (Missing.original_admitted 0).congr fun time _ _ =>
      congrArg (fun edge : PolynomialEdge => (⟨Path.turning edge edge.derivatives 1 time, 0⟩ : Canonical))
        (Missing.edge_original 0)
  · exact (Missing.original_admitted 1).congr fun time _ _ =>
      congrArg (fun edge : PolynomialEdge => (⟨Path.turning edge edge.derivatives 1 time, 0⟩ : Canonical))
        (Missing.edge_original 1)
  · exact (Missing.original_admitted 2).congr fun time _ _ =>
      congrArg (fun edge : PolynomialEdge => (⟨Path.turning edge edge.derivatives 1 time, 0⟩ : Canonical))
        (Missing.edge_original 2)

end Perimeter

end CompleteBoundary

end Physical

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
