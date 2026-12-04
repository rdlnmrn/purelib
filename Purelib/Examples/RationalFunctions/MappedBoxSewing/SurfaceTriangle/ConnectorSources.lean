module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Tangent
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Corner
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core

import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rational.Affine
import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Polynomial.Dense.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Geometry.Rational.Plane.Turn.Path
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Preparation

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

/-- The same original whole-side scan certifies the actual position throughout its unit interval. -/
public theorem whole_nonzero {horizontal vertical : Sparse Rational 2}
    (actual : Grid.WholeSides horizontal vertical Box.unit) (boundary : Fin 4)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value (actual.edges boundary) (1 : Rational) time ≠ 0 := by
  have inside : (actual.edges boundary).start ≤ time ∧ time ≤ (actual.edges boundary).stop := by
    rewrite [(actual.unit boundary).1, (actual.unit boundary).2]
    exact ⟨lower, upper⟩
  have original := (actual.comparisons.get boundary).eval_ne_zero inside
  intro zero
  cases original with
  | inl real => exact real (congrArg Pair.re zero)
  | inr imaginary => exact imaginary (congrArg Pair.im zero)

/-- The first original triangle side/corner connector has its genuine negative reflected angular coefficient.

The exact side and corner are the same retained entries adopted by the
six-occurrence triangle. Their original whole scans exclude zero; no new
path, derivative cache, scan, frame or source observation is constructed.
-/
private theorem first_leaving_coefficient (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.turning ((cornerWhole.get 0).edges 0) ((cornerWhole.get 0).edges 0).derivatives 1 time =
      -Path.turning ((sideWhole.get 0).edges 2) ((sideWhole.get 0).edges 2).derivatives 1 (1 - time) := by
  apply (Jacobian.Corner.fields.get 0).leaving_turning (Jacobian.contractions.get 0) rfl
    ((cornerWhole.get 0).original 0) ((sideWhole.get 0).original 2)
    ((cornerWhole.get 0).edges 0).derivatives ((sideWhole.get 0).edges 2).derivatives rfl rfl (by decide)
  · intro point pointLower pointUpper
    exact (Jacobian.bounds _ (Box.contains_line (by decide : Box.unit.Contains (⟨0, 0⟩ : Canonical))
      (by decide : Box.unit.Contains (finishes.get 0)) ⟨pointLower, pointUpper⟩)).1
  · exact lower
  · exact upper
  · exact whole_nonzero (cornerWhole.get 0) 0 time lower upper
  · exact whole_nonzero (sideWhole.get 0) 2 (1 - time)
      (Arithmetic.sub_nonneg_direct upper)
      ((Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by decide))

/-- The next original triangle side is joined by the same first corner's actual reflected incoming coefficient.

The saved second side and complete first corner retain the original
nominal parents and independent scans. Both clearing-square factors and
the true reversed derivative sign come from the shared Corner law.
-/
private theorem first_entering_coefficient (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.turning ((sideWhole.get 1).edges 0) ((sideWhole.get 1).edges 0).derivatives 1 time =
      -Path.turning ((cornerWhole.get 0).edges 2) ((cornerWhole.get 0).edges 2).derivatives 1 (1 - time) := by
  apply (Jacobian.Corner.fields.get 0).entering_turning (Tangent.contractions.get 1) (by
      apply Canonical.ext <;> decide)
    ((cornerWhole.get 0).original 2) ((sideWhole.get 1).original 0)
    ((cornerWhole.get 0).edges 2).derivatives ((sideWhole.get 1).edges 0).derivatives rfl rfl (by decide)
  · intro point pointLower pointUpper
    exact (Jacobian.bounds _ (Box.contains_line (by decide : Box.unit.Contains (⟨0, 0⟩ : Canonical))
      (by decide : Box.unit.Contains (finishes.get 0)) ⟨pointLower, pointUpper⟩)).1
  · exact lower
  · exact upper
  · exact whole_nonzero (sideWhole.get 1) 0 time lower upper
  · exact whole_nonzero (cornerWhole.get 0) 2 (1 - time)
      (Arithmetic.sub_nonneg_direct upper)
      ((Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by decide))

namespace ConnectorSources

/-- A whole original grid side inherits the same actual retained uniform image floor. -/
public theorem whole_norm_lower {horizontal vertical : Sparse Rational 2}
    (actual : Grid.WholeSides horizontal vertical Box.unit) (boundary : Fin 4) (floor : Rational)
    (uniform : Grid.ImageFloor horizontal vertical Box.unit floor)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    floor ≤ (Path.value (actual.edges boundary) (1 : Rational) time).norm := by
  let point := Affine.line (Grid.WholeSides.start Box.unit boundary)
    (Grid.WholeSides.finish Box.unit boundary - Grid.WholeSides.start Box.unit boundary) time
  have contained : Box.unit.Contains point :=
    Box.contains_line (Grid.WholeSides.start_inside Box.unit boundary)
      (Grid.WholeSides.finish_inside Box.unit boundary) ⟨lower, upper⟩
  have bound := uniform point contained
  rewrite [actual.value boundary time]
  exact bound.trans_eq (by change _ = _ * _ + 1 * _ * _; ring1)

/-- The four source entries retain the exact original top/bottom connector edges in paired chronological order. -/
private def edges : VectorData PolynomialEdge 4 :=
  .cons ((sideWhole.get 0).edges 2) (.cons ((cornerWhole.get 0).edges 0)
    (.cons ((cornerWhole.get 0).edges 2) (.cons ((sideWhole.get 1).edges 0) .nil)))

/-- The source entry floors are the same actual side/corner grid readings. -/
private def floors : VectorData Rational 4 :=
  .cons Jacobian.floor (.cons (Jacobian.Corner.floor 0) (.cons (Jacobian.Corner.floor 0)
    (.cons Jacobian.floor .nil)))

/-- Every displayed original grid floor is strictly positive. -/
private theorem floor_positive (index : Fin 4) : 0 < floors.get index := by
  refine Fin.cases Jacobian.floor_positive (fun rest => Fin.cases (corner_floor_positive 0)
    (fun last => Fin.cases (corner_floor_positive 0)
      (fun final => Fin.cases Jacobian.floor_positive (fun empty => Fin.elim0 empty) final) last) rest) index

/-- The same actual whole-grid geometry bounds all four original connector norms. -/
private theorem norm_original (index : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    floors.get index ≤ (Path.value (edges.get index) (1 : Rational) time).norm := by
  refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun last => Fin.cases ?_
    (fun final => Fin.cases ?_ (fun empty => Fin.elim0 empty) final) last) rest) index
  · exact whole_norm_lower (sideWhole.get 0) 2 Jacobian.floor (side_image_floor 0) time lower upper
  · exact whole_norm_lower (cornerWhole.get 0) 0 (Jacobian.Corner.floor 0)
      (corner_image_floor 0) time lower upper
  · exact whole_norm_lower (cornerWhole.get 0) 2 (Jacobian.Corner.floor 0)
      (corner_image_floor 0) time lower upper
  · exact whole_norm_lower (sideWhole.get 1) 0 Jacobian.floor (side_image_floor 1) time lower upper

/-- Only the genuinely missing Gaussian polynomial views of these four retained edges are constructed. -/
private def curves : VectorData RationalCurve 4 :=
  vectorOfFn fun index => CurvePrepared.polynomialCurve (edges.get index)

/-- Each view retains its same original whole polynomial edge constructor. -/
private theorem curve_original (index : Fin 4) :
    curves.get index = CurvePrepared.polynomialCurve (edges.get index) :=
  vectorOfFn_apply _ index

/-- Cache each missing original curve preparation once, outside every source and observation producer. -/
private def preparations : DependentVector fun index : Fin 4 => CurvePrepared (curves.get index) 0 1 :=
  .ofFn fun index => CurvePrepared.ofCurve (curves.get index) 0 1

/-- The same retained Gaussian polynomial view is defined at every actual original parameter. -/
private theorem defined (index : Fin 4) (time : Rational) : (curves.get index).denominatorAt time ≠ 0 := by
  rewrite [curve_original]
  exact CurvePrepared.polynomialCurve_defined _ _

/-- The new source preparation reads the same complete original connector value. -/
private theorem value (index : Fin 4) (time : Rational) :
    Path.value (preparations.get index).edge (1 : Rational) time = Path.value (edges.get index) 1 time := by
  have original := CurvePrepared.polynomialCurve_value (edges.get index)
    ((preparations.get index).cast (curve_original index)) 1 time
  rewrite [CurvePrepared.cast_edge] at original
  exact original

/-- The new source position remains the same original whole connector, without an endpoint-only replacement. -/
private theorem position (index : Fin 4) (time : Rational) :
    (preparations.get index).position (1 : Rational) time = Path.value (edges.get index) 1 time := by
  have original := CurvePrepared.polynomialCurve_position (edges.get index)
    ((preparations.get index).cast (curve_original index)) 1 time
  rewrite [CurvePrepared.cast_position] at original
  exact original

/-- Each source preparation has exactly the same original normalized formal coordinate derivatives. -/
private theorem derivatives (index : Fin 4) :
    (preparations.get index).edge.derivatives = (edges.get index).derivatives := by
  have original := CurvePrepared.polynomialCurve_derivatives (edges.get index)
    ((preparations.get index).cast (curve_original index))
  rewrite [CurvePrepared.cast_edge] at original
  exact original

/-- The original dense derivative bank type is retained without replacing its coordinate owners. -/
private abbrev PartialBank := VectorData (DensePolynomial Rational) 2

/-- Materialize only the four absent original whole-edge derivative banks, once outside source callbacks. -/
private def partials : VectorData PartialBank 4 :=
  vectorOfFn fun index => (edges.get index).derivatives

/-- The supplied derivative bank is the genuine derivative of the same retained source view. -/
private theorem partials_original (index : Fin 4) :
    partials.get index = (preparations.get index).edge.derivatives :=
  (vectorOfFn_apply _ index).trans (derivatives index).symm

/-- The original grid floor applies to the entire same retained prepared source path. -/
private theorem norm_lower (index : Fin 4) (time : Rational)
    (inside : Purelib.Data.Rat.Interval.Bounds.Contains ⟨0, 1, by decide⟩ time) :
    floors.get index ≤ (Path.value (preparations.get index).edge 1 time).norm := by
  rewrite [value]
  exact norm_original index time inside.1 inside.2

/-- Construct only the four required coordinate/derivative Horner bounds for one missing connector source. -/
private def boundRow (index : Fin 4) : VectorData Horner 4 :=
  .cons (Lipschitz.denseHornerSqBounds (preparations.get index).edge.realPart ⟨0, 1, by decide⟩)
    (.cons (Lipschitz.denseHornerSqBounds (preparations.get index).edge.imagPart ⟨0, 1, by decide⟩)
      (.cons (Lipschitz.denseHornerSqBounds ((partials.get index).get 0) ⟨0, 1, by decide⟩)
        (.cons (Lipschitz.denseHornerSqBounds ((partials.get index).get 1) ⟨0, 1, by decide⟩) .nil)))

/-- Retain all sixteen missing Horner caches once before any source programme is constructed. -/
private def bounds : VectorData (VectorData Horner 4) 4 :=
  vectorOfFn boundRow

/-- Read the exact original bound-row factory without recomputing it in the source producer. -/
private theorem bounds_original (index : Fin 4) : bounds.get index = boundRow index :=
  vectorOfFn_apply _ index

/-- Construct the missing genuine angular rational expressions from the same prepared edges and retained partials. -/
private def expressions : VectorData RationalPolynomial 4 :=
  vectorOfFn fun index =>
    (preparations.get index).turningExpression (partials.get index) 1

/-- Each saved angular expression retains the complete original turning-expression factory. -/
private theorem expression_original (index : Fin 4) : expressions.get index =
    (preparations.get index).turningExpression (partials.get index) 1 :=
  vectorOfFn_apply _ index

/-- The exact source type retains the original expression, interval, grid floor and all genuine Horner budgets. -/
private def Source (index : Fin 4) :=
  RefinementProgram.AffineSource (expressions.get index) ⟨0, 1⟩ (floors.get index)
    (((bounds.get index).get 0).value + ((bounds.get index).get 1).value)
    ((1 - 0 : Rational) ^ 2 *
      ((((bounds.get index).get 0).value + ((bounds.get index).get 1).value) *
        (((bounds.get index).get 2).value + ((bounds.get index).get 3).value)))

/-- Construct one genuinely missing affine source using only its already retained preparations, partials and budgets. -/
private def sourceAt (index : Fin 4) : Source index :=
  (preparations.get index).horner_source ⟨0, 1, by decide⟩ (partials.get index)
    ((bounds.get index).get 0) ((bounds.get index).get 1)
    ((bounds.get index).get 2) ((bounds.get index).get 3)
    (by rewrite [bounds_original]; rfl) (by rewrite [bounds_original]; rfl)
    (by rewrite [bounds_original]; rfl) (by rewrite [bounds_original]; rfl)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (floors.get index) (floor_positive index) (norm_lower index)
    (expressions.get index) (expression_original index)

/-- Retain each newly required source tuple once, before observations or cancellation comparisons. -/
private def sources : DependentVector Source := .ofFn sourceAt

/-- Every source entry keeps the same original genuine affine-source constructor. -/
private theorem source_original (index : Fin 4) : sources.get index = sourceAt index :=
  DependentVector.ofFn_get _ index

/-- The actual new programme admits the genuine original prepared connector angular coefficient. -/
private theorem admitted (index : Fin 4) :
    (sources.get index).program.Admits ((preparations.get index).turningCoefficient 1) :=
  (preparations.get index).turningExpression_affineSource_admitted_of_domain
    (positive := by decide) (partials.get index) (partials_original index)
    (expressions.get index) (expression_original index) _ _ _ (sources.get index)
    (fun time _ _ => defined index (0 + (1 - 0) * time))

/-- Each new curve preparation retains its complete original constructor and already selected curve parent. -/
private theorem preparation_original (index : Fin 4) :
    preparations.get index = CurvePrepared.ofCurve (curves.get index) 0 1 :=
  DependentVector.ofFn_get _ index

/-- Each original connector keeps both actual unit endpoint parameters. -/
private theorem edge_unit (index : Fin 4) : (edges.get index).start = 0 ∧ (edges.get index).stop = 1 := by
  refine Fin.cases ((sideWhole.get 0).unit 2) (fun rest => Fin.cases ((cornerWhole.get 0).unit 0)
    (fun last => Fin.cases ((cornerWhole.get 0).unit 2)
      (fun final => Fin.cases ((sideWhole.get 1).unit 0) (fun empty => Fin.elim0 empty) final) last) rest) index

/-- The new preparation preserves the original whole connector's independently normalized raw winding reading. -/
private theorem raw (index : Fin 4) :
    (preparations.get index).edge.doubledWinding = (edges.get index).doubledWinding := by
  have original := CurvePrepared.polynomialCurve_raw (edges.get index)
    ((preparations.get index).cast (curve_original index)) (edge_unit index).1.symm (edge_unit index).2.symm
  rewrite [CurvePrepared.cast_edge] at original
  exact original

/-- The genuine source coefficient is the angular differential of the same independently scanned original edge. -/
private theorem coefficient_original (index : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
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

/-- The same retained connector programme admits its original polynomial angular coefficient. -/
private theorem original_admitted (index : Fin 4) :
    (sources.get index).program.Admits
      (fun time => (⟨Path.turning (edges.get index) (edges.get index).derivatives 1 time, 0⟩ : Canonical)) :=
  (admitted index).congr (fun time lower upper => coefficient_original index time lower upper)

/-- Construct only the four absent complete programme observations before any paid cancellation producer. -/
private def observations : DependentVector fun index : Fin 4 => (sources.get index).program.Observation :=
  .ofFn fun index => RefinementProgram.Observation.prepare (sources.get index).program

/-- Every entry retains the complete original head, geometric stream and controller factory. -/
private theorem observation_original (index : Fin 4) :
    observations.get index = RefinementProgram.Observation.prepare (sources.get index).program :=
  DependentVector.ofFn_get _ index

/-- The same genuine outgoing connector programmes cancel through both retained observation controllers.

The actual original Corner law derives the signed coefficient reflection.
Both programmes, whole heads, geometric streams and completed controllers
are the retained new caches; the existing paid reversal operation builds
only the genuinely missing inter-programme comparison.
-/
private def leaving : Equivalence.NamedEquivalent
    (CoherentNamed.add (observations.get 0).output (observations.get 1).output).name
      (CoherentNamed.Coherence.exact 0).name := by
  have reversed (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      (⟨Path.turning (edges.get 1) (edges.get 1).derivatives 1 time, 0⟩ : Canonical) =
        -(⟨Path.turning (edges.get 0) (edges.get 0).derivatives 1 (1 - time), 0⟩ : Canonical) := by
    apply Canonical.ext
    · exact first_leaving_coefficient time lower upper
    · change (0 : Rational) = -0
      ring1
  let source := observations.get 0
  let target := observations.get 1
  exact (original_admitted 0).reverse_output_zero_ofHeadComparisons (original_admitted 1) reversed
    source.output target.output source.geometric target.geometric source.output_original target.output_original
    source.geometric_original target.geometric_original source.comparison target.comparison
    source.comparison_original target.comparison_original

/-- The same genuine incoming connector programmes cancel through their own two saved observation controllers.

The original second side and first corner keep their opposite boundary
orientations. Their true reflected coefficient relation supplies the paid
finite sample cancellation, without a desired source or period premise.
-/
private def entering : Equivalence.NamedEquivalent
    (CoherentNamed.add (observations.get 2).output (observations.get 3).output).name
      (CoherentNamed.Coherence.exact 0).name := by
  have reversed (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      (⟨Path.turning (edges.get 3) (edges.get 3).derivatives 1 time, 0⟩ : Canonical) =
        -(⟨Path.turning (edges.get 2) (edges.get 2).derivatives 1 (1 - time), 0⟩ : Canonical) := by
    apply Canonical.ext
    · exact first_entering_coefficient time lower upper
    · change (0 : Rational) = -0
      ring1
  let source := observations.get 2
  let target := observations.get 3
  exact (original_admitted 2).reverse_output_zero_ofHeadComparisons (original_admitted 3) reversed
    source.output target.output source.geometric target.geometric source.output_original target.output_original
    source.geometric_original target.geometric_original source.comparison target.comparison
    source.comparison_original target.comparison_original

end ConnectorSources

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
