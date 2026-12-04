module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.ConnectorSources

import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Data.Rat.Interval.Basic
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.Integration.Program.Comparison
public import Purelib.Polynomial.Bounds.Horner
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.RationalFunctions.Curve.Turning.Expression
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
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

namespace Coframe.Triangle.Angular.Source.Bottom.Missing

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane.Turn

/-- The two genuinely absent bottom source entries retain their original triangle boundary occurrence codes. -/
@[expose] public def codes : VectorData (Fin 6) 2 := .cons 4 (.cons 5 .nil)

/-- Each missing source uses its exact retained triangle whole bottom edge, without a replacement scan. -/
@[expose] public def edges : VectorData PolynomialEdge 2 :=
  vectorOfFn fun index => (whole (codes.get index)).edges 0

/-- Every selected missing bottom edge is the complete original whole-side operand. -/
public theorem edge_original (index : Fin 2) :
    edges.get index = (whole (codes.get index)).edges 0 :=
  vectorOfFn_apply _ index

/-- The source floors retain the original occurrence's true side-ray or affine-ray image payment. -/
public def floors : VectorData Rational 2 := vectorOfFn fun index =>
  Coframe.Triangle.floor (codes.get index)

/-- Every retained scalar floor belongs to its exact original coframe occurrence. -/
private theorem floor_original (index : Fin 2) : floors.get index = Coframe.Triangle.floor (codes.get index) :=
  vectorOfFn_apply _ index

/-- Original image geometry pays a true positive floor for each missing bottom source. -/
private theorem floor_positive (index : Fin 2) : 0 < floors.get index := by
  rewrite [floor_original]
  exact Coframe.Triangle.floor_positive (codes.get index)

/-- The same original whole bottom edge inherits its genuine retained image-floor certificate. -/
private theorem norm_original (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    floors.get index ≤ (Path.value (edges.get index) (1 : Rational) time).norm := by
  rewrite [edge_original, floor_original]
  exact Jacobian.Boundary.SurfaceReference.Triangle.ConnectorSources.whole_norm_lower (whole (codes.get index)) 0 _
    (image_floor (codes.get index)) time lower upper

/-- Only the genuinely missing Gaussian polynomial views of these two retained edges are constructed. -/
private def curves : VectorData RationalCurve 2 :=
  vectorOfFn fun index => CurvePrepared.polynomialCurve (edges.get index)

/-- Each view retains its same original whole polynomial edge constructor. -/
private theorem curve_original (index : Fin 2) :
    curves.get index = CurvePrepared.polynomialCurve (edges.get index) :=
  vectorOfFn_apply _ index

/-- Cache each missing original curve preparation once, outside every source and observation producer. -/
private def preparations : DependentVector fun index : Fin 2 => CurvePrepared (curves.get index) 0 1 :=
  .ofFn fun index => CurvePrepared.ofCurve (curves.get index) 0 1

/-- The same retained Gaussian polynomial view is defined at every actual original parameter. -/
private theorem defined (index : Fin 2) (time : Rational) : (curves.get index).denominatorAt time ≠ 0 := by
  rewrite [curve_original]
  exact CurvePrepared.polynomialCurve_defined _ _

/-- The new source preparation reads the same complete original bottom occurrence value. -/
private theorem value (index : Fin 2) (time : Rational) :
    Path.value (preparations.get index).edge (1 : Rational) time = Path.value (edges.get index) 1 time := by
  have original := CurvePrepared.polynomialCurve_value (edges.get index)
    ((preparations.get index).cast (curve_original index)) 1 time
  rewrite [CurvePrepared.cast_edge] at original
  exact original

/-- The new source position retains the same original whole bottom occurrence. -/
private theorem position (index : Fin 2) (time : Rational) :
    (preparations.get index).position (1 : Rational) time = Path.value (edges.get index) 1 time := by
  have original := CurvePrepared.polynomialCurve_position (edges.get index)
    ((preparations.get index).cast (curve_original index)) 1 time
  rewrite [CurvePrepared.cast_position] at original
  exact original

/-- Each source preparation retains the same original normalized formal derivatives. -/
private theorem derivatives (index : Fin 2) :
    (preparations.get index).edge.derivatives = (edges.get index).derivatives := by
  have original := CurvePrepared.polynomialCurve_derivatives (edges.get index)
    ((preparations.get index).cast (curve_original index))
  rewrite [CurvePrepared.cast_edge] at original
  exact original

/-- The original dense derivative bank type is retained without replacing its coordinate owners. -/
private abbrev PartialBank := VectorData (DensePolynomial Rational) 2

/-- Materialize only the two absent original whole-edge derivative banks, once outside source callbacks. -/
private def partials : VectorData PartialBank 2 :=
  vectorOfFn fun index => (edges.get index).derivatives

/-- The supplied derivative bank is the genuine derivative of the same retained source view. -/
private theorem partials_original (index : Fin 2) :
    partials.get index = (preparations.get index).edge.derivatives :=
  (vectorOfFn_apply _ index).trans (derivatives index).symm

/-- The original grid floor applies to the entire same retained prepared source path. -/
private theorem norm_lower (index : Fin 2) (time : Rational)
    (inside : Bounds.Contains ⟨0, 1, by decide⟩ time) :
    floors.get index ≤ (Path.value (preparations.get index).edge 1 time).norm := by
  rewrite [value]
  exact norm_original index time inside.1 inside.2

/-- Construct only the four required coordinate/derivative Horner bounds for one missing bottom occurrence source. -/
private def boundRow (index : Fin 2) : VectorData Horner 4 :=
  .cons (Lipschitz.denseHornerSqBounds (preparations.get index).edge.realPart ⟨0, 1, by decide⟩)
    (.cons (Lipschitz.denseHornerSqBounds (preparations.get index).edge.imagPart ⟨0, 1, by decide⟩)
      (.cons (Lipschitz.denseHornerSqBounds ((partials.get index).get 0) ⟨0, 1, by decide⟩)
        (.cons (Lipschitz.denseHornerSqBounds ((partials.get index).get 1) ⟨0, 1, by decide⟩) .nil)))

/-- Retain all eight missing Horner caches once before any source programme is constructed. -/
public def bounds : VectorData (VectorData Horner 4) 2 :=
  vectorOfFn boundRow

/-- Read the exact original bound-row factory without recomputing it in the source producer. -/
private theorem bounds_original (index : Fin 2) : bounds.get index = boundRow index :=
  vectorOfFn_apply _ index

/-- Construct the missing genuine angular rational expressions from the same prepared edges and retained partials. -/
public def expressions : VectorData RationalPolynomial 2 :=
  vectorOfFn fun index =>
    (preparations.get index).turningExpression (partials.get index) 1

/-- Each saved angular expression retains the complete original turning-expression factory. -/
private theorem expression_original (index : Fin 2) : expressions.get index =
    (preparations.get index).turningExpression (partials.get index) 1 :=
  vectorOfFn_apply _ index

/-- The exact source type retains the original expression, interval, grid floor and all genuine Horner budgets. -/
@[expose] public def Item (index : Fin 2) :=
  RefinementProgram.AffineSource (expressions.get index) ⟨0, 1⟩ (floors.get index)
    (((bounds.get index).get 0).value + ((bounds.get index).get 1).value)
    ((1 - 0 : Rational) ^ 2 *
      ((((bounds.get index).get 0).value + ((bounds.get index).get 1).value) *
        (((bounds.get index).get 2).value + ((bounds.get index).get 3).value)))

/-- Construct one genuinely missing affine source using only its already retained preparations, partials and budgets. -/
public def sourceAt (index : Fin 2) : Item index :=
  (preparations.get index).horner_source ⟨0, 1, by decide⟩ (partials.get index)
    ((bounds.get index).get 0) ((bounds.get index).get 1)
    ((bounds.get index).get 2) ((bounds.get index).get 3)
    (by rewrite [bounds_original]; rfl) (by rewrite [bounds_original]; rfl)
    (by rewrite [bounds_original]; rfl) (by rewrite [bounds_original]; rfl)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (floors.get index) (floor_positive index) (norm_lower index)
    (expressions.get index) (expression_original index)

/-- Retain each newly required source tuple once, before observations or cancellation comparisons. -/
@[expose] public def sources : DependentVector Item := .ofFn sourceAt

/-- Every source entry keeps the same original genuine affine-source constructor. -/
private theorem source_original (index : Fin 2) : sources.get index = sourceAt index :=
  DependentVector.ofFn_get _ index

/-- The actual new programme admits the genuine original prepared bottom occurrence angular coefficient. -/
private theorem admitted (index : Fin 2) :
    (sources.get index).program.Admits ((preparations.get index).turningCoefficient 1) :=
  (preparations.get index).turningExpression_affineSource_admitted_of_domain
    (positive := by decide) (partials.get index) (partials_original index)
    (expressions.get index) (expression_original index) _ _ _ (sources.get index)
    (fun time _ _ => defined index (0 + (1 - 0) * time))

/-- Each new curve preparation retains its complete original constructor and already selected curve parent. -/
private theorem preparation_original (index : Fin 2) :
    preparations.get index = CurvePrepared.ofCurve (curves.get index) 0 1 :=
  DependentVector.ofFn_get _ index

/-- Each original bottom occurrence keeps both actual unit endpoint parameters. -/
private theorem edge_unit (index : Fin 2) : (edges.get index).start = 0 ∧ (edges.get index).stop = 1 := by
  rewrite [edge_original]
  exact (whole (codes.get index)).unit 0

/-- The genuine source coefficient is the angular differential of the same independently scanned original edge. -/
private theorem coefficient_original (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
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

/-- The same retained bottom occurrence programme admits its original polynomial angular coefficient. -/
public theorem original_admitted (index : Fin 2) :
    (sources.get index).program.Admits
      (fun time => (⟨Path.turning (edges.get index) (edges.get index).derivatives 1 time, 0⟩ : Canonical)) :=
  (admitted index).congr (fun time lower upper => coefficient_original index time lower upper)

/-- Construct only the two absent complete programme observations before any paid cancellation producer. -/
@[expose] public def observations : DependentVector fun index : Fin 2 => (sources.get index).program.Observation :=
  .ofFn fun index => RefinementProgram.Observation.prepare (sources.get index).program

/-- Every entry retains the complete original head, geometric stream and controller factory. -/
private theorem observation_original (index : Fin 2) :
    observations.get index = RefinementProgram.Observation.prepare (sources.get index).program :=
  DependentVector.ofFn_get _ index

end Coframe.Triangle.Angular.Source.Bottom.Missing

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
