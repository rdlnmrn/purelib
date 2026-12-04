module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Tangent
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Corner
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors

import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Polynomial.Bounds.Horner
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
public import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
public import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.Polynomial.Dense.Basic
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

/-- Read the same independently scanned whole terminal physical occurrence. -/
public abbrev edge (kind : Bool) (side : Fin 4) : PolynomialEdge :=
  (Connectors.whole kind side).edges 1

/-- Materialize only the missing Gaussian coordinate views once in original side/corner order. -/
public def curveRows : VectorData (RationalCurve × RationalCurve) 4 :=
  vectorOfFn fun side =>
    (CurvePrepared.polynomialCurve (edge false side), CurvePrepared.polynomialCurve (edge true side))

/-- Read the same retained Gaussian coordinate view at its original occurrence. -/
@[expose] public def curve (kind : Bool) (side : Fin 4) : RationalCurve :=
  Bool.casesOn kind (curveRows.get side).1 (curveRows.get side).2

/-- Each retained view is the original polynomial-curve constructor on the same old physical edge. -/
private theorem curve_original (kind : Bool) (side : Fin 4) :
    curve kind side = CurvePrepared.polynomialCurve (edge kind side) := by
  cases kind <;> dsimp only [curve, curveRows] <;> rewrite [vectorOfFn_apply] <;> rfl

/-- The original side/corner source views are genuinely defined at every physical parameter. -/
private theorem defined (kind : Bool) (side : Fin 4) (time : Rational) :
    (curve kind side).denominatorAt time ≠ 0 := by
  rewrite [curve_original]
  exact CurvePrepared.polynomialCurve_defined _ _

/-- Cache the missing derivative banks and cleared source views once outside source requests. -/
public def preparationRows : DependentVector fun side : Fin 4 =>
    CurvePrepared (curve false side) 0 1 × CurvePrepared (curve true side) 0 1 :=
  .ofFn fun side => (CurvePrepared.ofCurve (curve false side) 0 1,
    CurvePrepared.ofCurve (curve true side) 0 1)

/-- Read each same actual source preparation without rebuilding its curve or derivatives. -/
@[expose] public def prepared (kind : Bool) (side : Fin 4) : CurvePrepared (curve kind side) 0 1 :=
  Bool.casesOn (motive := fun kind => CurvePrepared (curve kind side) 0 1) kind
    (preparationRows.get side).1 (preparationRows.get side).2

/-- Every actual source view reads the whole same old physical polynomial edge. -/
public theorem value (kind : Bool) (side : Fin 4) (time : Rational) :
    Path.value (prepared kind side).edge (1 : Rational) time = Path.value (edge kind side) 1 time := by
  have actual := CurvePrepared.polynomialCurve_value (edge kind side)
    ((prepared kind side).cast (curve_original kind side)) 1 time
  rewrite [CurvePrepared.cast_edge] at actual
  exact actual

/-- Both source representations retain the original whole raw Cauchy reading and its actual endpoint order. -/
private theorem raw (kind : Bool) (side : Fin 4) :
    (prepared kind side).edge.doubledWinding = (edge kind side).doubledWinding := by
  have unit := (Connectors.whole kind side).unit 1
  have actual := CurvePrepared.polynomialCurve_raw (edge kind side)
    ((prepared kind side).cast (curve_original kind side)) unit.1.symm unit.2.symm
  rewrite [CurvePrepared.cast_edge] at actual
  exact actual

/-- The source-view value reads the entire same terminal grid restriction, preserving its original parameter. -/
public theorem image (kind : Bool) (side : Fin 4) (time : Rational) :
    Path.value (prepared kind side).edge (1 : Rational) time =
      let point := Grid.image (Connectors.horizontal kind side) (Connectors.vertical kind side) ⟨1, time⟩
      (⟨point.x, point.y⟩ : Pair Rational 1) := by
  rewrite [value]
  have actual := (Connectors.whole kind side).value 1 time
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [parameters.2.2.1, parameters.2.2.2.1] at actual
  have coordinate : Affine.line (⟨1, 0⟩ : Canonical) ((⟨1, 1⟩ : Canonical) - ⟨1, 0⟩) time = ⟨1, time⟩ := by
    apply Canonical.ext
    · change 1 + (time * (1 - 1) - 0 * (1 - 0)) = 1
      ring1
    · change 0 + (time * (1 - 0) + 0 * (1 - 1)) = time
      ring1
  rewrite [coordinate] at actual
  exact actual

/-- The true original terminal side tangent, rather than the extending first-axis loop, is the source position. -/
public theorem tangent_value (side : Fin 4) (time : Rational) :
    Path.value (prepared false side).edge (1 : Rational) time =
      let point := Point.Vector.transform
        (Matrix.RationalFunctions.eval (Point.environment ((sourcePreparations.get side).chartPoint time))
          slopeExpressions.jacobian) ((sourcePreparations.get side).chartTangent time)
      Pair.scale ((Tangent.contractions.get side).source.denominator.eval
        (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2) (⟨point.x, point.y⟩ : Pair Rational 1) := by
  rewrite [image]
  change (let point := Grid.image (sideCoordinates side 0) (sideCoordinates side 1) ⟨1, time⟩
    (⟨point.x, point.y⟩ : Pair Rational 1)) = _
  rewrite [side_coordinates]
  exact congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
    (Tangent.terminal_tangent side time)

/-- The entire same terminal corner follows its true fixed chart vertex and ordered physical Jacobian rays. -/
public theorem corner_value (side : Fin 4) (time : Rational) :
    Path.value (prepared true side).edge (1 : Rational) time =
      let matrix := Matrix.RationalFunctions.eval
        (Point.environment ((sourcePreparations.get side).chartPoint 1)) slopeExpressions.jacobian
      let first := Point.Vector.transform matrix (sourceVelocities.get side)
      let last := Point.Vector.transform matrix (sourceVelocities.get (Sewing.following side))
      Pair.scale ((Corner.fields.get side).source.denominator.eval
        (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
        (⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩ : Pair Rational 1) := by
  rewrite [image]
  have actual := Corner.image_affine side (⟨1, time⟩ : Canonical)
  dsimp only at actual
  rewrite [Corner.terminal_point] at actual
  exact congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) actual

/-- The supplied physical side or corner retains its true positive grid image floor. -/
private theorem floor_positive (kind : Bool) (side : Fin 4) : 0 < Connectors.floor kind side := by
  cases kind
  · exact Jacobian.floor_positive
  · exact corner_floor_positive side

/-- The same actual grid floor applies to every original source-view coordinate value. -/
private theorem norm_lower (kind : Bool) (side : Fin 4) (time : Rational)
    (inside : Purelib.Data.Rat.Interval.Bounds.Contains ⟨0, 1, by decide⟩ time) :
    Connectors.floor kind side ≤ (Path.value (prepared kind side).edge 1 time).norm := by
  have uniform : Grid.ImageFloor (Connectors.horizontal kind side) (Connectors.vertical kind side)
      Box.unit (Connectors.floor kind side) := by
    cases kind
    · exact side_image_floor side
    · exact corner_image_floor side
  have pointInside : Box.unit.Contains (⟨1, time⟩ : Canonical) :=
    ⟨(show (0 : Rational) ≤ 1 by decide), (show (1 : Rational) ≤ 1 by decide), inside.1, inside.2⟩
  have actual := uniform (⟨1, time⟩ : Canonical) pointInside
  rewrite [image]
  change Connectors.floor kind side ≤
    (Grid.image (Connectors.horizontal kind side) (Connectors.vertical kind side) ⟨1, time⟩).x *
      (Grid.image (Connectors.horizontal kind side) (Connectors.vertical kind side) ⟨1, time⟩).x +
      1 * (Grid.image (Connectors.horizontal kind side) (Connectors.vertical kind side) ⟨1, time⟩).y *
        (Grid.image (Connectors.horizontal kind side) (Connectors.vertical kind side) ⟨1, time⟩).y
  exact actual.trans_eq (by ring1)

/-- The two original dense coordinate derivative tables form one exact source partial bank. -/
private abbrev PartialBank := VectorData (DensePolynomial Rational) 2

/-- Retain each newly required source derivative table once, outside program construction. -/
private def partialRows : VectorData (PartialBank × PartialBank) 4 :=
  vectorOfFn fun side => ((prepared false side).edge.derivatives, (prepared true side).edge.derivatives)

/-- Read the same retained source partial tables at their original side/corner occurrence. -/
private def partials (kind : Bool) (side : Fin 4) : PartialBank :=
  Bool.casesOn kind (partialRows.get side).1 (partialRows.get side).2

/-- Each partial bank is the actual formal derivative of its retained source-edge representation. -/
private theorem partials_original (kind : Bool) (side : Fin 4) :
    partials kind side = (prepared kind side).edge.derivatives := by
  cases kind <;> dsimp only [partials, partialRows] <;> rewrite [vectorOfFn_apply] <;> rfl

/-- Compute the four genuine scalar bound caches for one missing source view. -/
public def boundRow (kind : Bool) (side : Fin 4) : VectorData Horner 4 :=
  .cons (Lipschitz.denseHornerSqBounds (prepared kind side).edge.realPart ⟨0, 1, by decide⟩)
    (.cons (Lipschitz.denseHornerSqBounds (prepared kind side).edge.imagPart ⟨0, 1, by decide⟩)
      (.cons (Lipschitz.denseHornerSqBounds ((partials kind side).get 0) ⟨0, 1, by decide⟩)
        (.cons (Lipschitz.denseHornerSqBounds ((partials kind side).get 1) ⟨0, 1, by decide⟩) .nil)))

/-- Cache every actual four-table source bound bank once in retained row order. -/
public def boundRows : VectorData (VectorData Horner 4 × VectorData Horner 4) 4 :=
  vectorOfFn fun side => (boundRow false side, boundRow true side)

/-- Read the same four-table cache without rerunning a Horner bound producer. -/
@[expose] public def bounds (kind : Bool) (side : Fin 4) : VectorData Horner 4 :=
  Bool.casesOn kind (boundRows.get side).1 (boundRows.get side).2

/-- The stored four-table bank is exactly its original bound construction. -/
public theorem bounds_original (kind : Bool) (side : Fin 4) : bounds kind side = boundRow kind side := by
  cases kind <;> dsimp only [bounds, boundRows] <;> rewrite [vectorOfFn_apply] <;> rfl

/-- Materialize the genuine raw angular quotients from the same retained source edge and partials. -/
public def rawRows : VectorData (RationalPolynomial × RationalPolynomial) 4 :=
  vectorOfFn fun side => ((prepared false side).turningExpression (partials false side) 1,
    (prepared true side).turningExpression (partials true side) 1)

/-- Read the same original raw angular quotient at its actual occurrence. -/
@[expose] public def rawExpression (kind : Bool) (side : Fin 4) : RationalPolynomial :=
  Bool.casesOn kind (rawRows.get side).1 (rawRows.get side).2

/-- Each raw quotient retains the true angular numerator and norm denominator constructor. -/
private theorem raw_original (kind : Bool) (side : Fin 4) : rawExpression kind side =
    (prepared kind side).turningExpression (partials kind side) 1 := by
  cases kind <;> dsimp only [rawExpression, rawRows] <;> rewrite [vectorOfFn_apply] <;> rfl

/-- The exact affine angular-source type retains all genuine physical floor and four-bound indices. -/
public abbrev Source (kind : Bool) (side : Fin 4) :=
  RefinementProgram.AffineSource (rawExpression kind side) ⟨0, 1⟩ (Connectors.floor kind side)
    (((bounds kind side).get 0).value + ((bounds kind side).get 1).value)
    ((1 - 0 : Rational) ^ 2 *
      ((((bounds kind side).get 0).value + ((bounds kind side).get 1).value) *
        (((bounds kind side).get 2).value + ((bounds kind side).get 3).value)))

/-- Construct only the missing physical angular program and its genuine affine reciprocal caches. -/
private def sourceRow (kind : Bool) (side : Fin 4) : Source kind side :=
  (prepared kind side).horner_source ⟨0, 1, by decide⟩ (partials kind side)
    ((bounds kind side).get 0) ((bounds kind side).get 1)
    ((bounds kind side).get 2) ((bounds kind side).get 3)
    (by rewrite [bounds_original]; rfl) (by rewrite [bounds_original]; rfl)
    (by rewrite [bounds_original]; rfl) (by rewrite [bounds_original]; rfl)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (Connectors.floor kind side) (floor_positive kind side) (norm_lower kind side)
    (rawExpression kind side) (raw_original kind side)

/-- Retain all eight newly constructed source tuples once outside every observation or request callback. -/
public def sourceRows : DependentVector fun side : Fin 4 => Source false side × Source true side :=
  .ofFn fun side => (sourceRow false side, sourceRow true side)

/-- Read the same complete source tuple at the original signed physical occurrence. -/
@[expose] public def source (kind : Bool) (side : Fin 4) : Source kind side :=
  Bool.casesOn (motive := fun kind => Source kind side) kind
    (sourceRows.get side).1 (sourceRows.get side).2

/-- Each actual source program admits its genuine physical polynomial-coordinate angular coefficient.

The old physical edge and independent comparison remain untouched. The
source has its own formally differentiated Gaussian view, the same whole
time values and raw reading, and the genuine retained grid norm floor.
This is an admission theorem, not a desired source-period or Euler balance.
-/
private theorem admitted (kind : Bool) (side : Fin 4) :
    (source kind side).program.Admits ((prepared kind side).turningCoefficient 1) :=
  (prepared kind side).turningExpression_affineSource_admitted_of_domain
    (positive := natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    (partials kind side) (partials_original kind side) (rawExpression kind side) (raw_original kind side)
    _ _ _ (source kind side) (fun time _ _ => defined kind side (0 + (1 - 0) * time))

/-- The actual polynomial source position is the same old physical polynomial position in every time. -/
private theorem original_position (kind : Bool) (side : Fin 4) (time : Rational) :
    (prepared kind side).position 1 time = Path.value (edge kind side) 1 time := by
  have actual := CurvePrepared.polynomialCurve_position (edge kind side)
    ((prepared kind side).cast (curve_original kind side)) 1 time
  rewrite [CurvePrepared.cast_position] at actual
  exact actual

/-- The source view preserves the true old polynomial derivative bank across leading-zero representation differences. -/
private theorem original_derivatives (kind : Bool) (side : Fin 4) :
    (prepared kind side).edge.derivatives = (edge kind side).derivatives := by
  have actual := CurvePrepared.polynomialCurve_derivatives (edge kind side)
    ((prepared kind side).cast (curve_original kind side))
  rewrite [CurvePrepared.cast_edge] at actual
  exact actual

/-- Genuine formal derivatives identify the source coefficient with the same old independent physical path. -/
private theorem coefficient_original (kind : Bool) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (prepared kind side).turningCoefficient 1 time =
      (⟨Path.turning (edge kind side) (edge kind side).derivatives 1 time, 0⟩ : Canonical) := by
  have contained : ((Connectors.whole kind side).comparisons.get 1).interval.Contains time := by
    change ((Connectors.whole kind side).comparisons.get 1).interval.lower ≤ time ∧
      time ≤ ((Connectors.whole kind side).comparisons.get 1).interval.upper
    rewrite [(Connectors.interval_unit kind side 1).1, (Connectors.interval_unit kind side 1).2]
    exact ⟨lower, upper⟩
  have nonzero : (prepared kind side).position 1 time ≠ 0 := by
    rewrite [original_position]
    exact Path.value_ne_zero ((Connectors.whole kind side).comparisons.get 1).traversal.cover 1 contained
  have actual := (prepared kind side).edge_turning_parameter (by decide)
    (prepared kind side).edge.derivatives rfl time (defined kind side time) nonzero
  have same : Path.turning (prepared kind side).edge (prepared kind side).edge.derivatives 1 time =
      Path.turning (edge kind side) (edge kind side).derivatives 1 time := by
    dsimp only [Path.turning]
    rewrite [value, original_derivatives]
    rfl
  dsimp only [CurvePrepared.turningCoefficient]
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
  apply Purelib.Data.Gaussian.Basic.ext
  · change (1 - 0 : Rational) * _ = _
    rewrite [show (1 - 0 : Rational) = 1 by decide, one_mul]
    exact actual.symm.trans same
  · rfl

/-- The saved source program admits the angular differential of its same original independently scanned physical path.

Both the old scan and complete source tuple remain retained. The original
formal derivative identities, positive clearing geometry and true whole
zero exclusion derive this admission; no count, period or Euler relation
is accepted as a source premise.
-/
public theorem original_admitted (kind : Bool) (side : Fin 4) :
    (source kind side).program.Admits (fun time =>
      (⟨Path.turning (edge kind side) (edge kind side).derivatives 1 time, 0⟩ : Canonical)) :=
  (admitted kind side).congr (fun time lower upper => coefficient_original kind side time lower upper)

end Jacobian.Boundary.PhysicalSources

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
