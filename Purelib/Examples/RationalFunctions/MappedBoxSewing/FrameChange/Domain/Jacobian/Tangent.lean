module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian

public import Purelib.Geometry.Plane.Point.RationalMap.Contraction
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
public import Purelib.RationalFunctions.Multivariate.Composition.Guarded
public import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Rational.Affine
public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition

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
namespace Jacobian.Tangent

open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational
open Grid.Jacobian renaming Contraction → TangentContraction

/-- Retain the actual source-side direction maps once, reusing the existing first-axis map for the first side. -/
public def directions : VectorData RationalMap 4 := vectorOfFn fun side =>
  if side.val = 0 then sourceDirection else slopeExpressions.tangent (sourceVelocities.get side)

/-- Every retained side direction has the actual Jacobian action on its original differential's source velocity. -/
public theorem direction_original (side : Fin 4) :
    directions.get side = slopeExpressions.tangent (sourceVelocities.get side) := by
  dsimp only [directions]
  rewrite [vectorOfFn_apply]
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- The first physical side retains the same already computed original first-column direction payload. -/
private theorem first_direction : directions.get 0 = sourceDirection := (vectorOfFn_apply _ 0).trans rfl

/-- Construct the missing physical tangent fields from the same saved point maps and their original clearing sources. -/
@[expose] public def contractions : DependentVector (fun side => TangentContraction slopeExpressions
    (⟨0, 0⟩ : Canonical) (starts.get side) (finishes.get side) (sourceVelocities.get side)) :=
  .ofFn fun side => if first : side.val = 0 then
    TangentContraction.castVector
      (by have same : side = 0 := Fin.ext first; cases same; rfl) (Jacobian.contractions.get side)
  else TangentContraction.ofPointCaches slopeExpressions
    (⟨0, 0⟩ : Canonical) (starts.get side) (finishes.get side) (sourceVelocities.get side)
    (directions.get side) (direction_original side)
    (Jacobian.contractions.get side).points (Jacobian.contractions.get side).points_original
    (Jacobian.contractions.get side).parameterSource

/-- The actual first physical side retains the entire already computed first-axis contraction tuple. -/
public theorem first_contraction : @Eq
    (TangentContraction slopeExpressions (⟨0, 0⟩ : Canonical)
      (starts.get 0) (finishes.get 0) axis)
    (contractions.get (0 : Fin 4)) (Jacobian.contractions.get (0 : Fin 4)) := by
  dsimp only [contractions]
  rewrite [DependentVector.ofFn_get]
  have selected : (0 : Fin 4).val = 0 := rfl
  rewrite [dite_eq_left selected]
  exact TangentContraction.castVector_rfl (Jacobian.contractions.get 0)

/-- The physical tangent field retains its original side's same radial point-map cache. -/
private theorem points_same (side : Fin 4) :
    (contractions.get side).points = (Jacobian.contractions.get side).points := by
  by_cases first : side.val = 0
  · have same : side = 0 := Fin.ext first
    cases same
    exact congrArg (fun actual : TangentContraction slopeExpressions (⟨0, 0⟩ : Canonical)
      (starts.get 0) (finishes.get 0) axis => actual.points) first_contraction
  dsimp only [contractions]
  rewrite [DependentVector.ofFn_get, dite_eq_right first]
  exact TangentContraction.ofPointCaches_points slopeExpressions
    (⟨0, 0⟩ : Canonical) (starts.get side) (finishes.get side) (sourceVelocities.get side)
    (directions.get side) (direction_original side)
    (Jacobian.contractions.get side).points (Jacobian.contractions.get side).points_original
    (Jacobian.contractions.get side).parameterSource

/-- The physical tangent field adopts the same complete point-clearing source through its retained point-map index. -/
private theorem parameterSource_same (side : Fin 4) :
    HEq (contractions.get side).parameterSource (Jacobian.contractions.get side).parameterSource := by
  by_cases first : side.val = 0
  · have same : side = 0 := Fin.ext first
    cases same
    have source_congr (one two : TangentContraction slopeExpressions (⟨0, 0⟩ : Canonical)
        (starts.get 0) (finishes.get 0) axis) (same : one = two) :
        HEq one.parameterSource two.parameterSource := by
      cases same
      rfl
    exact source_congr _ _ first_contraction
  dsimp only [contractions]
  rewrite [DependentVector.ofFn_get, dite_eq_right first]
  exact TangentContraction.ofPointCaches_parameterSource slopeExpressions
    (⟨0, 0⟩ : Canonical) (starts.get side) (finishes.get side) (sourceVelocities.get side)
    (directions.get side) (direction_original side)
    (Jacobian.contractions.get side).points (Jacobian.contractions.get side).points_original
    (Jacobian.contractions.get side).parameterSource

/-- The actual whole terminal field is the Jacobian action on the same retained physical side differential. -/
public theorem terminal_tangent (side : Fin 4) (time : Rational) :
    Grid.image ((contractions.get side).coordinates 0) ((contractions.get side).coordinates 1) ⟨1, time⟩ =
      Point.Vector.scale
        ((contractions.get side).source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
        (Point.Vector.transform
          (Matrix.RationalFunctions.eval (Point.environment ((sourcePreparations.get side).chartPoint time))
            slopeExpressions.jacobian) ((sourcePreparations.get side).chartTangent time)) := by
  have actual := (contractions.get side).terminal_image time
    (slope_defined (Affine.line (starts.get side) (finishes.get side - starts.get side) time))
  have point : (⟨(Affine.line (starts.get side) (finishes.get side - starts.get side) time).re,
      (Affine.line (starts.get side) (finishes.get side - starts.get side) time).im⟩ : Point Rational) =
      (sourcePreparations.get side).chartPoint time :=
    (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational))
      (Jacobian.source_affine side time)).symm.trans (source_point side time).symm
  rewrite [point] at actual
  have tangent := congrArg (fun vector : Point Rational => Point.Vector.scale
    ((contractions.get side).source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
    (Point.Vector.transform
      (Matrix.RationalFunctions.eval (Point.environment ((sourcePreparations.get side).chartPoint time))
        slopeExpressions.jacobian) vector)) (source_tangent side time)
  exact actual.trans tangent.symm

/-- Every actual oriented unit side has its true retained differential norm square one. -/
public theorem vector_squared (side : Fin 4) :
    (sourceVelocities.get side).x ^ 2 + (sourceVelocities.get side).y ^ 2 = (1 : Rational) := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- All physical tangent directions retain the same genuine original Jacobian denominator products. -/
private theorem direction_denominator (side : Fin 4) (point : Point Rational) :
    (contractions.get side).direction.x.denominator.eval (Point.environment point) = 1 ∧
      (contractions.get side).direction.y.denominator.eval (Point.environment point) = 1 := by
  have old := Jacobian.direction_denominator side point
  rewrite [(Jacobian.contractions.get side).direction_original] at old
  have first := slopeExpressions.tangent_denominators axis point
  have current := slopeExpressions.tangent_denominators (sourceVelocities.get side) point
  rewrite [(contractions.get side).direction_original]
  exact ⟨current.1.trans (first.1.symm.trans old.1), current.2.trans (first.2.symm.trans old.2)⟩

/-- The actual source-composition cache and those same denominator payments give its true whole-plane lower bound. -/
private theorem denominator_lower (side : Fin 4) (parameters : Canonical) :
    1 ≤ (contractions.get side).source.denominator.eval
      (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) := by
  apply (contractions.get side).denominator_lower parameters
  intro entry
  have actual := direction_denominator side
    ((contractions.get side).points.eval (⟨parameters.re, parameters.im⟩ : Point Rational))
  refine Fin.cases ?_ (fun index => Fin.cases ?_ (fun empty => Fin.elim0 empty) index) entry
  · exact (show (1 : Rational) ≤ 1 by decide).trans_eq actual.1.symm
  · exact (show (1 : Rational) ≤ 1 by decide).trans_eq actual.2.symm

/-- The physical tangent clearing source retains the genuine squared denominator floor one. -/
public theorem denominator_squared (side : Fin 4) (parameters : Canonical) :
    1 ≤ (contractions.get side).source.denominator.eval
      (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2 :=
  (show (1 : Rational) = 1 ^ 2 by decide).trans_le
    (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) (denominator_lower side parameters) 2)

/-- The exact physical tangent preparation keeps its actual original coordinate, Horner and image-floor indices. -/
public abbrev Prepared (side : Fin 4) :=
  {actual : Grid.Prepared Box.unit ((contractions.get side).coordinates 0) ((contractions.get side).coordinates 1)
    (contractions.get side).horizontalBounds (contractions.get side).verticalBounds floor //
      Grid.CanonicalVertices actual}

/-- The exact first-side preparation family keeps the complete same original contraction cache as its index. -/
private abbrev FirstPrepared (actual : TangentContraction slopeExpressions (⟨0, 0⟩ : Canonical)
    (starts.get 0) (finishes.get 0) (sourceVelocities.get (0 : Fin 4))) :=
  {retained : Grid.Prepared Box.unit (actual.coordinates 0) (actual.coordinates 1)
    actual.horizontalBounds actual.verticalBounds floor // Grid.CanonicalVertices retained}

/-- Reuse the entire original first-axis preparation through only the proved complete first-side tuple identity. -/
public def firstPrepared : Prepared 0 :=
  Eq.mpr (congrArg FirstPrepared first_contraction) (Jacobian.prepared.get 0)

/-- Build only the missing physical tangent grids, retaining the complete original first-axis preparation. -/
@[expose] public def prepared : DependentVector Prepared := .ofFn fun side =>
  if first : side.val = 0 then
    (by have same : side = 0 := Fin.ext first; cases same; exact firstPrepared)
  else (contractions.get side).prepare Box.unit (by decide) (starts_inside side) (finishes_inside side)
    1 4 1 ceiling (by decide) (by decide) (by decide) ceiling_positive
    ((show (1 : Rational) ≤ 1 by decide).trans_eq (vector_squared side).symm) bounds
    (fun parameters _ => denominator_squared side parameters)

end Jacobian.Tangent

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
