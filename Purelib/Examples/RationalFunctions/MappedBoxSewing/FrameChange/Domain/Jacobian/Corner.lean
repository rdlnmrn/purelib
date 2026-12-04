module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Tangent

import Purelib.Geometry.Plane.Point.RationalMap.Contraction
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
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
public import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Rational.Affine
public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.Data.Nat.Order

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
namespace Jacobian.Corner

open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational
open Traces.Sources.Chords.Anchors

/-- Construct each missing corner from the same source vertex and its actual consecutive physical differentials. -/
@[expose] public def fields : DependentVector (fun side => Grid.Jacobian.Corner slopeExpressions
    (⟨0, 0⟩ : Canonical) (finishes.get side) (sourceVelocities.get side)
      (sourceVelocities.get (Sewing.following.get side))) :=
  .ofFn fun side => Grid.Jacobian.Corner.ofRays slopeExpressions (⟨0, 0⟩ : Canonical) (finishes.get side)
    (sourceVelocities.get side) (sourceVelocities.get (Sewing.following.get side))

/-- Every consecutive actual physical side differential has a genuine nonzero oriented corner determinant. -/
public theorem noncollinear (side : Fin 4) :
    (sourceVelocities.get side).x *
      (sourceVelocities.get (Sewing.following.get side)).y -
    (sourceVelocities.get side).y *
      (sourceVelocities.get (Sewing.following.get side)).x ≠ 0 := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- All four actual retained Jacobian entries have their literal polynomial unit denominators everywhere. -/
public theorem entry_denominators (point : Point Rational) :
    slopeExpressions.jacobian.a.denominator.eval (Point.environment point) = 1 ∧
    slopeExpressions.jacobian.b.denominator.eval (Point.environment point) = 1 ∧
    slopeExpressions.jacobian.c.denominator.eval (Point.environment point) = 1 ∧
    slopeExpressions.jacobian.d.denominator.eval (Point.environment point) = 1 := by
  have first : slopeExpressions.jacobian.a.denominator.terms = (Sparse.constant (1 : Rational)).terms := by decide
  have second : slopeExpressions.jacobian.b.denominator.terms = (Sparse.constant (1 : Rational)).terms := by decide
  have third : slopeExpressions.jacobian.c.denominator.terms = (Sparse.constant (1 : Rational)).terms := by decide
  have fourth : slopeExpressions.jacobian.d.denominator.terms = (Sparse.constant (1 : Rational)).terms := by decide
  exact ⟨(Sparse.eval_eq_of_terms_eq (Point.environment point) first).trans (Sparse.eval_constant _ _),
    (Sparse.eval_eq_of_terms_eq (Point.environment point) second).trans (Sparse.eval_constant _ _),
    (Sparse.eval_eq_of_terms_eq (Point.environment point) third).trans (Sparse.eval_constant _ _),
    (Sparse.eval_eq_of_terms_eq (Point.environment point) fourth).trans (Sparse.eval_constant _ _)⟩

/-- The original corner source keeps every actual denominator factor and hence its genuine unit value. -/
public theorem denominator_value (side : Fin 4) (parameters : Canonical) :
    (fields.get side).source.denominator.eval
      (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) = 1 := by
  have actual := (fields.get side).denominator_value parameters
  have entries := entry_denominators ((fields.get side).points.eval (⟨parameters.re, parameters.im⟩ : Point Rational))
  dsimp only at actual
  rewrite [entries.1, entries.2.1, entries.2.2.1, entries.2.2.2] at actual
  exact actual.trans (by decide)

/-- The actual corner clearing cache pays the original squared denominator floor one. -/
public theorem denominator_squared (side : Fin 4) (parameters : Canonical) :
    1 ≤ (fields.get side).source.denominator.eval
      (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2 := by
  rewrite [denominator_value]
  decide

/-- Retain the true side-indexed corner image floor, including the original affine-ray norm payment. -/
@[expose] public def floor (side : Fin 4) : Rational :=
  1 ^ 2 * (4 * Point.Vector.affineNormSqFloor (sourceVelocities.get side)
    (sourceVelocities.get (Sewing.following.get side)) / ceiling)

/-- Each corner preparation keeps its actual coordinate and Horner parents and its genuine canonical vertices. -/
public abbrev Prepared (side : Fin 4) :=
  {actual : Grid.Prepared Box.unit ((fields.get side).coordinates 0) ((fields.get side).coordinates 1)
    (fields.get side).horizontalBounds (fields.get side).verticalBounds (floor side) //
      Grid.CanonicalVertices actual}

/-- Build the four missing corner grids once using the same true chart bounds and actual endpoint differentials. -/
@[expose] public def prepared : DependentVector Prepared := .ofFn fun side =>
  Grid.Jacobian.Corner.prepare slopeExpressions Box.unit (⟨0, 0⟩ : Canonical) (finishes.get side)
    (sourceVelocities.get side) (sourceVelocities.get (Sewing.following.get side))
    (by decide) (finishes_inside side) (noncollinear side)
    (fields.get side).points (fields.get side).vectors (fields.get side).result
    (fields.get side).points_original (fields.get side).vectors_original (fields.get side).result_original
    (fields.get side).source (fields.get side).coordinates (fields.get side).coordinates_original
    (fields.get side).horizontalBounds (fields.get side).verticalBounds
    (fields.get side).horizontal_original (fields.get side).vertical_original
    1 4 ceiling (by decide) (by decide) ceiling_positive bounds
    (fun parameters _ => denominator_squared side parameters)

/-- The same retained corner image is the true Jacobian action on its entire ordered affine ray path. -/
public theorem image_affine (side : Fin 4) (parameters : Canonical) :
    let point := (fields.get side).points.eval (⟨parameters.re, parameters.im⟩ : Point Rational)
    let matrix := Matrix.RationalFunctions.eval (Point.environment point) slopeExpressions.jacobian
    let first := Point.Vector.transform matrix (sourceVelocities.get side)
    let last := Point.Vector.transform matrix
      (sourceVelocities.get (Sewing.following.get side))
    Grid.image ((fields.get side).coordinates 0) ((fields.get side).coordinates 1) parameters =
      Point.Vector.scale
        ((fields.get side).source.denominator.eval
          (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2)
        ⟨first.x + parameters.im * (last.x - first.x), first.y + parameters.im * (last.y - first.y)⟩ := by
  apply Grid.Jacobian.along_image_affine slopeExpressions
    (fields.get side).points (fields.get side).vectors (fields.get side).result
    (fields.get side).result_original (fields.get side).source (fields.get side).coordinates
    (fields.get side).coordinates_original
    (sourceVelocities.get side) (sourceVelocities.get (Sewing.following.get side))
    (fields.get side).vectors_original parameters
  · rewrite [(fields.get side).points_original]
    exact RationalMap.Contraction.defined _ _ _ _
  · let point := (fields.get side).points.eval (⟨parameters.re, parameters.im⟩ : Point Rational)
    exact slope_defined (⟨point.x, point.y⟩ : Canonical)
  · rfl
  · rfl

/-- The two original source preparations share the actual endpoint where their consecutive differentials meet. -/
public theorem source_meets (side : Fin 4) :
    (sourcePreparations.get side).chartPoint 1 =
      (sourcePreparations.get (Sewing.following.get side)).chartPoint 0 := by
  rewrite [source_point, source_point, Sewing.source_meets]
  rfl

/-- The same retained corner vertex is the next original side's actual starting vertex. -/
private theorem vertex_meets (side : Fin 4) : finishes.get side = starts.get (Sewing.following.get side) := by
  dsimp only [finishes, starts]
  rewrite [vectorOfFn_apply, vectorOfFn_apply, Sewing.source_meets]
  rfl

/-- Every retained corner point follows its original radial path independently of the ray parameter. -/
private theorem point_value (side : Fin 4) (parameters : Canonical) :
    (fields.get side).points.eval (⟨parameters.re, parameters.im⟩ : Point Rational) =
      let actual := Affine.line (⟨0, 0⟩ : Canonical) (finishes.get side - (⟨0, 0⟩ : Canonical)) parameters.re
      (⟨actual.re, actual.im⟩ : Point Rational) := by
  rewrite [(fields.get side).points_original, RationalMap.Contraction.eval,
    RationalMap.Contraction.point_same]
  rfl

/-- The complete terminal corner reads the same physical source endpoint retained by its original side preparation. -/
public theorem terminal_point (side : Fin 4) (time : Rational) :
    (fields.get side).points.eval (⟨1, time⟩ : Point Rational) =
      (sourcePreparations.get side).chartPoint 1 := by
  have actual := point_value side (⟨1, time⟩ : Canonical)
  dsimp only at actual
  rewrite [Affine.line_one] at actual
  have retained : (⟨(finishes.get side).re, (finishes.get side).im⟩ : Point Rational) =
      (sourcePreparations.get side).chartPoint 1 := by
    rewrite [source_point]
    dsimp only [finishes]
    rewrite [vectorOfFn_apply]
    rfl
  exact actual.trans retained

/-- Genuine outgoing side/corner incidence derives the full radial image ratio with both original clearing squares. -/
public theorem leaving_image (side : Fin 4) (scale : Rational) :
    let ratio := (fields.get side).source.denominator.eval
      (Point.environment (⟨scale, 0⟩ : Point Rational)) ^ 2 /
        (Tangent.contractions.get side).source.denominator.eval
          (Point.environment (⟨scale, 1⟩ : Point Rational)) ^ 2
    0 < ratio ∧ Grid.image ((fields.get side).coordinates 0) ((fields.get side).coordinates 1) ⟨scale, 0⟩ =
      Point.Vector.scale ratio (Grid.image ((Tangent.contractions.get side).coordinates 0)
        ((Tangent.contractions.get side).coordinates 1) ⟨scale, 1⟩) := by
  exact Grid.Jacobian.Corner.leaving_image (fields.get side) (Tangent.contractions.get side) rfl scale
    (slope_defined (Affine.line (⟨0, 0⟩ : Canonical) (finishes.get side - (⟨0, 0⟩ : Canonical)) scale))

/-- Genuine incoming side/corner incidence derives the full radial image ratio with both original clearing squares. -/
public theorem entering_image (side : Fin 4) (scale : Rational) :
    let ratio := (fields.get side).source.denominator.eval
      (Point.environment (⟨scale, 1⟩ : Point Rational)) ^ 2 /
        (Tangent.contractions.get (Sewing.following.get side)).source.denominator.eval
          (Point.environment (⟨scale, 0⟩ : Point Rational)) ^ 2
    0 < ratio ∧ Grid.image ((fields.get side).coordinates 0) ((fields.get side).coordinates 1) ⟨scale, 1⟩ =
      Point.Vector.scale ratio (Grid.image ((Tangent.contractions.get (Sewing.following.get side)).coordinates 0)
        ((Tangent.contractions.get (Sewing.following.get side)).coordinates 1) ⟨scale, 0⟩) := by
  exact Grid.Jacobian.Corner.entering_image (fields.get side)
    (Tangent.contractions.get (Sewing.following.get side)) (vertex_meets side) scale
    (slope_defined (Affine.line (⟨0, 0⟩ : Canonical) (finishes.get side - (⟨0, 0⟩ : Canonical)) scale))

end Jacobian.Corner

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
