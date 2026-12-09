module

import TestPurelib.Geometry.Annulus
import TestPurelib.Topology.Surface.Relabeling
import Purelib.Geometry.Surfaces.Triangulation.Realization.Relabeling
import Purelib.Geometry.Surfaces.Triangulation.Realization.Isometry
import Purelib.Geometry.Surfaces.Triangulation.Turning.Transport
import Purelib.Geometry.Surfaces.Triangulation.Refinement.Transport
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Topology.Polygon.Stokes.Relabeling

/-!
# Whole original annulus chart transports

All six original faces and six actual paired cells use the same retained
annulus realization. An explicit vertex swap preserves every source cache.
A nonidentity shear of determinant two and a nonzero translation use actual
target metric determinant one quarter; the whole target bank adopts the
original quadrance caches while deriving its own vector/direction transports.
-/

namespace TestPurelib.Geometry.SurfaceIsometries

open TestPurelib.Topology
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Point.Affine (translationPoint)
open Purelib.Geometry.Surfaces.Triangulation (FaceData FaceBank Realization)
open Purelib.Geometry.Surfaces.Triangulation (Refinement)
open Purelib.Topology.Surface.Triangulation (Corner Manifold)
open Purelib.Geometry.Surfaces.Triangulation.Turning (Expression Balance CommonParameter)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)

/-- Relabel the actual original metric annulus through the same certified original vertex swap as its topology. -/
private def relabeled := Annulus.realization.relabel Surface.Relabeling.annulusVertices

/-- Every relabeled original face executes the same entire original retained quadrance vector. -/
example (index : Fin 6) : (relabeled.face index).quadrances = (Annulus.realization.face index).quadrances :=
  FaceBank.relabel_quadrances Annulus.realization.bank Surface.Relabeling.annulusVertices index

/-- The whole relabeled realization has every actual target seam match, with its original internal-cell positions. -/
example (index : Fin
    (Surface.Annulus.owner.mapVertices Surface.Relabeling.annulusVertices.forward).internalEdges.length) :
    Realization.MatchedEdge Surface.Relabeling.annulus relabeled.bank index := relabeled.matched index

/-- The original supplied shear has positive determinant two and is not an orthogonal-coordinate assumption. -/
private def shear : Matrix2.Invertible Rational := ⟨⟨2, 1, 0, 1⟩, by decide⟩

/-- The actual target metric compensates for this same original nonidentity coordinate shear. -/
private def form : Gram Rational := Gram.ofCoefficients (1 / 4) (-1 / 4) (5 / 4)

/-- The target metric has its independently checked strictly positive minors. -/
private theorem positive : form.Positive := by constructor <;> decide

/-- Retain the actual target pullback once, outside the original face-entry producer. -/
private def pullback := form.pullback shear.matrix

/-- The base chart isometry retains one determinant factor and one actual pullback cache for the whole face family. -/
private def base : Gram.Isometry (Gram.ofCoefficients 1 0 1) form shear :=
  Gram.Isometry.ofPullback 2 (by decide) (by decide) pullback rfl (by apply Matrix2.ext <;> decide)

/-- The supplied nonzero chart translation is retained separately from the original matrix. -/
private def shift : Point Rational := ⟨3, -4⟩

/-- Transform the actual retained original coordinate points into this original face's supplied target input. -/
private def targetData (index : Fin 6) : FaceData :=
  ⟨form, vectorOfFn (fun position => translationPoint shift.x shift.y
    (transform shear.matrix ((Annulus.inputs index).points position)))⟩

/-- Materialize each original face's actual target input once. -/
private def inputs : VectorData FaceData 6 := vectorOfFn targetData

/-- Every target input lookup returns its same retained original target coordinate bank. -/
private theorem inputs_eq (index : Fin 6) : inputs index = targetData index := vectorOfFn_apply targetData index

/-- Retain the same supplied matrix once in each actual original face slot. -/
private def maps : VectorData (Matrix2.Invertible Rational) 6 := vectorOfFn (fun _ => shear)

/-- Each matrix lookup reads the same original supplied invertible shear. -/
private theorem maps_eq (index : Fin 6) : maps index = shear := vectorOfFn_apply (fun _ => shear) index

/-- Retain the same supplied translation point in the actual original face bank. -/
private def shifts : VectorData (Point Rational) 6 := vectorOfFn (fun _ => shift)

/-- Every translation lookup reads the same original supplied shift point. -/
private theorem shifts_eq (index : Fin 6) : shifts index = shift := vectorOfFn_apply (fun _ => shift) index

/-- Each original face transport adopts the same retained factor and pullback caches, rather than recomputing them. -/
private def change (index : Fin 6) : Gram.Isometry (Annulus.inputs index).form (inputs index).form (maps index) :=
  Gram.Isometry.ofPullback base.factor (by rewrite [maps_eq]; exact base.factor_eq) base.positive base.pullback
    (by rewrite [inputs_eq, maps_eq]; exact base.pullback_eq)
    (by rewrite [Annulus.inputs_form]; exact base.matrix_eq)

/-- Materialize the same original per-face chart-isometry certificates once before constructing target faces. -/
private def changes := DependentVector.ofFn change

/-- Every supplied target chart has the same checked positive target metric. -/
private theorem targetPositive (index : Fin 6) : (inputs index).form.Positive := by
  rewrite [inputs_eq]
  exact positive

/-- All target coordinates are independently the actual retained matrix image and translation of their source points. -/
private theorem points (index : Fin 6) :
    (Annulus.inputs index).IsometricPoints (inputs index) (maps index) (shifts index) := by
  intro position
  rewrite [inputs_eq, maps_eq, shifts_eq]
  dsimp only [targetData]
  exact vectorOfFn_apply _ position

/-- Construct the full six-face target realization from the same original source and retained isometry banks. -/
private def comparison := Realization.Isometry.ofRealization Annulus.realization inputs maps changes shifts
  targetPositive points

/-- The actual target bank adopts each entire original source quadrance vector literally. -/
example (index : Fin 6) : (comparison.realization.face index).quadrances =
    (Annulus.realization.face index).quadrances := comparison.face_quadrances index

/-- Every actual original target paired cell obtains its metric match from that same retained source-cell match. -/
example (index : Fin Surface.Annulus.owner.internalEdges.length) :
    Realization.MatchedEdge Surface.Annulus.surface comparison.realization.bank index :=
  comparison.realization.matched index

/-- Every target cached outgoing vector uses the same original shear matrix on its actual original source vector. -/
example (index : Fin 6) (position : Fin 3) : (comparison.realization.face index).triangle.edgeVectorAt position =
    transform shear.matrix ((Annulus.realization.face index).triangle.edgeVectorAt position) := by
  have actual := comparison.face_edgeVector index position
  rewrite [maps_eq] at actual
  exact actual

/-- Every target direction follows the exact retained original face's parameter map, including its factor. -/
example (index : Fin 6) (position : Fin 3) : (comparison.realization.face index).directions position =
    Direction.transport (changes.get index).parameterMap ((Annulus.realization.face index).directions position) :=
  comparison.face_directions index position

/-- Every actual supplied target face has parameter one quarter, distinct from the source Euclidean parameter one. -/
example (index : Fin 6) : (inputs index).form.determinant = 1 / 4 := by
  rewrite [inputs_eq]
  change form.determinant = 1 / 4
  decide

/-- Every actual retained chart change has the original same nonunit determinant factor two. -/
example (index : Fin 6) : (changes.get index).factor = 2 :=
  congrArg (fun value => value.factor) (DependentVector.ofFn_get change index)

/-- The actual target corner lift uses the same original retained parameter map and complete winding. -/
example (index : Fin 6) (position : Fin 3) : (comparison.realization.face index).cornerTurn position =
    Lifted.transport (changes.get index).parameterMap (changes.get index).positive
      (comparison.realization.face index).positive.2 ((Annulus.realization.face index).cornerTurn position) :=
  comparison.face_cornerTurn index position

/-- Compose the actual supplied chart-isometry transport with the same original vertex relabeling. -/
private def both := comparison.realization.relabel Surface.Relabeling.annulusVertices

/-- Both original transports compose while executing the same retained original quadrance vector at every face. -/
example (index : Fin 6) : (both.face index).quadrances = (Annulus.realization.face index).quadrances :=
  (FaceBank.relabel_quadrances comparison.realization.bank Surface.Relabeling.annulusVertices index).trans
    (comparison.face_quadrances index)

/-- The actual nonunit chart changes construct the common evaluator on their original target face bank. -/
private def common := Annulus.common.rechart comparison

/-- Every target common-map factor is the original unit factor divided by the retained chart determinant two. -/
example (index : Fin 6) : (common.maps.get index).factor = (Annulus.common.maps.get index).factor * 2⁻¹ := by
  have actual := Annulus.common.rechart_factor comparison index
  have retained : (changes.get index).factor = 2 :=
    congrArg (fun value => value.factor) (DependentVector.ofFn_get change index)
  rewrite [retained] at actual
  exact actual

/-- Every actual original corner has its same lifted reading through the constructed target evaluator. -/
example (occurrence : Purelib.Topology.Surface.Triangulation.Corner Surface.Annulus.owner) :
    common.corner occurrence = Annulus.common.corner occurrence := Annulus.common.rechart_corner comparison occurrence

/-- Every signed expression, including arbitrary reversal and full windings, preserves its original evaluation. -/
example (value : Expression Annulus.realization.bank) :
    (value.rechart comparison).evaluate common = value.evaluate Annulus.common :=
  value.evaluate_rechart Annulus.common comparison

/-- The actual source balance derives a target balance using the same original face positions and target dissections. -/
example {left right : Expression Annulus.realization.bank} (derivation : Balance Annulus.realization.bank left right) :
    Balance comparison.realization.bank (left.rechart comparison) (right.rechart comparison)
      := derivation.rechart comparison

/-- Every target vertex expression is the actual same original link contribution after its chart change. -/
example (vertex : Fin 6) :
    (Expression.vertexContribution (realization := Annulus.realization.bank)
      (orders := Surface.Annulus.orders) vertex).rechart comparison =
      Expression.vertexContribution (realization := comparison.realization.bank)
        (orders := Surface.Annulus.orders) vertex :=
  Expression.rechart_vertexContribution comparison vertex

/-- Relabeled common evaluation executes the entire same retained original source map bank. -/
example : (Annulus.common.relabel Surface.Relabeling.annulusVertices).maps = Annulus.common.maps := rfl

/-- Every actual relabeled vertex contribution has the transported original parent and whole signed evaluation. -/
example (vertex : Fin 6) :
    (Expression.vertexContribution (realization := Annulus.realization.bank)
      (orders := Surface.Annulus.orders) vertex).relabel
        Surface.Relabeling.annulusVertices =
      Expression.vertexContribution (realization := relabeled.bank)
        (orders := Manifold.relabelOrders Surface.Relabeling.annulusVertices Surface.Annulus.orders)
        (Surface.Relabeling.annulusVertices.forward vertex) :=
  Expression.relabel_vertexContribution Surface.Relabeling.annulusVertices vertex

/-- Arbitrary original signed expressions preserve their evaluation under the actual surface vertex relabeling. -/
example (value : Expression Annulus.realization.bank) :
    (value.relabel Surface.Relabeling.annulusVertices).evaluate
        (Annulus.common.relabel Surface.Relabeling.annulusVertices) = value.evaluate Annulus.common :=
  value.evaluate_relabel Annulus.common Surface.Relabeling.annulusVertices

/-- The actual relabeled target receives every retained original geometric balance derivation. -/
example {left right : Expression Annulus.realization.bank} (derivation : Balance Annulus.realization.bank left right) :
    Balance relabeled.bank (left.relabel Surface.Relabeling.annulusVertices)
      (right.relabel Surface.Relabeling.annulusVertices) := derivation.relabel Surface.Relabeling.annulusVertices

/-- The geometric comparison retains the actual original chart matrix at each singleton corner leaf. -/
private def chartRefinement := Refinement.rechart comparison

/-- Every geometric chart-refinement leaf refers to the same original nominal face-corner occurrence. -/
example (occurrence : Corner Surface.Annulus.owner) : chartRefinement.fiber occurrence = [occurrence] :=
  Refinement.rechart_fiber comparison occurrence

/-- The whole cached geometric tree independently derives the target corner sum from its actual source rays. -/
example (occurrence : Corner Surface.Annulus.owner) :
    Lifted.sum common.positive common.corner (chartRefinement.fiber occurrence) =
      Lifted.transport ((chartRefinement.sourceMaps common.maps).get occurrence.face)
        (chartRefinement.sourceMaps_positive common.maps common.factor_positive occurrence.face) common.positive
        ((Annulus.realization.face occurrence.face).cornerTurn occurrence.position) :=
  chartRefinement.corner_lifted_sum common.maps common.factor_positive common.positive occurrence

/-- The actual relabeling comparison retains the original cached rays and each actual transported occurrence. -/
example (occurrence : Corner Surface.Annulus.owner) :
    (Refinement.relabel Annulus.realization Surface.Relabeling.annulusVertices).fiber occurrence =
      [occurrence.map Surface.Relabeling.annulusVertices.forward] :=
  Refinement.relabel_fiber Surface.Relabeling.annulusVertices occurrence

/-- Retain an actual source face derivation through a corner refinement, nonidentity rechart and vertex relabeling. -/
private def repeatedBalance (index : Fin 6) :=
  (Balance.refine (Refinement.identity Annulus.realization)
    (Balance.ofFace (realization := Annulus.realization.bank) index)).rechart comparison
      |>.relabel Surface.Relabeling.annulusVertices

/-- The actual original triangle expression retains its three original corner occurrences. -/
private def sourceTriangle (index : Fin 6) : Expression Annulus.realization.bank :=
  .add (.add (.corner ⟨index, 0⟩) (.corner ⟨index, 1⟩)) (.corner ⟨index, 2⟩)

/-- The same actual expression passes through each retained geometric refinement in the nested chain. -/
private def repeatedExpression (index : Fin 6) : Expression both.bank :=
  (sourceTriangle index).refine Annulus.realization.bank (Refinement.identity Annulus.realization).fiber
    |>.rechart comparison |>.relabel Surface.Relabeling.annulusVertices

/-- Every nested geometric derivation retains a sound complete-turn evaluation under its actual final common bank. -/
example (index : Fin 6) : (repeatedExpression index).evaluate
    (common.relabel Surface.Relabeling.annulusVertices) = Lifted.halfTurn common.positive := by
  have actual := (repeatedBalance index).evaluate_eq (common.relabel Surface.Relabeling.annulusVertices)
  change (repeatedExpression index).evaluate (common.relabel Surface.Relabeling.annulusVertices) =
    Expression.evaluate (common.relabel Surface.Relabeling.annulusVertices) (.half 1) at actual
  exact actual.trans (Expression.evaluate_half_one _)

end TestPurelib.Geometry.SurfaceIsometries
