module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Preparation

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Filled

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data renaming Vector → VectorData
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison Reversal)
open Purelib.Data.Vector (DependentVector)

section WholeSides

variable {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
  {floor : Rational} {prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor}
  (filling : Filled prepared)

/-- The retained filling adopts any positive-parameter signed whole-side bank through its genuine mesh incidence.

Every supplied comparison and reversal remains its actual whole-path
owner. Original side codes, exact mesh cache casts, true physical values
and the saved filling derive the complete turn relation without rebuilding
any scan or assuming a boundary charge.
-/
theorem boundary_whole_turn_zero_of_comparisons {turnParameter : Rational} (positive : 0 < turnParameter)
    (supplied : Comparisons filling.originalPaths turnParameter) (proper : box.Proper)
    (canonical : CanonicalVertices prepared)
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
    (codes : VectorData (List (Fin prepared.leaves.length)) 4)
    (codesOriginal : codes = sideIndices prepared decomposition)
    (slots : VectorData (List (Fin filling.realization.mesh.triangulation.boundary.length)) 4)
    (selected : ∀ side, List.Forall₂ (fun code boundary =>
      filling.realization.incidence.slot (boundaryCorner prepared filling.realization.mesh code side) =
        .boundary boundary)
        (codes side) (slots side))
    (wholeEdges : Fin 4 → PolynomialEdge)
    (whole : ∀ side, Comparison (wholeEdges side) turnParameter ⊕ Reversal (wholeEdges side) turnParameter)
    (wholeUnit : ∀ side, Sum.elim (fun _ => (wholeEdges side).start = 0 ∧ (wholeEdges side).stop = 1)
      (fun _ => (wholeEdges side).start = 1 ∧ (wholeEdges side).stop = 0) (whole side))
    (wholeValues : ∀ side time, value (wholeEdges side) turnParameter time =
      let point := Affine.line (Corners.sideStart box side)
        (Corners.sideFinish box side - Corners.sideStart box side)
        (Sum.elim (fun _ => time) (fun _ => 1 - time) (whole side))
      (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational turnParameter)) :
    Lifted.sum positive
      (fun side : Fin 4 => Sum.elim
        (fun compared : Comparison (wholeEdges side) turnParameter => compared.traversal.turn)
        (fun reversed : Reversal (wholeEdges side) turnParameter => reversed.turn) (whole side))
      (List.ofFn (fun side : Fin 4 => side)) = Lifted.zero positive :=
  Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.boundary_whole_turn_zero_of_comparisons
    prepared filling.realization.mesh filling.realization.gluing filling.realization.incidence
    filling.originalPaths filling.pathReadback filling.originalComparisons filling.comparisonReadback
    positive supplied proper canonical filling.realization.vertices_nodup filling.noReversePair
    decomposition original codes codesOriginal slots selected wholeEdges whole wholeUnit wholeValues

end WholeSides

section CornerInParameter

variable {turnParameter : Rational} (positive : 0 < turnParameter)

variable {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
  {floor : Rational} {prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor}
  (filling : Filled prepared) (supplied : Comparisons filling.originalPaths turnParameter)
  (proper : box.Proper) (canonical : CanonicalVertices prepared)
  (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
  (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
  (codes : VectorData (List (Fin prepared.leaves.length)) 4)
  (codesOriginal : codes = sideIndices prepared decomposition)
  (slots : VectorData (List (Fin filling.realization.mesh.triangulation.boundary.length)) 4)
  (selected : ∀ side, List.Forall₂ (fun code boundary =>
    filling.realization.incidence.slot (boundaryCorner prepared filling.realization.mesh code side) =
      .boundary boundary)
      (codes side) (slots side))
  {firstEdge physicalEdge topEdge rawEdge : PolynomialEdge}
  (first : Comparison firstEdge turnParameter) (physical : Comparison physicalEdge turnParameter)
  (top : Comparison topEdge turnParameter) (raw : Comparison rawEdge turnParameter)
  (backward : Reversal rawEdge.reverse turnParameter)
  (firstUnit : firstEdge.start = 0 ∧ firstEdge.stop = 1)
  (physicalUnit : physicalEdge.start = 0 ∧ physicalEdge.stop = 1)
  (topUnit : topEdge.start = 0 ∧ topEdge.stop = 1) (rawUnit : rawEdge.start = 0 ∧ rawEdge.stop = 1)
  (bottomValue : ∀ time, value firstEdge turnParameter time =
    let point := Affine.line (Corners.sideStart box 0) (Corners.sideFinish box 0 - Corners.sideStart box 0) time
    let actual := image horizontal vertical point
    (⟨actual.x, actual.y⟩ : Pair Rational turnParameter))
  (rightValue : ∀ time, value physicalEdge turnParameter time =
    let point := Affine.line (Corners.sideStart box 1) (Corners.sideFinish box 1 - Corners.sideStart box 1) time
    let actual := image horizontal vertical point
    (⟨actual.x, actual.y⟩ : Pair Rational turnParameter))
  (topValue : ∀ time, value topEdge turnParameter time =
    let point := Affine.line (Corners.sideStart box 2) (Corners.sideFinish box 2 - Corners.sideStart box 2) time
    let actual := image horizontal vertical point
    (⟨actual.x, actual.y⟩ : Pair Rational turnParameter))
  (leftValue : ∀ time, value rawEdge.reverse turnParameter time =
    let point := Affine.line (Corners.sideStart box 3)
      (Corners.sideFinish box 3 - Corners.sideStart box 3) (1 - time)
    let actual := image horizontal vertical point
    (⟨actual.x, actual.y⟩ : Pair Rational turnParameter))

include positive supplied proper canonical original codesOriginal selected firstUnit physicalUnit topUnit rawUnit
  bottomValue rightValue topValue leftValue

/-- Four actual signed whole-side owners inherit zero complete turn from their retained geometric grid filling.

The independent comparisons and actual raw reversal remain supplied
objects. Original computed side codes, checked slots and genuine all-time
image readbacks derive cancellation through the supplied same-path scans;
the positive parameter and original mesh path bank stay explicit.
No boundary turn, scanner count or balance certificate is assumed.
-/
theorem signed_turn_zero_of_comparisons :
    Lifted.compose first.traversal.turn (Lifted.compose physical.traversal.turn
      (Lifted.compose top.traversal.turn backward.turn)) = Lifted.zero positive := by
  let edges : VectorData PolynomialEdge 4 :=
    .cons firstEdge (.cons physicalEdge (.cons topEdge (.cons rawEdge.reverse .nil)))
  let whole : DependentVector (fun side =>
      Comparison (edges side) turnParameter ⊕ Reversal (edges side) turnParameter) :=
    .cons (.inl first) (.cons (.inl physical) (.cons (.inl top) (.cons (.inr backward) .nil)))
  have unit (side : Fin 4) : Sum.elim
      (fun _ => (edges side).start = 0 ∧ (edges side).stop = 1)
      (fun _ => (edges side).start = 1 ∧ (edges side).stop = 0) (whole.get side) := by
    refine Fin.cases ?_ (fun side => Fin.cases ?_ (fun side =>
      Fin.cases ?_ (fun side => Fin.cases ?_ (fun empty => Fin.elim0 empty) side) side) side) side
    · exact firstUnit
    · exact physicalUnit
    · exact topUnit
    · exact ⟨rawUnit.2, rawUnit.1⟩
  have values (side : Fin 4) (time : Rational) : value (edges side) turnParameter time =
      let point := Affine.line (Corners.sideStart box side) (Corners.sideFinish box side - Corners.sideStart box side)
        (Sum.elim (fun _ => time) (fun _ => 1 - time) (whole.get side))
      let actual := image horizontal vertical point
      (⟨actual.x, actual.y⟩ : Pair Rational turnParameter) := by
    refine Fin.cases ?_ (fun side => Fin.cases ?_ (fun side =>
      Fin.cases ?_ (fun side => Fin.cases ?_ (fun empty => Fin.elim0 empty) side) side) side) side
    · exact bottomValue time
    · exact rightValue time
    · exact topValue time
    · exact leftValue time
  have actual := boundary_whole_turn_zero_of_comparisons filling positive supplied proper canonical
    decomposition original codes codesOriginal slots selected edges whole.get unit values
  change Lifted.compose first.traversal.turn (Lifted.compose physical.traversal.turn
    (Lifted.compose top.traversal.turn (Lifted.compose backward.turn (Lifted.zero positive)))) = _ at actual
  exact (congrArg (fun tail => Lifted.compose first.traversal.turn
    (Lifted.compose physical.traversal.turn (Lifted.compose top.traversal.turn tail)))
    (Lifted.compose_zero positive backward.turn)).symm.trans actual

end CornerInParameter

/-- Four actual signed whole-side owners inherit zero complete turn from their retained geometric grid filling.

The independent comparisons and actual raw reversal remain supplied
objects. Original computed side codes, checked slots and genuine all-time
image readbacks derive cancellation through the same stored leaf scans;
no boundary turn, scanner count or balance certificate is assumed.
-/
theorem signed_turn_zero
    {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
    {floor : Rational} {prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor}
    (filling : Filled prepared) (proper : box.Proper) (canonical : CanonicalVertices prepared)
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
    (codes : VectorData (List (Fin prepared.leaves.length)) 4)
    (codesOriginal : codes = sideIndices prepared decomposition)
    (slots : VectorData (List (Fin filling.realization.mesh.triangulation.boundary.length)) 4)
    (selected : ∀ side, List.Forall₂ (fun code boundary =>
      filling.realization.incidence.slot (boundaryCorner prepared filling.realization.mesh code side) =
        .boundary boundary)
        (codes side) (slots side))
    {firstEdge physicalEdge topEdge rawEdge : PolynomialEdge}
    (first : Comparison firstEdge (1 : Rational)) (physical : Comparison physicalEdge (1 : Rational))
    (top : Comparison topEdge (1 : Rational))
    (backward : Reversal rawEdge.reverse (1 : Rational))
    (firstUnit : firstEdge.start = 0 ∧ firstEdge.stop = 1)
    (physicalUnit : physicalEdge.start = 0 ∧ physicalEdge.stop = 1)
    (topUnit : topEdge.start = 0 ∧ topEdge.stop = 1) (rawUnit : rawEdge.start = 0 ∧ rawEdge.stop = 1)
    (bottomValue : ∀ time, value firstEdge (1 : Rational) time =
      let point := Affine.line (Corners.sideStart box 0) (Corners.sideFinish box 0 - Corners.sideStart box 0) time
      let actual := image horizontal vertical point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (rightValue : ∀ time, value physicalEdge (1 : Rational) time =
      let point := Affine.line (Corners.sideStart box 1) (Corners.sideFinish box 1 - Corners.sideStart box 1) time
      let actual := image horizontal vertical point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (topValue : ∀ time, value topEdge (1 : Rational) time =
      let point := Affine.line (Corners.sideStart box 2) (Corners.sideFinish box 2 - Corners.sideStart box 2) time
      let actual := image horizontal vertical point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (leftValue : ∀ time, value rawEdge.reverse (1 : Rational) time =
      let point := Affine.line (Corners.sideStart box 3)
        (Corners.sideFinish box 3 - Corners.sideStart box 3) (1 - time)
      let actual := image horizontal vertical point
      (⟨actual.x, actual.y⟩ : Pair Rational 1)) :
    Lifted.compose first.traversal.turn (Lifted.compose physical.traversal.turn
      (Lifted.compose top.traversal.turn backward.turn)) = Lifted.zero (by decide) := by
  exact signed_turn_zero_of_comparisons (positive := by decide) filling filling.originalComparisons
    proper canonical decomposition original codes codesOriginal slots selected
    first physical top backward firstUnit physicalUnit topUnit rawUnit bottomValue rightValue topValue leftValue

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Filled
