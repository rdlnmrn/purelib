module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Connector
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment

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
open Purelib.Data.Gaussian.Basic (Canonical)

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

/-- Genuine negative-ray connector geometry derives the physical corner reading against its same raw comparison.

The original affine top and previous connector keep both independent
covers and true coordinate products. Their all-time negative relation
preserves the complete lifted turn. The supplied raw reversal's original
constructor readback and the actual grid filling then derive the local
corner equation, retaining both endpoint connector contributions.
-/
theorem corner_turn_of_comparisons {previousEdge : PolynomialEdge} (previous : Comparison previousEdge turnParameter)
    (previousUnit : previousEdge.start = 0 ∧ previousEdge.stop = 1)
    (firstPoint lastPoint : Canonical)
    (real : ∀ time, topEdge.realPart.eval time = firstPoint.re + time * (lastPoint.re - firstPoint.re))
    (imaginary : ∀ time, topEdge.imagPart.eval time = firstPoint.im + time * (lastPoint.im - firstPoint.im))
    (opposite : ∀ time, value previousEdge turnParameter time = -value topEdge turnParameter time)
    (topAxis previousAxis : Bool) (topProducts : Winding.Comparison.CoordinateProducts top topAxis)
    (previousProducts : Winding.Comparison.CoordinateProducts previous previousAxis)
    (backwardOriginal : backward = Reversal.ofComparison raw) :
    Lifted.compose first.traversal.turn
      (Lifted.compose physical.traversal.turn previous.traversal.turn) = raw.traversal.turn := by
  have sameTurn : previous.traversal.turn = top.traversal.turn := by
    exact Winding.Comparison.turn_eq_of_opposite_affine
      (parameter := turnParameter) (firstEdge := topEdge) (secondEdge := previousEdge)
      top previous firstPoint lastPoint real imaginary topUnit.1 topUnit.2 previousUnit.1 previousUnit.2
      opposite topAxis previousAxis topProducts previousProducts
  let prependTurns (turn : Lifted turnParameter) : Lifted turnParameter :=
    Lifted.compose first.traversal.turn (Lifted.compose physical.traversal.turn turn)
  have actual : prependTurns top.traversal.turn = raw.traversal.turn := by
    exact connector_turn_of_comparisons (turnParameter := turnParameter) (positive := positive) filling supplied
      proper canonical decomposition original codes codesOriginal slots selected
      first physical top raw backward firstUnit physicalUnit topUnit rawUnit bottomValue rightValue topValue leftValue
      backwardOriginal
  have carried : prependTurns previous.traversal.turn = prependTurns top.traversal.turn :=
    congrArg prependTurns sameTurn
  exact carried.trans actual

end CornerInParameter

/-- Genuine negative-ray connector geometry derives the physical corner reading against its same raw comparison.

The original affine top and previous connector keep both independent
covers and true coordinate products. Their all-time negative relation
preserves the complete lifted turn. The supplied raw reversal's original
constructor readback and the actual grid filling then derive the local
corner equation, retaining both endpoint connector contributions.
-/
theorem corner_turn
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
    (top : Comparison topEdge (1 : Rational)) (raw : Comparison rawEdge (1 : Rational))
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
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    {previousEdge : PolynomialEdge} (previous : Comparison previousEdge (1 : Rational))
    (previousUnit : previousEdge.start = 0 ∧ previousEdge.stop = 1)
    (firstPoint lastPoint : Canonical)
    (real : ∀ time, topEdge.realPart.eval time = firstPoint.re + time * (lastPoint.re - firstPoint.re))
    (imaginary : ∀ time, topEdge.imagPart.eval time = firstPoint.im + time * (lastPoint.im - firstPoint.im))
    (opposite : ∀ time, value previousEdge (1 : Rational) time = -value topEdge (1 : Rational) time)
    (topAxis previousAxis : Bool) (topProducts : Winding.Comparison.CoordinateProducts top topAxis)
    (previousProducts : Winding.Comparison.CoordinateProducts previous previousAxis)
    (backwardOriginal : backward = Reversal.ofComparison raw) :
    Lifted.compose first.traversal.turn
      (Lifted.compose physical.traversal.turn previous.traversal.turn) = raw.traversal.turn := by
  exact corner_turn_of_comparisons (positive := by decide) filling filling.originalComparisons
    proper canonical decomposition original codes codesOriginal slots selected
    first physical top raw backward firstUnit physicalUnit topUnit rawUnit bottomValue rightValue topValue leftValue
    previous previousUnit firstPoint lastPoint real imaginary opposite topAxis previousAxis
    topProducts previousProducts backwardOriginal

section Words

/-- Actual filled corner geometry derives the complete finite connector and corner inventory.

Every occurrence keeps its own prepared grid, checked filling, computed
side codes, selected slots, a supplied same-path mesh bank, five independent comparisons and the same
original raw reversal. True whole-image and negative-affine geometry
supply each local identity before the ordered finite fold is taken;
no turn equality, count or proposed balance is an input.
-/
theorem corner_sum_of_comparisons {turnParameter : Rational} (positive : 0 < turnParameter)
    {Item : Type u} (items : List Item)
    (boxes : Item → Box) (horizontal vertical : Item → Sparse Rational 2)
    (horizontalBounds verticalBounds : Item → Horner) (floors : Item → Rational)
    (prepared : ∀ item, Prepared (boxes item) (horizontal item) (vertical item)
      (horizontalBounds item) (verticalBounds item) (floors item))
    (fillings : ∀ item, Filled (prepared item))
    (supplied : ∀ item, Comparisons (fillings item).originalPaths turnParameter)
    (proper : ∀ item, (boxes item).Proper) (canonical : ∀ item, CanonicalVertices (prepared item))
    (decompositions : ∀ item, PreparedBoxPartitions.SideDecomposition (prepared item).actualDepth)
    (decomposed : ∀ item, decompositions item = PreparedBoxPartitions.decomposeSides (prepared item).actualDepth)
    (codes : ∀ item, VectorData (List (Fin (prepared item).leaves.length)) 4)
    (codesOriginal : ∀ item, codes item = sideIndices (prepared item) (decompositions item))
    (slots : ∀ item, VectorData (List (Fin (fillings item).realization.mesh.triangulation.boundary.length)) 4)
    (selected : ∀ item side, List.Forall₂ (fun code boundary =>
      (fillings item).realization.incidence.slot
        (boundaryCorner (prepared item) (fillings item).realization.mesh code side) = .boundary boundary)
      (codes item side) (slots item side))
    (firstEdges physicalEdges topEdges rawEdges previousEdges : Item → PolynomialEdge)
    (first : ∀ item, Comparison (firstEdges item) turnParameter)
    (physical : ∀ item, Comparison (physicalEdges item) turnParameter)
    (top : ∀ item, Comparison (topEdges item) turnParameter)
    (raw : ∀ item, Comparison (rawEdges item) turnParameter)
    (previous : ∀ item, Comparison (previousEdges item) turnParameter)
    (backward : ∀ item, Reversal (rawEdges item).reverse turnParameter)
    (firstUnit : ∀ item, (firstEdges item).start = 0 ∧ (firstEdges item).stop = 1)
    (physicalUnit : ∀ item, (physicalEdges item).start = 0 ∧ (physicalEdges item).stop = 1)
    (topUnit : ∀ item, (topEdges item).start = 0 ∧ (topEdges item).stop = 1)
    (rawUnit : ∀ item, (rawEdges item).start = 0 ∧ (rawEdges item).stop = 1)
    (previousUnit : ∀ item, (previousEdges item).start = 0 ∧ (previousEdges item).stop = 1)
    (bottomValue : ∀ item time, value (firstEdges item) turnParameter time =
      let point := Affine.line (Corners.sideStart (boxes item) 0)
        (Corners.sideFinish (boxes item) 0 - Corners.sideStart (boxes item) 0) time
      let actual := image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational turnParameter))
    (rightValue : ∀ item time, value (physicalEdges item) turnParameter time =
      let point := Affine.line (Corners.sideStart (boxes item) 1)
        (Corners.sideFinish (boxes item) 1 - Corners.sideStart (boxes item) 1) time
      let actual := image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational turnParameter))
    (topValue : ∀ item time, value (topEdges item) turnParameter time =
      let point := Affine.line (Corners.sideStart (boxes item) 2)
        (Corners.sideFinish (boxes item) 2 - Corners.sideStart (boxes item) 2) time
      let actual := image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational turnParameter))
    (leftValue : ∀ item time, value (rawEdges item).reverse turnParameter time =
      let point := Affine.line (Corners.sideStart (boxes item) 3)
        (Corners.sideFinish (boxes item) 3 - Corners.sideStart (boxes item) 3) (1 - time)
      let actual := image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational turnParameter))
    (firstPoints lastPoints : Item → Canonical)
    (real : ∀ item time, (topEdges item).realPart.eval time =
      (firstPoints item).re + time * ((lastPoints item).re - (firstPoints item).re))
    (imaginary : ∀ item time, (topEdges item).imagPart.eval time =
      (firstPoints item).im + time * ((lastPoints item).im - (firstPoints item).im))
    (opposite : ∀ item time,
      value (previousEdges item) turnParameter time = -value (topEdges item) turnParameter time)
    (topAxes previousAxes : Item → Bool)
    (topProducts : ∀ item, Winding.Comparison.CoordinateProducts (top item) (topAxes item))
    (previousProducts : ∀ item, Winding.Comparison.CoordinateProducts (previous item) (previousAxes item))
    (backwardOriginal : ∀ item, backward item = Reversal.ofComparison (raw item)) :
    Lifted.compose (Lifted.sum positive (fun item => (first item).traversal.turn) items)
      (Lifted.compose (Lifted.sum positive (fun item => (physical item).traversal.turn) items)
        (Lifted.sum positive (fun item => (previous item).traversal.turn) items)) =
      Lifted.sum positive (fun item => (raw item).traversal.turn) items := by
  let initial := fun item => (first item).traversal.turn
  let middle := fun item => (physical item).traversal.turn
  let final := fun item => (previous item).traversal.turn
  let reference := fun item => (raw item).traversal.turn
  have each (item : Item) : Lifted.compose (initial item) (Lifted.compose (middle item) (final item)) =
      reference item :=
    corner_turn_of_comparisons (positive := positive) (fillings item) (supplied item)
      (proper item) (canonical item) (decompositions item) (decomposed item)
      (codes item) (codesOriginal item) (slots item) (selected item) (first item) (physical item) (top item)
      (raw item) (backward item) (firstUnit item) (physicalUnit item) (topUnit item) (rawUnit item)
      (bottomValue item) (rightValue item) (topValue item) (leftValue item) (previous item) (previousUnit item)
      (firstPoints item) (lastPoints item) (real item) (imaginary item) (opposite item)
      (topAxes item) (previousAxes item) (topProducts item) (previousProducts item) (backwardOriginal item)
  have all := Lifted.sum_congr positive items
    (fun item => Lifted.compose (initial item) (Lifted.compose (middle item) (final item))) reference
    (fun item _member => each item)
  have inner := Lifted.sum_compose positive middle final items
  have outer := Lifted.sum_compose positive initial
    (fun item => Lifted.compose (middle item) (final item)) items
  exact (outer.trans (congrArg (Lifted.compose (Lifted.sum positive initial items)) inner)).symm.trans all

/-- Actual filled corner geometry derives the complete finite connector and corner inventory.

Every occurrence keeps its own prepared grid, checked filling, computed
side codes, selected slots, five independent comparisons and the same
original raw reversal. True whole-image and negative-affine geometry
supply each local identity before the ordered finite fold is taken;
no turn equality, count or proposed balance is an input.
-/
theorem corner_sum {Item : Type u} (items : List Item)
    (boxes : Item → Box) (horizontal vertical : Item → Sparse Rational 2)
    (horizontalBounds verticalBounds : Item → Horner) (floors : Item → Rational)
    (prepared : ∀ item, Prepared (boxes item) (horizontal item) (vertical item)
      (horizontalBounds item) (verticalBounds item) (floors item))
    (fillings : ∀ item, Filled (prepared item))
    (proper : ∀ item, (boxes item).Proper) (canonical : ∀ item, CanonicalVertices (prepared item))
    (decompositions : ∀ item, PreparedBoxPartitions.SideDecomposition (prepared item).actualDepth)
    (decomposed : ∀ item, decompositions item = PreparedBoxPartitions.decomposeSides (prepared item).actualDepth)
    (codes : ∀ item, VectorData (List (Fin (prepared item).leaves.length)) 4)
    (codesOriginal : ∀ item, codes item = sideIndices (prepared item) (decompositions item))
    (slots : ∀ item, VectorData (List (Fin (fillings item).realization.mesh.triangulation.boundary.length)) 4)
    (selected : ∀ item side, List.Forall₂ (fun code boundary =>
      (fillings item).realization.incidence.slot
        (boundaryCorner (prepared item) (fillings item).realization.mesh code side) = .boundary boundary)
      (codes item side) (slots item side))
    (firstEdges physicalEdges topEdges rawEdges previousEdges : Item → PolynomialEdge)
    (first : ∀ item, Comparison (firstEdges item) (1 : Rational))
    (physical : ∀ item, Comparison (physicalEdges item) (1 : Rational))
    (top : ∀ item, Comparison (topEdges item) (1 : Rational))
    (raw : ∀ item, Comparison (rawEdges item) (1 : Rational))
    (previous : ∀ item, Comparison (previousEdges item) (1 : Rational))
    (backward : ∀ item, Reversal (rawEdges item).reverse (1 : Rational))
    (firstUnit : ∀ item, (firstEdges item).start = 0 ∧ (firstEdges item).stop = 1)
    (physicalUnit : ∀ item, (physicalEdges item).start = 0 ∧ (physicalEdges item).stop = 1)
    (topUnit : ∀ item, (topEdges item).start = 0 ∧ (topEdges item).stop = 1)
    (rawUnit : ∀ item, (rawEdges item).start = 0 ∧ (rawEdges item).stop = 1)
    (previousUnit : ∀ item, (previousEdges item).start = 0 ∧ (previousEdges item).stop = 1)
    (bottomValue : ∀ item time, value (firstEdges item) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 0)
        (Corners.sideFinish (boxes item) 0 - Corners.sideStart (boxes item) 0) time
      let actual := image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (rightValue : ∀ item time, value (physicalEdges item) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 1)
        (Corners.sideFinish (boxes item) 1 - Corners.sideStart (boxes item) 1) time
      let actual := image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (topValue : ∀ item time, value (topEdges item) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 2)
        (Corners.sideFinish (boxes item) 2 - Corners.sideStart (boxes item) 2) time
      let actual := image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (leftValue : ∀ item time, value (rawEdges item).reverse (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 3)
        (Corners.sideFinish (boxes item) 3 - Corners.sideStart (boxes item) 3) (1 - time)
      let actual := image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (firstPoints lastPoints : Item → Canonical)
    (real : ∀ item time, (topEdges item).realPart.eval time =
      (firstPoints item).re + time * ((lastPoints item).re - (firstPoints item).re))
    (imaginary : ∀ item time, (topEdges item).imagPart.eval time =
      (firstPoints item).im + time * ((lastPoints item).im - (firstPoints item).im))
    (opposite : ∀ item time,
      value (previousEdges item) (1 : Rational) time = -value (topEdges item) (1 : Rational) time)
    (topAxes previousAxes : Item → Bool)
    (topProducts : ∀ item, Winding.Comparison.CoordinateProducts (top item) (topAxes item))
    (previousProducts : ∀ item, Winding.Comparison.CoordinateProducts (previous item) (previousAxes item))
    (backwardOriginal : ∀ item, backward item = Reversal.ofComparison (raw item)) :
    Lifted.compose (Lifted.sum (by decide) (fun item => (first item).traversal.turn) items)
      (Lifted.compose (Lifted.sum (by decide) (fun item => (physical item).traversal.turn) items)
        (Lifted.sum (by decide) (fun item => (previous item).traversal.turn) items)) =
      Lifted.sum (by decide) (fun item => (raw item).traversal.turn) items := by
  exact corner_sum_of_comparisons (by decide) items boxes horizontal vertical
    horizontalBounds verticalBounds floors prepared fillings (fun item => (fillings item).originalComparisons)
    proper canonical decompositions decomposed codes codesOriginal slots selected
    firstEdges physicalEdges topEdges rawEdges previousEdges first physical top raw previous backward
    firstUnit physicalUnit topUnit rawUnit previousUnit bottomValue rightValue topValue leftValue
    firstPoints lastPoints real imaginary opposite topAxes previousAxes topProducts previousProducts backwardOriginal

end Words

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Filled
