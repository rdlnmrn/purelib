module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Boundary
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reparameterization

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

/-- A retained filled image grid derives its complete three-side turn against the same independent reference path.

All four actual whole-side comparisons, the original raw reversal and
computed leaf incidence remain supplied parents. Their true image
readbacks derive the relation from the same filled boundary. The reference
path can vary and carry a full winding; no constant-reference or desired
turn equation is supplied.
-/
theorem connector_turn_of_comparisons (backwardOriginal : backward = Reversal.ofComparison raw) :
    Lifted.compose first.traversal.turn
      (Lifted.compose physical.traversal.turn top.traversal.turn) = raw.traversal.turn := by
  have left : backward.turn = raw.traversal.turn.inverse :=
    (congrArg (fun reversed : Reversal rawEdge.reverse turnParameter => reversed.turn) backwardOriginal).trans
      (Reversal.ofComparison_turn raw)
  have closed := signed_turn_zero_of_comparisons (positive := positive) filling supplied
    proper canonical decomposition original codes codesOriginal slots selected
    first physical top backward firstUnit physicalUnit topUnit rawUnit bottomValue rightValue topValue leftValue
  rewrite [left] at closed
  have transported := congrArg (fun turn => Lifted.compose turn raw.traversal.turn) closed
  have regroup : Lifted.compose
      (Lifted.compose first.traversal.turn (Lifted.compose physical.traversal.turn
        (Lifted.compose top.traversal.turn raw.traversal.turn.inverse))) raw.traversal.turn =
      Lifted.compose first.traversal.turn (Lifted.compose physical.traversal.turn top.traversal.turn) := by
    rewrite [Lifted.compose_assoc, Lifted.compose_assoc, Lifted.compose_assoc,
      Lifted.inverse_compose, Lifted.compose_zero]
    rfl
  exact regroup.symm.trans (transported.trans (Lifted.zero_compose positive raw.traversal.turn))

end CornerInParameter

/-- A retained filled image grid derives its complete three-side turn against the same independent reference path.

All four actual whole-side comparisons, the original raw reversal and
computed leaf incidence remain supplied parents. Their true image
readbacks derive the relation from the same filled boundary. The reference
path can vary and carry a full winding; no constant-reference or desired
turn equation is supplied.
-/
theorem connector_turn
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
    (backwardOriginal : backward = Reversal.ofComparison raw) :
    Lifted.compose first.traversal.turn
      (Lifted.compose physical.traversal.turn top.traversal.turn) = raw.traversal.turn := by
  exact connector_turn_of_comparisons (positive := by decide) filling filling.originalComparisons
    proper canonical decomposition original codes codesOriginal slots selected
    first physical top raw backward firstUnit physicalUnit topUnit rawUnit bottomValue rightValue topValue leftValue
    backwardOriginal

section Words

/-- Actual filled image grids derive the complete finite whole-side connector inventory.

Each occurrence retains its original preparation, checked filling,
computed side codes, selected slots, four independent whole comparisons
and cached raw reversal. Genuine image readbacks derive the individual
relations before the SAME ordered finite folds are compared. The geometric
filling remains Gaussian while supplied same-path comparisons retain their
independent positive reading parameter. References may be nonconstant and
carry full winding; no local or total turn equation is an input.
-/
theorem connector_sum {turnParameter : Rational} (parameterPositive : 0 < turnParameter)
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
    (firstEdges physicalEdges topEdges rawEdges : Item → PolynomialEdge)
    (first : ∀ item, Comparison (firstEdges item) turnParameter)
    (physical : ∀ item, Comparison (physicalEdges item) turnParameter)
    (top : ∀ item, Comparison (topEdges item) turnParameter)
    (raw : ∀ item, Comparison (rawEdges item) turnParameter)
    (backward : ∀ item, Reversal (rawEdges item).reverse turnParameter)
    (firstUnit : ∀ item, (firstEdges item).start = 0 ∧ (firstEdges item).stop = 1)
    (physicalUnit : ∀ item, (physicalEdges item).start = 0 ∧ (physicalEdges item).stop = 1)
    (topUnit : ∀ item, (topEdges item).start = 0 ∧ (topEdges item).stop = 1)
    (rawUnit : ∀ item, (rawEdges item).start = 0 ∧ (rawEdges item).stop = 1)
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
    (backwardOriginal : ∀ item, backward item = Reversal.ofComparison (raw item)) :
    Lifted.compose (Lifted.sum parameterPositive (fun item => (first item).traversal.turn) items)
      (Lifted.compose (Lifted.sum parameterPositive (fun item => (physical item).traversal.turn) items)
        (Lifted.sum parameterPositive (fun item => (top item).traversal.turn) items)) =
      Lifted.sum parameterPositive (fun item => (raw item).traversal.turn) items := by
  let initial := fun item => (first item).traversal.turn
  let middle := fun item => (physical item).traversal.turn
  let final := fun item => (top item).traversal.turn
  let reference := fun item => (raw item).traversal.turn
  have each (item : Item) : Lifted.compose (initial item) (Lifted.compose (middle item) (final item)) =
      reference item :=
    connector_turn_of_comparisons (positive := parameterPositive) (fillings item) (supplied item)
      (proper item) (canonical item) (decompositions item) (decomposed item)
      (codes item) (codesOriginal item) (slots item) (selected item) (first item) (physical item) (top item)
      (raw item) (backward item) (firstUnit item) (physicalUnit item) (topUnit item) (rawUnit item)
      (bottomValue item) (rightValue item) (topValue item) (leftValue item) (backwardOriginal item)
  have all := Lifted.sum_congr parameterPositive items
    (fun item => Lifted.compose (initial item) (Lifted.compose (middle item) (final item))) reference
    (fun item _member => each item)
  have inner := Lifted.sum_compose parameterPositive middle final items
  have outer := Lifted.sum_compose parameterPositive initial
    (fun item => Lifted.compose (middle item) (final item)) items
  exact (outer.trans (congrArg (Lifted.compose (Lifted.sum parameterPositive initial items)) inner)).symm.trans all

/-- Genuine cyclic endpoint geometry cancels the same finite filled connector bank against its retained reference.

Every member keeps its original grid, four independent whole-side scans and
raw reversal. Actual successor occurrences and reflected positive scaling
derive full connector inverses, including axes and cut phases. The original
filled-sum theorem then leaves the physical and nonconstant reference folds;
no turn, raw count or proposed balance is supplied.
-/
theorem closed_connector_sum {turnParameter : Rational} (parameterPositive : 0 < turnParameter)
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
    (firstEdges physicalEdges topEdges rawEdges : Item → PolynomialEdge)
    (first : ∀ item, Comparison (firstEdges item) turnParameter)
    (physical : ∀ item, Comparison (physicalEdges item) turnParameter)
    (top : ∀ item, Comparison (topEdges item) turnParameter)
    (raw : ∀ item, Comparison (rawEdges item) turnParameter)
    (backward : ∀ item, Reversal (rawEdges item).reverse turnParameter)
    (firstUnit : ∀ item, (firstEdges item).start = 0 ∧ (firstEdges item).stop = 1)
    (physicalUnit : ∀ item, (physicalEdges item).start = 0 ∧ (physicalEdges item).stop = 1)
    (topUnit : ∀ item, (topEdges item).start = 0 ∧ (topEdges item).stop = 1)
    (rawUnit : ∀ item, (rawEdges item).start = 0 ∧ (rawEdges item).stop = 1)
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
    (backwardOriginal : ∀ item, backward item = Reversal.ofComparison (raw item))
    (successor : Item → Item) (order : List.Perm (items.map successor) items)
    (origin : Item → Rational) (ratio : Item → Rational → Rational)
    (initial : ∀ item, origin item - (first (successor item)).interval.lower = (top item).interval.upper)
    (terminal : ∀ item, origin item - (first (successor item)).interval.upper = (top item).interval.lower)
    (positive : ∀ item time, (first (successor item)).interval.Contains time → 0 < ratio item time)
    (geometric : ∀ item time, (first (successor item)).interval.Contains time →
      value (firstEdges (successor item)) turnParameter time =
        Pair.scale (ratio item time) (value (topEdges item) turnParameter (origin item - time))) :
    Lifted.sum parameterPositive (fun item => (physical item).traversal.turn) items =
        Lifted.sum parameterPositive (fun item => (raw item).traversal.turn) items ∧
      ∀ item, (firstEdges (successor item)).doubledWinding = -(topEdges item).doubledWinding := by
  let before := fun item => (first item).traversal.turn
  let after := fun item => (top item).traversal.turn
  have each (item : Item) : before (successor item) = (after item).inverse :=
    (top item).turn_eq_inverse_of_reflected_scale (first (successor item)) (origin item) (ratio item)
      (initial item) (terminal item) (positive item) (geometric item)
  have shifted : Lifted.sum parameterPositive (fun item => before (successor item)) items =
      Lifted.sum parameterPositive before items :=
    (Lifted.sum_map parameterPositive before successor items).symm.trans
      (Lifted.sum_permutation parameterPositive before order)
  have paired : Lifted.sum parameterPositive before items = (Lifted.sum parameterPositive after items).inverse :=
    shifted.symm.trans ((Lifted.sum_congr parameterPositive items (fun item => before (successor item))
      (fun item => (after item).inverse) (fun item _member => each item)).trans
        (Lifted.inverse_sum parameterPositive after items).symm)
  have retained := connector_sum parameterPositive items boxes horizontal vertical
    horizontalBounds verticalBounds floors
    prepared fillings supplied proper canonical decompositions decomposed codes codesOriginal slots selected
    firstEdges physicalEdges topEdges rawEdges first physical top raw backward
    firstUnit physicalUnit topUnit rawUnit bottomValue rightValue topValue leftValue backwardOriginal
  change Lifted.compose (Lifted.sum parameterPositive before items)
    (Lifted.compose (Lifted.sum parameterPositive (fun item => (physical item).traversal.turn) items)
      (Lifted.sum parameterPositive after items)) = _ at retained
  rewrite [paired] at retained
  have cancel (outside middle : Lifted turnParameter) :
      Lifted.compose outside.inverse (Lifted.compose middle outside) = middle := by
    rewrite [Lifted.compose_comm middle outside, ← Lifted.compose_assoc, Lifted.inverse_compose,
      Lifted.zero_compose]
    rfl
  refine ⟨(cancel _ _).symm.trans retained, ?_⟩
  intro item
  exact (top item).raw_eq_neg_of_reflected_scale (first (successor item)) (origin item) (ratio item)
    (initial item) (terminal item) (positive item) (geometric item)

end Words

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Filled
