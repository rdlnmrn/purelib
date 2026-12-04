module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Evaluation
public import Purelib.Geometry.Surfaces.Triangulation.Realization.Relabeling
public import Purelib.Geometry.Surfaces.Triangulation.Realization.Isometry
public import Purelib.Geometry.Surfaces.Triangulation.Refinement.Transport
import Purelib.Data.Vector.Dependent

/-!
# Transport of original geometric balances and their evaluations

Face reindexing maps the actual bounded corner occurrences and each retained
balance derivation. Vertex relabeling adopts the same common-parameter bank.
An actual chart-isometry comparison supplies its original face transports;
the target common bank composes their reciprocal parameter maps with the
retained source maps. Evaluated expressions therefore preserve both their
normalized directions and their independently carried integer windings.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic

variable {vertexCount faceCount targetVertexCount targetFaceCount : Nat}
  {owner : Stokes.Triangulation vertexCount faceCount} {gluing : Gluing owner}
  {orders : VectorData (LinkOrder owner) vertexCount} {surface : Manifold gluing orders}
  {inputs : VectorData FaceData faceCount} {original : Realization surface inputs}
  {targetOwner : Stokes.Triangulation targetVertexCount targetFaceCount} {targetGluing : Gluing targetOwner}
  {targetOrders : VectorData (LinkOrder targetOwner) targetVertexCount}
  {targetSurface : Manifold targetGluing targetOrders} {targetInputs : VectorData FaceData targetFaceCount}
  {parameter : Rational}

namespace Expression

/-- Reindex a signed expression through actual bounded target faces while preserving every cyclic corner position.

This is an operation on the original expression grammar. Geometric chart
correspondence and evaluator agreement are supplied by the named relabeling
and chart-isometry transports below, rather than inferred from face indices.
-/
@[expose] def map (target : Realization targetSurface targetInputs) (faces : Fin faceCount → Fin targetFaceCount) :
    Expression original.bank → Expression target.bank
  | .zero => .zero
  | .half count => .half count
  | .corner occurrence => .corner ⟨faces occurrence.face, occurrence.position⟩
  | .add left right => .add (map target faces left) (map target faces right)
  | .negate value => .negate (map target faces value)

/-- Reindexing consumes the same displayed expression list in its retained order. -/
theorem map_sum (target : Realization targetSurface targetInputs) (faces : Fin faceCount → Fin targetFaceCount)
    (values : List (Expression original.bank)) :
    (sum values).map target faces = sum (values.map (map target faces)) := by
  induction values with
  | nil => rfl
  | cons head tail retained => exact congrArg (Expression.add (head.map target faces)) retained

/-- Face reindexing retains the same ordered original corner list through its bounded face map. -/
theorem map_corners (target : Realization targetSurface targetInputs) (faces : Fin faceCount → Fin targetFaceCount)
    (occurrences : List (Corner owner)) :
    (corners (realization := original.bank) occurrences).map target faces =
      corners (occurrences.map fun occurrence => ⟨faces occurrence.face, occurrence.position⟩) := by
  induction occurrences with
  | nil => rfl
  | cons head tail retained => exact congrArg (Expression.add (.corner ⟨faces head.face, head.position⟩)) retained

/-- Relabel the actual original corner occurrences through the same whole-surface vertex bijection. -/
@[expose] def relabel (vertices : Bijection vertexCount targetVertexCount) (value : Expression original.bank) :
    Expression (original.relabel vertices).bank := value.map (original.relabel vertices) (fun index => index)

/-- A relabeled original corner retains its actual original face and cyclic position. -/
theorem relabel_corner (vertices : Bijection vertexCount targetVertexCount) (occurrence : Corner owner) :
    (corner occurrence : Expression original.bank).relabel vertices = .corner (occurrence.map vertices.forward) := rfl

/-- Relabeling retains the exact original ordered corner list through its original-parent corner map. -/
theorem relabel_corners (vertices : Bijection vertexCount targetVertexCount) (occurrences : List (Corner owner)) :
    (corners (realization := original.bank) occurrences).relabel vertices =
      corners (occurrences.map (Corner.map vertices.forward)) := map_corners _ _ occurrences

/-- Every relabeled original vertex contribution uses its actual transported link and original corner occurrences. -/
theorem relabel_vertexContribution (vertices : Bijection vertexCount targetVertexCount) (vertex : Fin vertexCount) :
    (vertexContribution (realization := original.bank) (orders := orders) vertex).relabel vertices =
      vertexContribution (realization := (original.relabel vertices).bank)
        (orders := Manifold.relabelOrders vertices orders) (vertices.forward vertex) := by
  unfold vertexContribution interiorDefect boundaryTurning
  rewrite [Manifold.relabelOrders_forward]
  dsimp only [LinkOrder.map]
  by_cases closed : (orders vertex).closed = true
  · rewrite (config := {transparency := .default}) [ite_eq_left closed, ite_eq_left closed]
    exact congrArg (Expression.add _) (congrArg Expression.negate (relabel_corners vertices _))
  · rewrite (config := {transparency := .default}) [ite_eq_right closed, ite_eq_right closed]
    exact congrArg (Expression.add _) (congrArg Expression.negate (relabel_corners vertices _))

/-- Reindexing preserves evaluation when the displayed original corners have their actual target readings.

The proof follows the retained expression grammar and uses equality of the
whole lifted turns, including winding. It makes no inference from projected
matrix or direction equality alone.
-/
theorem evaluate_map (target : Realization targetSurface targetInputs) (faces : Fin faceCount → Fin targetFaceCount)
    (common : CommonParameter original.bank parameter) (targetCommon : CommonParameter target.bank parameter)
    (corners : ∀ occurrence : Corner owner,
      targetCommon.corner ⟨faces occurrence.face, occurrence.position⟩ = common.corner occurrence)
    (value : Expression original.bank) : (value.map target faces).evaluate targetCommon = value.evaluate common := by
  induction value with
  | zero => rfl
  | half count => rfl
  | corner occurrence => exact corners occurrence
  | add left right first last => exact congrArg₂ Lifted.compose first last
  | negate value retained => exact congrArg Lifted.inverse retained

end Expression

namespace Balance

/-- Normalize actual singleton corner fibers to the same displayed face-map expression.

This uses only the exact occurrence readback and signed expression grammar.
The actual geometric certificate is retained separately by the balance
refinement rule; singleton normalization changes no chart or corner owner.
-/
@[expose] def refine_singleton (target : Realization targetSurface targetInputs)
    (faces : Fin faceCount → Fin targetFaceCount) (geometry : Refinement original.bank target)
    (fibers : ∀ occurrence : Corner owner,
      geometry.fiber occurrence = [⟨faces occurrence.face, occurrence.position⟩]) :
    (value : Expression original.bank) →
      Balance target.bank (value.refine target.bank geometry.fiber) (value.map target faces)
  | .zero => .refl .zero
  | .half count => .refl (.half count)
  | .corner occurrence => by
      dsimp only [Expression.refine, Expression.map]
      rewrite [fibers occurrence]
      exact zero_right (.corner ⟨faces occurrence.face, occurrence.position⟩)
  | .add left right => .add (refine_singleton target faces geometry fibers left)
      (refine_singleton target faces geometry fibers right)
  | .negate value => .negate (refine_singleton target faces geometry fibers value)

/-- Transport a retained source balance through actual singleton corner isometries at the displayed target faces.

The source derivation remains retained, including any earlier geometric
refinement steps. The supplied geometric comparison certifies the actual
cached rays, and its exact singleton fibers identify the displayed target
expression. An arbitrary face map alone is insufficient for this operation.
-/
@[expose] def map (target : Realization targetSurface targetInputs) (faces : Fin faceCount → Fin targetFaceCount)
    (geometry : Refinement original.bank target)
    (fibers : ∀ occurrence : Corner owner,
      geometry.fiber occurrence = [⟨faces occurrence.face, occurrence.position⟩])
    {left right : Expression original.bank} (derivation : Balance original.bank left right) :
    Balance target.bank (left.map target faces) (right.map target faces) :=
  .trans (.symm (refine_singleton target faces geometry fibers left))
    (.trans (.refine geometry derivation) (refine_singleton target faces geometry fibers right))

/-- Relabel a retained geometric balance through the same original surface vertex bijection. -/
@[expose] def relabel (vertices : Bijection vertexCount targetVertexCount) {left right : Expression original.bank}
    (derivation : Balance original.bank left right) :
    Balance (original.relabel vertices).bank (left.relabel vertices) (right.relabel vertices) :=
  derivation.map (original.relabel vertices) (fun index => index)
    (Refinement.relabel original vertices) (Refinement.relabel_fiber vertices)

end Balance

namespace CommonParameter

/-- Adopt the exact original common-parameter map bank under the same actual surface relabeling. -/
@[expose] def relabel (common : CommonParameter original.bank parameter)
    (vertices : Bijection vertexCount targetVertexCount) : CommonParameter (original.relabel vertices).bank parameter :=
  ofMaps common.positive common.maps common.factor_positive

/-- The relabeled evaluator executes the same entire retained original dependent map bank. -/
theorem relabel_maps (common : CommonParameter original.bank parameter)
    (vertices : Bijection vertexCount targetVertexCount) : (common.relabel vertices).maps = common.maps := rfl

/-- Every actual relabeled corner reads its same retained source turn and original common map. -/
theorem relabel_corner (common : CommonParameter original.bank parameter)
    (vertices : Bijection vertexCount targetVertexCount) (occurrence : Corner owner) :
    (common.relabel vertices).corner (occurrence.map vertices.forward) = common.corner occurrence := by
  change Lifted.transport (common.maps.get occurrence.face) (common.factor_positive occurrence.face) common.positive
    (((original.relabel vertices).face occurrence.face).cornerTurn occurrence.position) = _
  rewrite (config := {transparency := .default}) [Realization.relabel_face, Face.reindex_cornerTurn]
  rfl

end CommonParameter

namespace Expression

/-- Evaluation of every relabeled signed expression keeps its actual source turn and signed winding. -/
theorem evaluate_relabel (common : CommonParameter original.bank parameter)
    (vertices : Bijection vertexCount targetVertexCount) (value : Expression original.bank) :
    (value.relabel vertices).evaluate (common.relabel vertices) = value.evaluate common :=
  evaluate_map (original.relabel vertices) (fun index => index) common (common.relabel vertices)
    (common.relabel_corner vertices) value

end Expression

section ChartIsometry

variable {chartInputs : VectorData FaceData faceCount}
  {matrices : VectorData (Matrix2.Invertible Rational) faceCount}
  {changes : DependentVector (fun index => Gram.Isometry (inputs index).form (chartInputs index).form
    (matrices index))} {shifts : VectorData (Point Rational) faceCount}

namespace CommonParameter

/-- Materialize target common maps from the same retained chart-isometry factors and original source map bank.

Each actual target face is first returned through the inverse of its supplied
chart parameter map, then sent through the same retained source common map.
The resulting bank is built once; its factors are positive reciprocals times
original factors, with no square-root search or fresh chart preparation.
-/
@[expose] def rechart (common : CommonParameter original.bank parameter)
    (comparison : Realization.Isometry original chartInputs matrices changes shifts) :
    CommonParameter comparison.realization.bank parameter :=
  let maps := DependentVector.ofFn (fun index =>
    (changes.get index).parameterMap.inverse.compose (common.maps.get index))
  ofMaps common.positive maps (fun index => by
    have retained := congrArg Pair.ParameterMap.factor (DependentVector.ofFn_get
      (fun index => (changes.get index).parameterMap.inverse.compose (common.maps.get index)) index)
    rewrite [retained]
    exact Arithmetic.mul_pos_direct (common.factor_positive index) (Field.inv_pos_direct (changes.get index).positive))

/-- Each target common-map lookup executes its retained inverse-chart/source-map composition. -/
theorem rechart_map (common : CommonParameter original.bank parameter)
    (comparison : Realization.Isometry original chartInputs matrices changes shifts) (index : Fin faceCount) :
    (common.rechart comparison).maps.get index =
      (changes.get index).parameterMap.inverse.compose (common.maps.get index) :=
  DependentVector.ofFn_get _ index

/-- The actual target common factor uses the same retained source factor and reciprocal chart determinant. -/
theorem rechart_factor (common : CommonParameter original.bank parameter)
    (comparison : Realization.Isometry original chartInputs matrices changes shifts) (index : Fin faceCount) :
    ((common.rechart comparison).maps.get index).factor =
      (common.maps.get index).factor * (changes.get index).factor⁻¹ :=
  congrArg Pair.ParameterMap.factor (common.rechart_map comparison index)

/-- A target corner's inverse-chart common map recovers the whole original lifted corner reading.

This consumes the actual target cache's chart-isometry law before cancelling
the same retained parameter map. The equality preserves normalized direction
and winding, rather than merely the original triangle's half-turn total.
-/
theorem rechart_corner (common : CommonParameter original.bank parameter)
    (comparison : Realization.Isometry original chartInputs matrices changes shifts) (occurrence : Corner owner) :
    (common.rechart comparison).corner occurrence = common.corner occurrence := by
  let chart := (changes.get occurrence.face).parameterMap
  have inversePositive : 0 < chart.inverse.factor := Field.inv_pos_direct (changes.get occurrence.face).positive
  have composedPositive : 0 < (chart.inverse.compose (common.maps.get occurrence.face)).factor :=
    Arithmetic.mul_pos_direct (common.factor_positive occurrence.face) inversePositive
  have bank := Lifted.transport_eq_of_map_eq ((common.rechart comparison).maps.get occurrence.face)
    (chart.inverse.compose (common.maps.get occurrence.face))
    ((common.rechart comparison).factor_positive occurrence.face)
    composedPositive common.positive ((comparison.realization.face occurrence.face).cornerTurn occurrence.position)
    (common.rechart_map comparison occurrence.face)
  have composed := Lifted.transport_parameters_compose chart.inverse (common.maps.get occurrence.face)
    inversePositive (common.factor_positive occurrence.face) (original.face occurrence.face).positive.2 common.positive
    ((comparison.realization.face occurrence.face).cornerTurn occurrence.position)
  apply bank.trans
  apply composed.trans
  let turn := (original.face occurrence.face).cornerTurn occurrence.position
  let targetPositive := (comparison.realization.face occurrence.face).positive.2
  let restore := Lifted.transport chart.inverse inversePositive turn.positive
  let convert := Lifted.transport (common.maps.get occurrence.face)
    (common.factor_positive occurrence.face) common.positive
  have corner := comparison.face_cornerTurn occurrence.face occurrence.position
  exact congrArg (fun value => convert (restore value))
    (corner.trans (show _ = Lifted.transport chart (changes.get occurrence.face).positive
      targetPositive turn from rfl)) |>.trans
    (congrArg convert (Lifted.transport_inverse chart (changes.get occurrence.face).positive
      targetPositive turn))

end CommonParameter

namespace Expression

/-- Transport original corner expressions to the actual target realization of the retained chart-isometry comparison. -/
@[expose] def rechart (comparison : Realization.Isometry original chartInputs matrices changes shifts)
    (value : Expression original.bank) : Expression comparison.realization.bank :=
  value.map comparison.realization (fun index => index)

/-- The actual target vertex contribution transports the same independently defined original link expression. -/
theorem rechart_vertexContribution (comparison : Realization.Isometry original chartInputs matrices changes shifts)
    (vertex : Fin vertexCount) :
    (vertexContribution (realization := original.bank) (orders := orders) vertex).rechart comparison =
      vertexContribution (realization := comparison.realization.bank) (orders := orders) vertex := by
  have corners : (occurrences : List (Corner owner)) →
      (Expression.corners (realization := original.bank) occurrences).rechart comparison =
        Expression.corners occurrences := by
    intro occurrences
    induction occurrences with
    | nil => rfl
    | cons head tail retained => exact congrArg (Expression.add (.corner head)) retained
  unfold vertexContribution interiorDefect boundaryTurning
  cases (orders vertex).closed <;> exact congrArg (Expression.add _) (congrArg Expression.negate (corners _))

/-- Every actual chart-transformed signed expression has the same original common-parameter evaluation. -/
theorem evaluate_rechart (common : CommonParameter original.bank parameter)
    (comparison : Realization.Isometry original chartInputs matrices changes shifts)
    (value : Expression original.bank) :
    (value.rechart comparison).evaluate (common.rechart comparison) = value.evaluate common :=
  evaluate_map comparison.realization (fun index => index) common (common.rechart comparison)
    (common.rechart_corner comparison) value

end Expression

namespace Balance

/-- Transport the same retained balance to the actual chart-isometric target faces and their stored dissections. -/
@[expose] def rechart (comparison : Realization.Isometry original chartInputs matrices changes shifts)
    {left right : Expression original.bank} (derivation : Balance original.bank left right) :
    Balance comparison.realization.bank (left.rechart comparison) (right.rechart comparison) :=
  derivation.map comparison.realization (fun index => index)
    (Refinement.rechart comparison) (Refinement.rechart_fiber comparison)

end Balance

end ChartIsometry

end Purelib.Geometry.Surfaces.Triangulation.Turning
