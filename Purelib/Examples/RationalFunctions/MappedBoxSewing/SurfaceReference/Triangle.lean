module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Tangent
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Corner
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Geometry.Plane.Point.RationalMap.Contraction
public import Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter.JacobianTriangle
import Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter.Normalization.Meshes
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Geometry.Triangles.Metric
public import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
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

namespace Jacobian.Boundary.SurfaceReference.Triangle

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces.Triangulation (FaceData)
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Reversal)
open Purelib.Data.Rat.Fraction.Order

/-- The original lower source triangle starts at the same saved first side endpoint. -/
public theorem point_zero : JacobianTriangle.point (inputs := reference.inputs) 1 0 = starts.get 0 := by
  have retained := (congrArg (fun data : FaceData => data.points (0 : Fin 3)) (reference.inputs_eq 1)).trans
    (FaceData.ofPlanar_points Quadrilateral.disk positions 1 form 0)
  have actual := congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) retained
  exact actual.trans (by apply Canonical.ext <;> decide)

/-- The original lower source triangle's next point is the same retained first physical side finish. -/
public theorem point_one : JacobianTriangle.point (inputs := reference.inputs) 1 1 = finishes.get 0 := by
  have retained := (congrArg (fun data : FaceData => data.points (1 : Fin 3)) (reference.inputs_eq 1)).trans
    (FaceData.ofPlanar_points Quadrilateral.disk positions 1 form 1)
  have actual := congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) retained
  exact actual.trans (by apply Canonical.ext <;> decide)

/-- The original lower source triangle's last point is the same retained second physical side finish. -/
public theorem point_two : JacobianTriangle.point (inputs := reference.inputs) 1 2 = finishes.get 1 := by
  have retained := (congrArg (fun data : FaceData => data.points (2 : Fin 3)) (reference.inputs_eq 1)).trans
    (FaceData.ofPlanar_points Quadrilateral.disk positions 1 form 2)
  have actual := congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) retained
  exact actual.trans (by apply Canonical.ext <;> decide)

/-- The same original lower triangle retains the actual first physical source differential. -/
public theorem ray_zero : JacobianTriangle.ray (realization := reference.realization) 1 0 =
    sourceVelocities.get 0 := by
  have retained := reference.edgeVector_eq (⟨1, 0⟩ : Corner Quadrilateral.disk)
  exact retained.trans (by apply Point.ext <;> decide)

/-- The same original lower triangle retains the actual second physical source differential. -/
public theorem ray_one : JacobianTriangle.ray (realization := reference.realization) 1 1 =
    sourceVelocities.get 1 := by
  have retained := reference.edgeVector_eq (⟨1, 1⟩ : Corner Quadrilateral.disk)
  exact retained.trans (by apply Point.ext <;> decide)

/-- The remaining original face side has its genuine diagonal differential. -/
public theorem ray_two : JacobianTriangle.ray (realization := reference.realization) 1 2 =
    (⟨-1, -1⟩ : Point Rational) := by
  have retained := reference.edgeVector_eq (⟨1, 2⟩ : Corner Quadrilateral.disk)
  exact retained.trans (by apply Point.ext <;> decide)

set_option genInjectivity false in
/-- An exact view couples one original side field, preparation and complete filled-boundary parent chain. -/
public structure SideCaches (first last : Canonical) (vector : Point Rational) (lower : Rational) where
  /-- The retained Jacobian contraction field on the unit box for this side. -/
  field : Grid.Jacobian.Contraction slopeExpressions (⟨0, 0⟩ : Canonical) first last vector
  /-- The retained canonical-vertex prepared grid built from that side field. -/
  prepared : {actual : Grid.Prepared Box.unit (field.coordinates 0) (field.coordinates 1)
    field.horizontalBounds field.verticalBounds lower // Grid.CanonicalVertices actual}
  /-- The retained filled boundary cache built on that prepared grid. -/
  filled : Grid.FilledBoundary prepared.val Normalization.unit_proper prepared.property

/-- Package the prepared grid and filled boundary as the dependent entry pair expected by triangle banks. -/
@[expose] public def SideCaches.entry {first last : Canonical} {vector : Point Rational} {lower : Rational}
    (actual : SideCaches first last vector lower) :
    (prepared : {grid : Grid.Prepared Box.unit (actual.field.coordinates 0) (actual.field.coordinates 1)
      actual.field.horizontalBounds actual.field.verticalBounds lower // Grid.CanonicalVertices grid}) ×
      Grid.FilledBoundary prepared.val Normalization.unit_proper prepared.property :=
  ⟨actual.prepared, actual.filled⟩

set_option genInjectivity false in
/-- The analogous exact exterior view retains the original two ray indices and every boundary-cache parent. -/
public structure CornerCaches (vertex : Canonical) (left right : Point Rational) (lower : Rational) where
  /-- The retained Jacobian exterior-corner field on the unit box. -/
  field : Grid.Jacobian.Corner slopeExpressions (⟨0, 0⟩ : Canonical) vertex left right
  /-- The retained canonical-vertex prepared grid built from that corner field. -/
  prepared : {actual : Grid.Prepared Box.unit (field.coordinates 0) (field.coordinates 1)
    field.horizontalBounds field.verticalBounds lower // Grid.CanonicalVertices actual}
  /-- The retained filled boundary cache built on that prepared grid. -/
  filled : Grid.FilledBoundary prepared.val Normalization.unit_proper prepared.property

/-- Package the exterior prepared grid and filled boundary as the dependent entry pair expected by triangle banks. -/
@[expose] public def CornerCaches.entry {vertex : Canonical} {left right : Point Rational} {lower : Rational}
    (actual : CornerCaches vertex left right lower) :
    (prepared : {grid : Grid.Prepared Box.unit (actual.field.coordinates 0) (actual.field.coordinates 1)
      actual.field.horizontalBounds actual.field.verticalBounds lower // Grid.CanonicalVertices grid}) ×
      Grid.FilledBoundary prepared.val Normalization.unit_proper prepared.property :=
  ⟨actual.prepared, actual.filled⟩

/-- Reindex only genuine original side geometry and its exact scalar floor, preserving the coherent supplied cache. -/
@[expose] public def sideView {first last newFirst newLast : Canonical} {vector newVector : Point Rational}
    {lower newLower : Rational} (actual : SideCaches first last vector lower)
    (firstSame : newFirst = first) (lastSame : newLast = last) (vectorSame : newVector = vector)
    (floorSame : newLower = lower) : SideCaches newFirst newLast newVector newLower := by
  cases firstSame
  cases lastSame
  cases vectorSame
  cases floorSame
  exact actual

/-- The side reindexing preserves the complete original field and its entire dependent preparation/boundary chain. -/
private theorem sideView_original {first last newFirst newLast : Canonical} {vector newVector : Point Rational}
    {lower newLower : Rational} (actual : SideCaches first last vector lower)
    (firstSame : newFirst = first) (lastSame : newLast = last) (vectorSame : newVector = vector)
    (floorSame : newLower = lower) :
    HEq (sideView actual firstSame lastSame vectorSame floorSame).field actual.field ∧
      HEq (sideView actual firstSame lastSame vectorSame floorSame).entry actual.entry := by
  cases firstSame
  cases lastSame
  cases vectorSame
  cases floorSame
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- Reindex the original exterior vertex/rays and exact floor together, returning the same coherent cache. -/
@[expose] public def cornerView {vertex newVertex : Canonical} {left right newLeft newRight : Point Rational}
    {lower newLower : Rational} (actual : CornerCaches vertex left right lower)
    (vertexSame : newVertex = vertex) (leftSame : newLeft = left) (rightSame : newRight = right)
    (floorSame : newLower = lower) : CornerCaches newVertex newLeft newRight newLower := by
  cases vertexSame
  cases leftSame
  cases rightSame
  cases floorSame
  exact actual

/-- The exterior reindexing preserves all original field, preparation, filling, selector and scan parents. -/
private theorem cornerView_original {vertex newVertex : Canonical} {left right newLeft newRight : Point Rational}
    {lower newLower : Rational} (actual : CornerCaches vertex left right lower)
    (vertexSame : newVertex = vertex) (leftSame : newLeft = left) (rightSame : newRight = right)
    (floorSame : newLower = lower) :
    HEq (cornerView actual vertexSame leftSame rightSame floorSame).field actual.field ∧
      HEq (cornerView actual vertexSame leftSame rightSame floorSame).entry actual.entry := by
  cases vertexSame
  cases leftSame
  cases rightSame
  cases floorSame
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- Couple the original first side caches once, preserving every already computed object and controller. -/
@[expose]
public def firstOriginal : SideCaches (starts.get 0) (finishes.get 0) (sourceVelocities.get 0) Jacobian.floor :=
  ⟨Jacobian.contractions.get 0, Jacobian.prepared.get 0,
    ⟨Jacobian.Cycle.fillings.get 0,
      ⟨Jacobian.Cycle.decompositions.get 0, Jacobian.Cycle.decomposition_original 0⟩,
      ⟨Jacobian.Cycle.codes.get 0, Jacobian.Cycle.codes_original 0⟩,
      ⟨Jacobian.Cycle.slots.get 0, Jacobian.Cycle.slots_original 0⟩,
      sideWhole.get 0⟩⟩

/-- The retained second side selector has its original true same-parent factory. -/
public theorem second_selector : sideSlots.get 1 = Grid.boundarySlots (sideGrid 1)
    (sideFillings.get 1).realization.mesh (sideFillings.get 1).realization.incidence
    Normalization.unit_proper (sidePrepared 1).property (sideCodes.get 1) (side_code_boundary 1) :=
  (side_slot_original 1).trans rfl

/-- Couple the original second side caches without replaying its retained field, grid, mesh or scans. -/
@[expose]
public def secondOriginal : SideCaches (starts.get 1) (finishes.get 1) (sourceVelocities.get 1) Jacobian.floor :=
  ⟨Tangent.contractions.get 1, Tangent.prepared.get 1,
    ⟨sideFillings.get 1, ⟨sideDecompositions.get 1, side_decomposed 1⟩,
      ⟨sideCodes.get 1, side_codes_original 1⟩, ⟨sideSlots.get 1, second_selector⟩, sideWhole.get 1⟩⟩

/-- Couple the original first exterior corner caches, including the same already retained whole-side scans. -/
@[expose] public def cornerOriginal : CornerCaches (finishes.get 0)
    (sourceVelocities.get 0) (sourceVelocities.get 1) (Jacobian.Corner.floor 0) :=
  ⟨Jacobian.Corner.fields.get 0, Jacobian.Corner.prepared.get 0,
    ⟨cornerFillings.get 0, ⟨cornerDecompositions.get 0, corner_decomposed 0⟩,
      ⟨cornerCodes.get 0, corner_codes_original 0⟩,
      ⟨cornerSlots.get 0, corner_slots_original 0⟩, cornerWhole.get 0⟩⟩

/-- The actual first triangle ray gives the same retained original side floor. -/
public theorem first_floor :
    1 ^ 2 * (4 * JacobianTriangle.vectorFloor (realization := reference.realization) 1 0 / Jacobian.ceiling) =
      Jacobian.floor := by
  dsimp only [JacobianTriangle.vectorFloor]
  rewrite [ray_zero, Tangent.vector_squared]
  rfl

/-- The actual second triangle ray gives the same independently retained second-side floor. -/
public theorem second_floor :
    1 ^ 2 * (4 * JacobianTriangle.vectorFloor (realization := reference.realization) 1 1 / Jacobian.ceiling) =
      Jacobian.floor := by
  dsimp only [JacobianTriangle.vectorFloor]
  rewrite [ray_one, Tangent.vector_squared]
  rfl

/-- The same actual consecutive rays give exactly the old exterior corner's quantitative floor. -/
public theorem exterior_floor :
    1 ^ 2 * (4 * Point.Vector.affineNormSqFloor
      (JacobianTriangle.ray (realization := reference.realization) 1 0)
      (JacobianTriangle.ray (realization := reference.realization) 1 1) / Jacobian.ceiling) =
        Jacobian.Corner.floor 0 := by
  rewrite [ray_zero, ray_one]
  rfl

/-- Adopt the entire first side chain directly at the actual original following-position index. -/
@[expose] public def first : SideCaches (JacobianTriangle.point (inputs := reference.inputs) 1 0)
    (JacobianTriangle.point (inputs := reference.inputs) 1 (Corner.nextPosition 0))
    (JacobianTriangle.ray (realization := reference.realization) 1 0)
    (1 ^ 2 * (4 * JacobianTriangle.vectorFloor (realization := reference.realization) 1 0 / Jacobian.ceiling)) :=
  sideView firstOriginal point_zero
    ((congrArg (JacobianTriangle.point (inputs := reference.inputs) 1)
      (show Corner.nextPosition (0 : Fin 3) = 1 by decide)).trans point_one) ray_zero first_floor

/-- Adopt the entire second side chain at its actual original following-position index. -/
@[expose] public def second : SideCaches (JacobianTriangle.point (inputs := reference.inputs) 1 1)
    (JacobianTriangle.point (inputs := reference.inputs) 1 (Corner.nextPosition 1))
    (JacobianTriangle.ray (realization := reference.realization) 1 1)
    (1 ^ 2 * (4 * JacobianTriangle.vectorFloor (realization := reference.realization) 1 1 / Jacobian.ceiling)) :=
  sideView secondOriginal (point_one.trans (by apply Canonical.ext <;> decide))
    ((congrArg (JacobianTriangle.point (inputs := reference.inputs) 1)
      (show Corner.nextPosition (1 : Fin 3) = 2 by decide)).trans point_two) ray_one second_floor

/-- Adopt the original exterior chain at the same genuine next-vertex and next-ray indices. -/
@[expose] public def corner : CornerCaches
    (JacobianTriangle.point (inputs := reference.inputs) 1 (Corner.nextPosition 0))
    (JacobianTriangle.ray (realization := reference.realization) 1 0)
    (JacobianTriangle.ray (realization := reference.realization) 1 (Corner.nextPosition 0))
    (1 ^ 2 * (4 * Point.Vector.affineNormSqFloor
      (JacobianTriangle.ray (realization := reference.realization) 1 0)
      (JacobianTriangle.ray (realization := reference.realization) 1 (Corner.nextPosition 0)) /
        Jacobian.ceiling)) :=
  cornerView cornerOriginal
    ((congrArg (JacobianTriangle.point (inputs := reference.inputs) 1)
      (show Corner.nextPosition (0 : Fin 3) = 1 by decide)).trans point_one) ray_zero
    ((congrArg (JacobianTriangle.ray (realization := reference.realization) 1)
      (show Corner.nextPosition (0 : Fin 3) = 1 by decide)).trans ray_one) (by
      rewrite [show Corner.nextPosition (0 : Fin 3) = 1 by decide]
      exact exterior_floor)

/-- Retain both original physical fields while leaving only the true diagonal side absent. -/
public def sideSeeds : JacobianTriangle.SideSeeds (realization := reference.realization) 1
    slopeExpressions (⟨0, 0⟩ : Canonical) :=
  .cons (some first.field) (.cons (some second.field) (.cons none .nil))

/-- Retain the original exterior field while leaving only the two true diagonal corners absent. -/
public def cornerSeeds : JacobianTriangle.CornerSeeds (realization := reference.realization) 1
    slopeExpressions (⟨0, 0⟩ : Canonical) :=
  .cons (some corner.field) (.cons none (.cons none .nil))

/-- The actual lower source face keeps its three original side occurrences and only one new diagonal field. -/
@[expose] public def sides := JacobianTriangle.sides (realization := reference.realization) 1
  slopeExpressions (⟨0, 0⟩ : Canonical) none sideSeeds

/-- The same lower source face keeps all original exterior occurrences and only the two missing fields. -/
@[expose] public def corners := JacobianTriangle.corners (realization := reference.realization) 1
  slopeExpressions (⟨0, 0⟩ : Canonical) none cornerSeeds

/-- The selected side entry is literally the original retained first field after the complete-cache view. -/
public theorem first_field : sides.get 0 = first.field :=
  (JacobianTriangle.sides_entry 1 slopeExpressions (⟨0, 0⟩ : Canonical) sideSeeds 0).trans
    (JacobianTriangle.sideField_some 1 slopeExpressions (⟨0, 0⟩ : Canonical) 0 first.field)

/-- The selected next side entry is the complete independently retained original second field. -/
public theorem second_field : sides.get 1 = second.field :=
  (JacobianTriangle.sides_entry 1 slopeExpressions (⟨0, 0⟩ : Canonical) sideSeeds 1).trans
    (JacobianTriangle.sideField_some 1 slopeExpressions (⟨0, 0⟩ : Canonical) 1 second.field)

/-- The selected exterior entry is the complete original retained first exterior field. -/
public theorem corner_field : corners.get 0 = corner.field :=
  (JacobianTriangle.corners_entry 1 slopeExpressions (⟨0, 0⟩ : Canonical) cornerSeeds 0).trans
    (JacobianTriangle.cornerField_some 1 slopeExpressions (⟨0, 0⟩ : Canonical) 0 corner.field)

/-- Reindex the complete original first filled-boundary chain once into its selected triangle occurrence. -/
@[expose] public def firstEntry : JacobianTriangle.Entry 1 slopeExpressions (⟨0, 0⟩ : Canonical)
    sides corners 1 4 Jacobian.ceiling 0 := by
  change (prepared : {actual : Grid.Prepared Box.unit
    ((sides.get 0).coordinates 0) ((sides.get 0).coordinates 1)
    (sides.get 0).horizontalBounds (sides.get 0).verticalBounds
    (1 ^ 2 * (4 * JacobianTriangle.vectorFloor (realization := reference.realization) 1 0 / Jacobian.ceiling)) //
      Grid.CanonicalVertices actual}) ×
        Grid.FilledBoundary prepared.val Normalization.unit_proper prepared.property
  rewrite [first_field]
  exact first.entry

/-- Reindex the complete original second side chain once into its selected original triangle occurrence. -/
@[expose] public def secondEntry : JacobianTriangle.Entry 1 slopeExpressions (⟨0, 0⟩ : Canonical)
    sides corners 1 4 Jacobian.ceiling 2 := by
  change (prepared : {actual : Grid.Prepared Box.unit
    ((sides.get 1).coordinates 0) ((sides.get 1).coordinates 1)
    (sides.get 1).horizontalBounds (sides.get 1).verticalBounds
    (1 ^ 2 * (4 * JacobianTriangle.vectorFloor (realization := reference.realization) 1 1 / Jacobian.ceiling)) //
      Grid.CanonicalVertices actual}) ×
        Grid.FilledBoundary prepared.val Normalization.unit_proper prepared.property
  rewrite [second_field]
  exact second.entry

/-- Reindex the complete original exterior chain once, retaining its original two independent ray parents. -/
@[expose] public def cornerEntry : JacobianTriangle.Entry 1 slopeExpressions (⟨0, 0⟩ : Canonical)
    sides corners 1 4 Jacobian.ceiling 1 := by
  change (prepared : {actual : Grid.Prepared Box.unit
    ((corners.get 0).coordinates 0) ((corners.get 0).coordinates 1)
    (corners.get 0).horizontalBounds (corners.get 0).verticalBounds
    (1 ^ 2 * (4 * Point.Vector.affineNormSqFloor
      (JacobianTriangle.ray (realization := reference.realization) 1 0)
      (JacobianTriangle.ray (realization := reference.realization) 1 (Corner.nextPosition 0)) /
        Jacobian.ceiling)) // Grid.CanonicalVertices actual}) ×
        Grid.FilledBoundary prepared.val Normalization.unit_proper prepared.property
  rewrite [corner_field]
  exact corner.entry

/-- The alternating bank retains all three complete old cache chains and leaves exactly the diagonal three absent. -/
public def entrySeeds : DependentVector fun index => Option
    (JacobianTriangle.Entry 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners 1 4 Jacobian.ceiling index) :=
  .cons (some firstEntry) (.cons (some cornerEntry) (.cons (some secondEntry)
    (.cons none (.cons none (.cons none .nil)))))

/-- Every original source-face vertex belongs to the same old covered unit box. -/
public theorem vertices_inside (position : Fin 3) :
    Box.unit.Contains (JacobianTriangle.point (inputs := reference.inputs) 1 position) := by
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun last =>
    Fin.cases ?_ (fun empty => Fin.elim0 empty) last) next) position
  · rewrite [point_zero]
    exact starts_inside 0
  · change Box.unit.Contains (JacobianTriangle.point (inputs := reference.inputs) 1 1)
    rewrite [point_one]
    exact finishes_inside 0
  · change Box.unit.Contains (JacobianTriangle.point (inputs := reference.inputs) 1 2)
    rewrite [point_two]
    exact finishes_inside 1

/-- Every actual original side ray keeps the exact true unit denominators of the saved Jacobian tables. -/
public theorem side_direction_denominator (position : Fin 3) (point : Point Rational) :
    (sides.get position).direction.x.denominator.eval (Point.environment point) = 1 ∧
      (sides.get position).direction.y.denominator.eval (Point.environment point) = 1 := by
  rewrite [(sides.get position).direction_original]
  have actual := slopeExpressions.tangent_denominators
    (JacobianTriangle.ray (realization := reference.realization) 1 position) point
  have entries := Jacobian.Corner.entry_denominators point
  constructor
  · rewrite [actual.1, entries.1, entries.2.1]
    decide
  · rewrite [actual.2, entries.2.2.1, entries.2.2.2]
    decide

/-- The original guarded side composition pays the actual unit lower bound for every retained clearing cache. -/
private theorem side_denominator (position : Fin 3) (parameters : Canonical) :
    1 ≤ (sides.get position).source.denominator.eval
      (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2 := by
  have lower : 1 ≤ (sides.get position).source.denominator.eval
      (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) := by
    apply (sides.get position).denominator_lower parameters
    intro entry
    have actual := side_direction_denominator position
      ((sides.get position).points.eval (⟨parameters.re, parameters.im⟩ : Point Rational))
    refine Fin.cases ?_ (fun index => Fin.cases ?_ (fun empty => Fin.elim0 empty) index) entry
    · exact (show (1 : Rational) ≤ 1 by decide).trans_eq actual.1.symm
    · exact (show (1 : Rational) ≤ 1 by decide).trans_eq actual.2.symm
  exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
    (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) lower 2)

/-- The same original four Jacobian denominators give each genuine exterior clearing its exact unit value. -/
private theorem corner_denominator (position : Fin 3) (parameters : Canonical) :
    1 ≤ (corners.get position).source.denominator.eval
      (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2 := by
  have actual := (corners.get position).denominator_value parameters
  have entries := Jacobian.Corner.entry_denominators
    ((corners.get position).points.eval (⟨parameters.re, parameters.im⟩ : Point Rational))
  dsimp only at actual
  rewrite [entries.1, entries.2.1, entries.2.2.1, entries.2.2.2] at actual
  rewrite [actual]
  decide

/-- Each true alternating occurrence retains its own original denominator payment without changing parents. -/
public theorem denominator_lower (index : Fin 6) (parameters : Canonical) (_inside : Box.unit.Contains parameters) :
    1 ≤ (JacobianTriangle.denominator 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners index).eval
      (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2 := by
  cases selected : (JacobianTriangle.order index).1
  · dsimp only [JacobianTriangle.denominator]
    rewrite [selected]
    exact side_denominator (JacobianTriangle.order index).2 parameters
  · dsimp only [JacobianTriangle.denominator]
    rewrite [selected]
    exact corner_denominator (JacobianTriangle.order index).2 parameters

/-- Only a genuinely absent original occurrence runs its existing prepared/filling/boundary construction chain. -/
public def missing (index : Fin 6) :
    JacobianTriangle.Entry 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners 1 4 Jacobian.ceiling index :=
  JacobianTriangle.entry 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners 1 4 Jacobian.ceiling
    Box.unit (by decide) vertices_inside (by decide) (by decide) Jacobian.ceiling_positive
    Jacobian.bounds denominator_lower index none none (fun _ => none) (fun _ => none)
    (fun _ => none) (fun _ _ => none) (fun _ _ _ _ => none) none

/-- Retain the three complete old entries and construct only the missing diagonal side and two exterior entries. -/
@[expose] public def actual : JacobianTriangle.Entries 1 slopeExpressions (⟨0, 0⟩ : Canonical)
    sides corners 1 4 Jacobian.ceiling :=
  JacobianTriangle.entries 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners 1 4 Jacobian.ceiling
    none entrySeeds missing

/-- Read all six same original whole-side tuples from their coherent filled boundary caches. -/
@[expose] public def whole := JacobianTriangle.entryWholes 1 slopeExpressions (⟨0, 0⟩ : Canonical)
  sides corners 1 4 Jacobian.ceiling actual

/-- The actual parameter-one whole-side comparison bank adopts every original saved controller. -/
@[expose] public def compared : JacobianTriangle.WholeComparisons 1 slopeExpressions (⟨0, 0⟩ : Canonical)
    sides corners whole 1 :=
  .ofFn fun index => (whole.get index).comparisons

/-- The actual mesh bank adopts the same independent original comparisons already stored in each retained filling. -/
private def meshComparisons : JacobianTriangle.EntryMeshComparisons 1 slopeExpressions (⟨0, 0⟩ : Canonical)
    sides corners 1 4 Jacobian.ceiling actual 1 :=
  .ofFn fun index => (actual.get index).2.filled.originalComparisons

/-- Every raw reversal is the same original whole-side view of its genuine supplied raw comparison. -/
private def backward : JacobianTriangle.Backwards 1 slopeExpressions (⟨0, 0⟩ : Canonical)
    sides corners whole compared :=
  ⟨.ofFn (fun index => (whole.get index).backward), fun index => by
    have saved := DependentVector.ofFn_get
      (fun index => (whole.get index).comparisons) index
    have raw := congrArg (fun bank => bank.get 3) saved
    exact (DependentVector.ofFn_get _ index).trans
      ((whole.get index).backward_original.trans (congrArg Reversal.ofComparison raw.symm))⟩

/-- The actual original lower source face has equal complete physical and base-reference six-item lifted words.

The genuine finite meshes, retained independent scans, actual triangle
incidence and both independent source clearings derive the reflected
connector sewing. This is a Jacobian spatial-contraction reading; it
does not identify the varying metric coframe or discard a source,
developed or interior residual.
-/
public theorem boundary_turns :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun index => ((compared.get index).get 1).traversal.turn) JacobianTriangle.word =
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun index => ((compared.get index).get 3).traversal.turn) JacobianTriangle.word ∧
    ∀ index, ((whole.get (JacobianTriangle.successor index)).edges 0).doubledWinding =
      -((whole.get index).edges 2).doubledWinding :=
  JacobianTriangle.entry_boundary_turns 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners
    1 4 Jacobian.ceiling actual (by decide) compared meshComparisons backward Box.unit (by decide)
    vertices_inside Jacobian.bounds
/-- Proof-only reindexing preserves the complete supplied original cache even when its exact type changes. -/
public theorem reindex_original {source target : Sort u} (same : source = target) (value : target) :
    HEq (Eq.mpr same value) value := by
  cases same
  exact HEq.rfl

/-- The first occurrence reindexing returns the complete same original preparation and filled boundary entry. -/
private theorem firstEntry_original : HEq firstEntry first.entry := by
  dsimp only [firstEntry]
  exact reindex_original _ _

/-- The second side reindexing returns the complete same independently retained original cache chain. -/
private theorem secondEntry_original : HEq secondEntry second.entry := by
  dsimp only [secondEntry]
  exact reindex_original _ _

/-- The exterior reindexing preserves its complete original preparation, mesh, selector and whole scans. -/
private theorem cornerEntry_original : HEq cornerEntry corner.entry := by
  dsimp only [cornerEntry]
  exact reindex_original _ _

/-- The optional family adopts its complete first supplied occurrence instead of running the missing constructor. -/
public theorem actual_first : actual.get 0 = firstEntry :=
  (JacobianTriangle.entries_get 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners 1 4 Jacobian.ceiling
    entrySeeds missing 0).trans rfl

/-- The optional family adopts the original first exterior occurrence with every cache parent unchanged. -/
public theorem actual_corner : actual.get 1 = cornerEntry :=
  (JacobianTriangle.entries_get 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners 1 4 Jacobian.ceiling
    entrySeeds missing 1).trans rfl

/-- The optional family adopts the independently retained original second side occurrence unchanged. -/
public theorem actual_second : actual.get 2 = secondEntry :=
  (JacobianTriangle.entries_get 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners 1 4 Jacobian.ceiling
    entrySeeds missing 2).trans rfl

/-- The first filled-boundary occurrence is the complete old same-parent entry after only geometric reindexing. -/
private theorem retained_first : HEq (actual.get 0) firstOriginal.entry :=
  (heq_of_eq actual_first).trans (firstEntry_original.trans
    (sideView_original firstOriginal point_zero
      ((congrArg (JacobianTriangle.point (inputs := reference.inputs) 1)
        (show Corner.nextPosition (0 : Fin 3) = 1 by decide)).trans point_one) ray_zero first_floor).2)

/-- The second retained occurrence preserves its complete original side preparation and boundary cache chain. -/
private theorem retained_second : HEq (actual.get 2) secondOriginal.entry :=
  (heq_of_eq actual_second).trans (secondEntry_original.trans
    (sideView_original secondOriginal (point_one.trans (by apply Canonical.ext <;> decide))
      ((congrArg (JacobianTriangle.point (inputs := reference.inputs) 1)
        (show Corner.nextPosition (1 : Fin 3) = 2 by decide)).trans point_two) ray_one second_floor).2)

/-- The exterior occurrence preserves its complete original preparation, mesh, selector and scan owners. -/
private theorem retained_corner : HEq (actual.get 1) cornerOriginal.entry :=
  (heq_of_eq actual_corner).trans (cornerEntry_original.trans
    (cornerView_original cornerOriginal
      ((congrArg (JacobianTriangle.point (inputs := reference.inputs) 1)
        (show Corner.nextPosition (0 : Fin 3) = 1 by decide)).trans point_one) ray_zero
      ((congrArg (JacobianTriangle.ray (realization := reference.realization) 1)
        (show Corner.nextPosition (0 : Fin 3) = 1 by decide)).trans ray_one) (by
          rewrite [show Corner.nextPosition (0 : Fin 3) = 1 by decide]
          exact exterior_floor)).2)

/-- The first whole-side tuple is literally the original one retained by its coherent filled occurrence. -/
public theorem retained_whole (index : Fin 6) :
    whole.get index = (actual.get index).2.whole :=
  JacobianTriangle.entryWholes_original 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners
    1 4 Jacobian.ceiling actual index

/-- Every supplied whole-side comparison is the complete original independent controller, not an equal-reading scan. -/
public theorem retained_comparisons (index : Fin 6) :
    compared.get index = (whole.get index).comparisons :=
  DependentVector.ofFn_get _ index

/-- Every original whole-side raw reversal is retained before the connector-sum operation is applied. -/
private theorem retained_backward (index : Fin 6) :
    backward.val.get index = (whole.get index).backward := by
  dsimp only [backward]
  exact DependentVector.ofFn_get _ index

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
