module
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Balance
public import Purelib.Topology.Surface.Triangulation.Corners
public import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
public import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Tactic.QuotientFreeOmega

/-!
# Geometric balance of actual finite surface defects

The left side is constructed from each original vertex's actual incident
corners. Its finite derivation interchanges the retained original occurrence
orders, applies each actual cached face dissection, and uses independently
proved original incidence counts. No numerical corner equality across distinct
face parameters or triangle-sum premise is assumed.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs}

namespace Expression

/-- The actual finite vertex unit sum equals twice the closed-link count plus the boundary-path count. -/
theorem unitWeight_sum (values : List (Fin vertexCount)) :
    (values.map (unitWeight (orders := orders))).foldr Int.add 0 =
      2 * ((values.filter fun vertex => (orders vertex).closed).length : Int) +
        ((values.filter fun vertex => !(orders vertex).closed).length : Int) := by
  induction values with
  | nil => rfl
  | cons head tail retained =>
      rewrite [List.map_cons, List.foldr_cons, Filter.filter_cons, Filter.filter_cons]
      cases closed : (orders head).closed with
      | false =>
          have weight : unitWeight (orders := orders) head = 1 := by unfold unitWeight; rewrite [closed]; rfl
          rewrite [weight]
          change 1 + (tail.map (unitWeight (orders := orders))).foldr Int.add 0 =
            2 * ((tail.filter fun vertex => (orders vertex).closed).length : Int) +
              (((tail.filter fun vertex => !(orders vertex).closed).length + 1 : Nat) : Int)
          omega0
      | true =>
          have weight : unitWeight (orders := orders) head = 2 := by unfold unitWeight; rewrite [closed]; rfl
          rewrite [weight]
          change 2 + (tail.map (unitWeight (orders := orders))).foldr Int.add 0 =
            2 * (((tail.filter fun vertex => (orders vertex).closed).length + 1 : Nat) : Int) +
              ((tail.filter fun vertex => !(orders vertex).closed).length : Int)
          omega0

end Expression

namespace Balance

variable {bank : FaceBank owner inputs}

/-- The actual original three-corner face sum balances to its derived half-plane unit. -/
@[expose] def face_corners (index : Fin faceCount) :
    Balance bank (Expression.corners (Corner.faceEnumeration owner index))
      (.half 1) :=
  .trans (.add (.refl (.corner ⟨index, 0⟩))
      (.add (.refl (.corner ⟨index, 1⟩)) (zero_right (.corner ⟨index, 2⟩))))
    (.trans (.symm (.associate (.corner ⟨index, 0⟩) (.corner ⟨index, 1⟩) (.corner ⟨index, 2⟩))) (ofFace index))

/-- Consecutive actual original face blocks balance to one retained half-plane unit per displayed original face. -/
@[expose] def faces_half_sum (faces : List (Fin faceCount)) :
    Balance bank
      (Expression.corners (faces.flatMap (Corner.faceEnumeration owner)))
      (.half (faces.length : Int)) := by
  have first := corners_flatMap (realization := bank)
    (Corner.faceEnumeration owner) faces
  have second := sum_congr (realization := bank)
    (fun index => Expression.corners (Corner.faceEnumeration owner index))
    (fun _ => .half 1) faces (fun index _ => face_corners index)
  have unit_sum : Balance bank (Expression.sum (faces.map fun _ => .half 1))
      (.half (faces.length : Int)) := by
    clear first second
    induction faces with
    | nil => exact .symm .half_zero
    | cons head tail retained =>
        have sum := Balance.trans (Balance.add (Balance.refl (.half 1)) retained)
          (Balance.half_add (realization := bank) 1 (tail.length : Int))
        have count : (1 : Int) + (tail.length : Int) = ((head :: tail).length : Int) := by
          change (1 : Int) + (tail.length : Int) = ((tail.length + 1 : Nat) : Int)
          omega0
        rewrite [count] at sum
        exact sum
  exact .trans first (.trans second unit_sum)

/-- Reorder the same original face-major corner occurrences into the actual consecutive three-corner face blocks. -/
@[expose] def face_order_half_sum :
    Balance bank (Expression.corners (Corner.enumeration owner))
      (.half (faceCount : Int)) :=
  by
    have ordering := Corner.enumeration_faceBlocks owner
    have mapped := Permutation.flatMap
      (fun corner => [Expression.corner (realization := bank) corner]) ordering
    have mapped_eq (values : List (Corner owner)) :
        values.flatMap (fun corner => [Expression.corner (realization := bank) corner]) =
          values.map Expression.corner := by
      induction values with
      | nil => rfl
      | cons head tail retained => exact congrArg (List.cons (Expression.corner head)) retained
    rewrite [mapped_eq, mapped_eq] at mapped
    have first := Balance.reorder _ _ mapped
    have second := faces_half_sum (bank := bank) (List.ofFn fun index : Fin faceCount => index)
    have count : (List.ofFn fun index : Fin faceCount => index).length = faceCount := OfFn.Basic.length_ofFn
    rewrite [count] at second
    exact .trans first second

/-- Sum original vertex contributions into their unit sum minus the same concatenated corner list. -/
@[expose] def vertex_sum_normalize :
    Balance bank (Expression.totalContribution (realization := bank) (orders := orders))
      (.add (.half (2 * (((List.ofFn fun vertex : Fin vertexCount => vertex).filter
        fun vertex => (orders vertex).closed).length : Int) +
        (((List.ofFn fun vertex : Fin vertexCount => vertex).filter
          fun vertex => !(orders vertex).closed).length : Int)))
        (.negate (Expression.corners ((List.ofFn fun vertex : Fin vertexCount => vertex).flatMap
          fun vertex => (orders vertex).corners)))) := by
  let vertices := List.ofFn fun vertex : Fin vertexCount => vertex
  have first := sum_congr (realization := bank)
    (Expression.vertexContribution (realization := bank) (orders := orders))
    (fun vertex => .add (.half (Expression.unitWeight (orders := orders) vertex))
      (.negate (Expression.corners (orders vertex).corners))) vertices (fun vertex _ => by
        rewrite [Expression.vertexContribution_eq]
        exact .refl _)
  have second := sum_pairs (realization := bank)
    (fun vertex => .half (Expression.unitWeight (orders := orders) vertex))
    (fun vertex => .negate (Expression.corners (orders vertex).corners)) vertices
  have units := sum_halves (realization := bank) (vertices.map (Expression.unitWeight (orders := orders)))
  have units_map : (vertices.map (Expression.unitWeight (orders := orders))).map Expression.half =
      vertices.map (fun vertex => Expression.half (realization := bank)
        (Expression.unitWeight (orders := orders) vertex)) :=
    Map.map_map Expression.half (Expression.unitWeight (orders := orders)) vertices
  rewrite [units_map, Expression.unitWeight_sum] at units
  have reversed := negate_sum (realization := bank)
    (vertices.map fun vertex => Expression.corners (orders vertex).corners)
  have reversed_map := Map.map_map Expression.negate
    (fun vertex => Expression.corners (realization := bank) (orders vertex).corners) vertices
  rewrite [reversed_map] at reversed
  have corners := corners_flatMap (realization := bank) (fun vertex => (orders vertex).corners) vertices
  exact .trans first (.trans second (.add units (.trans (.symm reversed) (.negate (.symm corners)))))

/-- Construct the actual geometric Gauss–Bonnet balance of the same original metric surface.

Vertex defects and boundary turning are independently defined from original
incident sectors. The stored original corner permutation, actual derived face
dissections and independent integer incidence identities give the full-turn
Euler coefficient without evaluating unlike face parameters. -/
@[expose] def gaussBonnet (enumeration : Surface.Triangulation.CornerEnumeration surface) :
    Balance realization.bank (Expression.totalContribution (realization := realization.bank) (orders := orders))
      (Expression.fullTurns owner.eulerCharacteristic) := by
  have ordering := Permutation.flatMap (fun corner => [Expression.corner (realization := realization.bank) corner])
    enumeration.ordering
  have mapped_eq (values : List (Corner owner)) :
      values.flatMap (fun corner => [Expression.corner (realization := realization.bank) corner]) =
        values.map Expression.corner := by
    induction values with
    | nil => rfl
    | cons head tail retained => exact congrArg (List.cons (Expression.corner head)) retained
  rewrite [mapped_eq, mapped_eq] at ordering
  have reorder := Balance.reorder _ _ ordering
  rewrite [enumeration.vertices_eq, enumeration.faces_eq] at reorder
  have corners := Balance.trans reorder (face_order_half_sum (bank := realization.bank))
  have first := vertex_sum_normalize (bank := realization.bank) (orders := orders)
  have second := Balance.add
    (.refl (.half (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int))))
    (Balance.negate corners)
  have third := Balance.add (realization := realization.bank)
    (.refl (.half (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int))))
    (Balance.negate_half (faceCount : Int))
  have last := Balance.half_add (realization := realization.bank)
    (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)) (-(faceCount : Int))
  have coefficient : 2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int) +
      -(faceCount : Int) = 2 * owner.eulerCharacteristic := by
    have original := surface.weighted_vertex_face_count
    omega0
  rewrite [coefficient] at last
  exact .trans first (.trans second (.trans third last))

end Balance

end Purelib.Geometry.Surfaces.Triangulation.Turning

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)

/-- Original vertex defects and actual face excesses total the independently counted Euler turn.

The corner readings may come from different vertex metrics after genuine
positive parameter transport. Only the original incidence permutation and
closed-link or boundary-path unit weights are used. Every face excess is
retained; no triangle-half, curvature, winding or total-turn premise is
required, and the signed Euler multiple includes negative characteristics.
-/
theorem corner_inventory_euler {vertexCount faceCount : Nat}
    {owner : Stokes.Triangulation vertexCount faceCount} {gluing : Gluing owner}
    {orders : VectorData (LinkOrder owner) vertexCount} {parameter : Rational}
    (positive : 0 < parameter) (surface : Manifold gluing orders) (enumeration : CornerEnumeration surface)
    (corner : Corner owner → Lifted parameter) :
    Lifted.compose
      (Lifted.sum positive (fun vertex : Fin vertexCount => Lifted.compose
        (Lifted.multiple (Lifted.halfTurn positive) (Expression.unitWeight (orders := orders) vertex))
        (Lifted.sum positive corner (orders vertex).corners).inverse)
        (List.ofFn (fun vertex : Fin vertexCount => vertex)))
      (Lifted.sum positive (fun face : Fin faceCount => Lifted.compose
        (Lifted.sum positive corner (Corner.faceEnumeration owner face)) (Lifted.halfTurn positive).inverse)
        (List.ofFn (fun face : Fin faceCount => face))) =
      Lifted.integerTurns positive owner.eulerCharacteristic := by
  let vertices := List.ofFn (fun vertex : Fin vertexCount => vertex)
  let faces := List.ofFn (fun face : Fin faceCount => face)
  let half := Lifted.halfTurn positive
  let units := Lifted.sum positive
    (fun vertex => Lifted.multiple half (Expression.unitWeight (orders := orders) vertex)) vertices
  let vertexCorners := Lifted.sum positive
    (fun vertex => Lifted.sum positive corner (orders vertex).corners) vertices
  let faceCorners := Lifted.sum positive
    (fun face => Lifted.sum positive corner (Corner.faceEnumeration owner face)) faces
  let negatives := Lifted.sum positive (fun _ : Fin faceCount => half.inverse) faces
  have unitSum (items : List (Fin vertexCount)) :
      Lifted.sum positive (fun vertex => Lifted.multiple half (Expression.unitWeight (orders := orders) vertex))
        items = Lifted.multiple half ((items.map (Expression.unitWeight (orders := orders))).foldr Int.add 0) := by
    induction items with
    | nil => rfl
    | cons vertex tail retained =>
      change Lifted.compose (Lifted.multiple half (Expression.unitWeight (orders := orders) vertex))
        (Lifted.sum positive
          (fun vertex => Lifted.multiple half (Expression.unitWeight (orders := orders) vertex)) tail) =
        Lifted.multiple half (Expression.unitWeight (orders := orders) vertex +
          (tail.map (Expression.unitWeight (orders := orders))).foldr Int.add 0)
      exact (congrArg (Lifted.compose (Lifted.multiple half (Expression.unitWeight (orders := orders) vertex)))
        retained).trans (Lifted.multiple_add half _ _).symm
  have unitReading : units = Lifted.multiple half
      (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)) := by
    have actual := unitSum vertices
    rewrite [Expression.unitWeight_sum] at actual
    exact actual
  have faceLength : faces.length = faceCount := OfFn.Basic.length_ofFn
  have negativeReading : negatives = Lifted.multiple half (-(faceCount : Int)) := by
    have original := Lifted.sum_constant half faces
    rewrite [faceLength] at original
    exact (Lifted.inverse_sum positive (fun _ : Fin faceCount => half) faces).symm.trans
      ((congrArg Lifted.inverse original).trans (Lifted.multiple_neg_ofNat half faceCount).symm)
  have ordering := enumeration.ordering
  rewrite [enumeration.vertices_eq, enumeration.faces_eq] at ordering
  have blocks := ordering.trans (Corner.enumeration_faceBlocks owner)
  have corners : vertexCorners = faceCorners :=
    (Lifted.sum_flatMap positive corner (fun vertex => (orders vertex).corners) vertices).symm.trans
      ((Lifted.sum_permutation positive corner blocks).trans
        (Lifted.sum_flatMap positive corner (Corner.faceEnumeration owner) faces))
  have first := Lifted.sum_compose positive
    (fun vertex => Lifted.multiple half (Expression.unitWeight (orders := orders) vertex))
    (fun vertex => (Lifted.sum positive corner (orders vertex).corners).inverse) vertices
  have last := Lifted.sum_compose positive
    (fun face => Lifted.sum positive corner (Corner.faceEnumeration owner face))
    (fun _ => half.inverse) faces
  have inverseCorners := Lifted.inverse_sum positive
    (fun vertex => Lifted.sum positive corner (orders vertex).corners) vertices
  have normalized :
      Lifted.compose
        (Lifted.sum positive (fun vertex => Lifted.compose
          (Lifted.multiple half (Expression.unitWeight (orders := orders) vertex))
          (Lifted.sum positive corner (orders vertex).corners).inverse) vertices)
        (Lifted.sum positive (fun face => Lifted.compose
          (Lifted.sum positive corner (Corner.faceEnumeration owner face)) half.inverse) faces) =
        Lifted.compose units negatives := by
    have pair := congrArg₂ Lifted.compose first last
    have readings : Lifted.compose
        (Lifted.compose units (Lifted.sum positive
          (fun vertex => (Lifted.sum positive corner (orders vertex).corners).inverse) vertices))
        (Lifted.compose faceCorners negatives) = Lifted.compose units negatives := by
      rewrite [← inverseCorners]
      change Lifted.compose (Lifted.compose units vertexCorners.inverse)
        (Lifted.compose faceCorners negatives) = Lifted.compose units negatives
      rewrite [corners, Lifted.compose_assoc,
        ← Lifted.compose_assoc faceCorners.inverse faceCorners negatives,
        Lifted.inverse_compose, Lifted.zero_compose]
      rfl
    exact pair.trans readings
  have coefficient :
      2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int) +
        -(faceCount : Int) = owner.eulerCharacteristic + owner.eulerCharacteristic := by
    have incidence := surface.weighted_vertex_face_count
    omega0
  have counts : Lifted.compose units negatives = Lifted.integerTurns positive owner.eulerCharacteristic := by
    rewrite [unitReading, negativeReading, ← Lifted.multiple_add, coefficient, Lifted.multiple_add]
    have doubled := Lifted.multiple_compose half half owner.eulerCharacteristic
    rewrite [Lifted.halfTurn_compose] at doubled
    exact doubled.symm.trans (Lifted.multiple_fullTurn positive owner.eulerCharacteristic)
  exact normalized.trans counts

end Purelib.Geometry.Surfaces.Triangulation.Turning
