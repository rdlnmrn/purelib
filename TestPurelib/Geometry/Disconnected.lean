module

import TestPurelib.Topology.Surface.Disconnected
import Purelib.Geometry.Surfaces.Triangulation.Realization.Planar
import Purelib.Geometry.Surfaces.Triangulation.Turning.Vertex
import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field

/-!
# Actual rational planar disconnected contributions

The original complete surface reads one retained rational position bank.
Its face procedures build actual corner caches from positive metric and area
conditions. Original occurrence identifications prove all seam equalities;
common-parameter evaluation keeps each individual signed vertex branch.
-/

namespace TestPurelib.Geometry.Disconnected

open TestPurelib.Topology
open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning (CommonParameter Expression Balance)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner CornerEnumeration BoundaryComponents)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat

/-- The same original six vertices retain their displayed actual rational planar coordinates. -/
private def positions : VectorData (Point Rational) 6 := vectorOfFn fun vertex =>
  if vertex.val = 0 then ⟨0, 0⟩
  else if vertex.val = 1 then ⟨1, 0⟩
  else if vertex.val = 2 then ⟨0, 1⟩
  else if vertex.val = 3 then ⟨3, 0⟩
  else if vertex.val = 4 then ⟨4, 0⟩
  else ⟨3, 1⟩

/-- The original common Euclidean Gram form retains determinant one. -/
private def form : Gram Rational := Gram.ofCoefficients 1 0 1

/-- Materialize each actual original face's coordinate bank in its unchanged original cyclic order. -/
private def inputs : VectorData FaceData 2 := vectorOfFn fun index =>
  FaceData.ofPlanar Surface.Disconnected.owner positions index form

/-- Each retained original face input reads the same actual global coordinate bank and Gram cache. -/
private theorem inputs_eq (index : Fin 2) :
    inputs index = FaceData.ofPlanar Surface.Disconnected.owner positions index form := vectorOfFn_apply _ index

/-- Each original local face has the same actual positive metric. -/
private theorem positive (index : Fin 2) : (inputs index).form.Positive := by
  rewrite [inputs_eq]
  change form.Positive
  constructor <;> decide

/-- Every original local coordinate bank has independently checked positive rational oriented area. -/
private theorem oriented : ∀ index : Fin 2, 0 < (inputs index).area := by decide

/-- Each original face procedure succeeds from its actual metric and coordinate conditions. -/
private theorem admitted (index : Fin 2) :
    (Face.prepare Surface.Disconnected.owner index (inputs index)).Accepted := by
  rewrite [Face.prepare_of_conditions (positive index) (oriented index)]
  exact True.intro

/-- Materialize all original successful face outcomes once in their original dependent cache. -/
private def bank : FaceBank Surface.Disconnected.owner inputs :=
  FaceBank.ofConditions Surface.Disconnected.owner inputs admitted

/-- Adopt the original face bank through its actual planar endpoint identifications at every seam. -/
private def realization : Realization Surface.Disconnected.surface inputs :=
  Realization.ofPlanarBank Surface.Disconnected.surface bank positions form inputs_eq

/-- Planar realization retains the exact original completed face bank literally. -/
private theorem bank_adopted : realization.bank = bank := rfl

/-- The actual original complete metric procedure returns the same retained bank and derived seam certificate. -/
private theorem original_preparation :
    Realization.prepare Surface.Disconnected.surface inputs = .realization realization :=
  Realization.prepare_of_conditions admitted
    (Realization.planar_matched Surface.Disconnected.surface bank positions form inputs_eq)

/-- Each original actual face input retains common Gram determinant one. -/
private theorem parameter (index : Fin 2) : (inputs index).form.determinant = 1 := by
  rewrite [inputs_eq]
  change form.determinant = 1
  decide

/-- Materialize all original unit-factor parameter maps once at their unchanged original face indices. -/
private def common : CommonParameter realization.bank 1 := CommonParameter.ofConstant (by decide) parameter

/-- The original vertex, boundary, seam and face banks independently give the displayed Euler value. -/
private theorem original_counts : Surface.Disconnected.owner.boundary.length = 6 ∧
    Surface.Disconnected.owner.internalEdges.length = 0 ∧ Surface.Disconnected.owner.eulerCharacteristic = 2 := by
  constructor
  · decide
  · constructor <;> decide

/-- The original actual corner enumeration derives the complete geometric balance without an angle-sum premise. -/
private def geometric_balance : Balance realization.bank
    (Expression.totalContribution (orders := Surface.Disconnected.orders)
  (realization := realization.bank))
    (Expression.fullTurns Surface.Disconnected.owner.eulerCharacteristic) :=
  Balance.gaussBonnet (CornerEnumeration.ofManifold Surface.Disconnected.surface)

/-- Actual retained signed vertex contributions evaluate to the independently counted Euler multiple. -/
private theorem euler_balance : (Expression.totalContribution (orders := Surface.Disconnected.orders)
  (realization := realization.bank)).evaluate common =
    Lifted.multiple (Lifted.fullTurn common.positive) 2 := by
  have original := common.gaussBonnet (CornerEnumeration.ofManifold Surface.Disconnected.surface)
  rewrite [original_counts.2.2] at original
  exact original

/-- The original positive quarter turn keeps its canonical zero complete winding. -/
private def quarter : Lifted 1 := Lifted.positiveTurn (by decide) (Direction.ofPair ⟨0, 1⟩ (by decide))

/-- The original positive eighth turn reads the actual normalized rational diagonal ray. -/
private def eighth : Lifted 1 := Lifted.positiveTurn (by decide) (Direction.ofPair ⟨1, 1⟩ (by decide))

/-- The positive three-eighth turn reads the original northwest rational ray. -/
private def threeEighths : Lifted 1 :=
  Lifted.positiveTurn (by decide) (Direction.ofPair ⟨-1, 1⟩ (by decide))

/-- Each retained original corner direction reads the actual normalized pair of its translated right triangle. -/
private theorem source_pair (index : Fin 2) (position : Fin 3) :
    ((realization.bank.get index).directions position).value =
      if position.val = 0 then ⟨0, 1⟩ else ⟨1 / 2, 1 / 2⟩ := by
  rewrite [(realization.bank.get index).direction_eq position]
  change Direction.normalizedPair ((realization.bank.get index).triangle.turnAt position) = _
  have points := (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position
  rcases points with zero | one | two <;> cases ‹position = _›
  · change Direction.normalizedPair (realization.bank.get index).triangle.first.turn = ⟨0, 1⟩
    rewrite [(realization.bank.get index).triangle.first.turn_readback]
    have faces := (by decide : ∀ selected : Fin 2, selected = 0 ∨ selected = 1) index
    rcases faces with first | second <;> cases ‹index = _› <;> apply Pair.ext <;> decide
  · change Direction.normalizedPair (realization.bank.get index).triangle.second.turn = ⟨1 / 2, 1 / 2⟩
    rewrite [(realization.bank.get index).triangle.second.turn_readback]
    have faces := (by decide : ∀ selected : Fin 2, selected = 0 ∨ selected = 1) index
    rcases faces with first | second <;> cases ‹index = _› <;> apply Pair.ext <;> decide
  · change Direction.normalizedPair (realization.bank.get index).triangle.third.turn = ⟨1 / 2, 1 / 2⟩
    rewrite [(realization.bank.get index).triangle.third.turn_readback]
    have faces := (by decide : ∀ selected : Fin 2, selected = 0 ∨ selected = 1) index
    rcases faces with first | second <;> cases ‹index = _› <;> apply Pair.ext <;> decide

/-- Each original actual corner is evaluated from the same retained face direction and unit-factor map. -/
private theorem corner_turn (index : Fin 2) (position : Fin 3) : common.corner ⟨index, position⟩ =
    if position.val = 0 then quarter else eighth := by
  by_cases zero : position.val = 0
  · rewrite [ite_eq_left zero]
    apply common.corner_eq_of_pair _ quarter _ rfl
    rewrite [source_pair index position, ite_eq_left zero]
    apply Pair.ext
    · rfl
    · change (common.maps.get index).factor * 1 = 1
      have factor : (common.maps.get index).factor = 1 :=
        CommonParameter.ofConstant_factor (realization := realization) (by decide) parameter index
      rewrite [factor, Fraction.one_mul]
      rfl
  · rewrite [ite_eq_right zero]
    apply common.corner_eq_of_pair _ eighth _ rfl
    rewrite [source_pair index position, ite_eq_right zero]
    apply Pair.ext
    · rfl
    · change (common.maps.get index).factor * (1 / 2) = 1 / 2
      have factor : (common.maps.get index).factor = 1 :=
        CommonParameter.ofConstant_factor (realization := realization) (by decide) parameter index
      rewrite [factor, Fraction.one_mul]
      rfl

/-- Each actual boundary vertex keeps its canonical positive turn from the same original singleton corner link. -/
private theorem vertex_turn (vertex : Fin 6) :
    (Expression.vertexContribution (orders := Surface.Disconnected.orders)
      (realization := realization.bank) vertex).evaluate common =
      if vertex.val % 3 = 0 then quarter else threeEighths := by
  have cases := (by decide : ∀ selected : Fin 6, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨
    selected = 3 ∨ selected = 4 ∨ selected = 5) vertex
  rcases cases with zero | one | two | three | four | five
  all_goals
    cases ‹vertex = _›
    change (Expression.boundaryTurning _).evaluate common = _
    rewrite [Expression.evaluate_boundaryTurning]
    change Lifted.compose (Lifted.halfTurn common.positive)
      (Lifted.compose (common.corner ⟨_, _⟩) (Lifted.zero common.positive)).inverse = _
    rewrite [corner_turn, Lifted.compose_zero]
    apply Lifted.ext
    · apply Direction.ext
      apply Pair.ext <;> decide
    · decide

/-- The two original face banks have disjoint actual vertex occurrences. -/
private theorem component_vertices_disjoint : ∀ left right : Fin 3,
    (⟨0, left⟩ : Corner Surface.Disconnected.owner).vertex ≠
      (⟨1, right⟩ : Corner Surface.Disconnected.owner).vertex := by decide

/-- The actual original boundary decomposition has exactly two disjoint three-cell cycles. -/
private theorem boundary_cycles :
    Surface.Disconnected.boundaryComponents.decomposition.components.map
      (fun component => component.nodes.map Fin.val) = [[0, 1, 2], [3, 4, 5]] := by decide

/-- The first original connected component keeps its exact original bounded vertex list. -/
private def firstVertices : List (Fin 6) := [0, 1, 2]

/-- The second original connected component keeps its separate exact original bounded vertex list. -/
private def secondVertices : List (Fin 6) := [3, 4, 5]

/-- The original exhaustive vertex enumeration is the ordered concatenation of those same component lists. -/
private theorem vertex_bank : (List.ofFn fun vertex : Fin 6 => vertex) = firstVertices ++ secondVertices := by decide

/-- The first original connected component retains its own three actual boundary vertex contributions. -/
private def firstContribution : Expression realization.bank := Expression.sum
  (firstVertices.map (Expression.vertexContribution (orders := Surface.Disconnected.orders)
    (realization := realization.bank)))

/-- The second original connected component retains its separate three actual boundary vertex contributions. -/
private def secondContribution : Expression realization.bank := Expression.sum
  (secondVertices.map (Expression.vertexContribution (orders := Surface.Disconnected.orders)
    (realization := realization.bank)))

/-- The actual first component boundary turning evaluates to one full turn including winding. -/
private theorem first_fullTurn : firstContribution.evaluate common = Lifted.fullTurn common.positive := by
  change Lifted.compose ((Expression.vertexContribution (orders := Surface.Disconnected.orders)
    (realization := realization.bank) 0).evaluate common)
    (Lifted.compose ((Expression.vertexContribution (orders := Surface.Disconnected.orders)
      (realization := realization.bank) 1).evaluate common)
      (Lifted.compose ((Expression.vertexContribution (orders := Surface.Disconnected.orders)
        (realization := realization.bank) 2).evaluate common)
        (Lifted.zero common.positive))) = _
  rewrite [vertex_turn 0, vertex_turn 1, vertex_turn 2, Lifted.compose_zero]
  apply Lifted.ext
  · apply Direction.ext
    apply Pair.ext <;> decide
  · decide

/-- The actual second component boundary turning evaluates independently to one full turn including winding. -/
private theorem second_fullTurn : secondContribution.evaluate common = Lifted.fullTurn common.positive := by
  change Lifted.compose ((Expression.vertexContribution (orders := Surface.Disconnected.orders)
    (realization := realization.bank) 3).evaluate common)
    (Lifted.compose ((Expression.vertexContribution (orders := Surface.Disconnected.orders)
      (realization := realization.bank) 4).evaluate common)
      (Lifted.compose ((Expression.vertexContribution (orders := Surface.Disconnected.orders)
        (realization := realization.bank) 5).evaluate common)
        (Lifted.zero common.positive))) = _
  rewrite [vertex_turn 3, vertex_turn 4, vertex_turn 5, Lifted.compose_zero]
  apply Lifted.ext
  · apply Direction.ext
    apply Pair.ext <;> decide
  · decide

/-- The complete original disconnected contribution is the actual composition of its two retained component readings. -/
private theorem disconnected_addition : (Expression.totalContribution (orders := Surface.Disconnected.orders)
  (realization := realization.bank)).evaluate common =
    Lifted.compose (firstContribution.evaluate common) (secondContribution.evaluate common) := by
  dsimp only [Expression.totalContribution]
  rewrite [Expression.evaluate_sum, Lifted.sum_map, vertex_bank, Lifted.sum_append]
  have firstReading := (Expression.evaluate_sum common
    (firstVertices.map (Expression.vertexContribution (orders := Surface.Disconnected.orders)
      (realization := realization.bank)))).trans
      (Lifted.sum_map common.positive (Expression.evaluate common)
        (Expression.vertexContribution (orders := Surface.Disconnected.orders)
          (realization := realization.bank)) firstVertices)
  have secondReading := (Expression.evaluate_sum common
    (secondVertices.map (Expression.vertexContribution (orders := Surface.Disconnected.orders)
      (realization := realization.bank)))).trans
      (Lifted.sum_map common.positive (Expression.evaluate common)
        (Expression.vertexContribution (orders := Surface.Disconnected.orders)
          (realization := realization.bank)) secondVertices)
  exact congrArg₂ Lifted.compose firstReading.symm secondReading.symm

/-- The actual disconnected total composes the two independently evaluated one-full-turn boundary components. -/
private theorem total_two_fullTurns : (Expression.totalContribution (orders := Surface.Disconnected.orders)
  (realization := realization.bank)).evaluate common =
    Lifted.compose (Lifted.fullTurn common.positive) (Lifted.fullTurn common.positive) := by
  rewrite [disconnected_addition, first_fullTurn, second_fullTurn]
  rfl

/-- The disconnected actual contribution retains complete winding two despite its positive-real projection. -/
private theorem total_winding :
    ((Expression.totalContribution (orders := Surface.Disconnected.orders)
      (realization := realization.bank)).evaluate common).winding = 2 :=
  (congrArg Lifted.winding total_two_fullTurns).trans (by decide)

end TestPurelib.Geometry.Disconnected
