module

import Purelib.Data.List.Flatten

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Crossing.Fan
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Winding
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Winding.Cell.Sectors
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Winding.Reversal
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Winding.Interior.Separation
import Purelib.Data.List.Filter
import Purelib.Data.Vector.Basic

/-! # The Euler fold of the original sewn boundary scans -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.EdgeJetBank

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding (Comparison)
open Purelib.Topology.Surface.Triangulation

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {inside : Point Rational → Prop} (region : Region prepared inside)
  (jets : EdgeJetBank layout)

local notation "exterior" => (jets.exterior prepared region.accepted)
local notation "surface" => (prepared.manifold region.accepted)

/-- The actual exterior corner and side folds add to the independently counted Euler characteristic.

Closed and open fans follow their original strict physical realizations.
The comparison reads precisely the retained native exterior scans.
Each local cell contributes its original side and sector excess, and
opposite original side scans cancel through their genuine curve law.
-/
public theorem nativeCharges_eq_euler
    (scans : ∀ item : Sum (Fin layout.triangulation.boundary.length) (Fin layout.triangulation.boundary.length),
      Comparison ((exterior).nativeSourceEdge item) 1)
    (sides : ∀ corner : Corner layout.triangulation, Comparison (jets.atCorner corner).tangentSource.edge 1)
    (original : ∀ index, (scans (.inl index)).traversal.turn =
      (sides (layout.incidence.property.boundaryCorner index)).traversal.turn)
    (nonreversal : ∀ index,
      let first := (exterior).incomingRay index
      let last := (exterior).outgoingRay index
      (Direction.ofPair ⟨first.x, first.y⟩ (jets.exteriorIncoming_ne index)).opposite ≠
        Direction.ofPair ⟨last.x, last.y⟩ (jets.exteriorOutgoing_ne index))
    :
    (((exterior).boundary.decomposition.components.map (fun component =>
      (((exterior).calibratedComponentWord component).map fun item => (scans item).traversal.crossings).foldl
        Int.add 0)).foldl Int.add 0) =
      layout.triangulation.eulerCharacteristic := by
  let positive : (0 : Rational) < 1 := by decide +kernel
  let sector : Corner layout.triangulation → Lifted 1 :=
    @EdgeJetBank.nativeSector bankCount vertexCount strips cuts points layout jets
  let side : Corner layout.triangulation → Lifted 1 := fun corner => (sides corner).traversal.turn
  let corner : Fin layout.triangulation.boundary.length → Lifted 1 := fun index =>
    (scans (.inr index)).traversal.turn
  let boundary := (exterior).boundary
  let components := boundary.decomposition.components
  have closed (vertex : Fin vertexCount) (member : vertex ∈ (surface).interiorVertices) :
      Lifted.sum positive sector ((vectorOfFn layout.incidence.property.linkOrder) vertex).corners =
        Lifted.fullTurn positive :=
    Preparation.closedFan_turn (prepared := prepared) (accepted := region.accepted)
      jets jets.outgoingVelocity_ne jets.backwardsVelocity_ne region.strictImagesDisjoint
      ((surface).links vertex) (Purelib.Data.List.Filter.mem_filter.mp member).2 jets.directions_proper
  have opened (index : Fin layout.triangulation.boundary.length) :
      corner index = Lifted.compose (Lifted.halfTurn positive)
        (Lifted.sum positive sector ((vectorOfFn layout.incidence.property.linkOrder)
          ((surface).boundaryStart ((surface).nextBoundary index)).val).corners).inverse :=
    by
      have read := @EdgeJetBank.nativeCornerScan_turn bankCount vertexCount strips cuts points layout
        identifications prepared region.accepted jets index region.strictImagesDisjoint
        scans (nonreversal index)
      change (scans (.inr index)).traversal.turn = _
      exact read
  have opposite (pair : Corner layout.triangulation × Corner layout.triangulation)
      (member : pair ∈ (surface).incidence.internalCornerPairs) :
      Lifted.compose (side pair.1) (side pair.2) = Lifted.zero positive := by
    let saved := (surface).incidence.internalCornerPairIndex pair member
    have mate : layout.incidence.property.mate pair.1 = some pair.2 := by
      rw [← saved.property]
      exact layout.incidence.property.mate_internal_corner saved.val false
    have inverse := prepared.tangentScan_inverse region.accepted mate (jets.atCorner pair.1)
      (jets.atCorner pair.2) (sides pair.1) (sides pair.2)
    change Lifted.compose (side pair.1) (sides pair.2).traversal.turn = _
    rw [inverse]
    exact Lifted.compose_inverse _
  have diagonals (cell : layout.CellOccurrence) :
      Lifted.compose (side (layout.cellDiagonal cell.1 cell.2 false))
        (side (layout.cellDiagonal cell.1 cell.2 true)) = Lifted.zero positive := by
    let first := layout.cellDiagonal cell.1 cell.2 false
    let last := layout.cellDiagonal cell.1 cell.2 true
    have inverse := Preparation.cellDiagonalScan_inverse cell.1 cell.2 (jets.atCorner first)
      (jets.atCorner last) (sides first) (sides last)
    change Lifted.compose (side first) (sides last).traversal.turn = _
    rw [inverse]
    exact Lifted.compose_inverse _
  have total := boundary_winding_eq_euler_of_cells (layout := layout) positive surface boundary sector side corner
    closed opened opposite diagonals (fun cell => jets.nativeCell_side_excess cell sides)
  let read : Sum (Fin layout.triangulation.boundary.length) (Fin layout.triangulation.boundary.length) → Lifted 1 :=
    fun item => (scans item).traversal.turn
  let slots := components.flatMap fun component => component.nodes
  have side_eq (index : Fin layout.triangulation.boundary.length) :
      read (.inl index) = side (layout.incidence.property.boundaryCorner index) :=
    original index
  have combined :
      Lifted.sum positive read (components.flatMap (exterior).calibratedComponentWord) =
        Lifted.compose (Lifted.sum positive corner slots)
          (Lifted.sum positive (fun index => side (layout.incidence.property.boundaryCorner index)) slots) := by
    change Lifted.sum positive read (components.flatMap fun component =>
      component.nodes.flatMap (fun index => [.inl index, .inr index])) = _
    rw [← Purelib.Data.List.Flatten.flatMap_assoc_direct, Lifted.sum_flatMap]
    refine (Lifted.sum_congr positive slots _ (fun index => Lifted.compose (corner index)
      (side (layout.incidence.property.boundaryCorner index))) ?_).trans (Lifted.sum_compose positive _ _ _)
    intro index _
    change Lifted.compose (read (.inl index)) (Lifted.sum positive read [.inr index]) = _
    rw [Lifted.sum_singleton, side_eq, Lifted.compose_comm]
  let charge := fun component =>
    (((exterior).calibratedComponentWord component).map fun item => (scans item).traversal.crossings).foldl Int.add 0
  have lifted := Lifted.sum_congr positive components _
    (fun component => Lifted.integerTurns positive (charge component))
    (fun component _ => jets.nativeComponent_lift (prepared := prepared) (accepted := region.accepted) scans component)
  have charges := (Lifted.sum_flatMap positive read (exterior).calibratedComponentWord components).trans
    (lifted.trans (Lifted.sum_integerTurns positive charge components))
  exact congrArg Lifted.winding (charges.symm.trans (combined.trans total))

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.EdgeJetBank
