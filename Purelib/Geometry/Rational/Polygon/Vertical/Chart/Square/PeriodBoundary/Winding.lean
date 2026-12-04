module

public import Purelib.Geometry.Rational.Polygon.Vertical.Winding
public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.PeriodBoundary
public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Side.Coframe
public import Purelib.Topology.Chain.PathBoundary.Cycle
import Purelib.Geometry.Triangles.Crossing.Chain
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Tactic.Ring

/-! # Exact identification of original projective corner rays with the original affine winding fan -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Region

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Fin.Bijection (Component)
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Geometry.Triangles.Crossing
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Topology.Chain
open PathBoundary (PathEndpoints)

variable {loops : List (List (Point Rational))} {region : Region loops}

/-- The actual original two projective end rays define a single affine connector at their common vertex. -/
@[expose] def nativeCornerEdge (jets : region.surface.SquareBoundaryJets)
    (slot : Fin region.triangles.mesh.triangulation.boundary.length) : PolynomialEdge :=
  let incoming := jets.incomingRay slot
  let outgoing := jets.outgoingRay slot
  Comparison.raySegment (parameter := 1) ⟨incoming.x, incoming.y⟩ ⟨outgoing.x, outgoing.y⟩

/-- The actual two physical end rays give precisely the accepted original affine winding connector.

The initial ray is the negative of the first fan sector's backwards
direction, and the terminal ray is the final sector's original outgoing
direction, both at the original common physical vertex.
-/
theorem nativeCornerEdge_original (jets : region.surface.SquareBoundaryJets)
    (slot : Fin region.triangles.mesh.triangulation.boundary.length) :
    nativeCornerEdge jets slot =
      AffineRays.cornerEdge region.vertexPoint (AffineRays.LinkReadings.exteriorLink region.surface.manifold slot) := by
  let surface := region.surface
  let manifold := surface.manifold
  let link := AffineRays.LinkReadings.exteriorLink manifold slot
  let source := surface.exteriorCorner slot
  let target := surface.exteriorCorner (manifold.nextBoundary slot)
  let vertex := (manifold.boundaryFinish slot).val
  have nextVertex : (manifold.boundaryStart (manifold.nextBoundary slot)).val = vertex :=
    congrArg Subtype.val (manifold.boundaryStart_outgoing (manifold.boundaryFinish slot))
  have first : link.first = source.next := by
    change (manifold.links (manifold.boundaryStart (manifold.nextBoundary slot)).val).first = source.next
    rw [nextVertex]
    exact manifold.boundaryFinish_first slot
  have last : link.last = target := by
    change (manifold.links (manifold.boundaryStart (manifold.nextBoundary slot)).val).last = target
    rw [nextVertex]
    exact manifold.boundaryFinish_last slot
  have original := jets.cornerGeometry_eq slot
  have incoming : (⟨(jets.incomingRay slot).x, (jets.incomingRay slot).y⟩ : Pair Rational 1) =
      AffineRays.incomingVelocity region.vertexPoint link := by
    dsimp only [AffineRays.incomingVelocity]
    rw [first, Corner.previous_next, original.2.1]
    apply Pair.ext <;>
      dsimp only [edgeVelocity, Region.vertexPoint, Triangles.Surface.vertexPoint, displacement, Chain.point] <;>
      simp only [-eq_self, -iff_self, Pair.neg_re, Pair.neg_im] <;> ring1
  have outgoing : (⟨(jets.outgoingRay slot).x, (jets.outgoingRay slot).y⟩ : Pair Rational 1) =
      AffineRays.outgoingVelocity region.vertexPoint link := by
    dsimp only [AffineRays.outgoingVelocity]
    rw [last, original.2.2]
    rfl
  unfold nativeCornerEdge AffineRays.cornerEdge
  exact congrArg₂ Comparison.raySegment incoming outgoing

/-- Reuse the accepted affine fan scan of this actual original pair of projective end rays. -/
def nativeCornerScan (jets : region.surface.SquareBoundaryJets)
    (written : region.WindingCheck) (accepted : written.fans.Accepted)
    (slot : Fin region.triangles.mesh.triangulation.boundary.length) :
    Comparison (nativeCornerEdge jets slot) 1 :=
  (written.fans.exteriorScan accepted (by decide +kernel) slot).cast (nativeCornerEdge_original jets slot).symm

/-- The same retained actual corner turn has the independent original affine fan count. -/
theorem nativeCornerScan_turn (jets : region.surface.SquareBoundaryJets)
    (written : region.WindingCheck) (accepted : written.fans.Accepted)
    (slot : Fin region.triangles.mesh.triangulation.boundary.length) :
    (nativeCornerScan jets written accepted slot).traversal.turn =
      (written.fans.exteriorScan accepted (by decide +kernel) slot).traversal.turn :=
  Comparison.cast_turn _ _

/-- The exact two endpoint rays of an original polygon edge are the same fixed physical vector. -/
theorem adjacentNativeRays_eq (jets : region.surface.SquareBoundaryJets)
    (slot : Fin region.triangles.mesh.triangulation.boundary.length) :
    jets.outgoingRay slot = jets.incomingRay (region.surface.boundary.traversal.forward slot) := by
  let next := region.surface.boundary.traversal.forward slot
  let corner := region.surface.exteriorCorner next
  have original := region.surface.halfSide_velocities corner
  have first := ((jets.first.get next).tangent 0 (by decide +kernel) (by decide +kernel)).trans original.1
  have last := ((jets.last.get next).tangent 1 (by decide +kernel) (by decide +kernel)).trans original.2.1
  exact first.trans last.symm

/-- The real and imaginary coordinates of a nonzero tangent give a nonzero turn pair. -/
private theorem tangentPair_nonzero (value : Canonical) (nonzero : value ≠ 0) :
    (⟨value.re, value.im⟩ : Pair Rational 1) ≠ 0 := by
  intro zero
  have real := congrArg (fun pair : Pair Rational 1 => pair.re) zero
  have imaginary := congrArg (fun pair : Pair Rational 1 => pair.im) zero
  exact nonzero (Purelib.Data.Gaussian.Basic.ext real imaginary)

/-- Each true native corner's transported scan reads the two same actual nonzero original directions. -/
private theorem nativeEndpointRead (jets : region.surface.SquareBoundaryJets)
    (scans : ∀ slot, Comparison (nativeCornerEdge jets slot) 1)
    (slot : Fin region.triangles.mesh.triangulation.boundary.length) :
    let incoming := jets.incomingRay slot
    let outgoing := jets.outgoingRay slot
    ∃ first : (⟨incoming.x, incoming.y⟩ : Pair Rational 1) ≠ 0,
      ∃ last : (⟨outgoing.x, outgoing.y⟩ : Pair Rational 1) ≠ 0,
        (scans slot).traversal.initial.direction = Direction.ofPair ⟨incoming.x, incoming.y⟩ first ∧
          (scans slot).traversal.terminal.direction = Direction.ofPair ⟨outgoing.x, outgoing.y⟩ last := by
  let incoming := jets.incomingRay slot
  let outgoing := jets.outgoingRay slot
  let firstJet := jets.last.get slot
  let lastJet := jets.first.get (region.surface.boundary.traversal.forward slot)
  have first : (⟨incoming.x, incoming.y⟩ : Pair Rational 1) ≠ 0 :=
    tangentPair_nonzero (firstJet.first.tangent 1)
      (firstJet.tangentNonzero 1 (by decide +kernel) (by decide +kernel))
  have last : (⟨outgoing.x, outgoing.y⟩ : Pair Rational 1) ≠ 0 :=
    tangentPair_nonzero (lastJet.first.tangent 0)
      (lastJet.tangentNonzero 0 (by decide +kernel) (by decide +kernel))
  exact ⟨first, last, Comparison.raySegment_directions _ _ first last (scans slot)⟩

/-- The original native corner scans follow a closed path on each retained original boundary cycle. -/
theorem nativeComponent_path (jets : region.surface.SquareBoundaryJets)
    (scans : ∀ slot, Comparison (nativeCornerEdge jets slot) 1)
    (component : Component region.surface.boundary.traversal) :
    PathEndpoints (fun slot => (scans slot).traversal.initial.direction)
      (fun slot => (scans slot).traversal.terminal.direction) component.nodes
      (scans component.start).traversal.initial.direction (scans component.start).traversal.initial.direction := by
  let forward := region.surface.boundary.traversal.forward
  let initial := fun slot => (scans slot).traversal.initial.direction
  let terminal := fun slot => (scans slot).traversal.terminal.direction
  have join (slot : Fin region.triangles.mesh.triangulation.boundary.length) :
      terminal slot = initial (forward slot) := by
    obtain ⟨_, last, _, final⟩ := nativeEndpointRead jets scans slot
    obtain ⟨first, _, next, _⟩ := nativeEndpointRead jets scans (forward slot)
    apply final.trans (Eq.trans _ next.symm)
    have same := adjacentNativeRays_eq jets slot
    exact Direction.ext (congrArg (fun point : Point Rational =>
      Direction.normalizedPair (⟨point.x, point.y⟩ : Pair Rational 1)) same)
  have ret {word : List (Fin region.triangles.mesh.triangulation.boundary.length)} {start finish}
      (path : PathEndpoints id forward word start finish) :
      PathEndpoints initial terminal word (initial start) (initial finish) := by
    induction path with
    | nil => exact .nil _
    | @cons label _ _ _ tail => exact .cons (tail.castStart (join label).symm)
  exact ret (PathBoundary.componentPath component)

/-- The closed native corner word's count agrees with its original integer lift. -/
private theorem nativeCrossingFold_euler (jets : region.surface.SquareBoundaryJets)
    (scans : ∀ slot, Comparison (nativeCornerEdge jets slot) 1)
    (lifted :
      let slots := region.surface.boundary.decomposition.components.flatMap (fun component => component.nodes)
      let positive : (0 : Rational) < 1 := by decide +kernel
      Lifted.sum positive (fun slot => (scans slot).traversal.turn) slots =
        Lifted.integerTurns positive region.triangles.mesh.triangulation.eulerCharacteristic) :
    let slots := region.surface.boundary.decomposition.components.flatMap (fun component => component.nodes)
    ((slots.map fun slot => (scans slot).traversal.crossings).foldl Int.add 0) =
      region.triangles.mesh.triangulation.eulerCharacteristic := by
  let surface := region.surface
  let initial := fun slot => (scans slot).traversal.initial.direction
  let terminal := fun slot => (scans slot).traversal.terminal.direction
  let components := surface.boundary.decomposition.components
  let nodes := fun component : Component surface.boundary.traversal => component.nodes
  let slots := components.flatMap nodes
  let positive : (0 : Rational) < 1 := by decide +kernel
  have ordering (entries : List (Component surface.boundary.traversal)) :
      List.Perm ((entries.flatMap nodes).map initial) ((entries.flatMap nodes).map terminal) := by
    induction entries with
    | nil => exact .nil
    | cons first rest retained =>
      change List.Perm ((nodes first ++ rest.flatMap nodes).map initial)
        ((nodes first ++ rest.flatMap nodes).map terminal)
      rw [Map.map_append, Map.map_append]
      exact (Permutation.append_right _ (nativeComponent_path jets scans first).closed_endpointPerm).trans
        (Permutation.append_left _ retained)
  have scanned := Comparison.sum_turns_of_endpoints scans positive slots (ordering components)
  exact congrArg (fun path : Lifted 1 => path.winding) (scanned.symm.trans lifted)

/-- The original native corner crossing counts add to the independently counted polygon Euler characteristic. -/
theorem nativeCornerCrossings_euler (jets : region.surface.SquareBoundaryJets)
    (written : region.WindingCheck) (accepted : written.fans.Accepted)
    (scans : ∀ slot, Comparison (nativeCornerEdge jets slot) 1)
    (original : ∀ slot, (scans slot).traversal.turn =
      (written.fans.exteriorScan accepted (by decide +kernel) slot).traversal.turn) :
    let slots := region.surface.boundary.decomposition.components.flatMap (fun component => component.nodes)
    ((slots.map fun slot => (scans slot).traversal.crossings).foldl Int.add 0) =
      region.triangles.mesh.triangulation.eulerCharacteristic := by
  let slots := region.surface.boundary.decomposition.components.flatMap (fun component => component.nodes)
  let positive : (0 : Rational) < 1 := by decide +kernel
  let retained := written.exteriorScans accepted
  refine nativeCrossingFold_euler (region := region) jets scans ?_
  have agreed : Lifted.sum positive (fun slot => (scans slot).traversal.turn) slots =
      Lifted.sum positive (fun slot => (retained.values.get slot).traversal.turn) slots :=
    Lifted.sum_congr positive slots _ _ (fun slot _ =>
      (original slot).trans (congrArg (fun scan => scan.traversal.turn) (retained.original slot)).symm)
  exact agreed.trans (written.winding accepted retained)

end Purelib.Geometry.Rational.Polygon.Vertical.Region

end
