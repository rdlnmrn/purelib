module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.PolygonSharedWinding
public import Purelib.Geometry.Rational.Polygon.Vertical.Winding.Source
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.PolygonSharedWindingRectangle
-- The exact input polygon word uses the shared entry points and optionally the original rectangle.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.PolygonSharedSeams
-- Recover the exact corner scan from its own retained shared-wall half-plane.
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Cyclic

/-! # The shared input polygon and its actual checked triangulation have the same boundary turns -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.PieceBank.SharedCycle

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open OfFn.Cyclic (zip_ofFn successorWord)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Polygon.Vertical
open Purelib.Geometry.Surfaces.Implicit.Graph
open ContactLoop (portCoordinate port_nonzero port_nonopposite affineCornerTurn_eq)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.BranchedCover.Double.Attachment (cyclicSucc)

variable {root : Box} {mesh : Mesh root} {model : Sparse Rational 2}
variable {source : Canonical → Rational} {original : Observation mesh source} {depth : Nat}
variable {clip : ClipObservation original model} {bank : PieceBank clip depth}
variable {order : List (Fin bank.rows.length)} (cycle : SharedCycle order)

/-- The ordered original strokes keep their two Cartesian components at unit turn parameter. -/
private def velocity (value : Canonical) : Pair Rational 1 := ⟨value.re, value.im⟩

/-- The original uncut affine edge bank has one directed shared wall displacement per actual arc. -/
private theorem polygonVelocities (steps component : Nat) :
    (edges [cycle.polygonLoop steps] component).map Edge.velocity =
      List.ofFn (fun slot : Fin order.length => velocity (cycle.chordVelocity slot steps)) := by
  let vertex := fun slot : Fin order.length =>
    let tag := cycle.entryTag slot steps
    (⟨tag.re, tag.im⟩ : Point Rational)
  let displacement := fun pair : Point Rational × Point Rational =>
    (⟨pair.2.x - pair.1.x, pair.2.y - pair.1.y⟩ : Pair Rational 1)
  have endpoints := congrArg (List.map displacement) (edges_single_endpoints (cycle.polygonLoop steps) component)
  change ((edges [cycle.polygonLoop steps] component).map (fun edge => (edge.start, edge.finish))).map displacement =
    (List.zip (List.ofFn vertex) ((List.ofFn vertex).tail ++ (List.ofFn vertex).take 1)).map displacement at endpoints
  rw [Map.map_map, ← successorWord cycle.nonempty vertex, zip_ofFn, OfFn.Basic.map_ofFn] at endpoints
  exact endpoints.trans (OfFn.Basic.ofFn_congr fun slot => by
    have joined := cycle.exit_eq_next_entry slot steps
    let before := cycle.entryTag slot steps
    let after := cycle.exitTag slot steps
    change (⟨(cycle.entryTag (cyclicSucc cycle.nonempty slot) steps).re - before.re,
      (cycle.entryTag (cyclicSucc cycle.nonempty slot) steps).im - before.im⟩ : Pair Rational 1) =
      velocity (after - before)
    rw [← joined]
    exact Pair.ext (Purelib.Data.Gaussian.Basic.sub_re _ _).symm (Purelib.Data.Gaussian.Basic.sub_im _ _).symm)

/-- The actual directed affine corners use successive original shared chord velocities. -/
private theorem polygonCornerVelocities (steps component : Nat) :
    (Edge.transitions (edges [cycle.polygonLoop steps] component)).map
        (fun pair => (pair.1.velocity, pair.2.velocity)) =
      List.ofFn (fun slot : Fin order.length =>
        (velocity (cycle.chordVelocity slot steps),
          velocity (cycle.chordVelocity (cyclicSucc cycle.nonempty slot) steps))) := by
  rw [Edge.transitions_map, cycle.polygonVelocities steps component, ← successorWord cycle.nonempty, zip_ofFn]
  rfl

/-- Every original shared polygon corner provides an actual strict directed ray scan. -/
private theorem polygonReference (steps component : Nat) (pair : Edge × Edge)
    (member : pair ∈ Edge.transitions (edges [cycle.polygonLoop steps] component)) :
    ∃ (first : pair.1.velocity ≠ 0) (last : pair.2.velocity ≠ 0),
      (Direction.ofPair pair.1.velocity first).opposite ≠ Direction.ofPair pair.2.velocity last ∧
        ∃ scan : Comparison (Comparison.raySegment pair.1.velocity pair.2.velocity) 1,
          scan.traversal.turn = ContactLoop.affineCornerTurn (pair.1.velocity, pair.2.velocity) := by
  let label := fun (corner : Edge × Edge) => (corner.1.velocity, corner.2.velocity)
  have retained : label pair ∈ (Edge.transitions (edges [cycle.polygonLoop steps] component)).map label :=
    Map.mem_map.mpr ⟨pair, member, rfl⟩
  rw [cycle.polygonCornerVelocities] at retained
  obtain ⟨slot, actual⟩ := OfFn.Basic.mem_ofFn.mp retained
  let before := cycle.chordVelocity slot steps
  let after := cycle.chordVelocity (cyclicSucc cycle.nonempty slot) steps
  let port := (cycle.arc slot).2.port true
  have firstRay : velocity before = pair.1.velocity := congrArg Prod.fst actual
  have lastRay : velocity after = pair.2.velocity := congrArg Prod.snd actual
  have halfPlane := cycle.cornerHalfPlane slot steps
  have beforePos : 0 < portCoordinate port.axis.other port.upper (velocity before) := halfPlane.1
  have afterPos : 0 < portCoordinate port.axis.other port.upper (velocity after) := halfPlane.2.2
  rw [firstRay] at beforePos
  rw [lastRay] at afterPos
  have nonzeroFirst := port_nonzero port.axis.other port.upper beforePos
  have nonzeroLast := port_nonzero port.axis.other port.upper afterPos
  have nonopposite := port_nonopposite port.axis.other port.upper beforePos afterPos
  let reference := portComparison port.axis.other port.upper before after halfPlane.1 halfPlane.2.2
  have endpoints := congrArg (fun rays => Comparison.raySegment rays.1 rays.2) actual
  exact ⟨nonzeroFirst, nonzeroLast, nonopposite, reference.val.cast endpoints,
      (affineCornerTurn_eq nonzeroFirst nonzeroLast nonopposite (reference.val.cast endpoints)).symm⟩

/-- The independent affine scan on a shared corner equals its original half-plane scan. -/
private theorem polygonCorner_turn (slot : Fin order.length) (steps : Nat) :
    ContactLoop.affineCornerTurn (velocity (cycle.chordVelocity slot steps),
      velocity (cycle.chordVelocity (cyclicSucc cycle.nonempty slot) steps)) = cycle.chordCornerTurn slot steps := by
  let port := (cycle.arc slot).2.port true
  let before := cycle.chordVelocity slot steps
  let after := cycle.chordVelocity (cyclicSucc cycle.nonempty slot) steps
  have placement := cycle.cornerHalfPlane slot steps
  have beforePos : 0 < portCoordinate port.axis.other port.upper (velocity before) := placement.1
  have afterPos : 0 < portCoordinate port.axis.other port.upper (velocity after) := placement.2.2
  have first := port_nonzero port.axis.other port.upper beforePos
  have last := port_nonzero port.axis.other port.upper afterPos
  have separate := port_nonopposite port.axis.other port.upper beforePos afterPos
  unfold chordCornerTurn
  exact affineCornerTurn_eq first last separate
    (portComparison port.axis.other port.upper before after placement.1 placement.2.2).val

/-- The exact original uncut affine corner sum equals the shared polygon's directed chord sum. -/
private theorem polygonChordTurn (steps component : Nat) :
    Lifted.sum ContactLoop.unitPositive (fun (pair : Edge × Edge) =>
      ContactLoop.affineCornerTurn (pair.1.velocity, pair.2.velocity))
      (Edge.transitions (edges [cycle.polygonLoop steps] component)) =
      cycle.chordTurn steps := by
  let read := ContactLoop.affineCornerTurn
  let corners := Edge.transitions (edges [cycle.polygonLoop steps] component)
  let labels := fun (pair : Edge × Edge) => (pair.1.velocity, pair.2.velocity)
  let rows := fun slot : Fin order.length =>
    (velocity (cycle.chordVelocity slot steps), velocity (cycle.chordVelocity (cyclicSucc cycle.nonempty slot) steps))
  let indices := List.ofFn fun index : Fin order.length => index
  have table : indices.map rows = List.ofFn rows := OfFn.Basic.map_ofFn
  have summed := Lifted.sum_map ContactLoop.unitPositive read labels corners
  rw [cycle.polygonCornerVelocities, ← table, Lifted.sum_map] at summed
  have exactTurns := Lifted.sum_congr ContactLoop.unitPositive indices (fun slot => read (rows slot))
    (fun slot => cycle.chordCornerTurn slot steps) (fun slot _ => cycle.polygonCorner_turn slot steps)
  exact summed.symm.trans exactTurns

/-- The original tangent lift agrees geometrically with the accepted affine Euler lift of this closed trim contour.

A checked one-component affine region retains the exact directed shared
wall polygon and its positive clock subdivision. Each admitted corner
uses the original half-plane; no winding comparison is a hypothesis.
-/
public theorem tangentTurn_eq_euler (steps : Nat) (region : Region (cycle.polygonLoops steps false))
    (check : region.WindingCheck) (accepted : check.fans.Accepted) :
    cycle.tangentTurn steps =
      Lifted.integerTurns ContactLoop.unitPositive region.triangles.mesh.triangulation.eulerCharacteristic := by
  have source : region.sweep.originalTransitions = Edge.transitions (edges [cycle.polygonLoop steps] 0) := by
    rw [region.sweep.originalTransitions_single rfl, region.sweep.edges_eq]
    exact congrArg Edge.transitions (edges_single_filter (cycle.polygonLoop steps) 0)
  have actual := check.originalWinding_ofCorners accepted
    (fun pair => ContactLoop.affineCornerTurn (pair.1.velocity, pair.2.velocity))
    (fun edge => ContactLoop.affineCornerTurn_same edge.velocity) (fun pair member =>
      cycle.polygonReference steps 0 pair (source ▸ member))
  rw [source, cycle.polygonChordTurn] at actual
  exact (cycle.tangentTurn_eq_chordTurn steps).trans actual

/-- A region retaining the original root rectangle certifies both original positive widths. -/
private theorem root_proper_of_region (steps : Nat) (region : Region (cycle.polygonLoops steps true)) :
    root.Proper := by
  let component := region.sweep.edges.filter (fun edge => decide (edge.component = 0))
  have rootEdges : component = edges [exteriorRectangle root] 0 := by
    unfold component
    rw [region.sweep.edges_eq]
    exact (edges_two_filters (exteriorRectangle root) (cycle.polygonLoop steps)).1
  let vertices := exteriorRectangle root
  have endpoints : component.map (fun edge => (edge.start, edge.finish)) =
      List.zip vertices (vertices.tail ++ vertices.take 1) := by
    rw [rootEdges]
    exact edges_single_endpoints vertices 0
  have differs (pair : Point Rational × Point Rational)
      (belongs : pair ∈ List.zip vertices (vertices.tail ++ vertices.take 1)) : pair.1 ≠ pair.2 := by
    rw [← endpoints] at belongs
    obtain ⟨edge, member, reads⟩ := Map.mem_map.mp belongs
    have original : edge ∈ region.sweep.edges := (Filter.mem_filter.mp member).1
    obtain ⟨index, bounded, exactEdge⟩ := Membership.getElem_of_mem original
    have distinct := region.sweep.nonconstant ⟨index, bounded⟩
    change (region.sweep.edges[index]'bounded).start ≠
      (region.sweep.edges[index]'bounded).finish at distinct
    rw [exactEdge] at distinct
    exact fun same => distinct ((congrArg Prod.fst reads).trans (same.trans (congrArg Prod.snd reads).symm))
  let lowerLeft : Point Rational := ⟨root.xLower, root.yLower⟩
  let lowerRight : Point Rational := ⟨root.xUpper, root.yLower⟩
  let upperRight : Point Rational := ⟨root.xUpper, root.yUpper⟩
  have horizontal := differs (lowerLeft, lowerRight) List.mem_cons_self
  have vertical := differs (lowerRight, upperRight) (List.Mem.tail _ List.mem_cons_self)
  exact ⟨⟨root.x_valid, fun reverse => horizontal (Point.ext (Basic.le_antisymm _ _ root.x_valid reverse) rfl)⟩,
    ⟨root.y_valid, fun reverse => vertical (Point.ext rfl (Basic.le_antisymm _ _ root.y_valid reverse))⟩⟩

/-- The accepted two-component affine region adds the actual positive root rectangle turn.

The inner component retains the directed clipping contour and its own
clock subdivisions. The exterior component retains the actual four root
sides with positive physical widths. Each component closes independently.
-/
public theorem tangentTurn_add_root_eq_euler (steps : Nat)
    (region : Region (cycle.polygonLoops steps true)) (check : region.WindingCheck) (accepted : check.fans.Accepted) :
    Lifted.compose (cycle.tangentTurn steps) (Lifted.integerTurns ContactLoop.unitPositive 1) =
      Lifted.integerTurns ContactLoop.unitPositive region.triangles.mesh.triangulation.eulerCharacteristic := by
  have proper := cycle.root_proper_of_region steps region
  let outside := Edge.transitions (edges [exteriorRectangle root] 0)
  let inside := Edge.transitions (edges [cycle.polygonLoop steps] 1)
  have source : region.sweep.originalTransitions = outside ++ inside :=
    region.sweep.originalTransitions_two
  have actual := check.originalWinding_ofCorners accepted
    (fun pair => ContactLoop.affineCornerTurn (pair.1.velocity, pair.2.velocity))
    (fun edge => ContactLoop.affineCornerTurn_same edge.velocity) (fun pair member => by
      have retained : pair ∈ outside ++ inside := source ▸ member
      rcases Membership.mem_append.mp retained with outer | inner
      · exact exteriorRectangle_reference root proper 0 pair outer
      · exact cycle.polygonReference steps 1 pair inner)
  rw [source, Lifted.sum_append, exteriorRectangle_turn root proper 0, cycle.polygonChordTurn] at actual
  exact (congrArg (fun turn => Lifted.compose turn (Lifted.integerTurns ContactLoop.unitPositive 1))
    (cycle.tangentTurn_eq_chordTurn steps)).trans ((Lifted.compose_comm _ _).trans actual)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.PieceBank.SharedCycle
