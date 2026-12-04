module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Polygon
public import Purelib.Geometry.Rational.Polygon.Vertical.Winding.Source
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.PolygonCorner
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Tangent
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Membership

/-! # The exact original velocities of the discovered contact polygon -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Cycle

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Polygon.Vertical
open Purelib.Polynomial.Multivariate (Sparse)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {depth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip depth} {seed : Fin bank.rows.length} {table : List bank.Endpoints}
variable {seen : bank.Discovery seed table} (cycle : Cycle seen)

/-- The directed midpoint chord velocities in the original discovered arc order. -/
public def chordVelocities : List (Pair Rational 1) :=
  cycle.word.map fun arc =>
    let first := ContactWord.tag false arc
    let last := ContactWord.tag true arc
    ⟨last.re - first.re, last.im - first.im⟩

/-- The actual prepared polygon has one original directed velocity per retained contact occurrence. -/
public theorem polygon_velocities (region : Region cycle.polygonLoops) :
    region.sweep.edges.map Edge.velocity = cycle.chordVelocities := by
  let fromEndpoints := fun pair : Point Rational × Point Rational =>
    (⟨pair.2.x - pair.1.x, pair.2.y - pair.1.y⟩ : Pair Rational 1)
  have velocities := congrArg (List.map fromEndpoints) cycle.polygon_endpoints
  rw [← region.sweep.edges_eq, Map.map_map, Map.map_map] at velocities
  exact velocities

/-- The original paired directions retain every adjacent contact chord and the exact final return.

The polygon's uncut sides lie in the same component. The affine region's
actual triangulation may add clock cuts inside those sides, but the
original corner word keeps the original contact order.
-/
public theorem polygon_transition_velocities (region : Region cycle.polygonLoops) :
    let sides := region.sweep.edges.filter (fun edge => decide (edge.component = 0))
    (Edge.transitions sides).map (fun pair => (pair.1.velocity, pair.2.velocity)) =
      List.zip cycle.chordVelocities (cycle.chordVelocities.tail ++ cycle.chordVelocities.take 1) := by
  have retained : (region.sweep.edges.filter (fun edge => decide (edge.component = 0))) = region.sweep.edges := by
    rw [region.sweep.edges_eq, cycle.polygonLoops_eq]
    exact edges_single_filter _ 0
  dsimp only
  rw [retained, Edge.transitions_map, cycle.polygon_velocities region]

/-- Read both labels of every exact juxtaposed list occurrence. -/
private theorem zip_map {Entry Label : Type} (read : Entry → Label) :
    ∀ left right : List Entry, (left.zip right).map (fun p => (read p.1, read p.2)) =
      (left.map read).zip (right.map read)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | first :: rest, last :: tail => congrArg (List.cons (read first, read last)) (zip_map read rest tail)

/-- The velocity pair keeps both canonical chord coordinates in the original order. -/
private def pairedChord
    (arc : Σ cell : ClipCell (ambientTrimPolynomial height normal ambient) source, ContactPiece cell depth) :
    Pair Rational 1 :=
  let chord := spatialChord arc.2
  ⟨chord.re, chord.im⟩

/-- The original cyclic neighbors are labeled by the two genuine chord velocities. -/
private theorem neighbor_velocities :
    (cycle.neighbors.map (fun pair => (pairedChord pair.1, pairedChord pair.2))) =
      List.zip cycle.chordVelocities (cycle.chordVelocities.tail ++ cycle.chordVelocities.take 1) := by
  have read : cycle.word.map pairedChord = cycle.chordVelocities := by
    unfold chordVelocities
    apply Map.map_congr_left
    intro arc _
    exact Pair.ext (Purelib.Data.Gaussian.Basic.sub_re _ _) (Purelib.Data.Gaussian.Basic.sub_im _ _)
  rw [cycle.neighbors_eq, zip_map, ← read]
  cases cycle.word with
  | nil => rfl
  | cons first rest =>
    change
      List.zip ((first :: rest).map pairedChord) ((rest ++ [first]).map pairedChord) =
        List.zip ((first :: rest).map pairedChord) ((rest.map pairedChord) ++ [pairedChord first])
    rw [Map.map_append]
    rfl

/-- The original filled polygon's clock fragments retain the exact signed source turn of every matched corner. -/
private theorem source_turn (region : Region cycle.polygonLoops) (check : region.WindingCheck)
    (accepted : check.fans.Accepted) (index : Fin region.triangles.sourceTransitions.length) :
    let transition := region.triangles.sourceTransitions.get index
    check.exteriorTurn (region.sourceCorner index) =
      chordTurn (transition.1.edge.velocity, transition.2.edge.velocity) := by
  let transition := region.triangles.sourceTransitions.get index
  let labels := (transition.1.edge, transition.2.edge)
  let velocity (pair : Edge × Edge) := (pair.1.velocity, pair.2.velocity)
  let original := Edge.transitions (region.sweep.edges.filter (fun edge => decide (edge.component = 0)))
  have single : cycle.polygonLoops.length = 1 := by rw [cycle.polygonLoops_eq]; rfl
  have member : labels ∈ region.triangles.sourceTransitions.map (fun row => (row.1.edge, row.2.edge)) :=
    Map.mem_map.mpr ⟨transition, List.getElem_mem index.isLt, rfl⟩
  rw [region.triangles.sourceTransitions_edges single] at member
  obtain ⟨corner, originalMember, block⟩ := Flatten.mem_flatMap.mp member
  rcases Membership.mem_append.mp block with straight | changeSide
  · have same := Membership.eq_of_mem_replicate straight
    have straightSides : transition.1.edge = transition.2.edge :=
      (congrArg Prod.fst same).trans (congrArg Prod.snd same).symm
    exact (check.sourceCorner_straight accepted index straightSides).trans
      ((congrArg (fun pair => chordTurn (velocity pair)) same).trans (chordTurn_same corner.1.velocity)).symm
  · have uncut : labels = corner := Membership.mem_singleton.mp changeSide
    have appears : velocity labels ∈ original.map velocity :=
      Map.mem_map.mpr ⟨corner, originalMember, (congrArg velocity uncut).symm⟩
    have inventory := (cycle.polygon_transition_velocities region).trans cycle.neighbor_velocities.symm
    change (original.map velocity) =
      cycle.neighbors.map (fun pair => (pairedChord pair.1, pairedChord pair.2)) at inventory
    rw [inventory] at appears
    obtain ⟨neighbor, adjacent, actual⟩ := Map.mem_map.mp appears
    let first := spatialChord neighbor.1.2
    let last := spatialChord neighbor.2.2
    let axis := (neighbor.1.2.port true).axis.other
    let forward := (neighbor.1.2.port true).upper
    let firstRay : Pair Rational 1 := pairedChord neighbor.1
    let lastRay : Pair Rational 1 := pairedChord neighbor.2
    have originalFirst : firstRay = transition.1.edge.velocity := congrArg Prod.fst actual
    have originalLast : lastRay = transition.2.edge.velocity := congrArg Prod.snd actual
    have halfPlane := cycle.neighboringHalfPlane adjacent
    have firstPositive : 0 < portCoordinate axis forward firstRay := halfPlane.2.1
    have lastPositive : 0 < portCoordinate axis forward lastRay := halfPlane.2.2.2
    let scan := portComparison axis forward first last firstPositive lastPositive
    have sameEdge : Comparison.raySegment firstRay lastRay =
        Comparison.raySegment transition.1.edge.velocity transition.2.edge.velocity :=
      (congrArg (fun ray => Comparison.raySegment ray lastRay) originalFirst).trans
        (congrArg (Comparison.raySegment transition.1.edge.velocity) originalLast)
    have nzFirst : transition.1.edge.velocity ≠ 0 := originalFirst ▸ port_nonzero axis forward firstPositive
    have nzLast : transition.2.edge.velocity ≠ 0 := originalLast ▸ port_nonzero axis forward lastPositive
    have nonopposite :
        (Direction.ofPair transition.1.edge.velocity nzFirst).opposite ≠
          Direction.ofPair transition.2.edge.velocity nzLast := by
      have left := Direction.ofPair_congr (port_nonzero axis forward firstPositive) nzFirst originalFirst
      have right := Direction.ofPair_congr (port_nonzero axis forward lastPositive) nzLast originalLast
      rw [← left, ← right]
      exact port_nonopposite axis forward firstPositive lastPositive
    have turn := check.sourceCorner_turn accepted index nzFirst nzLast nonopposite (scan.val.cast sameEdge)
    exact turn.trans ((Comparison.cast_turn sameEdge scan.val).trans
      ((portComparison_turn axis forward first last firstPositive lastPositive).trans
        (congrArg chordTurn actual)))

/-- The original spatial chord winding equals the independently checked midpoint polygon Euler characteristic.

The original neighbor ports supply every short comparison. The signed
exterior sum uses the actual affine polygon triangulation, and the
retained positive clock subdivisions contribute zero where they split a side.
-/
public theorem chordWinding_eq_euler (region : Region cycle.polygonLoops) (check : region.WindingCheck)
    (accepted : check.fans.Accepted) :
    cycle.chordWinding = region.triangles.mesh.triangulation.eulerCharacteristic := by
  have single : cycle.polygonLoops.length = 1 := by rw [cycle.polygonLoops_eq]; rfl
  let corners := cycle.chordVelocities.zip (cycle.chordVelocities.tail ++ cycle.chordVelocities.take 1)
  let velocity (pair : Edge × Edge) := (pair.1.velocity, pair.2.velocity)
  let original := Edge.transitions (region.sweep.edges.filter (fun edge => decide (edge.component = 0)))
  have agreement := check.originalWinding accepted single (fun pair => chordTurn (velocity pair))
    (fun edge => chordTurn_same edge.velocity) (source_turn cycle region check accepted)
  have mapped := Lifted.sum_map unitPositive chordTurn velocity original
  have readback : original.map velocity = corners := cycle.polygon_transition_velocities region
  have euler : Lifted.sum unitPositive chordTurn corners =
      Lifted.integerTurns unitPositive region.triangles.mesh.triangulation.eulerCharacteristic := by
    rw [readback] at mapped
    exact mapped.trans agreement
  have cuts : (corners.map chordCut).sum = cycle.chordWinding := by
    have neighbors : cycle.neighbors.map (fun pair => (pairedChord pair.1, pairedChord pair.2)) = corners :=
      cycle.neighbor_velocities
    rw [← neighbors, Map.map_map, cycle.chordWinding_eq]
    apply congrArg List.sum
    apply Map.map_congr_left
    intro pair member
    have halfPlane := cycle.neighboringHalfPlane member
    exact portCut_real_eq (pair.1.2.port true).axis.other (pair.1.2.port true).upper
      (spatialChord pair.1.2) (spatialChord pair.2.2) halfPlane.2.1 halfPlane.2.2.2
  have closed := cyclic_turn cycle.chordVelocities
  change Lifted.sum unitPositive chordTurn corners =
    Lifted.integerTurns unitPositive (corners.map chordCut).sum at closed
  rw [cuts] at closed
  exact congrArg Lifted.winding (closed.symm.trans euler)

/-- The actual retained tangent word winds by the checked Euler count of its original midpoint polygon. -/
public theorem tangentWinding_eq_euler (region : Region cycle.polygonLoops) (check : region.WindingCheck)
    (accepted : check.fans.Accepted) :
    cycle.tangentWinding = region.triangles.mesh.triangulation.eulerCharacteristic :=
  cycle.tangentWinding_eq_chordWinding.trans (cycle.chordWinding_eq_euler region check accepted)

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Cycle
