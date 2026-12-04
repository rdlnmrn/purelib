module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimEndpoint.PolygonWinding
public import Purelib.Geometry.Rational.Polygon.Vertical.Winding.Source
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.PolygonCorner
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum.Reindex
import Purelib.Data.List.OfFn.Cyclic
import Purelib.Data.List.Map

/-! # Exact affine Euler readback of the original ambient trim tangent winding -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Fin.Bijection (Orbit)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open OfFn.Cyclic (zip_ofFn successorWord)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Polygon.Vertical
open Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop
  (affineCornerTurn affineCornerTurn_eq affineCornerTurn_same portCoordinate port_nonzero port_nonopposite unitPositive)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {count : Nat} {bank : Fin count → ChartArc equation trim}
variable {attempts : FaceAttempts bank} (closed : ClosedBank attempts) {start : Fin count}
variable (orbit : Orbit closed.permutation start)
variable (chords : closed.ChordReadings orbit)
variable (forward : ∀ position, closed.ChordForward orbit position (chords.get position).val)

/-- Read the two exact Cartesian coordinates as a ray of the unit affine turning plane. -/
private def velocity (vector : Canonical) : Pair Rational 1 := ⟨vector.re, vector.im⟩

/-- The actual region input sides read the original normalized chord displacements. -/
private theorem polygonVelocities (component : Nat) :
    (edges [closed.keptPolygon orbit] component).map Edge.velocity =
      List.ofFn fun position => velocity (closed.keptChord orbit position) := by
  let vertex := closed.keptVertex orbit
  let displacement := fun pair : Point Rational × Point Rational =>
    (⟨pair.2.x - pair.1.x, pair.2.y - pair.1.y⟩ : Pair Rational 1)
  have endpoints := congrArg (List.map displacement) (edges_single_endpoints (closed.keptPolygon orbit) component)
  change ((edges [closed.keptPolygon orbit] component).map (fun edge => (edge.start, edge.finish))).map
      displacement = (List.zip (closed.keptPolygon orbit)
        ((closed.keptPolygon orbit).tail ++ (closed.keptPolygon orbit).take 1)).map displacement at endpoints
  rw [Map.map_map, closed.keptPolygon_eq orbit, ← successorWord orbit.positive vertex, zip_ofFn, OfFn.Basic.map_ofFn]
    at endpoints
  rw [closed.keptPolygon_eq orbit]
  exact endpoints.trans (OfFn.Basic.ofFn_congr fun position => by
    have read := congrArg velocity (closed.keptChord_eq orbit position)
    exact read.symm)

/-- The actual affine corner occurrences read consecutive original normalized chord displacements. -/
private theorem polygonCornerVelocities (component : Nat) :
    (Edge.transitions (edges [closed.keptPolygon orbit] component)).map
      (fun pair => (pair.1.velocity, pair.2.velocity)) =
    List.ofFn fun position : Fin orbit.length =>
      (velocity (closed.keptChord orbit position), velocity (closed.keptChord orbit (orbit.nextIndex position))) := by
  rw [Edge.transitions_map, closed.polygonVelocities orbit component, ← successorWord orbit.positive, zip_ofFn]
  rfl

include chords forward in
/-- The actual whole polygon corner retains a signed scan on the corresponding original physical wall. -/
public theorem polygonReference (component : Nat) (pair : Edge × Edge)
    (member : pair ∈ Edge.transitions (edges [closed.keptPolygon orbit] component)) :
    ∃ (first : pair.1.velocity ≠ 0) (last : pair.2.velocity ≠ 0),
      (Direction.ofPair pair.1.velocity first).opposite ≠ Direction.ofPair pair.2.velocity last ∧
        ∃ scan : Comparison (Comparison.raySegment pair.1.velocity pair.2.velocity) 1,
          scan.traversal.turn = affineCornerTurn (pair.1.velocity, pair.2.velocity) := by
  let label := fun (corner : Edge × Edge) => (corner.1.velocity, corner.2.velocity)
  have retained : label pair ∈ (Edge.transitions (edges [closed.keptPolygon orbit] component)).map label :=
    Map.mem_map.mpr ⟨pair, member, rfl⟩
  rw [closed.polygonCornerVelocities orbit component] at retained
  obtain ⟨position, actual⟩ := OfFn.Basic.mem_ofFn.mp retained
  let corner := closed.keptCorner orbit chords forward position
  have firstRay := congrArg Prod.fst actual
  have lastRay := congrArg Prod.snd actual
  have firstPos : 0 < portCoordinate corner.axis corner.ascending pair.1.velocity :=
    (congrArg (fun ray => 0 < portCoordinate corner.axis corner.ascending ray) firstRay).mp corner.firstPositive
  have lastPos : 0 < portCoordinate corner.axis corner.ascending pair.2.velocity :=
    (congrArg (fun ray => 0 < portCoordinate corner.axis corner.ascending ray) lastRay).mp corner.lastPositive
  have first := port_nonzero _ _ firstPos
  have last := port_nonzero _ _ lastPos
  have separated := port_nonopposite _ _ firstPos lastPos
  let scan := corner.scan.cast (congrArg₂ Comparison.raySegment firstRay lastRay)
  exact ⟨first, last, separated, scan, (affineCornerTurn_eq first last separated scan).symm⟩

/-- Each original normalized chord corner has the exact selected source affine turn. -/
private theorem polygonCornerTurn_eq (position : Fin orbit.length) :
    affineCornerTurn (velocity (closed.keptChord orbit position),
      velocity (closed.keptChord orbit (orbit.nextIndex position))) =
    normalizeTurn (bank := bank) (start := start)
      (closed.chordCornerTurn orbit chords forward ((closed.keptCornerPermutation orbit).forward position)) := by
  let corner := closed.keptCorner orbit chords forward position
  let first := velocity (closed.keptChord orbit position)
  let last := velocity (closed.keptChord orbit (orbit.nextIndex position))
  have firstPos : 0 < portCoordinate corner.axis corner.ascending first := corner.firstPositive
  have lastPos : 0 < portCoordinate corner.axis corner.ascending last := corner.lastPositive
  exact (affineCornerTurn_eq (port_nonzero _ _ firstPos) (port_nonzero _ _ lastPos)
    (port_nonopposite _ _ firstPos lastPos) corner.scan).trans corner.scan_turn

/-- The actual polygon's retained affine corner sum is the normalized original chord lift. -/
public theorem polygonTurn (component : Nat) :
    Lifted.sum unitPositive (fun pair => affineCornerTurn (pair.1.velocity, pair.2.velocity))
      (Edge.transitions (edges [closed.keptPolygon orbit] component)) =
    normalizeTurn (bank := bank) (start := start) (closed.chordTurn orbit chords forward) := by
  let corners := Edge.transitions (edges [closed.keptPolygon orbit] component)
  let labels := fun (pair : Edge × Edge) => (pair.1.velocity, pair.2.velocity)
  let indices := List.ofFn fun position : Fin orbit.length => position
  let rows := fun position : Fin orbit.length => (velocity (closed.keptChord orbit position),
    velocity (closed.keptChord orbit (orbit.nextIndex position)))
  let normalize := normalizeTurn (bank := bank) (start := start)
  let turns := closed.chordCornerTurn orbit chords forward
  let move := closed.keptCornerPermutation orbit
  have table : indices.map rows = List.ofFn rows := OfFn.Basic.map_ofFn
  have former := Lifted.sum_map unitPositive affineCornerTurn labels corners
  rw [closed.polygonCornerVelocities orbit component, ← table, Lifted.sum_map] at former
  have each := Lifted.sum_congr unitPositive indices (fun position => affineCornerTurn (rows position))
    (fun position => normalize (turns (move.forward position)))
    (fun position _ => closed.polygonCornerTurn_eq orbit chords forward position)
  have regrouped := Lifted.sum_bijection unitPositive move (fun position => normalize (turns position))
  have original := congrArg normalize (closed.chordTurn_eq_sum orbit chords forward)
  exact former.symm.trans (each.trans (regrouped.trans
    ((closed.normalizeTurn_sum orbit turns).trans original.symm)))

/-- The original normalized smooth tangent lift agrees with the independently counted polygon Euler winding.

The actual closed orbit supplies the exact tangent source and the affine
region retains the same checked projected vertices. The affine region's
existing source winding theorem removes its internal subdivisions; each
original whole corner uses its retained strict physical wall comparison.
-/
public theorem tangentTurn_eq_euler {depth : Nat} (walls : closed.WallReadings orbit depth)
    (region : Region [closed.keptPolygon orbit])
    (winding : region.WindingCheck) (accepted : winding.fans.Accepted) :
    normalizeTurn (bank := bank) (start := start) (closed.tangentTurn orbit chords forward walls) =
      Lifted.integerTurns (by decide +kernel) region.triangles.mesh.triangulation.eulerCharacteristic := by
  have source : region.sweep.originalTransitions = Edge.transitions (edges [closed.keptPolygon orbit] 0) := by
    rw [region.sweep.originalTransitions_single rfl, region.sweep.edges_eq]
    exact congrArg Edge.transitions (edges_single_filter (closed.keptPolygon orbit) 0)
  have original := winding.originalWinding_ofCorners accepted
    (fun pair => affineCornerTurn (pair.1.velocity, pair.2.velocity))
    (fun edge => affineCornerTurn_same edge.velocity) (fun pair member =>
      closed.polygonReference orbit chords forward 0 pair (source ▸ member))
  rw [source, closed.polygonTurn orbit chords forward] at original
  exact (closed.normalizedTangentTurn_eq_chordTurn orbit chords forward walls).trans original

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank
