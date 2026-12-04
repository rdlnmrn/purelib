module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimEndpoint.PolygonComponents
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimEndpoint.PolygonWindingAffine
import Purelib.Geometry.Rational.Polygon.Vertical.Winding.Source
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.PolygonCorner
import Purelib.Data.Fin.Check
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Vector.Dependent

/-! # Exact signed winding on every original component of one kept polygon region -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank

open Purelib.Data.Fin (Check)
open Purelib.Data.Fin.Bijection (Decomposition Orbit)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Polygon.Vertical
open Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop (affineCornerTurn affineCornerTurn_same unitPositive)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {count : Nat} {bank : Fin count → ChartArc equation trim}
variable {attempts : FaceAttempts bank} (closed : ClosedBank attempts)
variable (saved : Decomposition closed.permutation (List.ofFn fun index : Fin count => index))

/-- The original kept corner word at one retained component index. -/
private def componentCorners (index : Fin saved.components.length) : List (Edge × Edge) :=
  Edge.transitions (edges [closed.keptPolygon (saved.components.get index).orbit] index.val)

/-- The original transition word of the combined region enumerates exactly the retained kept components. -/
private theorem originalComponentCorners (region : Region (closed.keptPolygons saved)) :
    region.sweep.originalTransitions =
      (List.ofFn fun index : Fin saved.components.length => index).flatMap (closed.componentCorners saved) := by
  let indices := List.ofFn fun index : Fin saved.components.length => index
  let corner := closed.componentCorners saved
  have materialized : List.ofFn corner = indices.map corner :=
    (OfFn.Basic.map_ofFn (function := fun index : Fin saved.components.length => index)
      (transform := corner)).symm
  have grouped := region.sweep.originalTransitions_components
  refine grouped.trans ?_
  have words : (List.ofFn fun index : Fin (closed.keptPolygons saved).length =>
      Edge.transitions (edges [(closed.keptPolygons saved).get index] index.val)) = List.ofFn corner := by
    apply OfFn.Basic.ofFn_congr_size (closed.keptPolygons_length saved)
    intro original index same
    have loop : (closed.keptPolygons saved).get original = closed.keptPolygon (saved.components.get index).orbit :=
      (getElem_congr rfl same original.isLt).trans (closed.keptPolygons_loop saved index)
    unfold corner componentCorners
    rw [loop, same]
  rw [words, materialized, Flatten.flatMap_map]
  rfl

/-- Each original component keeps its actual local chord check, including the exact unsuccessful position. -/
public abbrev ComponentChords :=
  DependentVector fun index : Fin saved.components.length => closed.ChordOutcome (saved.components.get index).orbit

/-- Compute the exact chord attempts in the retained exhaustive component order. -/
public def checkComponentChords : closed.ComponentChords saved :=
  DependentVector.ofFn fun index => closed.checkChords (saved.components.get index).orbit

variable {closed saved}

/-- Decide whether this original component chord attempt supplied its strict forward checks. -/
private def chordReady {start : Fin count} {orbit : Orbit closed.permutation start} :
    closed.ChordOutcome orbit → Bool
  | .ready .. => true
  | .unresolved .. => false

set_option genInjectivity false in
/-- An original component's exact accepted chord bank, actual wall observations and normalized tangent lift. -/
public structure TangentComponent {start : Fin count} {orbit : Orbit closed.permutation start}
    (depth : Nat) (attempt : closed.ChordOutcome orbit) where
  /-- The original displacements used by the actual local check. -/
  chords : closed.ChordReadings orbit
  /-- The two original projected clock directions of every chord advance strictly. -/
  forward : ∀ position, closed.ChordForward orbit position (chords.get position).val
  /-- The original component's chord check returned these same exact displacements. -/
  chords_eq : attempt = .ready chords forward
  /-- The actual original equation and trim observations at the shared wall tags. -/
  walls : closed.WallReadings orbit depth
  /-- The actual signed tangent lift in the kept chart orientation. -/
  turn : Lifted 1
  /-- The retained lift uses precisely this component's actual chords and wall observations. -/
  turn_eq : turn = normalizeTurn (bank := bank) (start := start) (closed.tangentTurn orbit chords forward walls)

/-- Observe the normalized original tangent lift using the same accepted original chord attempt. -/
private def readTangentComponent {start : Fin count} {orbit : Orbit closed.permutation start}
    (depth : Nat) (attempt : closed.ChordOutcome orbit) (accepted : chordReady attempt = true) :
    TangentComponent depth attempt := by
  cases computed : attempt with
  | ready chords forward =>
    let walls := closed.readWalls orbit depth
    let turn := normalizeTurn (bank := bank) (start := start) (closed.tangentTurn orbit chords forward walls)
    exact ⟨chords, forward, rfl, walls, turn, rfl⟩
  | unresolved readings position failed =>
    rw [computed] at accepted
    cases accepted

/-- Every complete component observation keeps its exact source-indexed original chord and wall data. -/
public abbrev TangentComponents (depth : Nat) (chords : closed.ComponentChords saved) :=
  DependentVector fun index : Fin saved.components.length => TangentComponent depth (chords.get index)

/-- The original signed component tangent lifts add to the winding of the combined kept region.

All original corners are justified in their own actual physical wall
half-planes. The independent region's winding theorem then removes the
zero-turn subdivisions and counts its Euler characteristic once for the
whole oriented family, including negative turns of holes.
-/
public theorem tangentComponents_eq_euler {depth : Nat} {chords : closed.ComponentChords saved}
    (readings : TangentComponents depth chords) (region : Region (closed.keptPolygons saved))
    (winding : region.WindingCheck) (accepted : winding.fans.Accepted) :
    Lifted.sum unitPositive (fun index => (readings.get index).turn)
      (List.ofFn fun index : Fin saved.components.length => index) =
      Lifted.integerTurns unitPositive region.triangles.mesh.triangulation.eulerCharacteristic := by
  let indices := List.ofFn fun index : Fin saved.components.length => index
  let corners := closed.componentCorners saved
  let read (pair : Edge × Edge) := affineCornerTurn (pair.1.velocity, pair.2.velocity)
  have source := closed.originalComponentCorners saved region
  have original := winding.originalWinding_ofCorners accepted read
    (fun edge => affineCornerTurn_same edge.velocity) (fun pair member => by
      rw [source] at member
      obtain ⟨index, _, found⟩ := Flatten.mem_flatMap.mp member
      let observed := readings.get index
      exact closed.polygonReference (saved.components.get index).orbit observed.chords observed.forward
        index.val pair found)
  rw [source, Lifted.sum_flatMap] at original
  have matching := Lifted.sum_congr unitPositive indices (fun index => (readings.get index).turn)
    (fun index => Lifted.sum unitPositive read (corners index)) (fun index _ => by
      let observed := readings.get index
      let orbit := (saved.components.get index).orbit
      exact observed.turn_eq.trans
        ((closed.normalizedTangentTurn_eq_chordTurn orbit observed.chords observed.forward observed.walls).trans
          (closed.polygonTurn orbit observed.chords observed.forward index.val).symm))
  exact matching.trans original

set_option genInjectivity false in
/-- An exact all-component tangent winding with its actual complete chord and polygon fan observations. -/
public structure TangentBank (region : Region (closed.keptPolygons saved)) (depth : Nat)
    (chords : closed.ComponentChords saved) where
  /-- The original component tangent turns, retained once in component order. -/
  readings : TangentComponents depth chords
  /-- The actual independent combined region winding attempt. -/
  winding : region.WindingCheck
  /-- Every actual original polygon vertex fan passed its check. -/
  accepted : winding.fans.Accepted
  /-- The signed total of all kept original component tangent lifts. -/
  turn : Lifted 1
  /-- The signed fold uses exactly the retained original component turns. -/
  turn_eq : turn = Lifted.sum unitPositive (fun index => (readings.get index).turn)
    (List.ofFn fun index : Fin saved.components.length => index)
  /-- The same fold agrees exactly with the combined polygon region's independent Euler count. -/
  euler_eq : turn = Lifted.integerTurns unitPositive region.triangles.mesh.triangulation.eulerCharacteristic

set_option genInjectivity false in
/-- A finite tangent winding attempt retains the actual first chord or polygon fan obstruction. -/
public inductive TangentBankOutcome (region : Region (closed.keptPolygons saved)) (depth : Nat)
    (chords : closed.ComponentChords saved) where
  /-- The original component failed its strict local projected chord direction test. -/
  | chord (index : Fin saved.components.length) (readings : closed.ChordReadings (saved.components.get index).orbit)
      (position : Fin (saved.components.get index).orbit.length)
      (failed : ¬ closed.ChordForward (saved.components.get index).orbit position (readings.get position).val)
      (readback : chords.get index = .unresolved readings position failed)
  /-- The original combined polygon vertex has unresolved fan geometry. -/
  | winding (attempt : region.WindingCheck) (vertex : Fin region.triangles.mesh.vertices.length)
      (failed : ¬ (attempt.fans.values.get vertex).Accepted)
      (readback : attempt.result = .invalid vertex failed)
  /-- Every original chord and whole polygon fan check passed. -/
  | ready (retained : TangentBank region depth chords)

/-- Check every original component chord bank and the actual combined polygon winding attempt. -/
public def checkTangentBank (region : Region (closed.keptPolygons saved)) (depth : Nat)
    (chords : closed.ComponentChords saved) : TangentBankOutcome region depth chords := by
  match Check.check (fun index => chordReady (chords.get index) = true) with
  | .invalid index failed =>
    match read : chords.get index with
    | .unresolved readings position unpaid => exact .chord index readings position unpaid read
    | .ready readings forward =>
      rw [read] at failed
      exact (failed rfl).elim
  | .valid all =>
    let winding := region.checkWinding
    match read : winding.result with
    | .invalid vertex failed => exact .winding winding vertex failed read
    | .valid accepted =>
      let observed := DependentVector.ofFn fun index => readTangentComponent depth (chords.get index) (all index)
      let turn := Lifted.sum unitPositive (fun index => (observed.get index).turn)
        (List.ofFn fun index : Fin saved.components.length => index)
      exact .ready ⟨observed, winding, accepted, turn, rfl,
        tangentComponents_eq_euler observed region winding accepted⟩

variable (closed saved) in
/-- Obtain the original typed chord attempts and the exact winding check of the same combined region. -/
public def inspectTangentBank (region : Region (closed.keptPolygons saved)) (depth : Nat) :
    (chords : closed.ComponentChords saved) × TangentBankOutcome region depth chords :=
  let chords := closed.checkComponentChords saved
  ⟨chords, checkTangentBank region depth chords⟩

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank
