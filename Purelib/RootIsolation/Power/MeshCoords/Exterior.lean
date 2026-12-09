module

public import Purelib.RootIsolation.Power.MeshCoords.Sides
public import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
import Purelib.RootIsolation.Power.MeshCoords.Occurrences
import Purelib.RootIsolation.Power.Mesh.Exterior.Locations
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates

/-! Recover the bounded triangle and ordered native corners of a retained exterior host. -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open EdgeBank (Entry Exterior)
open EdgeBank.Exterior (LiftedWord)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget}

/-- The bounded corners of one triangle have exactly their three native indices. -/
private theorem corner_cases (index : Fin 3) : index = 0 ∨ index = 1 ∨ index = 2 := by
  match index with
  | ⟨0, _⟩ => exact .inl (Fin.ext rfl)
  | ⟨1, _⟩ => exact .inr (.inl (Fin.ext rfl))
  | ⟨2, _⟩ => exact .inr (.inr (Fin.ext rfl))
  | ⟨value + 3, bound⟩ => exact (Nat.not_lt_of_ge (Nat.le_add_left 3 value) bound).elim

/-- A retained positive mesh triangle has distinct indexed corners. -/
private theorem corner_injective (mesh : Mesh budget) (index : Fin mesh.triangles.length) :
    Function.Injective (corner (mesh.triangulation.faces index)) := by
  let triangle := mesh.triangulation.faces index
  let positive := mesh.triangle_positive index
  have first : triangle.first ≠ triangle.second :=
    mesh.vertices.triangleArea_nonloop triangle positive (triangle.edge 0)
      (triangle.boundary_edges.symm ▸ List.mem_cons_self)
  have second : triangle.second ≠ triangle.third :=
    mesh.vertices.triangleArea_nonloop triangle positive (triangle.edge 1)
      (triangle.boundary_edges.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have third : triangle.third ≠ triangle.first :=
    mesh.vertices.triangleArea_nonloop triangle positive (triangle.edge 2)
      (triangle.boundary_edges.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  intro left right same
  rcases corner_cases left with rfl | rfl | rfl
  all_goals rcases corner_cases right with rfl | rfl | rfl
  all_goals
    first
    | rfl
    | exact (first same).elim
    | exact (second same).elim
    | exact (third same).elim
    | exact (first same.symm).elim
    | exact (second same.symm).elim
    | exact (third same.symm).elim

/-- The positive native side reads its ending vertex through its same ordered corner pair. -/
private theorem side_finish {count : Nat} (triangle : OrientedTriangle count) (side : Fin 4) :
    let corners := sideCorners side false
    (triangle.edge corners.1).finish = corner triangle corners.2 := by
  match side with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨value + 4, bound⟩ => exact (Nat.not_lt_of_ge (Nat.le_add_left 4 value) bound).elim

/-- The directed triangle side ends at the next original corner. -/
private theorem edge_finish_eq_cyclic_corner {count : Nat} (triangle : OrientedTriangle count) (side : Fin 3) :
    (triangle.edge side).finish = corner triangle (cyclicSuccessor (by decide) side) := by
  rcases corner_cases side with first | second | third
  · rw [first]
    rfl
  · rw [second]
    rfl
  · rw [third]
    rfl

/-- The saved exterior host uses consecutive original corners in the positive direction.

The actual directed side reads its original starting and finishing
vertices. Positivity of the original mesh face makes the two corner
readings identify the same final bounded corner.
-/
public theorem host_last_eq_cyclic (mesh : Mesh budget) {edge : OrientedEdge mesh.vertices.count}
    (host : LiftedWord.HostEntry mesh edge) :
    host.owner.last = cyclicSuccessor (by decide) host.owner.first := by
  let index := host.owner.position
  let triangle := mesh.triangulation.faces index
  have read := (congrArg (fun face => corner face host.owner.last) (mesh.faces_eq index)).trans
    host.owner.finish_eq
  have last := (congrArg OrientedEdge.finish host.face_side).symm.trans
    (edge_finish_eq_cyclic_corner triangle host.owner.first)
  exact corner_injective mesh index (read.trans last)

/-- An actual exterior host reads precisely the native face and ordered corners of its retained Entry.

The original exterior lookup fixes the complete leaf Entry and its
positive direction. Uniqueness in the original triangle table then
identifies the host's bounded occurrence and its two saved corners.
-/
public theorem exterior_host_position (mesh : Mesh budget) (bank : EdgeBank mesh)
    (coordinates : Coordinates mesh) (exterior : Exterior bank) (index : Fin exterior.entries.length)
    (incoming : Fin degree.value) {edge : OrientedEdge mesh.vertices.count}
    (host : LiftedWord.HostEntry mesh edge)
    (hostRead : host.edge = (exterior.entryAt index).1.indexedEdge (exterior.entryAt index).2 incoming) :
    let selected := exterior.entryAt index
    let located := exterior.entryLocation mesh bank coordinates.count coordinates.count_eq index
    let position := sidePosition bank coordinates located.1 located.2.val selected.1 selected.2 incoming
    host.owner.position = encode mesh coordinates position ∧
      (host.owner.first, host.owner.last) = sideCorners located.2.val selected.2 := by
  let selected := exterior.entryAt index
  let located := exterior.entryLocation mesh bank coordinates.count coordinates.count_eq index
  let side : Fin 4 := located.2.val
  let position := sidePosition bank coordinates located.1 side selected.1 selected.2 incoming
  let native := encode mesh coordinates position
  let corners := sideCorners side false
  let triangle := mesh.triangulation.faces native
  let nativeEdge := triangle.edge corners.1
  have forward : selected.2 = false :=
    exterior.entryAt_forward mesh bank coordinates.count coordinates.count_eq index
  have entryRead : selected.1 = (coordinates.leaf mesh located.1).2.edgeEntries[side.val]'side.isLt :=
    located.2.property.symm
  have encoded := congrArg (fun face : OrientedTriangle mesh.vertices.count => face.edge corners.1)
    (face_encode mesh coordinates position)
  let orient := fun edge : OrientedEdge mesh.vertices.count => if selected.2 then edge.reverse else edge
  have lifted : selected.1.indexedEdge selected.2 incoming = orient nativeEdge :=
    (side_indexedEdge bank coordinates located.1 side selected.1 entryRead selected.2 incoming).trans
      (congrArg orient encoded.symm)
  have positive : orient nativeEdge = nativeEdge :=
    congrArg (fun reversed : Bool => if reversed then nativeEdge.reverse else nativeEdge) forward
  have literal : host.edge = nativeEdge := hostRead.trans (lifted.trans positive)
  have paired : (host.owner.position, host.owner.first) = (native, corners.1) :=
    triangleEdge_injective mesh coordinates (host.face_side.trans literal)
  have faceIndex := congrArg Prod.fst paired
  have first := congrArg Prod.snd paired
  have hostEnd : corner (mesh.triangulation.faces host.owner.position) host.owner.last = host.edge.finish :=
    (congrArg (fun face => corner face host.owner.last) (mesh.faces_eq host.owner.position)).trans host.owner.finish_eq
  have moved := (congrArg (fun face => corner (mesh.triangulation.faces face) host.owner.last) faceIndex).symm.trans
    hostEnd
  have last : host.owner.last = corners.2 :=
    corner_injective mesh native
      (moved.trans ((congrArg OrientedEdge.finish literal).trans (side_finish triangle side)))
  exact ⟨faceIndex, (congrArg₂ Prod.mk first last).trans (congrArg (sideCorners side) forward).symm⟩

/-- Transport the actual original query through exact position and clock identities.

The supplied cache is the result after eliminating the three equalities.
The saved geometric program is the same executable value.
-/
private def queryAt_reindex (mesh : Mesh budget) (coordinates : Coordinates mesh)
    {first last : FaceIndex coordinates}
    {firstOuter firstInner lastOuter lastInner : Fraction.Rational}
    {firstOuterUnit : 0 ≤ firstOuter ∧ firstOuter ≤ 1} {firstInnerUnit : 0 ≤ firstInner ∧ firstInner ≤ 1}
    {lastOuterUnit : 0 ≤ lastOuter ∧ lastOuter ≤ 1} {lastInnerUnit : 0 ≤ lastInner ∧ lastInner ≤ 1}
    (positionSame : first = last) (outerSame : firstOuter = lastOuter) (innerSame : firstInner = lastInner)
    (query : QueryAt budget mesh coordinates first firstOuter firstInner firstOuterUnit firstInnerUnit) :
    {actual : QueryAt budget mesh coordinates last lastOuter lastInner lastOuterUnit lastInnerUnit //
      actual.geometric = query.geometric} := by
  cases positionSame
  cases outerSame
  cases innerSame
  exact ⟨query, rfl⟩

namespace FaceQuery

/-- Compare a saved exterior host query to the same original signed edge samples.

The actual exterior occurrence supplies the complete retained Entry and
its native triangle. Exact clock identities transport the saved query
to the existing side view. The side comparison consumes both caches.
-/
public def exterior_host_equivalent (mesh : Mesh budget) (bank : EdgeBank mesh)
    (coordinates : Coordinates mesh) (exterior : Exterior bank) (index : Fin exterior.entries.length)
    (incoming : Fin degree.value) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    {edge : OrientedEdge mesh.vertices.count} (host : LiftedWord.HostEntry mesh edge)
    (hostRead : host.edge = (exterior.entryAt index).1.indexedEdge (exterior.entryAt index).2 incoming)
    (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1)
    (query : FaceQuery budget mesh coordinates host.owner.position outer inner outerUnit innerUnit)
    (entryCoordinates : Entry.Coordinates mesh (exterior.entryAt index).1)
    (samples : Entry.SignedSamples budget mesh bank (exterior.entryAt index).1 (exterior.entryAt_mem index)
      entryCoordinates (exterior.entryAt index).2 incoming time unit)
    (clocks : let located := exterior.entryLocation mesh bank coordinates.count coordinates.count_eq index
      (outer, inner) = (sideOuter located.2.val (exterior.entryAt index).2 time,
        sideInner located.2.val (exterior.entryAt index).2 time)) :
    NamedEquivalent (CoherentNamed.ofApproximation query.get.geometric.toApproximation).name
      (Entry.Samples.value (mesh := mesh) (bank := bank) (member := exterior.entryAt_mem index)
        (inside := Entry.orientedTime_inside (exterior.entryAt index).2 unit) samples).name := by
  let selected := exterior.entryAt index
  let located := exterior.entryLocation mesh bank coordinates.count coordinates.count_eq index
  let side : Fin 4 := located.2.val
  let native := sidePosition bank coordinates located.1 side selected.1 selected.2 incoming
  have owner := exterior_host_position mesh bank coordinates exterior index incoming host hostRead
  have indexSame := query.position_eq.trans owner.1
  have positionSame : query.position = native :=
    (decode_encode mesh coordinates query.position).symm.trans
      ((congrArg (decode mesh coordinates) indexSame).trans (decode_encode mesh coordinates native))
  have entryRead : selected.1 = (coordinates.leaf mesh located.1).2.edgeEntries[side.val]'side.isLt :=
    located.2.property.symm
  let aligned := queryAt_reindex mesh coordinates
    (lastOuterUnit := sideOuter_inside side selected.2 unit)
    (lastInnerUnit := sideInner_inside side selected.2 unit)
    positionSame (congrArg Prod.fst clocks) (congrArg Prod.snd clocks) query.get
  let comparison := QueryAt.side_edge_equivalent budget mesh bank coordinates located.1 side
    selected.1 entryRead (exterior.entryAt_mem index) entryCoordinates selected.2 incoming time unit
    aligned.val samples
  exact comparison.transport
    (congrArg (fun output : GeometricApproximation => (CoherentNamed.ofApproximation output.toApproximation).name)
      aligned.property) (Eq.refl _)

end FaceQuery

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
