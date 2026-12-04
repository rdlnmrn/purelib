module

public import Purelib.Geometry.Space.Box.Partition.Tetrahedra
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition
-- The ambient map compares the exact affine and polynomial clocks of the retained mixed fiber.
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion
-- The reverse choices use the exact original inverse clock and spatial motion.
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion.Inverse
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Motion along the retained fibers of an entire original partition -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_bijection)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval.Bisection (midpoint)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Location CheckedFaces locate vertices_mkDivMod)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open TetrahedronInspection (Inspection)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {point : Fin 3 → Rational}

/-- Read the original inspection of the actual retained location. -/
public abbrev inspectionAt (volume : SectionVolume equation partition) (location : Location partition point) :
    Inspection equation (partition.leaves.get location.1) location.2.index :=
  (volume.get location.1).get location.2.index

/-- A mixed point of a resolved original tetrahedron admits the original crossing. -/
@[expose] public def crossingAtMixed {child : Box} {index : Fin 6} (inspection : Inspection equation child index)
    (ready : inspection.Resolved) (barycentric : Barycentric)
    (mixed : barycentric.Mixed inspection.readings.label) : inspection.CrossingAt barycentric := by
  cases inspection with
  | gridZero _ _ _ => exact False.elim ready
  | oneSide readings side _ all _ =>
    have empty (other : Bool) (different : side ≠ other) : barycentric.mass readings.label other = 0 := by
      change Purelib.Algebra.FiniteSum.Fin.sumFin (barycentric.part readings.label other) = 0
      rw [sumFin_congr (right := fun _ => (0 : Rational))]
      · decide +kernel
      · intro vertex
        change (if readings.label vertex = other then barycentric.weight vertex else 0) = 0
        rw [all vertex, ite_eq_right different]
    cases side with
    | false => exact False.elim (mixed.2.ne' (empty true (by decide +kernel)))
    | true => exact False.elim (mixed.1.ne' (empty false (by decide +kernel)))
  | mixed readings attempt => exact ⟨attempt, rfl, ready, mixed⟩

/-- Choose the finite motion direction on the same admitted original fiber. -/
@[expose] public def crossingMotion {child : Box} {cellIndex : Fin 6} {inspection : Inspection equation child cellIndex}
    {barycentric : Barycentric} (backward : Bool) (crossing : inspection.CrossingAt barycentric)
    (depth : Nat) : Barycentric :=
  if backward then crossing.unmove depth else crossing.move depth

/-- Both choices are read using the same split transport with its designated source and target. -/
private abbrev crossingMotionClock {child : Box} {cellIndex : Fin 6}
    {inspection : Inspection equation child cellIndex} {barycentric : Barycentric}
    (backward : Bool) (crossing : inspection.CrossingAt barycentric) (depth : Nat) : Rational :=
  if backward then crossing.unmovedClock depth crossing.time else crossing.movedClock depth crossing.time

/-- The chosen motion reads the retained clock on the unchanged original physical segment. -/
private theorem crossingMotion_position {child : Box} {cellIndex : Fin 6}
    {inspection : Inspection equation child cellIndex} {barycentric : Barycentric}
    (backward : Bool) (crossing : inspection.CrossingAt barycentric) (depth : Nat) :
    let vertices := child.tetrahedronVertices cellIndex
    let clock := crossingMotionClock backward crossing depth
    (crossingMotion backward crossing depth).position vertices =
      Vector3.add (Vector3.scale (1 - clock) (crossing.fiber.first.position vertices))
        (Vector3.scale clock (crossing.fiber.last.position vertices)) := by
  cases backward
  · exact crossing.fiber.atTime_position _ (crossing.movedClock_inside depth).1.le
      (crossing.movedClock_inside depth).2.le _
  · exact crossing.fiber.atTime_position _ (crossing.unmovedClock_inside depth).1.le
      (crossing.unmovedClock_inside depth).2.le _

/-- Read a finite motion together with its exact location in the same original tetrahedron.

Positive mass on both original labels selects the mixed fiber. A point
with zero mass on one label keeps its original position and location.
-/
@[expose] public def locationMotion (backward : Bool) (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition point) (depth : Nat) :
    (moved : Fin 3 → Rational) × Location partition moved :=
  let inspection := volume.inspectionAt location
  let barycentric := location.2.barycentric
  let labels := inspection.readings.label
  letI : Decidable (barycentric.Mixed labels) :=
    inferInstanceAs (Decidable (0 < barycentric.mass labels false ∧ 0 < barycentric.mass labels true))
  if mixed : barycentric.Mixed labels then
    let crossing := crossingAtMixed inspection (ready location.1 location.2.index) barycentric mixed
    let moved := crossingMotion backward crossing depth
    let child := partition.leaves.get location.1
    let place := fun axis => moved.affine (child.tetrahedronCoordinate location.2.index axis)
    ⟨place, location.1, ⟨location.2.index, moved, child.tetrahedron_position_eq location.2.index moved⟩⟩
  else ⟨point, location⟩

/-- The actual forward motion in the specified original tetrahedron. -/
@[expose] public def moveLocation (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition point)
    (depth : Nat) : Fin 3 → Rational :=
  (locationMotion false volume ready location depth).1

/-- The actual inverse motion in the specified original tetrahedron. -/
@[expose] public def unmoveLocation (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition point)
    (depth : Nat) : Fin 3 → Rational :=
  (locationMotion true volume ready location depth).1

/-- Read the exact original tetrahedron and moved weights of the forward result. -/
@[expose] public def moveLocated (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition point)
    (depth : Nat) : Location partition (volume.moveLocation ready location depth) :=
  (locationMotion false volume ready location depth).2

/-- Read the exact original tetrahedron and moved weights of the inverse result. -/
@[expose] public def unmoveLocated (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition point)
    (depth : Nat) : Location partition (volume.unmoveLocation ready location depth) :=
  (locationMotion true volume ready location depth).2

/-- The finite motion retains both indices of the actual original containing tetrahedron. -/
private theorem locationMotion_indices (backward : Bool) (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition point) (depth : Nat) :
    let retained := (locationMotion backward volume ready location depth).2
    retained.1 = location.1 ∧ retained.2.index = location.2.index := by
  unfold locationMotion
  dsimp only
  by_cases mixed : location.2.barycentric.Mixed (volume.inspectionAt location).readings.label
  · rw [dite_eq_left mixed]
    exact ⟨rfl, rfl⟩
  · rw [dite_eq_right mixed]
    exact ⟨rfl, rfl⟩

/-- The forward image keeps the original leaf and tetrahedron indices. -/
public theorem moveLocated_indices (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition point) (depth : Nat) :
    let retained := volume.moveLocated ready location depth
    retained.1 = location.1 ∧ retained.2.index = location.2.index :=
  locationMotion_indices false volume ready location depth

/-- The inverse image keeps the original leaf and tetrahedron indices. -/
public theorem unmoveLocated_indices (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition point) (depth : Nat) :
    let retained := volume.unmoveLocated ready location depth
    retained.1 = location.1 ∧ retained.2.index = location.2.index :=
  locationMotion_indices true volume ready location depth

/-- The exact location of a finite motion pays containment in the same original box. -/
public theorem locationMotion_inside (backward : Bool) (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition point)
    (depth : Nat) : box.Contains (locationMotion backward volume ready location depth).1 := by
  let moved := (locationMotion backward volume ready location depth).2
  let child := partition.leaves.get moved.1
  have subbox := partition.leaf_refines (List.getElem_mem moved.1.isLt)
  apply subbox.contains
  intro axis
  rw [← moved.2.readback_coordinate axis]
  exact child.tetrahedron_contains moved.2.index moved.2.barycentric axis

/-- The original box contains the forward image. -/
public theorem moveLocation_inside (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition point)
    (depth : Nat) : box.Contains (volume.moveLocation ready location depth) :=
  locationMotion_inside false volume ready location depth

/-- The original box contains the inverse image. -/
public theorem unmoveLocation_inside (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition point)
    (depth : Nat) : box.Contains (volume.unmoveLocation ready location depth) :=
  locationMotion_inside true volume ready location depth

/-- Compute the actual finite fiber motion at any ambient rational point of the original box. -/
@[expose] public def movePoint (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper)
    (point : Fin 3 → Rational) (inside : box.Contains point) (depth : Nat) :
    { moved : Fin 3 → Rational // box.Contains moved } :=
  let location := locate partition proper point inside
  ⟨volume.moveLocation ready location depth, volume.moveLocation_inside ready location depth⟩

/-- Compute the exact inverse motion at any rational point of the original box. -/
@[expose] public def unmovePoint (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper)
    (point : Fin 3 → Rational) (inside : box.Contains point) (depth : Nat) :
    { moved : Fin 3 → Rational // box.Contains moved } :=
  let location := locate partition proper point inside
  ⟨volume.unmoveLocation ready location depth, volume.unmoveLocation_inside ready location depth⟩

/-- Every admissible location of the same point gives the identical ambient motion.

This compares all original tetrahedron pairs, even where several contain
the point. Common-face evidence identifies the supported original weights
and signed vertex readings. Positive-mass locations therefore share the
full physical fiber, affine clock and polynomial clock at each depth.
-/
public theorem locationMotion_eq (backward : Bool) (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper)
    (faces : CheckedFaces partition) (first last : Location partition point)
    (depth : Nat) (axis : Fin 3) :
    (locationMotion backward volume ready first depth).1 axis =
      (locationMotion backward volume ready last depth).1 axis := by
  let firstInspection := volume.inspectionAt first
  let lastInspection := volume.inspectionAt last
  let left := first.2.barycentric
  let right := last.2.barycentric
  let firstBox := partition.leaves.get first.1
  let lastBox := partition.leaves.get last.1
  let firstVertices := firstBox.tetrahedronVertices first.2.index
  let lastVertices := lastBox.tetrahedronVertices last.2.index
  have common : left.position firstVertices = right.position lastVertices :=
    first.2.readback.trans last.2.readback.symm
  have face := faces (Fin.mkDivMod first.1 first.2.index) (Fin.mkDivMod last.1 last.2.index)
  rw [vertices_mkDivMod, vertices_mkDivMod] at face
  have firstProper := partition.leaf_proper proper (List.getElem_mem first.1.isLt)
  have weights (slot : Fin 4) : left.weight slot = right.weight (face.order.forward slot) :=
    (firstBox.tetrahedron_weight_unique_of_position_eq firstProper first.2.index
      (common.trans (face.reindexLast_position common).symm) slot).trans (face.reindexLast_weight right slot)
  have vertices (slot : Fin 4) (active : left.weight slot ≠ 0) :=
    face.active_vertex_eq common slot active
  have labels (slot : Fin 4) (active : left.weight slot ≠ 0) :=
    firstInspection.readings.label_eq_of_vertex_eq lastInspection.readings slot (face.order.forward slot)
      (vertices slot active)
  have masses (side : Bool) :
      left.mass firstInspection.readings.label side = right.mass lastInspection.readings.label side := by
    apply Eq.trans (sumFin_congr _) (sumFin_bijection face.order _)
    intro slot
    change (if firstInspection.readings.label slot = side then left.weight slot else 0) =
      (if lastInspection.readings.label (face.order.forward slot) = side then
        right.weight (face.order.forward slot) else 0)
    by_cases active : left.weight slot = 0
    · rw [active, (weights slot).symm.trans active]
      split <;> split <;> rfl
    · rw [labels slot active, weights slot]
  by_cases mixed : left.Mixed firstInspection.readings.label
  · have otherMixed : right.Mixed lastInspection.readings.label :=
      ⟨masses false ▸ mixed.1, masses true ▸ mixed.2⟩
    let before := crossingAtMixed firstInspection (ready first.1 first.2.index) left mixed
    let after := crossingAtMixed lastInspection (ready last.1 last.2.index) right otherMixed
    have read (slot : Fin 4) (active : left.weight slot ≠ 0) :
        firstInspection.readings.value slot = lastInspection.readings.value (face.order.forward slot) :=
      (firstInspection.readings.value_eq slot).trans
        ((congrArg (spatialEval equation) (vertices slot active)).trans
          (lastInspection.readings.value_eq (face.order.forward slot)).symm)
    have affine := Barycentric.fiber_affine_agrees face.order weights labels before.mixed after.mixed
      firstInspection.readings.value lastInspection.readings.value read
    have affineClock : before.affineClock = after.affineClock := by
      unfold Inspection.CrossingAt.affineClock
      change -(before.fiber.first.affine firstInspection.readings.value) /
        (before.fiber.last.affine firstInspection.readings.value -
          before.fiber.first.affine firstInspection.readings.value) = _
      rw [affine.1, affine.2]
      rfl
    have endpoints := Barycentric.fiber_position_agrees face.order weights labels before.mixed after.mixed
      firstVertices lastVertices vertices
    have bracket := before.admitted.faceSigns.crossing_agrees after.admitted.faceSigns
      left right before.mixed after.mixed endpoints.1 endpoints.2 depth
    have rootClock : before.rootClock depth = after.rootClock depth := congrArg midpoint bracket.1
    have clock : crossingMotionClock backward before depth = crossingMotionClock backward after depth := by
      unfold crossingMotionClock Inspection.CrossingAt.movedClock Inspection.CrossingAt.unmovedClock
      rw [affineClock, rootClock]
      cases backward <;> exact congrArg (Interval.SplitTransport.map _ _) (masses true)
    have moved : (crossingMotion backward before depth).position firstVertices =
        (crossingMotion backward after depth).position lastVertices := by
      rw [crossingMotion_position, crossingMotion_position, endpoints.1, endpoints.2, clock]
    have readMoved := congrArg (fun vertex => spatialCoordinate vertex axis) moved
    change spatialCoordinate
      ((crossingMotion backward before depth).position (firstBox.tetrahedronVertices first.2.index)) axis =
      spatialCoordinate
        ((crossingMotion backward after depth).position (lastBox.tetrahedronVertices last.2.index)) axis at readMoved
    rw [firstBox.tetrahedron_position_eq, lastBox.tetrahedron_position_eq] at readMoved
    have leftRead := spatialCoordinate_assembled
      (fun selected => (crossingMotion backward before depth).affine
        (firstBox.tetrahedronCoordinate first.2.index selected)) axis
    have rightRead := spatialCoordinate_assembled
      (fun selected => (crossingMotion backward after depth).affine
        (lastBox.tetrahedronCoordinate last.2.index selected)) axis
    unfold locationMotion
    dsimp only
    rw [dite_eq_left mixed, dite_eq_left otherMixed]
    exact leftRead.symm.trans (readMoved.trans rightRead)
  · have otherMixed : ¬ right.Mixed lastInspection.readings.label := fun atRight =>
      mixed ⟨(masses false).symm ▸ atRight.1, (masses true).symm ▸ atRight.2⟩
    unfold locationMotion
    dsimp only
    rw [dite_eq_right mixed, dite_eq_right otherMixed]

/-- Independent original locations of one point have identical forward images. -/
public theorem moveLocation_eq (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper)
    (faces : CheckedFaces partition) (first last : Location partition point)
    (depth : Nat) (axis : Fin 3) :
    volume.moveLocation ready first depth axis = volume.moveLocation ready last depth axis :=
  locationMotion_eq false volume ready proper faces first last depth axis

/-- Independent original locations of one point have identical inverse images. -/
public theorem unmoveLocation_eq (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper)
    (faces : CheckedFaces partition) (first last : Location partition point)
    (depth : Nat) (axis : Fin 3) :
    volume.unmoveLocation ready first depth axis = volume.unmoveLocation ready last depth axis :=
  locationMotion_eq true volume ready proper faces first last depth axis

/-- Both motions keep positive mass on both of the original complementary faces. -/
private theorem crossingMotion_mixed {child : Box} {cellIndex : Fin 6}
    {inspection : Inspection equation child cellIndex} {barycentric : Barycentric}
    (backward : Bool) (before : inspection.CrossingAt barycentric) (depth : Nat) :
    (crossingMotion backward before depth).Mixed inspection.readings.label := by
  cases backward
  · exact (before.moveCrossing depth).mixed
  · exact (before.unmoveCrossing depth).mixed

/-- Both selected directions use the same original normalized endpoints for each stored weight. -/
private theorem crossingMotion_weight {child : Box} {cellIndex : Fin 6}
    {inspection : Inspection equation child cellIndex} {barycentric : Barycentric}
    (backward : Bool) (before : inspection.CrossingAt barycentric) (depth : Nat) (vertex : Fin 4) :
    let clock := crossingMotionClock backward before depth
    (crossingMotion backward before depth).weight vertex =
      (1 - clock) * before.fiber.first.weight vertex + clock * before.fiber.last.weight vertex := by
  cases backward
  · exact before.fiber.atTime_weight _ (before.movedClock_inside depth).1.le
      (before.movedClock_inside depth).2.le vertex
  · exact before.fiber.atTime_weight _ (before.unmovedClock_inside depth).1.le
      (before.unmovedClock_inside depth).2.le vertex

/-- Any admitted reading of the same original mixed point has the same chosen clock and image weights. -/
public theorem crossingMotion_agrees {child : Box} {cellIndex : Fin 6}
    {inspection : Inspection equation child cellIndex} {barycentric : Barycentric}
    (backward : Bool) (before after : inspection.CrossingAt barycentric) (depth : Nat) (vertex : Fin 4) :
    (crossingMotion backward before depth).weight vertex = (crossingMotion backward after depth).weight vertex := by
  have bracket := before.admitted.faceSigns.crossing_agrees after.admitted.faceSigns
    barycentric barycentric before.mixed after.mixed rfl rfl depth
  have root : before.rootClock depth = after.rootClock depth := congrArg midpoint bracket.1
  have affine : before.affineClock = after.affineClock := rfl
  have clock : crossingMotionClock backward before depth = crossingMotionClock backward after depth := by
    unfold crossingMotionClock Inspection.CrossingAt.movedClock Inspection.CrossingAt.unmovedClock
    rw [root, affine]
  rw [crossingMotion_weight, crossingMotion_weight, clock]

/-- The two motions compose pointwise on the original weights for any admitted reading of the image. -/
private theorem crossingMotion_reverse {child : Box} {cellIndex : Fin 6}
    {inspection : Inspection equation child cellIndex} {barycentric : Barycentric}
    (backward : Bool) (before : inspection.CrossingAt barycentric) (depth : Nat)
    (after : inspection.CrossingAt (crossingMotion backward before depth)) (vertex : Fin 4) :
    (crossingMotion (!backward) after depth).weight vertex = barycentric.weight vertex := by
  cases backward
  · exact (crossingMotion_agrees true after (before.moveCrossing depth) depth vertex).trans
      (before.unmove_move_weight depth vertex)
  · exact (crossingMotion_agrees false after (before.unmoveCrossing depth) depth vertex).trans
      (before.move_unmove_weight depth vertex)

/-- Reversing a finite image at its retained original location recovers each original coordinate. -/
private theorem locationMotion_reverse (backward : Bool) (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition point) (depth : Nat)
    (axis : Fin 3) :
    (locationMotion (!backward) volume ready (locationMotion backward volume ready location depth).2 depth).1 axis =
      point axis := by
  let inspection := volume.inspectionAt location
  let barycentric := location.2.barycentric
  by_cases mixed : barycentric.Mixed inspection.readings.label
  · let before := crossingAtMixed inspection (ready location.1 location.2.index) barycentric mixed
    let moved := crossingMotion backward before depth
    have atMoved := crossingMotion_mixed backward before depth
    unfold locationMotion
    dsimp only
    rw [dite_eq_left mixed]
    dsimp only
    rw [dite_eq_left atMoved]
    let after := crossingAtMixed inspection (ready location.1 location.2.index) moved atMoved
    let values := (partition.leaves.get location.1).tetrahedronCoordinate location.2.index axis
    change (crossingMotion (!backward) after depth).affine values = point axis
    have recovered : (crossingMotion (!backward) after depth).affine values = barycentric.affine values :=
      sumFin_congr (fun vertex => congrArg (fun weight => weight * values vertex)
        (crossingMotion_reverse backward before depth after vertex))
    exact recovered.trans (location.2.readback_coordinate axis)
  · unfold locationMotion
    dsimp only
    rw [dite_eq_right mixed]
    dsimp only
    rw [dite_eq_right mixed]

/-- Undo the actual forward image using its original containing tetrahedron. -/
public theorem unmoveLocation_moveLocated (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition point) (depth : Nat)
    (axis : Fin 3) : volume.unmoveLocation ready (volume.moveLocated ready location depth) depth axis = point axis :=
  locationMotion_reverse false volume ready location depth axis

/-- Undo the actual inverse image using its original containing tetrahedron. -/
public theorem moveLocation_unmoveLocated (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition point) (depth : Nat)
    (axis : Fin 3) : volume.moveLocation ready (volume.unmoveLocated ready location depth) depth axis = point axis :=
  locationMotion_reverse true volume ready location depth axis

/-- The two global finite motions compose to the original point even if relocalization chooses an incident cell.

The intermediate movement retains its original containing tetrahedron.
The common-face certificate equates that location's inverse value with
the result of relocalizing the moved point through the public evaluator.
-/
public theorem unmovePoint_movePoint (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (point : Fin 3 → Rational) (inside : box.Contains point) (depth : Nat) (axis : Fin 3) :
    let moved := volume.movePoint ready proper point inside depth
    (volume.unmovePoint ready proper moved.val moved.property depth).val axis = point axis := by
  let location := locate partition proper point inside
  let moved := volume.movePoint ready proper point inside depth
  let after := locate partition proper moved.val moved.property
  exact (volume.unmoveLocation_eq ready proper faces after (volume.moveLocated ready location depth) depth axis).trans
    (volume.unmoveLocation_moveLocated ready location depth axis)

/-- The inverse and forward global motions also compose in the opposite order. -/
public theorem movePoint_unmovePoint (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (point : Fin 3 → Rational) (inside : box.Contains point) (depth : Nat) (axis : Fin 3) :
    let moved := volume.unmovePoint ready proper point inside depth
    (volume.movePoint ready proper moved.val moved.property depth).val axis = point axis := by
  let location := locate partition proper point inside
  let moved := volume.unmovePoint ready proper point inside depth
  let after := locate partition proper moved.val moved.property
  exact (volume.moveLocation_eq ready proper faces after (volume.unmoveLocated ready location depth) depth axis).trans
    (volume.moveLocation_unmoveLocated ready location depth axis)

/-- All later physical samples stay within the actual earlier fiber width on each original axis. -/
public theorem moveLocation_gap (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition point)
    {earlier later : Nat} (ordered : earlier ≤ later) (axis : Fin 3) :
    Fraction.abs (volume.moveLocation ready location later axis - volume.moveLocation ready location earlier axis) ≤
      (1 / 2 : Rational) ^ earlier * ((partition.leaves.get location.1).axis axis).width := by
  let child := partition.leaves.get location.1
  let inspection := volume.inspectionAt location
  let barycentric := location.2.barycentric
  let values := child.tetrahedronCoordinate location.2.index axis
  have widthNonneg := (child.axis axis).width_nonneg
  have dyadicNonneg := Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) earlier
  by_cases mixed : barycentric.Mixed inspection.readings.label
  · let crossing := crossingAtMixed inspection (ready location.1 location.2.index) barycentric mixed
    let left := crossing.fiber.first.affine values
    let right := crossing.fiber.last.affine values
    let before := crossing.movedClock earlier crossing.time
    let after := crossing.movedClock later crossing.time
    have span : Fraction.abs (right - left) ≤ (child.axis axis).width :=
      Interval.Bounds.abs_sub_le_width (child.tetrahedron_contains location.2.index crossing.fiber.last axis)
        (child.tetrahedron_contains location.2.index crossing.fiber.first axis)
    have clock := crossing.movedClock_gap ordered crossing.time ⟨mixed.2.le, mixed.clock_lt_one.le⟩
    have clockGap : Fraction.abs (after - before) ≤ (1 / 2 : Rational) ^ earlier := clock
    unfold moveLocation locationMotion
    dsimp only
    rw [dite_eq_left mixed, dite_eq_left mixed]
    change Fraction.abs ((crossing.move later).affine values - (crossing.move earlier).affine values) ≤ _
    unfold Inspection.CrossingAt.move
    rw [crossing.fiber.atTime_affine, crossing.fiber.atTime_affine]
    change Fraction.abs (((1 - after) * left + after * right) -
      ((1 - before) * left + before * right)) ≤ _
    rw [show ((1 - after) * left + after * right) - ((1 - before) * left + before * right) =
      (after - before) * (right - left) by ring1, Bounds.Abs.abs_mul_direct]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct span (Arithmetic.abs_nonneg_direct _)).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct clockGap widthNonneg)
  · unfold moveLocation locationMotion
    dsimp only
    rw [dite_eq_right mixed, dite_eq_right mixed, sub_self]
    exact (show Fraction.abs (0 : Rational) = 0 by decide +kernel).trans_le
      (Arithmetic.mul_nonneg_direct dyadicNonneg widthNonneg)

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
