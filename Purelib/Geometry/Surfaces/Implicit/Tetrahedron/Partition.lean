module

public import Purelib.Geometry.Space.Box.Partition
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clearance
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Fin.Check
import Purelib.Data.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.FilterMap
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Vector.Dependent.Parallel
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clock

/-!
# Tetrahedral sections of an original box partition

Each original leaf retains six tetrahedron inspections. On a resolved
partition a rational zero locates in an admitted tetrahedron and
projects to the zero of its original linear interpolant.
-/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Fin (Check divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Data.Rat.List.Minimum (positiveMinimum positiveMinimum_le_of_mem positiveMinimum_pos)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space
open Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)
open TetrahedronInspection (Inspection VertexReadings MixedAttempt)

/-- The six retained tetrahedral inspections of each original leaf box. -/
public abbrev SectionVolume (equation : Sparse Rational 3) {box : Box} (partition : box.Partition) :=
  DependentVector (fun leaf : Fin partition.leaves.length =>
    DependentVector (fun index : Fin 6 => Inspection equation (partition.leaves.get leaf) index))

namespace SectionVolume

variable {equation : Sparse Rational 3} {box : Box} {partition : box.Partition}

/-- Inspect each original tetrahedron using its retained original vertex readings. -/
public def inspectWith (equation : Sparse Rational 3) (partition : box.Partition)
    (readings : (leaf : Fin partition.leaves.length) → (index : Fin 6) →
      VertexReadings equation (partition.leaves.get leaf) index)
    (fallback : Option (FaceValueRange.Fallback equation) := none) : SectionVolume equation partition :=
  DependentVector.ofFnParallelWith 8 fun leaf =>
    DependentVector.ofFn fun index => TetrahedronInspection.inspectReadings (readings leaf index) fallback

/-- Reading a stored inspection recovers the outcome for the original supplied vertex cache. -/
public theorem inspectWith_get (equation : Sparse Rational 3) (partition : box.Partition)
    (readings : (leaf : Fin partition.leaves.length) → (index : Fin 6) →
      VertexReadings equation (partition.leaves.get leaf) index)
    (leaf : Fin partition.leaves.length) (index : Fin 6)
    (fallback : Option (FaceValueRange.Fallback equation) := none) :
    ((inspectWith equation partition readings fallback).get leaf).get index =
      TetrahedronInspection.inspectReadings (readings leaf index) fallback := by
  unfold inspectWith
  rw [DependentVector.ofFnParallelWith_get 8, DependentVector.ofFn_get]

/-- Inspect each tetrahedron of every original leaf in its exact stored order. -/
public def inspect (equation : Sparse Rational 3) (partition : box.Partition)
    (fallback : Option (FaceValueRange.Fallback equation) := none) : SectionVolume equation partition :=
  inspectWith equation partition
    (fun leaf index => VertexReadings.ofEquation equation (partition.leaves.get leaf) index) fallback

/-- The ordinary section bank inspects the exact original cached vertex evaluations. -/
public theorem inspect_eq_inspectWith (equation : Sparse Rational 3) (partition : box.Partition)
    (fallback : Option (FaceValueRange.Fallback equation)) :
    inspect equation partition fallback = inspectWith equation partition
      (fun leaf index => VertexReadings.ofEquation equation (partition.leaves.get leaf) index) fallback := (rfl)

/-- A leaf is resolved when every one of its original tetrahedra is resolved. -/
@[expose] public def LeafResolved (volume : SectionVolume equation partition)
    (leaf : Fin partition.leaves.length) : Prop :=
  ∀ index, ((volume.get leaf).get index).Resolved

/-- Check the six retained tetrahedra and identify the first unresolved original index. -/
public def verifyLeaf (volume : SectionVolume equation partition) (leaf : Fin partition.leaves.length) :
    Check (fun index => ((volume.get leaf).get index).Resolved) :=
  Check.check fun index => ((volume.get leaf).get index).Resolved

/-- Verify the retained local statuses and return the first unresolved leaf. -/
public def verify (volume : SectionVolume equation partition) : Check volume.LeafResolved :=
  letI : DecidablePred volume.LeafResolved := fun leaf =>
    match volume.verifyLeaf leaf with
    | .valid ready => isTrue ready
    | .invalid index unresolved => isFalse (fun ready => unresolved (ready index))
  Check.check volume.LeafResolved

/-- An original retained leaf and tetrahedron whose inspection does not resolve. -/
public abbrev Unresolved (volume : SectionVolume equation partition) :=
  { row : Fin partition.leaves.length × Fin 6 // ¬ ((volume.get row.1).get row.2).Resolved }

/-- Read back the actual retained inspection at an unresolved row. -/
public abbrev Unresolved.inspection {volume : SectionVolume equation partition} (row : volume.Unresolved) :
    Inspection equation (partition.leaves.get row.val.1) row.val.2 :=
  (volume.get row.val.1).get row.val.2

/-- Keep one original row when its saved inspection is unresolved. -/
private def unresolvedAt (volume : SectionVolume equation partition) (row : Fin partition.leaves.length × Fin 6) :
    Option volume.Unresolved :=
  if resolved : ((volume.get row.1).get row.2).Resolved then none else some ⟨row, resolved⟩

/-- Enumerate every unresolved original tetrahedron in leaf and local index order.

Each row refers to the retained inspection, including its actual vertex,
face and slope checks. The enumeration does not recompute any ranges.
-/
public def unresolved (volume : SectionVolume equation partition) : List volume.Unresolved :=
  (List.ofFn fun flat : Fin (partition.leaves.length * 6) => (divNat flat, modNat flat)).filterMap
    (volume.unresolvedAt)

/-- Every unresolved original row is present in the complete diagnostic enumeration. -/
public theorem unresolved_complete (volume : SectionVolume equation partition) (row : volume.Unresolved) :
    row ∈ volume.unresolved := by
  apply Purelib.Data.List.FilterMap.mem_filterMap.mpr
  refine ⟨row.val, mem_ofFn.mpr ⟨Fin.mkDivMod row.val.1 row.val.2, ?_⟩, ?_⟩
  · rw [divNat_mkDivMod, modNat_mkDivMod]
  · rw [unresolvedAt, dite_eq_right row.property]

set_option genInjectivity false in
/-- An admitted tetrahedral fiber through an original rational input point.

The location retains the actual original leaf, exact spatial readback and
mixed attempt in the original section bank.
-/
public structure FiberLocation (volume : SectionVolume equation partition) (point : Fin 3 → Rational) where
  /-- The exact stored leaf index. -/
  leaf : Fin partition.leaves.length
  /-- The tetrahedral index and barycentric weights of the original spatial point. -/
  tetrahedron : (partition.leaves.get leaf).TetrahedronLocation point
  /-- The actual original inspection admits the mixed fiber at this point. -/
  crossing : ((volume.get leaf).get tetrahedron.index).CrossingAt tetrahedron.barycentric

namespace FiberLocation

variable {volume : SectionVolume equation partition} {point : Fin 3 → Rational}

/-- Read the exact vertex cache retained at the original location. -/
public abbrev readings (located : FiberLocation volume point) :
    VertexReadings equation (partition.leaves.get located.leaf) located.tetrahedron.index :=
  ((volume.get located.leaf).get located.tetrahedron.index).readings

/-- Read the actual computed mixed-cell ranges at the original location. -/
public abbrev attempt (located : FiberLocation volume point) : MixedAttempt located.readings :=
  located.crossing.attempt

/-- The original ranges admit the oriented crossing at this location. -/
public theorem admitted (located : FiberLocation volume point) : located.attempt.Admitted :=
  located.crossing.admitted

/-- Both complementary faces carry positive barycentric mass at the original point. -/
public theorem mixed (located : FiberLocation volume point) : located.tetrahedron.barycentric.Mixed
    located.readings.label :=
  located.crossing.mixed

/-- Project to the exact piecewise-linear section along the retained original fiber. -/
public def linearPoint (located : FiberLocation volume point) :
    { image : Barycentric // image.Mixed located.readings.label ∧ image.affine located.readings.value = 0 } :=
  located.admitted.faceSigns.linearPointFromReadings located.tetrahedron.barycentric located.mixed
    located.readings.value located.readings.value_eq

/-- The projection uses the exact retained vertex readings on the original fiber. -/
public theorem linearPoint_eq (located : FiberLocation volume point) :
    located.linearPoint =
      located.admitted.faceSigns.linearPointFromReadings located.tetrahedron.barycentric located.mixed
        located.readings.value located.readings.value_eq := (rfl)

/-- The original point lies in the crossing's clock interval enlarged by the residual over the slope floor. -/
public theorem clock_near (located : FiberLocation volume point) (residual : Rational)
    (small : Fraction.abs (equation.eval point) ≤ residual) (depth : Nat) :
    let start := located.admitted.faceSigns.crossing located.tetrahedron.barycentric located.mixed
    let saved := (Bracket.latest (start.refine depth)).interval
    let time := located.tetrahedron.barycentric.mass located.readings.label true
    saved.lower - residual / located.attempt.clockFloor ≤ time ∧
      time ≤ saved.upper + residual / located.attempt.clockFloor := by
  apply located.admitted.crossingNear_point _ located.mixed residual _ depth
  rw [located.tetrahedron.readback, spatialEval_coordinates]
  exact small

/-- Read one point from the same original fiber at the retained finite crossing clock. -/
public def lowerSample (located : FiberLocation volume point) (depth : Nat) : Fin 3 → Rational :=
  let sample := located.admitted.lowerSample located.tetrahedron.barycentric located.mixed depth
  fun axis => sample.affine ((partition.leaves.get located.leaf).tetrahedronCoordinate located.tetrahedron.index axis)

/-- The original scalar sample is the affine coordinate of its actual barycentric bracket sample. -/
public theorem lowerSample_eq (located : FiberLocation volume point) (depth : Nat) (axis : Fin 3) :
    located.lowerSample depth axis =
      (located.admitted.lowerSample located.tetrahedron.barycentric located.mixed depth).affine
        ((partition.leaves.get located.leaf).tetrahedronCoordinate located.tetrahedron.index axis) :=
  (rfl)

/-- The spatial sample reads the three original scalar coordinates. -/
public theorem lowerSample_position (located : FiberLocation volume point) (depth : Nat) :
    (located.admitted.lowerSample located.tetrahedron.barycentric located.mixed depth).position
      ((partition.leaves.get located.leaf).tetrahedronVertices located.tetrahedron.index) =
      ⟨located.lowerSample depth 0, located.lowerSample depth 1, located.lowerSample depth 2⟩ :=
  (partition.leaves.get located.leaf).tetrahedron_position_eq located.tetrahedron.index _

/-- The computed crossing sample belongs to the original leaf, including its boundary. -/
public theorem lowerSample_inside (located : FiberLocation volume point) (depth : Nat) :
    (partition.leaves.get located.leaf).Contains (located.lowerSample depth) := by
  intro axis
  exact (partition.leaves.get located.leaf).tetrahedron_contains located.tetrahedron.index
    (located.admitted.lowerSample located.tetrahedron.barycentric located.mixed depth) axis

/-- The original coordinate is within the paid spatial gap of its retained finite crossing sample. -/
public theorem lowerSample_gap (located : FiberLocation volume point) (residual : Rational)
    (small : Fraction.abs (equation.eval point) ≤ residual) (depth : Nat) (axis : Fin 3) :
    let start := located.admitted.faceSigns.crossing located.tetrahedron.barycentric located.mixed
    let saved := (Bracket.latest (start.refine depth)).interval
    let spatialWidth := ((partition.leaves.get located.leaf).axis axis).width
    Fraction.abs (point axis - located.lowerSample depth axis) ≤
      (saved.width + residual / located.attempt.clockFloor) * spatialWidth := by
  have bound := located.admitted.lowerSample_gap located.tetrahedron.barycentric located.mixed residual
    (by rw [located.tetrahedron.readback, spatialEval_coordinates]; exact small) depth axis
  dsimp only at bound
  rw [located.tetrahedron.readback_coordinate axis] at bound
  exact bound

end FiberLocation

/-- Locate an original point that is below the clearance of its actual original tetrahedron. -/
private def locateCrossing (volume : SectionVolume equation partition)
    (resolved : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper)
    (point : Fin 3 → Rational) (inside : box.Contains point)
    (small : ∀ leaf index, Fraction.abs (equation.eval point) < ((volume.get leaf).get index).clearance) :
    FiberLocation volume point := by
  let leaf := partition.locate point inside
  let child := partition.leaves.get leaf.val
  have childProper : child.Proper := partition.leaf_proper proper (List.getElem_mem leaf.val.isLt)
  let located := child.locateTetrahedron childProper point leaf.property
  refine ⟨leaf.val, located, ((volume.get leaf.val).get located.index).locateCrossing
    (resolved leaf.val located.index) located.barycentric ?_⟩
  rw [located.readback, spatialEval_coordinates]
  exact small leaf.val located.index

set_option genInjectivity false in
/-- The positive uniform clearance retained for the original resolved partition. -/
public structure Clearance (volume : SectionVolume equation partition) where
  /-- The rational bound shared by all original tetrahedra. -/
  margin : Rational
  /-- The computed bound is separated from zero. -/
  positive : 0 < margin
  /-- This exact bound is within every original tetrahedron's local clearance. -/
  le_cell : ∀ leaf index, margin ≤ ((volume.get leaf).get index).clearance

/-- Compute one uniform bound from the original checked face and volume ranges. -/
public def clearance (volume : SectionVolume equation partition)
    (resolved : ∀ leaf, volume.LeafResolved leaf) : volume.Clearance := by
  let localClearance (cell : Fin (partition.leaves.length * 6)) :=
    ((volume.get (divNat cell)).get (modNat cell)).clearance
  let margins := List.ofFn localClearance
  refine ⟨positiveMinimum margins, positiveMinimum_pos margins ?_, ?_⟩
  · intro value member
    obtain ⟨cell, original⟩ := mem_ofFn.mp member
    rw [← original]
    exact ((volume.get (divNat cell)).get (modNat cell)).clearance_pos (resolved (divNat cell) (modNat cell))
  · intro leaf index
    have small := positiveMinimum_le_of_mem (values := margins) (mem_ofFn.mpr ⟨Fin.mkDivMod leaf index, rfl⟩)
    change positiveMinimum margins ≤ ((volume.get (divNat (Fin.mkDivMod leaf index))).get
      (modNat (Fin.mkDivMod leaf index))).clearance at small
    rw [divNat_mkDivMod, modNat_mkDivMod] at small
    exact small

/-- Locate a near-zero rational observation using the same retained uniform clearance. -/
public def locateNear (volume : SectionVolume equation partition) (ready : ∀ leaf, volume.LeafResolved leaf)
    (proper : box.Proper) (clearance : volume.Clearance) (point : Fin 3 → Rational)
    (inside : box.Contains point) (small : Fraction.abs (equation.eval point) < clearance.margin) :
    FiberLocation volume point :=
  volume.locateCrossing ready proper point inside fun leaf index => small.trans_le (clearance.le_cell leaf index)

set_option genInjectivity false in
/-- An admitted original fiber location at a rational zero of the equation. -/
public structure ZeroLocation (volume : SectionVolume equation partition) (point : Fin 3 → Rational)
    extends FiberLocation volume point where
  /-- The spatial readback is a zero of the original equation. -/
  zero : spatialEval equation
    (tetrahedron.barycentric.position
      ((partition.leaves.get leaf).tetrahedronVertices tetrahedron.index)) = 0

/-- Locate each original rational zero in one of the retained admitted sections. -/
public def locateZero (volume : SectionVolume equation partition)
    (resolved : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper)
    (point : Fin 3 → Rational) (inside : box.Contains point) (zero : equation.eval point = 0) :
    ZeroLocation volume point := by
  let found := volume.locateCrossing resolved proper point inside (fun leaf index => by
    rw [zero, show Fraction.abs (0 : Rational) = 0 by decide]
    exact ((volume.get leaf).get index).clearance_pos (resolved leaf index))
  refine ⟨found, ?_⟩
  rw [found.tetrahedron.readback, spatialEval_coordinates, zero]

end SectionVolume

end Purelib.Geometry.Surfaces.Implicit
