module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionPlane
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Pull back a failed sampled tetrahedron facet to the actual source triangle -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Data.Fin (Check divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (lt_of_not_ge_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (CheckedFaces Index TriangleLocation vertices)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}

/-- The source plane for a target tetrahedron facet along the same sampled affine projection.

Its value is the original signed target weight after projection. The
normal and constant use one shared combination of the original facet
and the original sampled affine zero plane. Transversality is checked
by the original retained directional slope.
-/
public def projectedFacetPlane (volume : SectionVolume equation partition)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (slot : Fin 4) (direction : Fin 3 → Rational)
    (_ : volume.affineDirectionalSlope leaf index direction ≠ 0) : Plane3 Rational :=
  let weight := (partition.leaves.get leaf).tetrahedronWeightPlane index slot
  let sampled := volume.affineExtensionPlane leaf index
  let ray : Vector3 Rational := ⟨direction 0, direction 1, direction 2⟩
  let multiple := weight.normal.dot ray / sampled.normal.dot ray
  ⟨weight.normal.sub (sampled.normal.scale multiple), weight.constant - multiple * sampled.constant⟩

/-- Equal original coordinates of a direction determine the same pulled-back plane. -/
public theorem projectedFacetPlane_congr (volume : SectionVolume equation partition)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (slot : Fin 4) (first last : Fin 3 → Rational)
    (same : ∀ axis, first axis = last axis) (firstSlope : volume.affineDirectionalSlope leaf index first ≠ 0)
    (lastSlope : volume.affineDirectionalSlope leaf index last ≠ 0) :
    volume.projectedFacetPlane leaf index slot first firstSlope =
      volume.projectedFacetPlane leaf index slot last lastSlope := by
  have direction : (⟨first 0, first 1, first 2⟩ : Vector3 Rational) =
      ⟨last 0, last 1, last 2⟩ := Vector3.ext (same 0) (same 1) (same 2)
  unfold projectedFacetPlane
  rw [direction]

/-- The pulled-back plane reads the exact signed target weight at the original projection step.

This applies to a failed projection too. The original target weight
extends affinely across its facet, so its negative reading is retained
on the source without locating the projected point in a different cell.
-/
public theorem projectedFacetPlane_read (volume : SectionVolume equation partition)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (slot : Fin 4) (point direction : Fin 3 → Rational)
    (step : AffineProjectionStep volume leaf index point direction) :
    let plane := volume.projectedFacetPlane leaf index slot direction step.property.1
    plane.normal.dot ⟨point 0, point 1, point 2⟩ + plane.constant =
      (partition.leaves.get leaf).tetrahedronWeights index (pointOnLine point direction step.val) slot := by
  let box := partition.leaves.get leaf
  let weight := box.tetrahedronWeightPlane index slot
  let sampled := volume.affineExtensionPlane leaf index
  let ray : Vector3 Rational := ⟨direction 0, direction 1, direction 2⟩
  let source : Vector3 Rational := ⟨point 0, point 1, point 2⟩
  let multiple := weight.normal.dot ray / sampled.normal.dot ray
  dsimp only
  calc
    _ = weight.normal.dot source + weight.constant - multiple * (sampled.normal.dot source + sampled.constant) := by
      unfold projectedFacetPlane
      dsimp only [Vector3.dot, Vector3.sub, Vector3.scale, weight, sampled, ray, source, multiple]
      ring1
    _ = weight.normal.dot source + weight.constant + step.val * weight.normal.dot ray := by
      have slope : sampled.normal.dot ray = volume.affineDirectionalSlope leaf index direction :=
        volume.affineExtensionPlane_slope leaf index direction
      have original : sampled.normal.dot source + sampled.constant = volume.affineExtension leaf index point :=
        volume.affineExtensionPlane_level leaf index point
      unfold multiple
      rw [slope, original, step.property.2, div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      ring1
    _ = _ := by
      rw [← box.tetrahedronWeightPlane_read index slot (pointOnLine point direction step.val)]
      dsimp only [weight, source, ray, pointOnLine, Vector3.dot]
      ring1

namespace TriangleTransfer

variable {other : box.Partition} {volume : SectionVolume equation partition} {next : SectionVolume equation other}
  {proper : box.Proper} {sourceLeaf : Fin partition.leaves.length} {corners : Fin 3 → Fin 3 → Rational}
  {source : TriangleLocation partition sourceLeaf corners} {leaf : Fin other.leaves.length} {index : Fin 6}
  {direction : Fin 3 → Rational}

set_option genInjectivity false in
/-- An actual negative target facet weight retained by a stopped original whole-triangle projection. -/
public structure FacetFailure (inspection : Inspection volume next proper source leaf index direction) where
  /-- The original rejected source triangle corner. -/
  corner : Fin 3
  /-- The checked affine zero step before the failed target test. -/
  step : AffineProjectionStep next leaf index (corners corner) direction
  /-- The exact original target tetrahedron facet that failed. -/
  facet : Fin 4
  /-- The retained signed weight at that exact line projection. -/
  weight : { weight : Rational // weight = (other.leaves.get leaf).tetrahedronWeights index
    (pointOnLine (corners corner) direction step.val) facet }
  /-- The original failed weight is strictly negative. -/
  negative : weight.val < 0
  /-- The same retained whole-triangle check refused exactly this original row. -/
  reads : inspection = .obstructed corner (.outside step facet weight negative) True.intro

namespace FacetFailure

variable {inspection : Inspection volume next proper source leaf index direction}

/-- The precise pullback plane determined by the actual rejected target facet. -/
public def plane (failure : FacetFailure inspection) : Plane3 Rational :=
  next.projectedFacetPlane leaf index failure.facet direction failure.step.property.1

/-- The plane uses the retained original facet and the checked slope of the unchanged direction. -/
public theorem plane_eq (failure : FacetFailure inspection) :
    failure.plane = next.projectedFacetPlane leaf index failure.facet direction failure.step.property.1 := (rfl)

/-- The pulled-back weight at one original source triangle corner. -/
public def level (failure : FacetFailure inspection) (corner : Fin 3) : Rational :=
  failure.plane.normal.dot ⟨corners corner 0, corners corner 1, corners corner 2⟩ + failure.plane.constant

/-- Each exposed scalar reading uses the same retained plane and original triangle corner. -/
public theorem level_read (failure : FacetFailure inspection) (corner : Fin 3) :
    failure.level corner = failure.plane.normal.dot ⟨corners corner 0, corners corner 1, corners corner 2⟩ +
      failure.plane.constant := (rfl)

/-- The pulled-back source plane reads the actual negative rejected weight at the same corner. -/
public theorem level_eq (failure : FacetFailure inspection) : failure.level failure.corner = failure.weight.val :=
  (next.projectedFacetPlane_read leaf index failure.facet (corners failure.corner) direction failure.step).trans
    failure.weight.property.symm

/-- The rejected corner is strictly outside the projected target facet, in the original source coordinates. -/
public theorem level_negative (failure : FacetFailure inspection) : failure.level failure.corner < 0 :=
  failure.level_eq.symm ▸ failure.negative

set_option genInjectivity false in
/-- The exact source triangle either remains on the exterior side or straddles the pulled-back target facet. -/
public inductive Sides (failure : FacetFailure inspection) where
  /-- Every source corner is on the exterior weak side of the rejected target facet. -/
  | exterior (all : ∀ corner, failure.level corner ≤ 0)
  /-- This positive source corner and the retained negative row make an actual strict crossing. -/
  | crosses (corner : Fin 3) (positive : 0 < failure.level corner)

/-- Test the exact same pullback on all three original corners, retaining an actual opposite corner if present. -/
public def checkSides (failure : FacetFailure inspection) : failure.Sides :=
  let plane := failure.plane
  let level (corner : Fin 3) := plane.normal.dot ⟨corners corner 0, corners corner 1, corners corner 2⟩ + plane.constant
  match Check.check (fun corner => level corner ≤ 0) with
  | .valid all => .exterior all
  | .invalid corner outside => .crosses corner (lt_of_not_ge_direct outside)

/-- The checked original cell pair marks precisely the three vertices of the rejected facet as common. -/
public abbrev MateFacet (failure : FacetFailure inspection) (faces : CheckedFaces other)
    (candidate : Index other) (slot : Fin 4) : Prop :=
  (faces (Fin.mkDivMod leaf index) candidate).shared slot = if slot = failure.facet then false else true

/-- Verify the actual original facet mate, retaining the first mismatched common vertex index if it fails. -/
public def checkMate (failure : FacetFailure inspection) (faces : CheckedFaces other) (candidate : Index other) :
    Check (failure.MateFacet faces candidate) :=
  let common := faces (Fin.mkDivMod leaf index) candidate
  Check.check (fun slot => common.shared slot = if slot = failure.facet then false else true)

/-- Find the first exact original target tetrahedron sharing precisely the rejected original facet. -/
public def findMate (failure : FacetFailure inspection) (faces : CheckedFaces other) :
    Option { cell : Index other // ∀ slot, failure.MateFacet faces cell slot } :=
  (List.ofFn fun cell : Index other => cell).findSome? fun cell =>
    match failure.checkMate faces cell with
    | .valid shares => some ⟨cell, shares⟩
    | .invalid .. => none

/-- A verified mate has the same original spatial vertex at each of the three retained facet positions. -/
public theorem mate_vertex_eq (failure : FacetFailure inspection) (faces : CheckedFaces other)
    (candidate : Index other) (sharedSlots : ∀ slot, failure.MateFacet faces candidate slot)
    (slot : Fin 4) (onFacet : slot ≠ failure.facet) :
    vertices other (Fin.mkDivMod leaf index) slot =
      vertices other candidate ((faces (Fin.mkDivMod leaf index) candidate).order.forward slot) := by
  have common := sharedSlots slot
  change (faces (Fin.mkDivMod leaf index) candidate).shared slot =
    if slot = failure.facet then false else true at common
  rw [ite_eq_right onFacet] at common
  exact (faces (Fin.mkDivMod leaf index) candidate).vertex_eq slot common

/-- Try the same original source triangle and direction in an exact checked mate of the rejected tetrahedron.

The original source zeros stay in their original tetrahedron. The
mate uses its own sampled values, so the resulting whole projection
retains an exact success or its actual original obstruction.
-/
public def inspectMate (failure : FacetFailure inspection) (faces : CheckedFaces other)
    (candidate : { cell : Index other // ∀ slot, failure.MateFacet faces cell slot })
    (sourceZero : ∀ corner, volume.affineValue ⟨sourceLeaf, (source.atCorner proper corner).val⟩ = 0) :
    Inspection volume next proper source (divNat candidate.val) (modNat candidate.val) direction :=
  inspect volume next proper source (divNat candidate.val) (modNat candidate.val) direction sourceZero

end FacetFailure
end TriangleTransfer
end Purelib.Geometry.Surfaces.Implicit.SectionVolume
