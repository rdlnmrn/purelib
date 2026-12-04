module

public import Purelib.Geometry.Space.Box.Ray
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.SegmentZero
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionRadial
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.SegmentZero.Monotone
import Purelib.Tactic.Ring

/-! # Exact positive ray roots from the original box boundary to its centre -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.RadialCenter

open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (SegmentSplit)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (CheckedFaces Location locate)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {volume : SectionVolume equation partition} {center : Vector3 Rational} {direction : Fin 3 → Rational}
  {proper : box.Proper}

set_option genInjectivity false in
/-- The retained original sampled reading at a strictly interior centre. -/
public structure CenterReading (volume : SectionVolume equation partition) (center : Vector3 Rational) where
  /-- The original centre lies in the strict interior of the common box. -/
  interior : box.StrictContains (spatialCoordinate center)
  /-- The retained original tetrahedron location at that centre. -/
  location : Location partition (spatialCoordinate center)
  /-- The actual sampled affine reading at the centre. -/
  value : Rational
  /-- The retained reading uses the actual original location and sampled values. -/
  value_eq : value = volume.affineValue location

namespace CenterReading

/-- Locate the strictly interior centre and evaluate that original sampled affine placement once. -/
public def read (volume : SectionVolume equation partition) (proper : box.Proper)
    (interior : box.StrictContains (spatialCoordinate center)) : CenterReading volume center :=
  let start := locate partition proper (spatialCoordinate center) interior.contains
  ⟨interior, start, volume.affineValue start, rfl⟩

end CenterReading

set_option genInjectivity false in
/-- The original sampled readings at a ray's centre and its first forward boundary point. -/
public structure RayEndpoints (volume : SectionVolume equation partition) (center : Vector3 Rational)
    (direction : Fin 3 → Rational) where
  /-- The original ray centre lies in the strict interior of the common box. -/
  interior : box.StrictContains (spatialCoordinate center)
  /-- The exact positive forward exit on one actual original face. -/
  exit : Box.RayExit box (spatialCoordinate center) direction
  /-- An original containing tetrahedron at the centre. -/
  centerLocation : Location partition (spatialCoordinate center)
  /-- An original containing tetrahedron at the actual exit. -/
  exitLocation : Location partition exit.point
  /-- The exact sampled affine centre reading. -/
  centerValue : Rational
  /-- The centre value reads the retained original tetrahedron. -/
  centerValue_eq : centerValue = volume.affineValue centerLocation
  /-- The exact sampled affine reading at the actual forward boundary point. -/
  exitValue : Rational
  /-- The exit value reads the retained original boundary tetrahedron. -/
  exitValue_eq : exitValue = volume.affineValue exitLocation

namespace RayEndpoints

/-- Read the original ray exit while preserving the already observed centre location and sampled value. -/
public def readFrom (start : CenterReading volume center) (proper : box.Proper)
    (exit : Box.RayExit box (spatialCoordinate center) direction) : RayEndpoints volume center direction :=
  let finish := locate partition proper exit.point exit.inside
  ⟨start.interior, exit, start.location, finish, start.value, start.value_eq, volume.affineValue finish, rfl⟩

/-- Locate and sample each actual ray endpoint in an original partition occurrence. -/
public def read (volume : SectionVolume equation partition) (proper : box.Proper)
    (interior : box.StrictContains (spatialCoordinate center))
    (exit : Box.RayExit box (spatialCoordinate center) direction) : RayEndpoints volume center direction :=
  readFrom (CenterReading.read volume proper interior) proper exit

/-- Subdivide the actual segment from the original centre to the original box exit. -/
public def split (ends : RayEndpoints volume center direction) (proper : box.Proper) :
    SegmentSplit partition (spatialCoordinate center) ends.exit.point (⟨0, 1, by decide +kernel⟩ : Interval) :=
  partition.splitSegment proper (spatialCoordinate center) ends.exit.point ends.interior.contains ends.exit.inside
    ⟨0, 1, by decide +kernel⟩ (by decide +kernel) ⟨Basic.le_refl _, Basic.le_refl _⟩

/-- The lower endpoint of the retained segment is the original centre. -/
private theorem start (ends : RayEndpoints volume center direction) (axis : Fin 3) :
    spatialCoordinate center axis = Box.segmentPoint (spatialCoordinate center) ends.exit.point 0 axis := by
  unfold Box.segmentPoint
  ring1

/-- The upper endpoint of the retained segment is the exact first forward exit. -/
private theorem finish (ends : RayEndpoints volume center direction) (axis : Fin 3) :
    ends.exit.point axis = Box.segmentPoint (spatialCoordinate center) ends.exit.point 1 axis := by
  unfold Box.segmentPoint
  ring1

end RayEndpoints

set_option genInjectivity false in
/-- The exact original sampled root on a ray with strict opposing endpoint readings.

The retained segment split and root are the existing finite tetrahedral
solver's data. The forward ray clock is the normalized root clock times
the original positive exit clock.
-/
public structure RayRoot (ends : RayEndpoints volume center direction) (proper : box.Proper) where
  /-- The original sampled reading is negative at the centre. -/
  centerNegative : ends.centerValue < 0
  /-- The original sampled reading is positive at this ray's actual endpoint on the box. -/
  exitPositive : 0 < ends.exitValue
  /-- The actual ordered split, retaining its original tetrahedral pieces. -/
  split : SegmentSplit partition (spatialCoordinate center) ends.exit.point (⟨0, 1, by decide +kernel⟩ : Interval)
  /-- The retained split is exactly the segment of the original endpoints. -/
  split_eq : split = ends.split proper
  /-- The original finite solver's actual sampled zero. -/
  root : SegmentZero volume split proper

namespace RayRoot

variable {ends : RayEndpoints volume center direction}

/-- With strict original endpoint signs the existing segment solver gives an exact forward root. -/
public def build (ends : RayEndpoints volume center direction) (proper : box.Proper)
    (faces : CheckedFaces partition) (negative : ends.centerValue < 0) (positive : 0 < ends.exitValue) :
    RayRoot ends proper :=
  let split := ends.split proper
  let start := ends.centerLocation.ofEqualCoordinates ends.start
  let finish := ends.exitLocation.ofEqualCoordinates ends.finish
  let saved := volume.segmentZeroFromReading split proper faces start finish ⟨ends.centerValue, ends.centerValue_eq⟩
    negative (ends.exitValue_eq ▸ positive)
  ⟨negative, positive, split, rfl, saved⟩

/-- Convert the normalized root clock back to the original forward ray clock. -/
@[expose] public def clock (saved : RayRoot ends proper) : Rational := ends.exit.clock * saved.root.clock

/-- The exact physical location of the original positive ray root. -/
public def location (saved : RayRoot ends proper) :
    Location partition (pointOnLine (spatialCoordinate center) direction saved.clock) :=
  saved.root.location.ofEqualCoordinates fun axis => by
    unfold Box.segmentPoint pointOnLine Box.RayExit.point clock
    ring1

/-- The exact original affine interpolant vanishes at the retained ray position. -/
public theorem zero (saved : RayRoot ends proper) : volume.affineValue saved.location = 0 := saved.root.zero

/-- The original sampled root is strictly ahead of the centre. -/
public theorem positive (saved : RayRoot ends proper) (faces : CheckedFaces partition) : 0 < saved.clock := by
  have nonnegative : 0 ≤ saved.root.clock := saved.root.clock_in_domain.1
  have unitPositive : 0 < saved.root.clock := ⟨nonnegative, fun backward => by
    have eq : saved.root.clock = 0 := Basic.le_antisymm _ _ backward nonnegative
    let atCenter : Location partition (spatialCoordinate center) :=
      saved.root.location.ofEqualCoordinates (fun axis =>
        (congrArg (fun unit => Box.segmentPoint (spatialCoordinate center) ends.exit.point unit axis) eq).trans
          (ends.start axis).symm)
    have same := volume.affineValue_agrees faces proper ends.centerLocation atCenter
    exact saved.centerNegative.ne (ends.centerValue_eq.trans (same.trans saved.root.zero))⟩
  exact Arithmetic.mul_pos_direct ends.exit.positive unitPositive

/-- The original sampled root lies strictly before the selected outer box face. -/
public theorem before_exit (saved : RayRoot ends proper) (faces : CheckedFaces partition) :
    saved.clock < ends.exit.clock := by
  have atMost : saved.root.clock ≤ 1 := saved.root.clock_in_domain.2
  have unitStrict : saved.root.clock < 1 := ⟨atMost, fun backward => by
    have eq : saved.root.clock = 1 := Basic.le_antisymm _ _ atMost backward
    let atExit : Location partition ends.exit.point := saved.root.location.ofEqualCoordinates (fun axis =>
      (congrArg (fun unit => Box.segmentPoint (spatialCoordinate center) ends.exit.point unit axis) eq).trans
        (ends.finish axis).symm)
    have same := volume.affineValue_agrees faces proper ends.exitLocation atExit
    exact saved.exitPositive.ne' (ends.exitValue_eq.trans (same.trans saved.root.zero))⟩
  exact (Arithmetic.mul_lt_mul_of_pos_left_direct ends.exit.positive unitStrict).trans_eq (mul_one _)

end RayRoot

set_option genInjectivity false in
/-- A checked exact ray root, or the precise original failure of the forward bracket. -/
public inductive RaySearch (volume : SectionVolume equation partition) (center : Vector3 Rational)
    (direction : Fin 3 → Rational) (proper : box.Proper) where
  /-- The original direction has all three coordinates equal to zero. -/
  | stationary (zero : ∀ axis, direction axis = 0)
  /-- The actual sampled centre is nonnegative. The endpoint observations are retained. -/
  | centerNonnegative (ends : RayEndpoints volume center direction) (nonnegative : 0 ≤ ends.centerValue)
  /-- The actual sampled centre is negative, but the same ray's exit reading is nonpositive. -/
  | exitNonpositive (ends : RayEndpoints volume center direction) (negative : ends.centerValue < 0)
      (nonpositive : ends.exitValue ≤ 0)
  /-- The original finite subdivided segment gives an exact original sampled zero. -/
  | found (ends : RayEndpoints volume center direction) (saved : RayRoot ends proper)

/-- Run the actual ray decision, evaluating the centre reading only on a moving branch. -/
private def inspectRayWith (proper : box.Proper) (faces : CheckedFaces partition)
    (interior : box.StrictContains (spatialCoordinate center))
    (start : Unit → CenterReading volume center) (direction : Fin 3 → Rational) :
    RaySearch volume center direction proper :=
  match box.inspectRayExit (spatialCoordinate center) direction interior with
  | .stationary zero => .stationary zero
  | .exited exit =>
    let ends := RayEndpoints.readFrom (start ()) proper exit
    if negative : ends.centerValue < 0 then
      if positive : 0 < ends.exitValue then .found ends (RayRoot.build ends proper faces negative positive)
      else .exitNonpositive ends negative (Arithmetic.le_of_not_gt_direct positive)
    else .centerNonnegative ends (Arithmetic.le_of_not_gt_direct negative)

/-- Inspect the ray using an already retained original centre reading. -/
public def inspectRayFrom (start : CenterReading volume center) (proper : box.Proper)
    (faces : CheckedFaces partition) (direction : Fin 3 → Rational) : RaySearch volume center direction proper :=
  inspectRayWith proper faces start.interior (fun _ => start) direction

/-- The actual ray search keeps its supplied centre location and sampled value wherever it reads endpoints. -/
@[expose] public def RaySearch.ReadsCenter (outcome : RaySearch volume center direction proper)
    (start : CenterReading volume center) : Prop :=
  match outcome with
  | .stationary _ => True
  | .centerNonnegative ends _ | .exitNonpositive ends _ _ | .found ends _ =>
    ends.centerLocation = start.location ∧ ends.centerValue = start.value

/-- The cached-centre entry records that exact original location and its sampled value. -/
public theorem inspectRayFrom_reads (start : CenterReading volume center) (proper : box.Proper)
    (faces : CheckedFaces partition) (direction : Fin 3 → Rational) :
    (inspectRayFrom start proper faces direction).ReadsCenter start := by
  unfold inspectRayFrom inspectRayWith
  split
  · exact True.intro
  · dsimp only
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- Inspect the original ray's strict sign bracket and run the existing sampled segment solver when it is present. -/
public def inspectRay (volume : SectionVolume equation partition) (proper : box.Proper)
    (faces : CheckedFaces partition) (center : Vector3 Rational) (direction : Fin 3 → Rational)
    (interior : box.StrictContains (spatialCoordinate center)) : RaySearch volume center direction proper :=
  inspectRayWith proper faces interior (fun _ => CenterReading.read volume proper interior) direction

/-- Supplying the ordinary centre reading gives exactly the ordinary ray search result. -/
public theorem inspectRayFrom_read (volume : SectionVolume equation partition) (proper : box.Proper)
    (faces : CheckedFaces partition) (center : Vector3 Rational) (direction : Fin 3 → Rational)
    (interior : box.StrictContains (spatialCoordinate center)) :
    inspectRayFrom (CenterReading.read volume proper interior) proper faces direction =
      inspectRay volume proper faces center direction interior := (rfl)

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.RadialCenter
