module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Interpolant.Cover
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopySegmentBounds
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Variation
import Purelib.Tactic.Ring

/-! # A common original graph fiber throughout a sampled homotopy -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (SegmentSplit)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (CheckedFaces Location)
open Purelib.Geometry.Surfaces.Implicit.SectionVolume (SegmentSlopes)
open Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy
open Purelib.Polynomial.Multivariate (Sparse)

variable {outer chart : Box} {equation : Sparse Rational 3} {normal : Fin 3}
  {patch : Patch equation chart normal} {base : Point Rational} {inside : patch.Contains base}
  {initial terminal : outer.Partition} {proper : outer.Proper}
  {source : SectionVolume equation initial} {target : SectionVolume equation terminal}
  {start : patch.WallSplit initial base inside} {finish : patch.WallSplit terminal base inside}
  {shared : SegmentSplit.Common start finish} {time : Rational}

/-- The initial exact original split sample lies on its negative wall. -/
private theorem lowerClock_lt_zero {partition : outer.Partition} (volume : SectionVolume equation partition)
    (walk : patch.WallSplit partition base inside) (proper : outer.Proper)
    (paid : affineAllowance equation partition < patch.wallMargin false) :
    volume.affineValue (walk.locateClock proper affineClock.lower ⟨Basic.le_refl _, affineClock.valid⟩) < 0 := by
  let read := walk.locateClock proper affineClock.lower ⟨Basic.le_refl _, affineClock.valid⟩
  let wall : Location partition (patch.wallPoint base inside false) :=
    read.ofEqualCoordinates (fun axis => by unfold Box.segmentPoint; ring1)
  exact patch.affine_negative volume base inside wall paid

/-- The final exact original split sample lies on its positive wall. -/
private theorem upperClock_pos {partition : outer.Partition} (volume : SectionVolume equation partition)
    (walk : patch.WallSplit partition base inside) (proper : outer.Proper)
    (paid : affineAllowance equation partition < patch.wallMargin true) :
    0 < volume.affineValue (walk.locateClock proper affineClock.upper ⟨affineClock.valid, Basic.le_refl _⟩) := by
  let read := walk.locateClock proper affineClock.upper ⟨affineClock.valid, Basic.le_refl _⟩
  let wall : Location partition (patch.wallPoint base inside true) :=
    read.ofEqualCoordinates (fun axis => by unfold Box.segmentPoint; ring1)
  exact patch.affine_positive volume base inside wall paid

/-- Build the exact sampled homotopy root on the original chart fiber.

Both original wall checks serve every blend time and the caller retains
the same common split. The output keeps the original containing
tetrahedron in each of the two independent samplings.
-/
public def blendRoot (common : SegmentSplit.Common start finish)
    (sourceFaces : CheckedFaces initial) (targetFaces : CheckedFaces terminal)
    (sourcePaid : ∀ positive, affineAllowance equation initial < patch.wallMargin positive)
    (targetPaid : ∀ positive, affineAllowance equation terminal < patch.wallMargin positive)
    (time : Rational) (insideTime : 0 ≤ time ∧ time ≤ 1) : SegmentRoot source target common proper time :=
  segmentRootOfWalls common sourceFaces targetFaces time insideTime
    (lowerClock_lt_zero source start proper (sourcePaid false))
    (lowerClock_lt_zero target finish proper (targetPaid false))
    (upperClock_pos source start proper (sourcePaid true)).le
    (upperClock_pos target finish proper (targetPaid true)).le

/-- The actual ambient point of a sampled homotopy root on the signed chart fiber. -/
public abbrev blendPoint (root : SegmentRoot source target shared proper time) : Fin 3 → Rational :=
  Box.segmentPoint (patch.wallPoint base inside false) (patch.wallPoint base inside true) root.clock

/-- The retained homotopy root stays in its original checked chart. -/
public theorem blendPoint_inside (root : SegmentRoot source target shared proper time) :
    chart.Contains (blendPoint root) :=
  patch.wallSegment_inside base inside (clockInDomain shared root.occurrence root.inside)

/-- The homotopy root has exactly the original transverse tag. -/
public theorem blendPoint_project (root : SegmentRoot source target shared proper time) :
    patch.project (blendPoint root) = base :=
  patch.wallSegment_project base inside root.clock

/-- Positive slopes and checked face ties recover every exact blend zero over the same transverse tag. -/
public theorem blendPoint_covers (root : SegmentRoot source target shared proper time)
    (sourceSlopes : SegmentSlopes source start proper) (targetSlopes : SegmentSlopes target finish proper)
    (sourceFaces : CheckedFaces initial) (targetFaces : CheckedFaces terminal)
    (sourcePositive : ∀ occurrence, 0 < sourceSlopes.get occurrence)
    (targetPositive : ∀ occurrence, 0 < targetSlopes.get occurrence)
    (insideTime : 0 ≤ time ∧ time ≤ 1) {query : Fin 3 → Rational}
    (inChart : chart.Contains query) (sameTag : patch.project query = base)
    (sourceLocation : Location initial query) (targetLocation : Location terminal query)
    (zero : value (source.affineValue sourceLocation) (target.affineValue targetLocation) time = 0) :
    ∀ axis, blendPoint root axis = query axis := by
  let clock := patch.wallClock base inside query inChart sameTag
  let a := sourceLocation.ofEqualCoordinates (fun axis => (clock.property.2 axis).symm)
  let b := targetLocation.ofEqualCoordinates (fun axis => (clock.property.2 axis).symm)
  have atClock : segmentValue source target start finish proper time clock.val clock.property.1 = 0 := by
    rw [segmentValue_eq source target start finish proper time clock.val clock.property.1,
      source.affineValue_agrees sourceFaces proper _ a, target.affineValue_agrees targetFaces proper _ b]
    exact zero
  have same := root.unique sourceSlopes targetSlopes sourceFaces targetFaces sourcePositive
    targetPositive insideTime clock.property.1 atClock
  intro axis
  change Box.segmentPoint (patch.wallPoint base inside false) (patch.wallPoint base inside true) root.clock axis =
    query axis
  rw [← same]
  exact clock.property.2 axis

/-- A sampled homotopy point is close to the original smooth reading at the same chart tag.

The error uses the actual two original Taylor allowances and the same
nonnegative time weights as the sampled blend. The chart supplies its
original secant margin and the requested smooth bracket depth.
-/
public theorem blendPoint_liftAt_gap (root : SegmentRoot source target shared proper time)
    (sourceFaces : CheckedFaces initial) (targetFaces : CheckedFaces terminal)
    (insideTime : 0 ≤ time ∧ time ≤ 1) (depth : Nat) (axis : Fin 3) :
    ratAbs (patch.liftAt base inside depth axis - blendPoint root axis) ≤
      patch.liftAtAllowance
        ((1 - time) * FaceValueRange.remainderBound equation (initial.leaves.get root.initialLocation.1) +
          time * FaceValueRange.remainderBound equation (terminal.leaves.get root.terminalLocation.1)) depth axis := by
  have inChart := blendPoint_inside root
  have paid := patch.liftAtAllowance_covers inChart
    (root.polynomial_residual_le sourceFaces targetFaces insideTime) depth axis
  have same := patch.liftAt_eq_of_tag_eq (blendPoint_project root) (patch.project_inside inChart) inside depth axis
  rw [same] at paid
  exact paid

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
