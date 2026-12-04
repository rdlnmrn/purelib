module

public import Purelib.Geometry.Surfaces.Implicit.Segment.Residual
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Segment.Projection
public import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-!
# Comparison of two original near-zero observations

The checked segment uses the original endpoints and one retained
evaluation. A successful residual test retains the actual ordered
subdivision and its computed three coordinate rates.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (SegmentSplit)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open SecantRanges (SegmentResidual)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {first last : Fin 3 → Rational} {volume : SectionVolume equation partition}

namespace FiberLocation

/-- The exact original barycentric readback puts a located observation in the original root box. -/
public theorem insideBox (located : FiberLocation volume first) : box.Contains first := by
  let child := partition.leaves.get located.leaf
  apply (partition.leaf_refines (List.getElem_mem located.leaf.isLt)).contains
  intro axis
  have inside := child.tetrahedron_contains located.tetrahedron.index located.tetrahedron.barycentric axis
  exact located.tetrahedron.readback_coordinate axis ▸ inside

/-- Change the spatial presentation while keeping the original occurrence, weights and crossing. -/
@[expose] public def ofEqualCoordinates {other : Fin 3 → Rational} (located : FiberLocation volume first)
    (same : ∀ axis, first axis = other axis) : FiberLocation volume other :=
  ⟨located.leaf, ⟨located.tetrahedron.index, located.tetrahedron.barycentric,
    located.tetrahedron.readback.trans (Vector3.ext (same 0) (same 1) (same 2))⟩, located.crossing⟩

/-- Changing only the spatial presentation preserves the original sampled root coordinate. -/
public theorem ofEqualCoordinates_lowerSample {other : Fin 3 → Rational} (located : FiberLocation volume first)
    (same : ∀ axis, first axis = other axis) (depth : Nat) (axis : Fin 3) :
    (located.ofEqualCoordinates same).lowerSample depth axis = located.lowerSample depth axis := by
  rw [lowerSample_eq, lowerSample_eq]
  rfl

/-- Coordinatewise readback keeps the original projected coordinate. -/
private theorem ofEqualCoordinates_projectedCoordinate {other : Fin 3 → Rational}
    (located : FiberLocation volume first) (same : ∀ axis, first axis = other axis) (axis : Fin 3) :
    (located.ofEqualCoordinates same).projectedCoordinate axis = located.projectedCoordinate axis := by
  let changed := located.ofEqualCoordinates same
  have point : changed.linearPoint = located.linearPoint :=
    changed.linearPoint_eq.trans located.linearPoint_eq.symm
  exact congrArg (fun read => read.val.affine
    ((partition.leaves.get located.leaf).tetrahedronCoordinate located.tetrahedron.index axis)) point

end FiberLocation

set_option genInjectivity false in
/-- The exact segment comparison of the two original admitted observations. -/
public structure ObservationComparison (clearance : volume.Clearance) (saved : SecantRanges equation box)
    (firstValue : { value : Rational // value = equation.eval first })
    (left : FiberLocation volume first) (right : FiberLocation volume last) where
  /-- The retained computation of the original whole-segment residual allowance. -/
  residual : SegmentResidual saved first last firstValue
  /-- Every original segment point is within the prepared partition's clearance. -/
  covered : residual.bound < clearance.margin
  /-- The exact ordered split of the original unit-clock segment. -/
  split : SegmentSplit partition first last (⟨0, 1, by decide⟩ : Interval)
  /-- The actual computed projection rates in the original three coordinate slots. -/
  rates : VectorData Rational 3
  /-- Each cached coordinate rate uses the same retained original split and residual. -/
  rates_eq : ∀ axis, rates.get axis = volume.segmentProjectionRate split residual.bound axis
  /-- The original endpoint projections differ within the retained rate in each coordinate. -/
  distance : ∀ axis,
    Fraction.abs (left.projectedCoordinate axis - right.projectedCoordinate axis) ≤ rates.get axis

/-- A covered observation comparison spends the global projection rate times its original coordinate gap.

The given bound on the original residual pays each piece of the same
retained segment. Per-coordinate differences at the actual two
projections use that checked segment's common bound.
-/
public theorem ObservationComparison.distance_le_gap {clearance : volume.Clearance}
    {saved : SecantRanges equation box} {firstValue : {value : Rational // value = equation.eval first}}
    {left : FiberLocation volume first} {right : FiberLocation volume last}
    (comparison : ObservationComparison clearance saved firstValue left right)
    (resolved : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper)
    (halfPaid : comparison.residual.bound ≤ clearance.margin / 2)
    (gap : Rational) (gapNonnegative : 0 ≤ gap)
    (close : ∀ axis, Fraction.abs (last axis - first axis) ≤ gap) (axis : Fin 3) :
    Fraction.abs (left.projectedCoordinate axis - right.projectedCoordinate axis) ≤
      volume.projectionGapRate clearance axis * gap :=
  (comparison.distance axis).trans ((comparison.rates_eq axis).trans_le
    (volume.segmentProjectionRate_le_gapRate_mul resolved proper clearance comparison.split
      comparison.residual.bound halfPaid gap gapNonnegative close axis))

set_option genInjectivity false in
/-- The residual test either covers the original request or records its unmet clearance. -/
public inductive ObservationComparisonOutcome (clearance : volume.Clearance) (saved : SecantRanges equation box)
    (firstValue : { value : Rational // value = equation.eval first })
    (left : FiberLocation volume first) (right : FiberLocation volume last) where
  /-- The computed whole-segment allowance did not fit the retained clearance. -/
  | uncovered (attempt : SegmentResidual saved first last firstValue)
      (unresolved : ¬ attempt.bound < clearance.margin)
  /-- The exact original segment and its coordinate rate bounds are retained. -/
  | certified (comparison : ObservationComparison clearance saved firstValue left right)

/-- Compare two original admitted observations using their already computed and paid whole-segment bound. -/
public def ObservationComparison.ofResidual
    (resolved : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (clearance : volume.Clearance)
    (faces : Box.Partition.Tetrahedra.CheckedFaces partition) {saved : SecantRanges equation box}
    {firstValue : { value : Rational // value = equation.eval first }}
    (left : FiberLocation volume first) (right : FiberLocation volume last)
    (residual : SegmentResidual saved first last firstValue) (covered : residual.bound < clearance.margin) :
    ObservationComparison clearance saved firstValue left right := by
  let clock : Interval := ⟨0, 1, by decide⟩
  have positive : clock.lower < clock.upper := by decide
  have within : 0 ≤ clock.lower ∧ clock.upper ≤ 1 := ⟨Basic.le_refl _, Basic.le_refl _⟩
  let split := partition.splitSegment proper first last left.insideBox right.insideBox clock positive within
  let entries := fun axis => volume.segmentProjectionRate split residual.bound axis
  let rates := vectorOfFn entries
  have rates_eq (axis : Fin 3) : rates.get axis = volume.segmentProjectionRate split residual.bound axis :=
    vectorOfFn_apply entries axis
  have firstRead (axis : Fin 3) : first axis = Box.segmentPoint first last clock.lower axis := by
    change first axis = first axis + (last axis - first axis) * 0
    ring1
  have lastRead (axis : Fin 3) : last axis = Box.segmentPoint first last clock.upper axis := by
    change last axis = first axis + (last axis - first axis) * 1
    ring1
  let start := left.ofEqualCoordinates firstRead
  let finish := right.ofEqualCoordinates lastRead
  have width : clock.width = 1 := by decide
  refine ⟨residual, covered, split, rates, rates_eq, fun axis => ?_⟩
  have paid := volume.segment_projectedCoordinate_distance resolved proper clearance faces split
    left.insideBox right.insideBox within residual.bound covered
    (fun time inside => residual.covers time inside.1 inside.2) start finish axis
  change Fraction.abs (start.projectedCoordinate axis - finish.projectedCoordinate axis) ≤ _ at paid
  rw [left.ofEqualCoordinates_projectedCoordinate firstRead axis,
    right.ofEqualCoordinates_projectedCoordinate lastRead axis, width, one_mul, ← rates_eq axis] at paid
  exact paid

/-- The comparison retains exactly the supplied residual allowance. -/
public theorem ObservationComparison.ofResidual_residual
    (resolved : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (clearance : volume.Clearance)
    (faces : Box.Partition.Tetrahedra.CheckedFaces partition) {saved : SecantRanges equation box}
    {firstValue : { value : Rational // value = equation.eval first }}
    (left : FiberLocation volume first) (right : FiberLocation volume last)
    (residual : SegmentResidual saved first last firstValue) (covered : residual.bound < clearance.margin) :
    (ofResidual resolved proper clearance faces left right residual covered).residual = residual :=
  (rfl)

/-- Compare two actual admitted observations using the cached first value and root-box secant bounds.

The residual check is performed once. A covered request materializes the
original clipped pieces and their three rates, using the caller's two
original locations for the final coordinate comparison.
-/
public def compareObservations (volume : SectionVolume equation partition)
    (resolved : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (clearance : volume.Clearance)
    (faces : Box.Partition.Tetrahedra.CheckedFaces partition) (saved : SecantRanges equation box)
    (firstValue : { value : Rational // value = equation.eval first })
    (left : FiberLocation volume first) (right : FiberLocation volume last) :
    ObservationComparisonOutcome clearance saved firstValue left right := by
  let residual := saved.segmentResidual left.insideBox right.insideBox firstValue
  if covered : residual.bound < clearance.margin then
    exact .certified (ObservationComparison.ofResidual resolved proper clearance faces left right residual covered)
  else
    exact .uncovered residual covered

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
