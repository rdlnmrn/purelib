module

import Purelib.Curves.Superelliptic.Branches.Polygon.Comparison
public import Purelib.Curves.Superelliptic.Branches.Holes.Separation
public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions
import Purelib.Curves.Superelliptic.Branches.Polygon.Directions
public import Purelib.Curves.Superelliptic.Branches.Polygon
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.List.Map
import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Power.Gaussian
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Whole parameter-segment separation from the retained affine boundary

The original boundary computes every affine hull and box-gap check. Its
positive common summary clips the sampling request before point production.
The same power polynomial and cap multiplier pass into the original sampling
and path constructors. Every successful original affine pair check then
excludes intersections of the corresponding complete parameter segments.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound denseLipschitzBound_pos)
open Purelib.RootIsolation
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Cyclic
open Framed (ChartDomains)

variable {capSquare : Purelib.Geometry.Rational.Box}

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare}

namespace ParameterSampling

/-- The retained sampling payment separates two readings whose affine gap and curve residuals meet that payment. -/
private theorem ne_of_affine_gap (sampling : ParameterSampling overlaps requested)
    (firstAffine lastAffine firstParameter lastParameter : Gaussian.Basic.Canonical) {gap : Fraction.Rational}
    (firstInside : (domains.val.bank.cell (faces.holes[hole.val]'hole.isLt).index).box.Contains firstAffine)
    (lastInside : (domains.val.bank.cell (faces.holes[hole.val]'hole.isLt).index).box.Contains lastAffine)
    (lower : gap ≤ Gaussian.Norm.Basic.normSq (firstAffine - lastAffine))
    (firstResidual : Gaussian.Norm.Basic.normSq (curve.polynomial.eval firstAffine - firstParameter ^ sheets) <
      2 * (sampling.lipschitz * (4 * sampling.accuracy) + sampling.accuracy))
    (lastResidual : Gaussian.Norm.Basic.normSq (curve.polynomial.eval lastAffine - lastParameter ^ sheets) <
      2 * (sampling.lipschitz * (4 * sampling.accuracy) + sampling.accuracy))
    (paid : (64 * sampling.lipschitz) * requested ≤ (neighborhoods.separation higher).margin * gap) :
    firstParameter ≠ lastParameter := by
  intro same
  have inverse := (Fraction.Order.Field.le_div_iff_pos (neighborhoods.separation higher).margin_pos).mp
    (domains.inverse_bound (faces.holes[hole.val]'hole.isLt).index
      firstInside lastInside)
  have firstError := firstResidual
  rewrite [same] at firstError
  have lastError := (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_lt lastResidual
  have values := (Gaussian.Norm.Bounds.normSq_sub_le_via
    (curve.polynomial.eval firstAffine) (lastParameter ^ sheets)
    (curve.polynomial.eval lastAffine)).trans_lt
      (Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Fraction.Rational) < 2)
        (Arithmetic.add_lt_add_direct firstError lastError))
  have scaled := inverse.trans_lt
    (Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Fraction.Rational) < 4) values)
  have target := Arithmetic.mul_le_mul_of_nonneg_left_direct lower
    (neighborhoods.separation higher).margin_pos.le
  have left : (neighborhoods.separation higher).margin * gap <
      16 * (2 * (sampling.lipschitz * (4 * sampling.accuracy) + sampling.accuracy)) :=
    target.trans_lt ((Fraction.Field.mul_comm _ _).trans_lt (scaled.trans_eq (by ring1)))
  have errorBudget := Arithmetic.mul_le_mul_of_nonneg_left_direct sampling.power_error_budget
    (by decide : (0 : Fraction.Rational) ≤ 16)
  have regroup : 16 * (16 * sampling.lipschitz * sampling.accuracy) =
      (64 * sampling.lipschitz) * (4 * sampling.accuracy) := by ring1
  have accuracy := Arithmetic.mul_le_mul_of_nonneg_left_direct sampling.accuracy_paid
    (Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le
      sampling.lipschitz_positive.le)
  exact ((left.trans_le (errorBudget.trans_eq regroup)).trans_le (accuracy.trans paid)).not_ge
    (Fraction.Order.Basic.le_refl _)

end ParameterSampling

namespace ParameterPath

namespace Segment

variable {path : ParameterPath overlaps requested}

/-- A paid affine gap excludes intersections of both complete original parameter segments.

Coincident parameter readings have the same displayed sheet power. The
actual curve residuals would then bound the polynomial-value difference.
The original branch inverse estimate and retained sampling accuracy
contradict the paid affine gap throughout the two unit intervals.
-/
theorem ne_of_affine_gap (first last : Segment path) {gap : Fraction.Rational}
    (lower : ∀ {firstTime lastTime : Fraction.Rational},
      0 ≤ firstTime ∧ firstTime ≤ 1 → 0 ≤ lastTime ∧ lastTime ≤ 1 →
        gap ≤ Gaussian.Norm.Basic.normSq (first.affinePoint firstTime - last.affinePoint lastTime))
    (paid : (64 * path.sampling.lipschitz) * requested ≤ (neighborhoods.separation higher).margin * gap)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) : first.point firstTime ≠ last.point lastTime := by
  exact path.sampling.ne_of_affine_gap _ _ _ _ (first.affine_inside firstUnit) (last.affine_inside lastUnit)
    (lower firstUnit lastUnit) (first.power_error_bound firstUnit) (last.power_error_bound lastUnit) paid

end Segment

namespace Polygon

variable {path : ParameterPath overlaps requested}

/-- A paid affine gap separates two complete joined parameter segments.

Both actual joined edges use their original affine readings and the same
retained power-error budget. The sampling payment therefore excludes a
coincident parameter reading throughout the two displayed unit intervals.
-/
theorem joined_ne_of_paid_gap (polygon : Polygon path)
    {first last : Segment path × ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
      (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    {gap firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (lower : gap ≤ Gaussian.Norm.Basic.normSq
      (Affine.line first.2.1.2 (first.2.2.2 - first.2.1.2) firstTime -
        Affine.line last.2.1.2 (last.2.2.2 - last.2.1.2) lastTime))
    (paid : (64 * path.sampling.lipschitz) * requested ≤ (neighborhoods.separation higher).margin * gap) :
    Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime :=
  path.sampling.ne_of_affine_gap _ _ _ _
    (polygon.joinedReadings_affine_inside firstMember firstUnit)
    (polygon.joinedReadings_affine_inside lastMember lastUnit) lower
    (polygon.joinedReadings_power_error_bound firstMember firstUnit)
    (polygon.joinedReadings_power_error_bound lastMember lastUnit) paid

end Polygon

/-- A complete affine pair bank and an original parameter path prepared against that bank's actual common gap.

The positive internal request stays below the original requested accuracy.
The original sampling plan and direction preparation are retained before
the actual seam-refined path is produced. Its payment concerns the same
boundary bank, margin and cap multiplier. All absent affine pair checks
remain available from that bank.
-/
@[expose] def Separation (overlaps : BranchOverlaps cycle start capSquare) (requested : Fraction.Rational) :=
  (bank : HoleBoundary.Separation boundary) ×
  (budget : {value : Fraction.Rational // 0 < value ∧ value ≤ requested}) ×
  (sampling : ParameterSampling overlaps budget.val) ×
  (directions : sampling.DirectionPreparation) ×
    {path : ParameterPath overlaps budget.val // path = directions.refineSeams.path ∧
      (64 * path.sampling.lipschitz) * budget.val ≤ (neighborhoods.separation higher).margin * bank.bound}

namespace Separation

/-- Read the same complete retained affine boundary-pair bank. -/
@[expose] def bank (prepared : Separation overlaps requested) : HoleBoundary.Separation boundary := prepared.1

/-- Read the actual positive request used by the retained path. -/
@[expose] def budget (prepared : Separation overlaps requested) : Fraction.Rational := prepared.2.1.val

/-- The original affine separation preparation computes a positive internal request. -/
theorem positive (prepared : Separation overlaps requested) : 0 < prepared.budget := prepared.2.1.property.1

/-- The same internal path request is no larger than the original requested accuracy. -/
theorem budget_le (prepared : Separation overlaps requested) : prepared.budget ≤ requested :=
  prepared.2.1.property.2

/-- Read the original sampling plan retained before direction and seam preparation. -/
@[expose] def sampling (prepared : Separation overlaps requested) : ParameterSampling overlaps prepared.budget :=
  prepared.2.2.1

/-- Read the same direction preparation consumed by the retained path constructor. -/
@[expose] def directions (prepared : Separation overlaps requested) : prepared.sampling.DirectionPreparation :=
  prepared.2.2.2.1

/-- Read the same original parameter path and all its retained caches. -/
@[expose] def path (prepared : Separation overlaps requested) : ParameterPath overlaps prepared.budget :=
  prepared.2.2.2.2.val

/-- The retained path is exactly the original direction preparation with its seams refined before production. -/
theorem path_eq (prepared : Separation overlaps requested) :
    prepared.path = prepared.directions.refineSeams.path := prepared.2.2.2.2.property.1

/-- The retained path pays its own cap multiplier against the same original boundary bank's squared gap. -/
theorem payment (prepared : Separation overlaps requested) :
    (64 * prepared.path.sampling.lipschitz) * prepared.budget ≤
      (neighborhoods.separation higher).margin * prepared.bank.bound := prepared.2.2.2.2.property.2

/-- An absent affine pair check leaves one original occurrence or a join of the retained affine endpoints.

The same bank classifies its original signed edges without a supplied
intersection witness. Scalar readbacks identify their source and target
with the actual retained path's zero and unit observations. Equality of
base occurrences retains both original packet rows and their sheet labels.
-/
theorem rows_of_pair_none (prepared : Separation overlaps requested) (first last : Fin cycle.edges.length)
    (absent : prepared.bank.pair (cycle.source first).position (cycle.source last).position = none) :
    (cycle.source first).position = (cycle.source last).position ∨
      prepared.path.last.affine first = prepared.path.first.affine last ∨
        prepared.path.last.affine last = prepared.path.first.affine first := by
  let path := prepared.path
  have sourceReading (index : Fin cycle.edges.length) :
      path.first.affine index = (boundary.occurrence (cycle.source index).position).key.1 :=
    (path.first.affine_eq index).trans
      ((congrArg (fun time : Fraction.Rational => (boundary.occurrence (cycle.source index).position).point time)
        path.first_time).trans
          (((boundary.occurrence (cycle.source index).position).point_eq 0).trans (Affine.line_zero _ _)))
  have targetReading (index : Fin cycle.edges.length) :
      path.last.affine index = (boundary.occurrence (cycle.source index).position).key.2 :=
    (path.last.affine_eq index).trans
      ((congrArg (fun time : Fraction.Rational => (boundary.occurrence (cycle.source index).position).point time)
        path.last_time).trans
          (((boundary.occurrence (cycle.source index).position).point_eq 1).trans (Affine.line_one _ _)))
  rcases prepared.bank.pair_none_classification (cycle.source first).position (cycle.source last).position absent with
    same | forward | backward
  · exact Or.inl same
  · exact Or.inr (Or.inl ((targetReading first).trans (forward.trans (sourceReading last).symm)))
  · exact Or.inr (Or.inr ((targetReading last).trans (backward.trans (sourceReading first).symm)))

/-- Every successful affine check excludes intersections of the corresponding complete parameter segments. -/
theorem segments_ne (prepared : Separation overlaps requested) (first last : Segment prepared.path)
    {certificate : Box.SeparationCertificate (prepared.bank.box (cycle.source first.1).position)
      (prepared.bank.box (cycle.source last.1).position)}
    (found : prepared.bank.pair (cycle.source first.1).position (cycle.source last.1).position = some certificate)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) : first.point firstTime ≠ last.point lastTime := by
  apply first.ne_of_affine_gap last (gap := prepared.bank.bound) _ prepared.payment firstUnit lastUnit
  intro firstTime lastTime firstUnit lastUnit
  have lower := prepared.bank.distance_lower (cycle.source first.1).position (cycle.source last.1).position
    found (first.parameter_inside firstUnit) (last.parameter_inside lastUnit)
  exact lower.trans_eq (congrArg Gaussian.Norm.Basic.normSq
    (congrArg₂ (fun first last => first - last) (first.affine_eq firstTime).symm (last.affine_eq lastTime).symm))

/-- Every successful retained affine pair check separates the corresponding complete joined parameter segments.

Joining retains both exact incoming affine readings. The same boundary
pair certificate supplies their common squared gap, and the original
sampling payment covers both joined parameter residuals.
-/
theorem joined_segments_ne (prepared : Separation overlaps requested) (polygon : Polygon prepared.path)
    {first last : Segment prepared.path × ((Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) ×
      (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    {certificate : Box.SeparationCertificate (prepared.bank.box (cycle.source first.1.1).position)
      (prepared.bank.box (cycle.source last.1.1).position)}
    (found : prepared.bank.pair (cycle.source first.1.1).position (cycle.source last.1.1).position = some certificate)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime := by
  have lower := prepared.bank.distance_lower (cycle.source first.1.1).position (cycle.source last.1.1).position
    found (first.1.parameter_inside firstUnit) (last.1.parameter_inside lastUnit)
  have firstAffine : Affine.line first.2.1.2 (first.2.2.2 - first.2.1.2) firstTime =
      (boundary.occurrence (cycle.source first.1.1).position).point (first.1.parameter firstTime) :=
    (congrArg (fun edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical =>
      Affine.line edge.1 (edge.2 - edge.1) firstTime) (polygon.joinedReadings_affine firstMember)).trans
        (first.1.affine_eq firstTime)
  have lastAffine : Affine.line last.2.1.2 (last.2.2.2 - last.2.1.2) lastTime =
      (boundary.occurrence (cycle.source last.1.1).position).point (last.1.parameter lastTime) :=
    (congrArg (fun edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical =>
      Affine.line edge.1 (edge.2 - edge.1) lastTime) (polygon.joinedReadings_affine lastMember)).trans
        (last.1.affine_eq lastTime)
  exact polygon.joined_ne_of_paid_gap firstMember lastMember firstUnit lastUnit
    (lower.trans_eq (congrArg Gaussian.Norm.Basic.normSq
      (congrArg₂ (fun first last => first - last) firstAffine.symm lastAffine.symm))) prepared.payment

/-- Intersecting complete joined segments belong to the same original packet row or to actual cyclic neighbors.

The original affine pair bank excludes separated hulls. Its complete
negative classification leaves a common occurrence or one directed base
join. Separated original sheets identify equal rows in the first case;
the retained predecessor and common-step payment force the actual cyclic
successor in either directed join case.
-/
theorem joined_rows_of_point_eq (prepared : Separation overlaps requested) (polygon : Polygon prepared.path)
    {first last : Segment prepared.path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (same : Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime =
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime) :
    first.1.1 = last.1.1 ∨ last.1.1 = overlaps.next first.1.1 ∨ first.1.1 = overlaps.next last.1.1 := by
  cases found : prepared.bank.pair (cycle.source first.1.1).position (cycle.source last.1.1).position with
  | some certificate =>
      exact False.elim (prepared.joined_segments_ne polygon firstMember lastMember found firstUnit lastUnit same)
  | none =>
      rcases prepared.bank.pair_none_classification (cycle.source first.1.1).position
        (cycle.source last.1.1).position found with samePosition | forward | backward
      · by_cases sameRow : first.1.1 = last.1.1
        · exact Or.inl sameRow
        · exact False.elim (polygon.joined_ne_of_same_occurrence firstMember lastMember samePosition sameRow
            firstUnit lastUnit same)
      · by_cases adjacent : last.1.1 = overlaps.next first.1.1
        · exact Or.inr (Or.inl adjacent)
        · exact False.elim (polygon.joined_ne_of_nonmatching_join prepared.directions prepared.path prepared.path_eq
            firstMember lastMember forward adjacent firstUnit lastUnit same)
      · by_cases adjacent : first.1.1 = overlaps.next last.1.1
        · exact Or.inr (Or.inr adjacent)
        · exact False.elim (polygon.joined_ne_of_nonmatching_join prepared.directions prepared.path prepared.path_eq
            lastMember firstMember backward adjacent lastUnit firstUnit same.symm)

/-- Ordered distinct same-row indices can meet only at their actual shared directed endpoint.

A strict index gap supplies an intervening original chord and excludes
intersection. The remaining consecutive indices identify the same cached
paired endpoint, whose direction payment forces the unit-to-zero meeting.
-/
private theorem joined_point_eq_ordered (prepared : Separation overlaps requested) (polygon : Polygon prepared.path)
    {first last : Segment prepared.path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (sameRow : first.1.1 = last.1.1) (firstPosition lastPosition : Fin prepared.path.chords.length)
    (firstSelected : first.1.2 = some firstPosition) (lastSelected : last.1.2 = some lastPosition)
    (ordered : firstPosition.val + 1 ≤ lastPosition.val)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (same : Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime =
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime) :
    first.1.Consecutive last.1 ∧ firstTime = 1 ∧ lastTime = 0 := by
  rcases Nat.lt_or_eq_of_le ordered with gap | adjacent
  · exact False.elim (polygon.joined_ne_of_index_gap prepared.directions prepared.path prepared.path_eq
      firstMember lastMember sameRow firstPosition lastPosition firstSelected lastSelected gap
      firstUnit lastUnit same)
  · have consecutive : first.1.Consecutive last.1 :=
      ⟨firstPosition, lastPosition, firstSelected, lastSelected, Or.inl ⟨sameRow, adjacent⟩⟩
    have times := (polygon.joinedReadings_point_eq_iff prepared.directions prepared.path prepared.path_eq
      firstMember lastMember (polygon.joinedReadings_consecutive firstMember lastMember consecutive)
      firstUnit lastUnit).mp same
    exact ⟨consecutive, times⟩

/-- Intersecting actual cyclic neighbor rows meet only at their retained final-to-initial chord endpoint.

Their original signed keys identify the common base vertex. The complete
intersection forces the original end-chord positions; their paired cache
readbacks then supply the unique unit-to-zero parameter meeting.
-/
private theorem joined_point_eq_neighbor (prepared : Separation overlaps requested) (polygon : Polygon prepared.path)
    {first last : Segment prepared.path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (nextRow : last.1.1 = overlaps.next first.1.1)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (same : Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime =
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime) :
    first.1.Consecutive last.1 ∧ firstTime = 1 ∧ lastTime = 0 := by
  have baseJoin := (overlaps.adjacent_key first.1.1).trans
    (congrArg (fun row => (boundary.occurrence (cycle.source row).position).key.1) nextRow.symm)
  obtain ⟨firstPosition, lastPosition, firstSelected, lastSelected, final, initial⟩ :=
    polygon.joined_join_positions_of_point_eq prepared.directions prepared.path prepared.path_eq
      firstMember lastMember baseJoin firstUnit lastUnit same
  have consecutive : first.1.Consecutive last.1 :=
    ⟨firstPosition, lastPosition, firstSelected, lastSelected, Or.inr ⟨nextRow, final, initial⟩⟩
  have times := (polygon.joinedReadings_point_eq_iff prepared.directions prepared.path prepared.path_eq
    firstMember lastMember (polygon.joinedReadings_consecutive firstMember lastMember consecutive)
    firstUnit lastUnit).mp same
  exact ⟨consecutive, times⟩

/-- Every intersection of actual complete joined segments is exactly a same-edge reading or a directed endpoint join.

The retained affine bank first identifies equal or actual neighboring
packet rows. Original bounded chord indices then exclude every nonneighbor
interval and identify both paired endpoint caches. The same computed
direction preparation gives injectivity and the unique unit-to-zero
meeting at each retained join, including one-chord rows and cyclic closure.
-/
theorem joined_point_eq_iff (prepared : Separation overlaps requested) (polygon : Polygon prepared.path)
    {first last : Segment prepared.path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime =
        Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime ↔
      (first.1 = last.1 ∧ firstTime = lastTime) ∨
        (first.1.Consecutive last.1 ∧ firstTime = 1 ∧ lastTime = 0) ∨
          (last.1.Consecutive first.1 ∧ firstTime = 0 ∧ lastTime = 1) := by
  constructor
  · intro same
    rcases prepared.joined_rows_of_point_eq polygon firstMember lastMember firstUnit lastUnit same with
      sameRow | nextRow | previousRow
    · obtain ⟨firstPosition, firstSelected⟩ := polygon.joinedReadings_position firstMember
      obtain ⟨lastPosition, lastSelected⟩ := polygon.joinedReadings_position lastMember
      rcases Nat.lt_trichotomy firstPosition.val lastPosition.val with before | identical | after
      · exact Or.inr (Or.inl (prepared.joined_point_eq_ordered polygon firstMember lastMember sameRow
          firstPosition lastPosition firstSelected lastSelected before firstUnit lastUnit same))
      · have labels : first.1 = last.1 := Prod.ext sameRow
          (firstSelected.trans ((congrArg Option.some (Fin.ext identical)).trans lastSelected.symm))
        have actual := polygon.joinedReadings_label_eq firstMember lastMember labels
        have edgeMember : (first.2.1.1, first.2.2.1) ∈ polygon.joinedParameterEdges := by
          rewrite [polygon.joinedParameterEdges_eq]
          exact List.Map.mem_map_of_mem firstMember
        have pointEq := same.trans
          (congrArg (fun reading =>
            Affine.line reading.2.1.1 (reading.2.2.1 - reading.2.1.1) lastTime) actual).symm
        exact Or.inl ⟨labels, (polygon.joined_parameter_injective prepared.directions prepared.path
          prepared.path_eq edgeMember) pointEq⟩
      · have reversed := prepared.joined_point_eq_ordered polygon lastMember firstMember sameRow.symm
          lastPosition firstPosition lastSelected firstSelected after lastUnit firstUnit same.symm
        exact Or.inr (Or.inr ⟨reversed.1, reversed.2.2, reversed.2.1⟩)
    · exact Or.inr (Or.inl (prepared.joined_point_eq_neighbor polygon firstMember lastMember
        nextRow firstUnit lastUnit same))
    · have reversed := prepared.joined_point_eq_neighbor polygon lastMember firstMember
        previousRow lastUnit firstUnit same.symm
      exact Or.inr (Or.inr ⟨reversed.1, reversed.2.2, reversed.2.1⟩)
  · intro identified
    rcases identified with ⟨labels, rfl⟩ | ⟨consecutive, rfl, rfl⟩ | ⟨consecutive, rfl, rfl⟩
    · exact congrArg (fun reading =>
        Affine.line reading.2.1.1 (reading.2.2.1 - reading.2.1.1) firstTime)
        (polygon.joinedReadings_label_eq firstMember lastMember labels)
    · rewrite [Affine.Segment.line_segment_one, Affine.Segment.line_segment_zero]
      exact congrArg Prod.fst (polygon.joinedReadings_consecutive firstMember lastMember consecutive)
    · rewrite [Affine.Segment.line_segment_zero, Affine.Segment.line_segment_one]
      exact (congrArg Prod.fst (polygon.joinedReadings_consecutive lastMember firstMember consecutive)).symm

/-- The original computed separation preparation proves embeddedness of its same actual cached joined polygon. -/
theorem embedded (prepared : Separation overlaps requested) (polygon : Polygon prepared.path) : polygon.Embedded := by
  refine ⟨polygon.joinedSegments_nodup, ?_⟩
  intro first last firstMember lastMember firstTime lastTime firstUnit lastUnit
  exact prepared.joined_point_eq_iff polygon firstMember lastMember firstUnit lastUnit

/-- A positive retained cap multiplier gives a positive whole-segment request denominator. -/
private theorem denominator_positive {lipschitz : Fraction.Rational} (positive : 0 < lipschitz) :
    0 < 64 * lipschitz :=
  Arithmetic.mul_pos_direct (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)) positive

/-- The original affine bank, positive internal budget and sampling plan before any direction or path production.

The same scalar payment concerns the stored bank and sampling multiplier.
The exact tuple retains those original values, so further finite depth
requests can be paid before constructing their common path.
-/
@[expose] def SamplingPreparation (overlaps : BranchOverlaps cycle start capSquare) (requested : Fraction.Rational) :=
  (bank : HoleBoundary.Separation boundary) ×
  (budget : {value : Fraction.Rational // 0 < value ∧ value ≤ requested}) ×
  {sampling : ParameterSampling overlaps budget.val //
    (64 * sampling.lipschitz) * budget.val ≤ (neighborhoods.separation higher).margin * bank.bound}

namespace SamplingPreparation

/-- Read the complete original affine pair bank prepared before sampling. -/
@[expose] def bank (prepared : SamplingPreparation overlaps requested) : HoleBoundary.Separation boundary := prepared.1

/-- Read the original positive clipped request. -/
@[expose] def budget (prepared : SamplingPreparation overlaps requested) : Fraction.Rational := prepared.2.1.val

/-- The retained clipped request is positive. -/
theorem positive (prepared : SamplingPreparation overlaps requested) : 0 < prepared.budget :=
  prepared.2.1.property.1

/-- The retained clipped request meets the original requested accuracy. -/
theorem budget_le (prepared : SamplingPreparation overlaps requested) : prepared.budget ≤ requested :=
  prepared.2.1.property.2

/-- Read the original sampling plan without constructing a direction bank or path. -/
@[expose] def sampling (prepared : SamplingPreparation overlaps requested) :
    ParameterSampling overlaps prepared.budget := prepared.2.2.val

/-- The same stored multiplier pays the original affine bank's fixed distance floor. -/
theorem payment (prepared : SamplingPreparation overlaps requested) :
    (64 * prepared.sampling.lipschitz) * prepared.budget ≤
      (neighborhoods.separation higher).margin * prepared.bank.bound := prepared.2.2.property

end SamplingPreparation

/-- Prepare the original affine bank, clipped request and sampling plan before producing a path.

One power polynomial and cap multiplier determine the internal request.
The original sampling constructor consumes those exact cached values and
retains the scalar payment against the same original affine pair bank.
-/
def prepareSampling (boundary : exteriors.HoleBoundary neighbors hole)
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {cycle : lifted.Cycle base} {start : Nat} (overlaps : BranchOverlaps cycle start capSquare)
    (requested : Fraction.Rational) (positive : 0 < requested) : SamplingPreparation overlaps requested := by
  let bank := HoleBoundary.Separation.ofBoundary boundary
  let polynomial := Power.Gaussian.rootPolynomial 0 ⟨sheets, overlaps.cap.neighborhoods.sheetsPositive⟩
  let lipschitz := denseLipschitzBound polynomial overlaps.cap.box
  have lipschitzPositive : 0 < lipschitz := denseLipschitzBound_pos _ _
  let margin := (overlaps.cap.neighborhoods.separation higher).margin
  have marginEq : margin = (neighborhoods.separation higher).margin :=
    congrArg (fun family : Neighborhoods curve => (family.separation higher).margin) overlaps.cap.neighborhoods_eq
  let budget := min requested (margin * bank.bound / (64 * lipschitz))
  have budgetPositive : 0 < budget := Fraction.Order.Basic.lt_min positive
    (Fraction.Order.Field.div_pos_direct
      (Arithmetic.mul_pos_direct (overlaps.cap.neighborhoods.separation higher).margin_pos bank.positive)
      (denominator_positive lipschitzPositive))
  let sampling := ParameterSampling.ofPowerBound overlaps ⟨polynomial, rfl⟩ ⟨lipschitz, rfl⟩ budget budgetPositive
  have multiplier : sampling.lipschitz = lipschitz :=
    ParameterSampling.ofPowerBound_lipschitz overlaps _ _ budget budgetPositive
  have paid := (Fraction.Order.Field.le_div_iff_pos (denominator_positive lipschitzPositive)).mp
    (Fraction.Order.Basic.min_le_right requested (margin * bank.bound / (64 * lipschitz)))
  refine ⟨bank, ⟨budget, budgetPositive, Fraction.Order.Basic.min_le_left _ _⟩, sampling, ?_⟩
  exact ((congrArg (fun value => (64 * value) * budget) multiplier).trans (Fraction.Field.mul_comm _ _)).trans_le
    (paid.trans_eq (congrArg (fun value => value * bank.bound) marginEq))

/-- Retain the supplied direction caches and their original seam-refined path.

The optional path defaults to the original refinement. A stored path with
its exact defining identity is reused directly. Only the enclosing tuple
is exposed, preserving its budget, sampling and original path ownership.
-/
@[expose] def ofDirections (overlaps : BranchOverlaps cycle start capSquare)
    (prepared : SamplingPreparation overlaps requested) (directions : prepared.sampling.DirectionPreparation)
    (retained : {path : ParameterPath overlaps prepared.budget // path = directions.refineSeams.path} :=
      ⟨directions.refineSeams.path, rfl⟩) : Separation overlaps requested :=
  ⟨prepared.bank, prepared.2.1, prepared.sampling, directions, retained.val, retained.property,
    (congrArg (fun value => (64 * value) * prepared.budget)
      ((congrArg (fun path : ParameterPath overlaps prepared.budget => path.sampling.lipschitz)
        retained.property).trans directions.refineSeams.path_lipschitz)).trans_le prepared.payment⟩

/-- Construct the original affine separation preparation and its single retained path.

The original sampling stage precedes direction and seam refinement. The
same cached bank, polynomial, multiplier and clipped request pass through
both constructors before the original path is materialized once.
-/
def ofOverlaps (boundary : exteriors.HoleBoundary neighbors hole)
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {cycle : lifted.Cycle base} {start : Nat} (overlaps : BranchOverlaps cycle start capSquare)
    (requested : Fraction.Rational) (positive : 0 < requested) : Separation overlaps requested :=
  let prepared := prepareSampling boundary overlaps requested positive
  ofDirections overlaps prepared prepared.sampling.prepareDirections

end Separation

namespace Polygon

/-- Compute one stored direction at each corner of the original prepared joined polygon.

The same paired cache supplies the incoming and outgoing occurrences.
Its cyclic endpoint law and the original prepared intersection theorem
certify both positive projections, including the final-to-first corner.
The cache and its count are retained outside the entry-producing function.
-/
def cornerDirections (prepared : Separation overlaps requested) (polygon : Polygon prepared.path) :
    polygon.CornerDirections := by
  let entries := polygon.joinedReadings
  let count := entries.length
  have positive : 0 < count := polygon.joinedReadings_pos
  refine DependentVector.ofFn ?_
  intro index
  let previous := Predecessor.cyclicPredecessor positive index
  let incoming := entries[previous.val]'previous.isLt
  let outgoing := entries[index.val]'index.isLt
  have joined : incoming.2.2 = outgoing.2.1 := by
    have closed := polygon.joined_closed.cyclic_get positive previous
    rewrite [Successor.successor_predecessor] at closed
    exact closed
  have incomingMember : incoming ∈ polygon.joinedReadings := List.getElem_mem previous.isLt
  have outgoingMember : outgoing ∈ polygon.joinedReadings := List.getElem_mem index.isLt
  apply Affine.Segment.forwardDirection incoming.2.1.1 outgoing.2.1.1 outgoing.2.2.1
  intro firstTime lastTime firstUnit lastUnit same
  have original : Affine.line incoming.2.1.1 (incoming.2.2.1 - incoming.2.1.1) firstTime =
      Affine.line outgoing.2.1.1 (outgoing.2.2.1 - outgoing.2.1.1) lastTime :=
    (congrArg (fun point => Affine.line incoming.2.1.1 (point - incoming.2.1.1) firstTime)
      (congrArg Prod.fst joined)).trans same
  exact (polygon.joinedReadings_point_eq_iff prepared.directions prepared.path prepared.path_eq
    incomingMember outgoingMember joined firstUnit lastUnit).mp original

/-- Construct one original cached joined polygon with its computed complete embeddedness guarantee.

The retained separation preparation supplies the same actual path and all
direction payments. One original polygon builder materializes its cached
observations; the complete intersection theorem certifies those exact data.
-/
def ofSeparation (prepared : Separation overlaps requested) :
    {polygon : Polygon prepared.path // polygon.Embedded} :=
  let polygon := ofPath prepared.path
  ⟨polygon, prepared.embedded polygon⟩

end Polygon

end ParameterPath

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
