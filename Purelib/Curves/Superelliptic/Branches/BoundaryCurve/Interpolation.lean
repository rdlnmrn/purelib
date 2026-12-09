module

public import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions
import Purelib.Curves.Superelliptic.Branches.Polygon.Interpolation
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Tactic.Ring

/-!
# Interpolation tubes for the original saved boundary programs

Each retained preparation supplies its own original packet reading.
Independent later samples remain close to that occurrence's rational
joined point. A paid original nonneighbor clearance separates the complete
same-parameter segments joining those two displayed readings.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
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
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace ParameterPath.Polygon.BoundaryCurve

/-- A scalar time equality transports the supplied original packet reading through the joined interpolation bound. -/
private theorem interpolation_of_time {sampling : ParameterSampling overlaps requested}
    (directions : sampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = directions.refineSeams.path) (polygon : Polygon path)
    (coefficient : Fraction.Rational) (bounded : ∀ index, directions.coefficient index ≤ coefficient)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) {position : Fin path.chords.length}
    (positionEq : entry.1.2 = some position) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1)
    {readingTime : Fraction.Rational} {inside : 0 ≤ readingTime ∧ readingTime ≤ 1}
    (readings : overlaps.At readingTime inside)
    (timeEq : readingTime = (path.chords[position.val]'position.isLt).parameter time)
    {readingStage : Nat} (later : path.sampling.stage ≤ readingStage) :
    Gaussian.Norm.Basic.normSq
      (Affine.line entry.2.1.1 (entry.2.2.1 - entry.2.1.1) time -
        (readings.overlap entry.1.1).input.sample readingStage) ≤
      (8 * coefficient + 2) * (quarterRadius 1 path.sampling.depth) ^ 2 := by
  cases timeEq
  exact Polygon.joinedReadings_interpolation_error_bound directions path pathEq polygon
    coefficient bounded member positionEq unit readings later

/-- Two strict endpoint displacement bounds keep their original segment in the same reference ball. -/
private theorem strip_close (source target reference : Canonical) {tolerance time : Fraction.Rational}
    (sourceClose : Gaussian.Norm.Basic.normSq (source - reference) < tolerance)
    (targetClose : Gaussian.Norm.Basic.normSq (target - reference) < tolerance)
    (unit : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq (Affine.line source (target - source) time - reference) < tolerance := by
  have same : Affine.line source (target - source) time - reference =
      Affine.line (source - reference) ((target - reference) - (source - reference)) time := by
    unfold Affine.line
    ring1
  exact (congrArg Gaussian.Norm.Basic.normSq same).trans_lt
    (Affine.Segment.normSq_line_lt_of_endpoint_bounds _ _ sourceClose targetClose unit)

public section

namespace Preparation

/-- Every later sample of the saved original input has the retained fourth-order joined interpolation bound.

The bound concerns this preparation's stored cofinal input samples.
Its existing `parameter` comparison identifies the original named program
`readings.samples.value.name` with the cap coordinate's named y program.
The cofinal input tail has its own sample readbacks; no literal equality
with the cap coordinate's independently prepared output is asserted.
-/
theorem interpolation_error_bound {sampling : ParameterSampling overlaps requested}
    (directions : sampling.DirectionPreparation) {path : ParameterPath overlaps requested}
    (pathEq : path = directions.refineSeams.path) {polygon : Polygon path}
    {index : Fin polygon.joinedReadings.length} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (prepared : Preparation polygon index time unit)
    (coefficient : Fraction.Rational) (bounded : ∀ row, directions.coefficient row ≤ coefficient)
    {readingStage : Nat} (later : path.sampling.stage ≤ readingStage) :
    Gaussian.Norm.Basic.normSq
      (Affine.line (polygon.joinedReadings[index.val]'index.isLt).2.1.1
          ((polygon.joinedReadings[index.val]'index.isLt).2.2.1 -
            (polygon.joinedReadings[index.val]'index.isLt).2.1.1) time -
        (prepared.readings.overlap (row polygon index)).input.sample readingStage) ≤
      (8 * coefficient + 2) * (quarterRadius 1 path.sampling.depth) ^ 2 := by
  have selected : (polygon.joinedReadings[index.val]'index.isLt).1.2 = some (position polygon index) :=
    (congrArg Prod.snd (segment_eq polygon index)).symm.trans (position_eq polygon index)
  have timeEq : BoundaryCurve.parameter polygon index time =
      (path.chords[(position polygon index).val]'(position polygon index).isLt).parameter time := by
    have same := parameter_segment polygon index time
    unfold Segment.parameter at same
    rewrite [position_eq polygon index] at same
    exact same
  have boundedInput := interpolation_of_time directions path pathEq polygon coefficient bounded
    (List.getElem_mem index.isLt) selected unit prepared.readings timeEq later
  have sameRow := congrArg (fun originalRow : Fin cycle.edges.length => Gaussian.Norm.Basic.normSq
    (Affine.line (polygon.joinedReadings[index.val]'index.isLt).2.1.1
        ((polygon.joinedReadings[index.val]'index.isLt).2.2.1 -
          (polygon.joinedReadings[index.val]'index.isLt).2.1.1) time -
      (prepared.readings.overlap originalRow).input.sample readingStage)) (row_eq polygon index)
  exact sameRow.trans_le boundedInput

end Preparation

/-- Nearby source points have disjoint segments to the saved actual samples at original nonneighbor positions.

Each supplied source and its actual sample lie within one quarter of the
same original clearance from the corresponding rational boundary point.
The preparations, sample stages and segment parameters remain independent.
The complete segments stay in those two disjoint reference balls.
-/
theorem strip_points_ne_of_nearby_sources {sampling : ParameterSampling overlaps requested}
    (directions : sampling.DirectionPreparation) {path : ParameterPath overlaps requested}
    (pathEq : path = directions.refineSeams.path) (polygon : Polygon path)
    (coefficient : Fraction.Rational) (bounded : ∀ row, directions.coefficient row ≤ coefficient)
    (clearance : polygon.NonneighborClearance) (first last : Fin polygon.joinedReadings.length)
    (nonneighbors : first ≠ last ∧
      Successor.cyclicSuccessor polygon.joinedReadings_pos first ≠ last ∧
        Successor.cyclicSuccessor polygon.joinedReadings_pos last ≠ first)
    {firstTime lastTime : Fraction.Rational}
    {firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1} {lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1}
    (firstPrepared : Preparation polygon first firstTime firstUnit)
    (lastPrepared : Preparation polygon last lastTime lastUnit)
    {firstStage lastStage : Nat} (firstLater : path.sampling.stage ≤ firstStage)
    (lastLater : path.sampling.stage ≤ lastStage)
    {firstStripTime lastStripTime : Fraction.Rational}
    (firstStripUnit : 0 ≤ firstStripTime ∧ firstStripTime ≤ 1)
    (lastStripUnit : 0 ≤ lastStripTime ∧ lastStripTime ≤ 1)
    (firstSource lastSource : Canonical)
    (firstSourceClose : Gaussian.Norm.Basic.normSq
      (firstSource - Affine.line (polygon.joinedReadings[first.val]'first.isLt).2.1.1
        ((polygon.joinedReadings[first.val]'first.isLt).2.2.1 -
          (polygon.joinedReadings[first.val]'first.isLt).2.1.1) firstTime) < clearance.val / 4)
    (lastSourceClose : Gaussian.Norm.Basic.normSq
      (lastSource - Affine.line (polygon.joinedReadings[last.val]'last.isLt).2.1.1
        ((polygon.joinedReadings[last.val]'last.isLt).2.2.1 -
          (polygon.joinedReadings[last.val]'last.isLt).2.1.1) lastTime) < clearance.val / 4)
    (paid : (8 * coefficient + 2) * (quarterRadius 1 path.sampling.depth) ^ 2 < clearance.val / 4) :
    Affine.line firstSource
        ((firstPrepared.readings.overlap (row polygon first)).input.sample firstStage - firstSource) firstStripTime ≠
      Affine.line lastSource
        ((lastPrepared.readings.overlap (row polygon last)).input.sample lastStage - lastSource) lastStripTime := by
  let firstReference := Affine.line (polygon.joinedReadings[first.val]'first.isLt).2.1.1
    ((polygon.joinedReadings[first.val]'first.isLt).2.2.1 -
      (polygon.joinedReadings[first.val]'first.isLt).2.1.1) firstTime
  let lastReference := Affine.line (polygon.joinedReadings[last.val]'last.isLt).2.1.1
    ((polygon.joinedReadings[last.val]'last.isLt).2.2.1 -
      (polygon.joinedReadings[last.val]'last.isLt).2.1.1) lastTime
  let firstSample := (firstPrepared.readings.overlap (row polygon first)).input.sample firstStage
  let lastSample := (lastPrepared.readings.overlap (row polygon last)).input.sample lastStage
  let firstPoint := Affine.line firstSource (firstSample - firstSource) firstStripTime
  let lastPoint := Affine.line lastSource (lastSample - lastSource) lastStripTime
  have firstInterpolation := Preparation.interpolation_error_bound directions pathEq firstPrepared
    coefficient bounded firstLater
  have lastInterpolation := Preparation.interpolation_error_bound directions pathEq lastPrepared
    coefficient bounded lastLater
  have firstOuter : Gaussian.Norm.Basic.normSq (firstSample - firstReference) < clearance.val / 4 :=
    ((Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le firstInterpolation).trans_lt paid
  have lastOuter : Gaussian.Norm.Basic.normSq (lastSample - lastReference) < clearance.val / 4 :=
    ((Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le lastInterpolation).trans_lt paid
  have firstNear := strip_close _ _ _ firstSourceClose firstOuter firstStripUnit
  have lastNear := strip_close _ _ _ lastSourceClose lastOuter lastStripUnit
  change firstPoint ≠ lastPoint
  intro meeting
  have lastNearFirst : Gaussian.Norm.Basic.normSq (firstPoint - lastReference) < clearance.val / 4 :=
    (congrArg (fun point : Canonical => Gaussian.Norm.Basic.normSq (point - lastReference)) meeting).trans_lt lastNear
  have firstNearReverse : Gaussian.Norm.Basic.normSq (firstReference - firstPoint) < clearance.val / 4 :=
    (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_lt firstNear
  have lower := clearance.property.2 first last nonneighbors firstTime lastTime firstUnit lastUnit
  have sum := Arithmetic.add_lt_add_direct firstNearReverse lastNearFirst
  have upper := (Gaussian.Norm.Bounds.normSq_sub_le_via firstReference firstPoint lastReference).trans_lt
    (Arithmetic.mul_lt_mul_of_pos_left_direct (show (0 : Fraction.Rational) < 2 by decide) sum)
  have paidTotal : 2 * (clearance.val / 4 + clearance.val / 4) = clearance.val :=
    (show 2 * (clearance.val / 4 + clearance.val / 4) = (clearance.val / 4) * 4 by ring1).trans
      (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
  exact (upper.trans_eq paidTotal).not_ge lower

/-- Paid original nonneighbors have disjoint same-parameter segments to their saved actual input samples.

Both bounded occurrences, local times, preparations, sample stages and
strip parameters are independent. Each segment lies in the interpolation
tube of its own original rational point. The original boundary clearance
and displayed finite payment exclude a common point of those two tubes.
-/
theorem strip_points_ne_of_nonneighbors {sampling : ParameterSampling overlaps requested}
    (directions : sampling.DirectionPreparation) {path : ParameterPath overlaps requested}
    (pathEq : path = directions.refineSeams.path) (polygon : Polygon path)
    (coefficient : Fraction.Rational) (bounded : ∀ row, directions.coefficient row ≤ coefficient)
    (clearance : polygon.NonneighborClearance) (first last : Fin polygon.joinedReadings.length)
    (nonneighbors : first ≠ last ∧
      Successor.cyclicSuccessor polygon.joinedReadings_pos first ≠ last ∧
        Successor.cyclicSuccessor polygon.joinedReadings_pos last ≠ first)
    {firstTime lastTime : Fraction.Rational}
    {firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1} {lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1}
    (firstPrepared : Preparation polygon first firstTime firstUnit)
    (lastPrepared : Preparation polygon last lastTime lastUnit)
    {firstStage lastStage : Nat} (firstLater : path.sampling.stage ≤ firstStage)
    (lastLater : path.sampling.stage ≤ lastStage)
    {firstStripTime lastStripTime : Fraction.Rational}
    (firstStripUnit : 0 ≤ firstStripTime ∧ firstStripTime ≤ 1)
    (lastStripUnit : 0 ≤ lastStripTime ∧ lastStripTime ≤ 1)
    (paid : 4 * (8 * coefficient + 2) * (quarterRadius 1 path.sampling.depth) ^ 2 < clearance.val) :
    let firstSource := Affine.line (polygon.joinedReadings[first.val]'first.isLt).2.1.1
      ((polygon.joinedReadings[first.val]'first.isLt).2.2.1 -
        (polygon.joinedReadings[first.val]'first.isLt).2.1.1) firstTime
    let lastSource := Affine.line (polygon.joinedReadings[last.val]'last.isLt).2.1.1
      ((polygon.joinedReadings[last.val]'last.isLt).2.2.1 -
        (polygon.joinedReadings[last.val]'last.isLt).2.1.1) lastTime
    Affine.line firstSource
        ((firstPrepared.readings.overlap (row polygon first)).input.sample firstStage - firstSource) firstStripTime ≠
      Affine.line lastSource
        ((lastPrepared.readings.overlap (row polygon last)).input.sample lastStage - lastSource) lastStripTime := by
  let firstSource := Affine.line (polygon.joinedReadings[first.val]'first.isLt).2.1.1
    ((polygon.joinedReadings[first.val]'first.isLt).2.2.1 -
      (polygon.joinedReadings[first.val]'first.isLt).2.1.1) firstTime
  let lastSource := Affine.line (polygon.joinedReadings[last.val]'last.isLt).2.1.1
    ((polygon.joinedReadings[last.val]'last.isLt).2.2.1 -
      (polygon.joinedReadings[last.val]'last.isLt).2.1.1) lastTime
  have quarterPositive : 0 < clearance.val / 4 := Field.div_pos_direct clearance.property.1 (by decide)
  have sameClose (point : Canonical) : Gaussian.Norm.Basic.normSq (point - point) < clearance.val / 4 := by
    rewrite [Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero]
    exact quarterPositive
  have interpolationPaid : (8 * coefficient + 2) * (quarterRadius 1 path.sampling.depth) ^ 2 <
      clearance.val / 4 :=
    (Field.lt_div_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mpr
      ((show ((8 * coefficient + 2) * (quarterRadius 1 path.sampling.depth) ^ 2) * 4 =
        4 * (8 * coefficient + 2) * (quarterRadius 1 path.sampling.depth) ^ 2 by ring1).trans_lt paid)
  exact strip_points_ne_of_nearby_sources directions pathEq polygon coefficient bounded clearance
    first last nonneighbors firstPrepared lastPrepared firstLater lastLater firstStripUnit lastStripUnit
    firstSource lastSource (sameClose firstSource) (sameClose lastSource) interpolationPaid

end

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
