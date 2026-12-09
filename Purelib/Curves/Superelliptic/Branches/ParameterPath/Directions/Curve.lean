module

public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Tactic.Ring

/-!
# Finite direction requests on the original curved boundary

Two distinct positions inside one retained chord determine a positive
fourth-order residual target. Its finite request controls independent
later readings of the actual curve programs, rather than only the
already sampled endpoints of the rational chord.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_pos quarterRadius_nonneg quarterRadius_le_scale)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)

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
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace ParameterPath

/-- Distinct local positions give distinct original parameters on every retained chord. -/
theorem chord_parameter_ne (path : ParameterPath overlaps requested)
    (chord : ParameterChord overlaps path.sampling.stage) (member : chord ∈ path.chords)
    {first last : Fraction.Rational} (different : first ≠ last) :
    chord.parameter first ≠ chord.parameter last := by
  have nonzero : chord.2.endpoint.parameter - chord.1.endpoint.parameter ≠ 0 := by
    intro zero
    have same : (chord.1.endpoint.parameter - chord.2.endpoint.parameter) ^ 2 = 0 := by
      have reverse : chord.1.endpoint.parameter - chord.2.endpoint.parameter =
          -(chord.2.endpoint.parameter - chord.1.endpoint.parameter) := by ring1
      rewrite [reverse, zero]
      decide
    exact (quarterRadius_pos (by decide) path.sampling.depth).ne'
      ((path.displacement chord member).symm.trans same)
  intro same
  apply different
  apply Fraction.mul_left_cancel_of_nonzero nonzero
  have shifted := congrArg (fun value => value - chord.1.endpoint.parameter) same
  exact (show (chord.2.endpoint.parameter - chord.1.endpoint.parameter) * first =
    chord.parameter first - chord.1.endpoint.parameter by unfold ParameterChord.parameter; ring1).trans
      (shifted.trans (by unfold ParameterChord.parameter; ring1))

/-- Two unit positions on one original chord have squared gap at most its saved dyadic width. -/
theorem chord_parameter_gap (path : ParameterPath overlaps requested)
    (chord : ParameterChord overlaps path.sampling.stage) (member : chord ∈ path.chords)
    {first last : Fraction.Rational} (firstUnit : 0 ≤ first ∧ first ≤ 1)
    (lastUnit : 0 ≤ last ∧ last ≤ 1) :
    (chord.parameter first - chord.parameter last) ^ 2 ≤ quarterRadius 1 path.sampling.depth := by
  have firstBounds := path.parameter_between chord member firstUnit
  have lastBounds := path.parameter_between chord member lastUnit
  have ordered := path.ordered chord member
  have reverse : (chord.2.endpoint.parameter - chord.1.endpoint.parameter) ^ 2 =
      quarterRadius 1 path.sampling.depth :=
    (show (chord.2.endpoint.parameter - chord.1.endpoint.parameter) ^ 2 =
      (chord.1.endpoint.parameter - chord.2.endpoint.parameter) ^ 2 by ring1).trans
        (path.displacement chord member)
  rcases Basic.le_total (chord.parameter first) (chord.parameter last) with before | after
  · have bounded := Arithmetic.sub_le_sub_direct lastBounds.2 firstBounds.1
    have square := Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct before) bounded 2
    exact (show (chord.parameter first - chord.parameter last) ^ 2 =
      (chord.parameter last - chord.parameter first) ^ 2 by ring1).trans_le (square.trans_eq reverse)
  · have bounded := Arithmetic.sub_le_sub_direct firstBounds.2 lastBounds.1
    exact (Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct after) bounded 2).trans_eq reverse

/-- Request both finite residuals against the actual fourth power of two distinct chord positions.

The original path supplies the starting stage and its saved chord supplies
both endpoint parameters. The existing finite geometric search computes
the stage; no curve program, inverse bank or path node is prepared again.
-/
def curveDirectionRequest (path : ParameterPath overlaps requested)
    (chord : ParameterChord overlaps path.sampling.stage) (member : chord ∈ path.chords)
    (first last : Fraction.Rational) (different : first ≠ last) :
    Search.Selection 1 path.sampling.stage (((chord.parameter first - chord.parameter last) ^ 2) ^ 2 / 2) :=
  let width := (chord.parameter first - chord.parameter last) ^ 2
  have nonzero : chord.parameter first - chord.parameter last ≠ 0 := by
    intro same
    apply path.chord_parameter_ne chord member different
    calc
      _ = (chord.parameter first - chord.parameter last) + chord.parameter last := by ring1
      _ = 0 + chord.parameter last := congrArg (fun value => value + chord.parameter last) same
      _ = _ := Fraction.Field.zero_add _
  have positive : 0 < width := Arithmetic.exact_rational_sq_pos nonzero
  Search.Selection.build 1 (by decide) path.sampling.stage (width ^ 2 / 2)
    (Field.div_pos_direct (Arithmetic.pow_pos_direct positive 2) (by decide))

/-- The same retained request pays two independent later residuals against its exact squared gap. -/
theorem curveDirectionRequest_paid (path : ParameterPath overlaps requested)
    (chord : ParameterChord overlaps path.sampling.stage)
    (first last : Fraction.Rational)
    (request : Search.Selection 1 path.sampling.stage
      (((chord.parameter first - chord.parameter last) ^ 2) ^ 2 / 2))
    {firstStage lastStage : Nat} (firstLater : request.stage ≤ firstStage) (lastLater : request.stage ≤ lastStage) :
    quarterRadius 1 firstStage + quarterRadius 1 lastStage <
      ((chord.parameter first - chord.parameter last) ^ 2) ^ 2 := by
  have firstPaid := request.later_accurate firstLater
  have lastPaid := request.later_accurate lastLater
  exact (Arithmetic.add_lt_add_direct firstPaid lastPaid).trans_eq (by
    calc
      _ = (((chord.parameter first - chord.parameter last) ^ 2) ^ 2 / 2) * 2 := by ring1
      _ = _ := Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide))

end ParameterPath

namespace ParameterSampling.DirectionPreparation

variable {originalSampling : ParameterSampling overlaps requested}

/-- Actual curve readings at distinct positions of one saved chord point forward along their original linearization.

The original direction preparation pays the spatial width. A finite
request computed from these two positions pays both independent later
sample stages. The original inverse and Taylor laws then give a strict
projection bound for the actual parameter programs, without substituting
their rational chord endpoints.
-/
theorem curve_forward (prepared : originalSampling.DirectionPreparation)
    (path : ParameterPath overlaps requested) (pathEq : path = prepared.path)
    (chord : ParameterChord overlaps path.sampling.stage) (member : chord ∈ path.chords)
    (index : Fin cycle.edges.length) {first last : Fraction.Rational}
    (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1) (different : first ≠ last)
    (firstReadings : overlaps.At (chord.parameter first) (path.parameter_inside chord member firstUnit))
    (lastReadings : overlaps.At (chord.parameter last) (path.parameter_inside chord member lastUnit))
    (request : Search.Selection 1 path.sampling.stage
      (((chord.parameter first - chord.parameter last) ^ 2) ^ 2 / 2))
    {firstStage lastStage : Nat} (firstLater : request.stage ≤ firstStage) (lastLater : request.stage ≤ lastStage) :
    let actual := (firstReadings.overlap index).input.sample firstStage -
      (lastReadings.overlap index).input.sample lastStage
    let linear := (Dense.Gaussian.GCD.derivative curve.polynomial).eval
      ((boundary.occurrence (cycle.source index).position).point (chord.parameter last)) *
      ((boundary.occurrence (cycle.source index).position).point (chord.parameter first) -
        (boundary.occurrence (cycle.source index).position).point (chord.parameter last)) /
          (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval
            ((lastReadings.overlap index).input.sample lastStage)
    0 < actual.re * linear.re + actual.im * linear.im := by
  let firstPoint := ParameterPoint.ofReadings overlaps firstStage
    ⟨chord.parameter first, path.parameter_inside chord member firstUnit⟩ firstReadings
  let lastPoint := ParameterPoint.ofReadings overlaps lastStage
    ⟨chord.parameter last, path.parameter_inside chord member lastUnit⟩ lastReadings
  let width := (chord.parameter first - chord.parameter last) ^ 2
  have firstTime : firstPoint.val.endpoint.parameter = chord.parameter first :=
    congrArg Subdivision.Endpoint.parameter firstPoint.property.1
  have lastTime : lastPoint.val.endpoint.parameter = chord.parameter last :=
    congrArg Subdivision.Endpoint.parameter lastPoint.property.1
  have small : (firstPoint.val.endpoint.parameter - lastPoint.val.endpoint.parameter) ^ 2 ≤ width := by
    rewrite [firstTime, lastTime]
    exact Basic.le_refl _
  have residual := path.curveDirectionRequest_paid chord first last request firstLater lastLater
  have projection := firstPoint.val.interval_projection_lower path.sampling lastPoint.val index small residual.le
  have nonzero : chord.parameter first - chord.parameter last ≠ 0 := by
    intro same
    apply path.chord_parameter_ne chord member different
    calc
      _ = (chord.parameter first - chord.parameter last) + chord.parameter last := by ring1
      _ = 0 + chord.parameter last := congrArg (fun value => value + chord.parameter last) same
      _ = _ := Fraction.Field.zero_add _
  have widthPositive : 0 < width := Arithmetic.exact_rational_sq_pos nonzero
  have gap := path.chord_parameter_gap chord member firstUnit lastUnit
  have widthBound : width ≤ 1 := gap.trans (quarterRadius_le_scale (by decide) path.sampling.depth)
  have quadratic := overlaps.remainderBound_quadratic index ⟨widthPositive.le, widthBound⟩
  have pathDepth : prepared.depth ≤ path.sampling.depth := prepared.path_depth.ge.trans_eq
    (congrArg (fun value : ParameterPath overlaps requested => value.sampling.depth) pathEq).symm
  have multiplier : path.sampling.lipschitz = originalSampling.lipschitz :=
    (congrArg (fun value : ParameterPath overlaps requested => value.sampling.lipschitz) pathEq).trans
      prepared.path_lipschitz
  have paid := prepared.width_paid index pathDepth
  rewrite [← multiplier] at paid
  have scaledGap : 32 * width ≤ 32 * quarterRadius 1 path.sampling.depth :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct gap
      (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 32) (by decide))
  have budget := scaled_direction_budget (factor := 1) (overlaps.cap.neighborhoods.separation higher).margin
    (Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source index).position).key.2 -
      (boundary.occurrence (cycle.source index).position).key.1)) path.sampling.lipschitz
    (overlaps.remainderBound index 1 1) width
    (Fraction.Cast.Order.natCast_le_direct (m := 1) (n := 32) (by decide)) path.sampling.lipschitz_positive
    (overlaps.remainderBound_positive index (by decide)) widthPositive (scaledGap.trans_lt paid)
  rewrite [Fraction.Field.one_mul] at budget
  have positive := Field.div_pos_direct (Arithmetic.sub_pos_direct budget) (by decide : (0 : Fraction.Rational) < 2)
  have firstAffine := (firstPoint.val.affine_eq index).trans
    (congrArg (fun time => (boundary.occurrence (cycle.source index).position).point time) firstTime)
  have lastAffine := (lastPoint.val.affine_eq index).trans
    (congrArg (fun time => (boundary.occurrence (cycle.source index).position).point time) lastTime)
  have affineGap := congrArg Gaussian.Norm.Basic.normSq (congrArg₂ (fun first last => first - last)
    firstAffine lastAffine)
  rewrite [Occurrence.point_eq, Occurrence.point_eq, Affine.normSq_line_sub] at affineGap
  have lower := (Field.divide_mono
    (Arithmetic.sub_le_sub_left_direct quadratic
      ((overlaps.cap.neighborhoods.separation higher).margin *
        Gaussian.Norm.Basic.normSq (firstPoint.val.affine index - lastPoint.val.affine index) /
          path.sampling.lipschitz)) (by decide : (0 : Fraction.Rational) < 2)).trans projection
  rewrite [affineGap] at lower
  have forward := positive.trans_le lower
  rewrite [ParameterPoint.ofReadings_get, ParameterPoint.ofReadings_get, firstAffine, lastAffine] at forward
  exact forward

end ParameterSampling.DirectionPreparation

namespace ParameterPath

/-- Two original local chord times have their exact squared parameter gap at the same dyadic depth. -/
theorem chord_parameter_gap_eq (path : ParameterPath overlaps requested)
    (chord : ParameterChord overlaps path.sampling.stage) (member : chord ∈ path.chords)
    (first last : Fraction.Rational) :
    (chord.parameter first - chord.parameter last) ^ 2 =
      (first - last) ^ 2 * quarterRadius 1 path.sampling.depth := by
  have identity : (chord.parameter first - chord.parameter last) ^ 2 =
      (first - last) ^ 2 * (chord.1.endpoint.parameter - chord.2.endpoint.parameter) ^ 2 := by
    unfold ParameterChord.parameter
    ring1
  exact identity.trans
    (congrArg (fun value => (first - last) ^ 2 * value) (path.displacement chord member))

/-- Two independent later original input samples obey their same-row movement bound relative to their local time gap.

The original retained request pays both residuals against the fourth power
of their actual parameter gap. The same source occurrence supplies its
original movement scale and derivative margin; no point program or inverse
bank is produced by the statement or request.
-/
theorem curve_secant_movement_bound (path : ParameterPath overlaps requested)
    (chord : ParameterChord overlaps path.sampling.stage) (member : chord ∈ path.chords)
    (index : Fin cycle.edges.length) {first last : Fraction.Rational}
    (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1)
    (firstReadings : overlaps.At (chord.parameter first) (path.parameter_inside chord member firstUnit))
    (lastReadings : overlaps.At (chord.parameter last) (path.parameter_inside chord member lastUnit))
    (request : Search.Selection 1 path.sampling.stage
      (((chord.parameter first - chord.parameter last) ^ 2) ^ 2 / 2))
    {firstStage lastStage : Nat} (firstLater : request.stage ≤ firstStage) (lastLater : request.stage ≤ lastStage) :
    let occurrence := boundary.occurrence (cycle.source index).position;
    Gaussian.Norm.Basic.normSq ((firstReadings.overlap index).input.sample firstStage -
      (lastReadings.overlap index).input.sample lastStage) ≤
      (16 * (occurrence.movementScale + 1) / occurrence.derivativeMargin) *
        (first - last) ^ 2 * quarterRadius 1 path.sampling.depth := by
  let firstPoint := ParameterPoint.ofReadings overlaps firstStage
    ⟨chord.parameter first, path.parameter_inside chord member firstUnit⟩ firstReadings
  let lastPoint := ParameterPoint.ofReadings overlaps lastStage
    ⟨chord.parameter last, path.parameter_inside chord member lastUnit⟩ lastReadings
  let occurrence := boundary.occurrence (cycle.source index).position
  let gap := (chord.parameter first - chord.parameter last) ^ 2
  have firstTime : firstPoint.val.endpoint.parameter = chord.parameter first :=
    congrArg Subdivision.Endpoint.parameter firstPoint.property.1
  have lastTime : lastPoint.val.endpoint.parameter = chord.parameter last :=
    congrArg Subdivision.Endpoint.parameter lastPoint.property.1
  have gapSmall : gap ≤ 1 := (path.chord_parameter_gap chord member firstUnit lastUnit).trans
    (quarterRadius_le_scale (by decide) path.sampling.depth)
  have squareSmall : gap ^ 2 ≤ gap :=
    (show gap ^ 2 = gap * gap by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct gapSmall
        (Arithmetic.sq_nonneg_direct _)).trans_eq (Fraction.Field.one_mul gap))
  have residual : quarterRadius 1 firstStage + quarterRadius 1 lastStage ≤ gap :=
    (path.curveDirectionRequest_paid chord first last request firstLater lastLater).le.trans squareSmall
  have movement := firstPoint.val.movement_bound lastPoint.val index
  rewrite [firstTime, lastTime] at movement
  have numerator := Arithmetic.add_le_add_direct
    (Basic.le_refl (occurrence.movementScale * gap)) residual
  have enlarged := Field.divide_mono
    (Arithmetic.mul_le_mul_of_nonneg_left_direct numerator (by decide : (0 : Fraction.Rational) ≤ 16))
    occurrence.derivativeMargin_positive
  have scalar : 16 * (occurrence.movementScale * gap + gap) / occurrence.derivativeMargin =
      (16 * (occurrence.movementScale + 1) / occurrence.derivativeMargin) * gap := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have associated : occurrence.movementScale * gap + quarterRadius 1 firstStage + quarterRadius 1 lastStage =
      occurrence.movementScale * gap + (quarterRadius 1 firstStage + quarterRadius 1 lastStage) := by ring1
  have original := movement.trans_eq
    (congrArg (fun value => 16 * value / occurrence.derivativeMargin) associated)
  have bound := original.trans (enlarged.trans_eq scalar)
  have factored := path.chord_parameter_gap_eq chord member first last
  have result : Gaussian.Norm.Basic.normSq (firstPoint.val.get index - lastPoint.val.get index) ≤
      (16 * (occurrence.movementScale + 1) / occurrence.derivativeMargin) *
        (first - last) ^ 2 * quarterRadius 1 path.sampling.depth := bound.trans_eq
    ((congrArg (fun value => (16 * (occurrence.movementScale + 1) / occurrence.derivativeMargin) * value)
      factored).trans (by ring1))
  rewrite [ParameterPoint.ofReadings_get, ParameterPoint.ofReadings_get] at result
  exact result

end ParameterPath

namespace ParameterSampling.DirectionPreparation

/-- The exact same-base Taylor remainder of two original input samples is fourth order in their local chord gap.

The later stages are independent and consume the same original retained
request. The derivative quotient is based at the second actual sample and
its original signed affine point. The bound retains the local time gap;
it is stronger than a fixed interpolation tube as the two times approach.
-/
theorem curve_secant_remainder_bound {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (chord : ParameterChord overlaps path.sampling.stage) (member : chord ∈ path.chords)
    (index : Fin cycle.edges.length) {first last : Fraction.Rational}
    (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1)
    (firstReadings : overlaps.At (chord.parameter first) (path.parameter_inside chord member firstUnit))
    (lastReadings : overlaps.At (chord.parameter last) (path.parameter_inside chord member lastUnit))
    (coefficient : Fraction.Rational) (bounded : ∀ row, prepared.coefficient row ≤ coefficient)
    (request : Search.Selection 1 path.sampling.stage
      (((chord.parameter first - chord.parameter last) ^ 2) ^ 2 / 2))
    {firstStage lastStage : Nat} (firstLater : request.stage ≤ firstStage) (lastLater : request.stage ≤ lastStage) :
    let firstBase := (boundary.occurrence (cycle.source index).position).point (chord.parameter first);
    let lastBase := (boundary.occurrence (cycle.source index).position).point (chord.parameter last);
    let firstSample := (firstReadings.overlap index).input.sample firstStage;
    let lastSample := (lastReadings.overlap index).input.sample lastStage;
    let linear := (Dense.Gaussian.GCD.derivative curve.polynomial).eval lastBase * (firstBase - lastBase) /
      (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval lastSample;
    Gaussian.Norm.Basic.normSq (firstSample - lastSample - linear) ≤
      coefficient * (first - last) ^ 4 * (quarterRadius 1 path.sampling.depth) ^ 2 := by
  let firstPoint := ParameterPoint.ofReadings overlaps firstStage
    ⟨chord.parameter first, path.parameter_inside chord member firstUnit⟩ firstReadings
  let lastPoint := ParameterPoint.ofReadings overlaps lastStage
    ⟨chord.parameter last, path.parameter_inside chord member lastUnit⟩ lastReadings
  let width := (chord.parameter first - chord.parameter last) ^ 2
  have firstTime : firstPoint.val.endpoint.parameter = chord.parameter first :=
    congrArg Subdivision.Endpoint.parameter firstPoint.property.1
  have lastTime : lastPoint.val.endpoint.parameter = chord.parameter last :=
    congrArg Subdivision.Endpoint.parameter lastPoint.property.1
  have small : (firstPoint.val.endpoint.parameter - lastPoint.val.endpoint.parameter) ^ 2 ≤ width := by
    rewrite [firstTime, lastTime]
    exact Basic.le_refl _
  have residual := (path.curveDirectionRequest_paid chord first last request firstLater lastLater).le
  have remainder := firstPoint.val.interval_remainder_bound path.sampling lastPoint.val index small residual
  have widthSmall : width ≤ 1 := (path.chord_parameter_gap chord member firstUnit lastUnit).trans
    (quarterRadius_le_scale (by decide) path.sampling.depth)
  have quadratic := overlaps.remainderBound_quadratic index (width := width)
    ⟨Arithmetic.sq_nonneg_direct _, widthSmall⟩
  have rowBound : overlaps.remainderBound index 1 1 ≤ coefficient :=
    (prepared.coefficient_eq index).symm.trans_le (bounded index)
  have common := quadratic.trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct rowBound (Arithmetic.sq_nonneg_direct width))
  have factored : coefficient * width ^ 2 =
      coefficient * (first - last) ^ 4 * (quarterRadius 1 path.sampling.depth) ^ 2 :=
    (congrArg (fun value => coefficient * value ^ 2)
      (path.chord_parameter_gap_eq chord member first last)).trans (by ring1)
  have firstAffine := (firstPoint.val.affine_eq index).trans
    (congrArg (fun time => (boundary.occurrence (cycle.source index).position).point time) firstTime)
  have lastAffine := (lastPoint.val.affine_eq index).trans
    (congrArg (fun time => (boundary.occurrence (cycle.source index).position).point time) lastTime)
  have result := (remainder.trans common).trans_eq factored
  rewrite [ParameterPoint.ofReadings_get, ParameterPoint.ofReadings_get, firstAffine, lastAffine] at result
  exact result

end ParameterSampling.DirectionPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
