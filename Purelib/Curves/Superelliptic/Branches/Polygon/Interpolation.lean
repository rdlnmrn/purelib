module

public import Purelib.Curves.Superelliptic.Branches.Polygon
public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions.Curve
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Cast
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Tactic.Ring

/-!
# Fourth-order interpolation of the original joined curve readings

The retained chord bounds its actual same-parameter input program. An
absorbed cyclic connector changes only the joined target, whose original
seam payment controls the same affine interpolation. Both errors consume
the retained direction preparation and supplied packet reading.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_nonneg quarterRadius_le_scale quarterRadius_antitone)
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

namespace ParameterPath.Polygon

/-- Refining the original seam request pays both retained endpoint residuals and its actual joined-target gap. -/
private theorem interpolation_payments {sampling : ParameterSampling overlaps requested}
    (prepared : sampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) :
    (quarterRadius 1 path.sampling.stage + quarterRadius 1 path.sampling.stage <
      (quarterRadius 1 path.sampling.depth) ^ 2) ∧
      path.seamAccuracy ≤ (quarterRadius 1 path.sampling.depth) ^ 2 := by
  have stageSame := congrArg (fun value : ParameterPath overlaps requested => value.sampling.stage) pathEq
  have depthSame := congrArg (fun value : ParameterPath overlaps requested => value.sampling.depth) pathEq
  have residual := prepared.refineSeams.path_residual_paid
  rewrite [← stageSame, ← depthSame] at residual
  have seamSame : path.seamAccuracy = prepared.refineSeams.seamAccuracy :=
    (congrArg (fun value : ParameterPath overlaps requested => value.seamAccuracy) pathEq).trans
      prepared.refineSeams.path_seamAccuracy
  have depthOriginal : path.sampling.depth = prepared.depth :=
    depthSame.trans (prepared.refineSeams.path_depth.trans prepared.refineSeams_depth)
  have seam := (seamSame.trans_le prepared.refineSeams_accuracy_le).trans_eq
    (congrArg (fun depth => (quarterRadius 1 depth) ^ 2) depthOriginal).symm
  exact ⟨residual, seam⟩

/-- Joining the retained cyclic connector changes every interpolated chord point by at most its paid seam gap. -/
private theorem joined_chord_gap {path : ParameterPath overlaps requested} (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) {position : Fin path.chords.length}
    (positionEq : entry.1.2 = some position)
    (seam : path.seamAccuracy ≤ (quarterRadius 1 path.sampling.depth) ^ 2)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      (Affine.line entry.2.1.1 (entry.2.2.1 - entry.2.1.1) time -
        (path.chords[position.val]'position.isLt).point entry.1.1 time) ≤
      (quarterRadius 1 path.sampling.depth) ^ 2 := by
  let chord := path.chords[position.val]'position.isLt
  have sourceEq : entry.2.1.1 = chord.1.get entry.1.1 := by
    have scalar := congrArg Prod.fst (polygon.joinedReadings_source member)
    change entry.2.1.1 = entry.1.parameterEdge.1 at scalar
    unfold Segment.parameterEdge at scalar
    rewrite [Segment.read, positionEq] at scalar
    exact scalar
  have sourceGap : Gaussian.Norm.Basic.normSq (entry.2.1.1 - chord.1.get entry.1.1) ≤
      (quarterRadius 1 path.sampling.depth) ^ 2 := by
    rewrite [sourceEq, Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero]
    exact Arithmetic.sq_nonneg_direct _
  have targetGap : Gaussian.Norm.Basic.normSq (entry.2.2.1 - chord.2.get entry.1.1) ≤
      (quarterRadius 1 path.sampling.depth) ^ 2 := by
    rcases polygon.joinedReadings_target member positionEq with original | ⟨row, actual, middle⟩
    · rewrite [congrArg Prod.fst original, Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero]
      exact Arithmetic.sq_nonneg_direct _
    · have incoming : chord.2.get entry.1.1 = path.last.get row := congrArg Prod.fst middle
      rewrite [congrArg Prod.fst actual, incoming]
      exact (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le ((path.seam_close_bound row).le.trans seam)
  exact Affine.Segment.normSq_line_sub_line_le_of_endpoint_bounds _ _ _ _ sourceGap targetGap unit

public section

/-- A common original row coefficient bounds each joined segment's actual input program at every later sample stage.

The retained bounded position identifies the supporting chord and the
supplied complete reading keeps its original interpolated time. The paid
fourth-order residual bounds that chord's error by four times the common
coefficient; the original absorbed-target seam gives the displayed total.
No point, packet bank or curve-coordinate cache is prepared again.
-/
theorem joinedReadings_interpolation_error_bound {sampling : ParameterSampling overlaps requested}
    (prepared : sampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    (coefficient : Fraction.Rational) (bounded : ∀ index, prepared.coefficient index ≤ coefficient)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) {position : Fin path.chords.length}
    (positionEq : entry.1.2 = some position) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1)
    {inside : 0 ≤ (path.chords[position.val]'position.isLt).parameter time ∧
      (path.chords[position.val]'position.isLt).parameter time ≤ 1}
    (readings : overlaps.At ((path.chords[position.val]'position.isLt).parameter time) inside)
    {readingStage : Nat} (later : path.sampling.stage ≤ readingStage) :
    Gaussian.Norm.Basic.normSq
      (Affine.line entry.2.1.1 (entry.2.2.1 - entry.2.1.1) time -
        (readings.overlap entry.1.1).input.sample readingStage) ≤
      (8 * coefficient + 2) * (quarterRadius 1 path.sampling.depth) ^ 2 := by
  let chord := path.chords[position.val]'position.isLt
  let width := quarterRadius 1 path.sampling.depth
  have payments := interpolation_payments prepared path pathEq
  have residual : quarterRadius 1 path.sampling.stage + quarterRadius 1 readingStage ≤ width ^ 2 :=
    (Arithmetic.add_le_add_direct (Basic.le_refl _) (quarterRadius_antitone (by decide) later)).trans payments.1.le
  have error := path.interpolation_error_bound_of_residual chord (List.getElem_mem position.isLt)
    entry.1.1 unit readings readingStage residual
  have quadratic := overlaps.remainderBound_quadratic entry.1.1 (width := width)
    ⟨quarterRadius_nonneg (by decide) _, quarterRadius_le_scale (by decide) _⟩
  have rowBound := (prepared.coefficient_eq entry.1.1).symm.trans_le (bounded entry.1.1)
  have common := quadratic.trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct rowBound (Arithmetic.sq_nonneg_direct width))
  have chordError : Gaussian.Norm.Basic.normSq
      (chord.point entry.1.1 time - (readings.overlap entry.1.1).input.sample readingStage) ≤
        4 * coefficient * width ^ 2 :=
    error.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct common (by decide : (0 : Fraction.Rational) ≤ 4)).trans_eq
      (show 4 * (coefficient * width ^ 2) = 4 * coefficient * width ^ 2 by ring1))
  have gap := joined_chord_gap polygon member positionEq payments.2 unit
  have triangle := Gaussian.Norm.Bounds.normSq_sub_le_via
    (Affine.line entry.2.1.1 (entry.2.2.1 - entry.2.1.1) time) (chord.point entry.1.1 time)
      ((readings.overlap entry.1.1).input.sample readingStage)
  exact triangle.trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct gap chordError)
      (by decide : (0 : Fraction.Rational) ≤ 2)).trans_eq
        (show 2 * (width ^ 2 + 4 * coefficient * width ^ 2) = (8 * coefficient + 2) * width ^ 2 by ring1))

/-- The difference of two endpoint remainders is the whole chord's linearization error at the same actual base. -/
private theorem chord_linearization_error_bound {sampling : ParameterSampling overlaps requested}
    (prepared : sampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (chord : ParameterChord overlaps path.sampling.stage) (member : chord ∈ path.chords)
    {sampleStage : Nat} (sample : ParameterPoint overlaps sampleStage) (index : Fin cycle.edges.length)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1)
    (atTime : sample.endpoint.parameter = chord.parameter time)
    (coefficient : Fraction.Rational) (bounded : ∀ row, prepared.coefficient row ≤ coefficient)
    (residual : quarterRadius 1 path.sampling.stage + quarterRadius 1 sampleStage ≤
      (quarterRadius 1 path.sampling.depth) ^ 2) :
    let linear := (Dense.Gaussian.GCD.derivative curve.polynomial).eval (sample.affine index) *
      (chord.2.affine index - chord.1.affine index) /
        (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval (sample.get index);
    Gaussian.Norm.Basic.normSq (chord.2.get index - chord.1.get index - linear) ≤
      4 * coefficient * (quarterRadius 1 path.sampling.depth) ^ 2 := by
  let width := quarterRadius 1 path.sampling.depth
  let sourceSlope := (Dense.Gaussian.GCD.derivative curve.polynomial).eval (sample.affine index)
  let targetSlope := (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval (sample.get index)
  let firstError := chord.1.get index - sample.get index -
    sourceSlope * (chord.1.affine index - sample.affine index) / targetSlope
  let lastError := chord.2.get index - sample.get index -
    sourceSlope * (chord.2.affine index - sample.affine index) / targetSlope
  have zeroTime : chord.parameter 0 = chord.1.endpoint.parameter := by unfold ParameterChord.parameter; ring1
  have oneTime : chord.parameter 1 = chord.2.endpoint.parameter := by unfold ParameterChord.parameter; ring1
  have firstSmall : (chord.1.endpoint.parameter - sample.endpoint.parameter) ^ 2 ≤ width :=
    (congrArg₂ (fun first last : Fraction.Rational => (first - last) ^ 2) zeroTime.symm atTime).trans_le
      (path.chord_parameter_gap chord member (show (0 : Fraction.Rational) ≤ 0 ∧ 0 ≤ 1 by decide) unit)
  have lastSmall : (chord.2.endpoint.parameter - sample.endpoint.parameter) ^ 2 ≤ width :=
    (congrArg₂ (fun first last : Fraction.Rational => (first - last) ^ 2) oneTime.symm atTime).trans_le
      (path.chord_parameter_gap chord member (show (0 : Fraction.Rational) ≤ 1 ∧ 1 ≤ 1 by decide) unit)
  have firstBound := chord.1.interval_remainder_bound path.sampling sample index firstSmall residual
  have lastBound := chord.2.interval_remainder_bound path.sampling sample index lastSmall residual
  have quadratic := overlaps.remainderBound_quadratic index (width := width)
    ⟨quarterRadius_nonneg (by decide) _, quarterRadius_le_scale (by decide) _⟩
  have rowBound : overlaps.remainderBound index 1 1 ≤ coefficient :=
    (prepared.coefficient_eq index).symm.trans_le (bounded index)
  have common := quadratic.trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct rowBound (Arithmetic.sq_nonneg_direct width))
  have identity : chord.2.get index - chord.1.get index -
      sourceSlope * (chord.2.affine index - chord.1.affine index) / targetSlope = lastError - firstError := by
    change chord.2.get index - chord.1.get index -
        sourceSlope * (chord.2.affine index - chord.1.affine index) * targetSlope⁻¹ =
      (chord.2.get index - sample.get index -
        sourceSlope * (chord.2.affine index - sample.affine index) * targetSlope⁻¹) -
      (chord.1.get index - sample.get index -
        sourceSlope * (chord.1.affine index - sample.affine index) * targetSlope⁻¹)
    ring1
  have triangle := Gaussian.Norm.Bounds.normSq_sub_le_two lastError firstError
  exact (congrArg Gaussian.Norm.Basic.normSq identity).trans_le
    (triangle.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (lastBound.trans common) (firstBound.trans common))
      (show (0 : Fraction.Rational) ≤ 2 by decide)).trans_eq (by ring1)))

/-- The complete original joined edge has a fourth-order linearization error about one later actual input sample.

Both original chord endpoints are expanded about that same sample and
its identical derivative quotient. The original absorbed-target seam
contributes its saved additional error; the original endpoint stages
remain distinct from the later sample stage.
-/
theorem joinedReadings_linearization_error_bound {sampling : ParameterSampling overlaps requested}
    (prepared : sampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    (coefficient : Fraction.Rational) (bounded : ∀ row, prepared.coefficient row ≤ coefficient)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) {position : Fin path.chords.length}
    (positionEq : entry.1.2 = some position) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1)
    (readings : overlaps.At ((path.chords[position.val]'position.isLt).parameter time)
      (path.parameter_inside (path.chords[position.val]'position.isLt) (List.getElem_mem position.isLt) unit))
    {readingStage : Nat} (later : path.sampling.stage ≤ readingStage) :
    let chord := path.chords[position.val]'position.isLt;
    let base := (boundary.occurrence (cycle.source entry.1.1).position).point (chord.parameter time);
    let sample := (readings.overlap entry.1.1).input.sample readingStage;
    let linear := (Dense.Gaussian.GCD.derivative curve.polynomial).eval base *
      (chord.2.affine entry.1.1 - chord.1.affine entry.1.1) /
        (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval sample;
    Gaussian.Norm.Basic.normSq (entry.2.2.1 - entry.2.1.1 - linear) ≤
      (8 * coefficient + 2) * (quarterRadius 1 path.sampling.depth) ^ 2 := by
  let chord := path.chords[position.val]'position.isLt
  let included : chord ∈ path.chords := List.getElem_mem position.isLt
  let sample := ParameterPoint.ofReadings overlaps readingStage
    ⟨chord.parameter time, path.parameter_inside chord included unit⟩ readings
  let width := quarterRadius 1 path.sampling.depth
  let linear := (Dense.Gaussian.GCD.derivative curve.polynomial).eval (sample.val.affine entry.1.1) *
    (chord.2.affine entry.1.1 - chord.1.affine entry.1.1) /
      (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval (sample.val.get entry.1.1)
  have sampleTime : sample.val.endpoint.parameter = chord.parameter time :=
    congrArg Subdivision.Endpoint.parameter sample.property.1
  have payments := interpolation_payments prepared path pathEq
  have residual : quarterRadius 1 path.sampling.stage + quarterRadius 1 readingStage ≤ width ^ 2 :=
    (Arithmetic.add_le_add_direct (Basic.le_refl _) (quarterRadius_antitone (by decide) later)).trans payments.1.le
  have original := chord_linearization_error_bound prepared path chord included sample.val entry.1.1
    unit sampleTime coefficient bounded residual
  have sourceEq : entry.2.1.1 = chord.1.get entry.1.1 := by
    have scalar := congrArg Prod.fst (polygon.joinedReadings_source member)
    change entry.2.1.1 = entry.1.parameterEdge.1 at scalar
    unfold Segment.parameterEdge at scalar
    rewrite [Segment.read, positionEq] at scalar
    exact scalar
  have targetGap := joined_chord_gap polygon member positionEq payments.2
    (time := 1) (show (0 : Fraction.Rational) ≤ 1 ∧ 1 ≤ 1 by decide)
  rewrite [Affine.line_one, ParameterChord.point, Affine.line_one] at targetGap
  have identity : entry.2.2.1 - entry.2.1.1 - linear =
      (entry.2.2.1 - chord.2.get entry.1.1) +
        (chord.2.get entry.1.1 - chord.1.get entry.1.1 - linear) := by
    rewrite [sourceEq]
    ring1
  have triangle := Gaussian.Norm.Bounds.normSq_add_le_two (entry.2.2.1 - chord.2.get entry.1.1)
    (chord.2.get entry.1.1 - chord.1.get entry.1.1 - linear)
  have result : Gaussian.Norm.Basic.normSq (entry.2.2.1 - entry.2.1.1 - linear) ≤
      (8 * coefficient + 2) * width ^ 2 :=
    (congrArg Gaussian.Norm.Basic.normSq identity).trans_le
      (triangle.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct targetGap original) (show (0 : Fraction.Rational) ≤ 2 by decide)).trans_eq
          (show 2 * (width ^ 2 + 4 * coefficient * width ^ 2) =
            (8 * coefficient + 2) * width ^ 2 by ring1)))
  have affine := (sample.val.affine_eq entry.1.1).trans
    (congrArg (fun parameter => (boundary.occurrence (cycle.source entry.1.1).position).point parameter) sampleTime)
  dsimp only [linear] at result
  rewrite [ParameterPoint.ofReadings_get, affine] at result
  exact result

/-- One common Gaussian quotient commutes with the affine difference between two local parameters. -/
private theorem quotient_line_difference (source target numerator denominator : Canonical)
    (first last : Fraction.Rational) :
    numerator * (Affine.line source (target - source) first - Affine.line source (target - source) last) /
        denominator =
      Affine.line 0 (numerator * (target - source) / denominator) (first - last) := by
  change numerator * (Affine.line source (target - source) first - Affine.line source (target - source) last) *
      denominator⁻¹ = Affine.line 0 (numerator * (target - source) * denominator⁻¹) (first - last)
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Gaussian.Cast.ofCoordinate_re,
      Gaussian.Cast.ofCoordinate_im] <;> ring1

/-- Two actual later input samples retain a squared secant error proportional to their original local time gap.

The original pair-specific receipt pays their fourth-order residuals.
Their same-base Taylor quotient is compared with the complete original
joined edge, including its absorbed target seam. Both complete reading
banks and their independent sample stages remain the supplied values.
-/
theorem joinedReadings_secant_error_bound {sampling : ParameterSampling overlaps requested}
    (prepared : sampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    (coefficient : Fraction.Rational) (bounded : ∀ row, prepared.coefficient row ≤ coefficient)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) {position : Fin path.chords.length}
    (positionEq : entry.1.2 = some position) {first last : Fraction.Rational}
    (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1) (ordered : last ≤ first)
    (firstReadings : overlaps.At ((path.chords[position.val]'position.isLt).parameter first)
      (path.parameter_inside (path.chords[position.val]'position.isLt) (List.getElem_mem position.isLt) firstUnit))
    (lastReadings : overlaps.At ((path.chords[position.val]'position.isLt).parameter last)
      (path.parameter_inside (path.chords[position.val]'position.isLt) (List.getElem_mem position.isLt) lastUnit))
    (request : Search.Selection 1 path.sampling.stage
      ((((path.chords[position.val]'position.isLt).parameter first -
          (path.chords[position.val]'position.isLt).parameter last) ^ 2) ^ 2 / 2))
    {firstStage lastStage : Nat} (firstLater : request.stage ≤ firstStage) (lastLater : request.stage ≤ lastStage) :
    Gaussian.Norm.Basic.normSq
      ((firstReadings.overlap entry.1.1).input.sample firstStage -
        (lastReadings.overlap entry.1.1).input.sample lastStage -
        Affine.line 0 (entry.2.2.1 - entry.2.1.1) (first - last)) ≤
      2 * (coefficient + (8 * coefficient + 2)) * (first - last) ^ 2 *
        (quarterRadius 1 path.sampling.depth) ^ 2 := by
  let chord := path.chords[position.val]'position.isLt
  let included : chord ∈ path.chords := List.getElem_mem position.isLt
  let width := quarterRadius 1 path.sampling.depth
  let delta := first - last
  let edge := entry.2.2.1 - entry.2.1.1
  let firstSample := (firstReadings.overlap entry.1.1).input.sample firstStage
  let lastSample := (lastReadings.overlap entry.1.1).input.sample lastStage
  let numerator := (Dense.Gaussian.GCD.derivative curve.polynomial).eval
    ((boundary.occurrence (cycle.source entry.1.1).position).point (chord.parameter last))
  let denominator := (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval lastSample
  let linear := numerator * (chord.2.affine entry.1.1 - chord.1.affine entry.1.1) / denominator
  have firstAffine := (chord.affine_point_eq entry.1.1 first).symm
  have lastAffine := (chord.affine_point_eq entry.1.1 last).symm
  have quotient := quotient_line_difference (chord.1.affine entry.1.1) (chord.2.affine entry.1.1)
    numerator denominator first last
  have affineDifference :
      (boundary.occurrence (cycle.source entry.1.1).position).point (chord.parameter first) -
        (boundary.occurrence (cycle.source entry.1.1).position).point (chord.parameter last) =
      Affine.line (chord.1.affine entry.1.1) (chord.2.affine entry.1.1 - chord.1.affine entry.1.1) first -
        Affine.line (chord.1.affine entry.1.1) (chord.2.affine entry.1.1 - chord.1.affine entry.1.1) last :=
    congrArg₂ (fun first last : Canonical => first - last) firstAffine lastAffine
  have scaledLinear : numerator *
      ((boundary.occurrence (cycle.source entry.1.1).position).point (chord.parameter first) -
        (boundary.occurrence (cycle.source entry.1.1).position).point (chord.parameter last)) / denominator =
      Affine.line 0 linear delta :=
    (congrArg (fun displacement => numerator * displacement / denominator) affineDifference).trans quotient
  have originalRemainder := prepared.curve_secant_remainder_bound path chord included entry.1.1 firstUnit lastUnit
    firstReadings lastReadings coefficient bounded request firstLater lastLater
  have remainder : Gaussian.Norm.Basic.normSq
      (firstSample - lastSample - Affine.line 0 linear delta) ≤ coefficient * delta ^ 4 * width ^ 2 :=
    (congrArg (fun value => Gaussian.Norm.Basic.normSq (firstSample - lastSample - value)) scaledLinear).symm.trans_le
      originalRemainder
  have original := joinedReadings_linearization_error_bound prepared path pathEq polygon coefficient bounded
    member positionEq lastUnit lastReadings (request.lower.trans lastLater)
  have scaledNorm : Gaussian.Norm.Basic.normSq (Affine.line 0 (edge - linear) delta) =
      Gaussian.Norm.Basic.normSq (edge - linear) * delta ^ 2 := by
    have scalar := Affine.normSq_line_sub 0 (edge - linear) delta 0
    rewrite [Affine.line_zero, Gaussian.Basic.sub_zero] at scalar
    exact scalar.trans (congrArg (fun value => Gaussian.Norm.Basic.normSq (edge - linear) * value)
      (show (delta - 0) ^ 2 = delta ^ 2 by ring1))
  have correction : Gaussian.Norm.Basic.normSq (Affine.line 0 (edge - linear) delta) ≤
      (8 * coefficient + 2) * delta ^ 2 * width ^ 2 :=
    scaledNorm.trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct original (Arithmetic.sq_nonneg_direct delta)).trans_eq
        (by ring1))
  have identity : firstSample - lastSample - Affine.line 0 edge delta =
      (firstSample - lastSample - Affine.line 0 linear delta) - Affine.line 0 (edge - linear) delta := by
    unfold Affine.line
    ring1
  have deltaNonnegative : 0 ≤ delta := Arithmetic.sub_nonneg_direct ordered
  have deltaSmall : delta ≤ 1 :=
    (Arithmetic.sub_le_sub_direct firstUnit.2 lastUnit.1).trans_eq (by ring1)
  have squareSmall : delta ^ 2 ≤ 1 :=
    (Arithmetic.pow_le_pow_direct deltaNonnegative deltaSmall 2).trans_eq (by decide)
  have fourthSmall : delta ^ 4 ≤ delta ^ 2 :=
    (show delta ^ 4 = delta ^ 2 * delta ^ 2 by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct squareSmall (Arithmetic.sq_nonneg_direct delta)).trans_eq
        (Fraction.Field.one_mul _))
  have coefficientNonnegative : 0 ≤ coefficient :=
    ((overlaps.remainderBound_positive entry.1.1 (width := 1) (residual := 1)
      (by decide : (0 : Fraction.Rational) < 1)).trans_le
      ((prepared.coefficient_eq entry.1.1).symm.trans_le (bounded entry.1.1))).le
  have leading := Arithmetic.mul_le_mul_of_nonneg_left_direct fourthSmall coefficientNonnegative
  have weakened := Arithmetic.mul_le_mul_of_nonneg_right_direct leading (Arithmetic.sq_nonneg_direct width)
  have triangle := Gaussian.Norm.Bounds.normSq_sub_le_two
    (firstSample - lastSample - Affine.line 0 linear delta) (Affine.line 0 (edge - linear) delta)
  exact (congrArg Gaussian.Norm.Basic.normSq identity).trans_le
    (triangle.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (remainder.trans weakened) correction)
      (show (0 : Fraction.Rational) ≤ 2 by decide)).trans_eq (by ring1)))

end

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
