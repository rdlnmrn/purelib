module

public import Purelib.Curves.Superelliptic.Branches.Polygon
public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions
import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Curves.Superelliptic.Branches.Holes
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Data.Gaussian.Cast
import Purelib.Data.List.Map
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Chain.PathBoundary.Joins
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.List.Membership
import Purelib.Data.List.Prefix.Take
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

/-!
# Geometry of the actual joined parameter polygon

Each cached joined edge retains its original bounded chord and the actual
point supplying its target. The same prepared residual and seam payments
control both endpoint expansions and the complete curve-equation residual.
The same retained budgets give local intersection laws and separate
nonneighbor intervals of each original occurrence row.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_pos quarterRadius_nonneg quarterRadius_le_scale)
open Framed (ChartDomains)

variable {capSquare : Purelib.Geometry.Rational.Box}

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

namespace ParameterPath

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare}

namespace Polygon

variable {path : ParameterPath overlaps requested}

/-- Construct one retained path and joined polygon from the original direction preparation.

Seam accuracy is refined before producing any point. The actual resulting
path is passed once to the original polygon constructor and retained with
its defining identity, so later consumers use that same path value.
-/
def ofPreparation {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) :
    (retained : {value : ParameterPath overlaps requested // value = prepared.refineSeams.path}) ×
      Polygon retained.val :=
  let refined := prepared.refineSeams
  let path := refined.path
  ⟨⟨path, rfl⟩, ofPath path⟩

/-- A joined edge retains its original chord's exact squared affine displacement.

The cached affine readback identifies both original endpoints. Their
retained dyadic position therefore gives the same signed-row quadrance
multiplied by the original squared parameter width.
-/
theorem joinedReadings_affine_displacement (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) :
    Gaussian.Norm.Basic.normSq (entry.2.1.2 - entry.2.2.2) =
      Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source entry.1.1).position).key.2 -
        (boundary.occurrence (cycle.source entry.1.1).position).key.1) * quarterRadius 1 path.sampling.depth := by
  obtain ⟨position, positionEq⟩ := polygon.joinedReadings_position member
  let chord := path.chords[position.val]'position.isLt
  have included : chord ∈ path.chords := List.getElem_mem position.isLt
  have actual := polygon.joinedReadings_affine member
  unfold Segment.affineEdge at actual
  rewrite [Segment.read, positionEq] at actual
  change (entry.2.1.2, entry.2.2.2) = (chord.1.affine entry.1.1, chord.2.affine entry.1.1) at actual
  exact (congrArg (fun edge : Canonical × Canonical => Gaussian.Norm.Basic.normSq (edge.1 - edge.2)) actual).trans
    ((Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans (path.affine_displacement chord included entry.1.1))

/-- Each joined target retains one actual endpoint owner with its original affine value and paid seam gap.

The original bounded chord identifies the unmodified endpoint. An absorbed
connector instead supplies its exact outgoing point while retaining the
incoming endpoint and the original seam comparison.
-/
private theorem joinedReadings_target_point (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) {position : Fin path.chords.length}
    (positionEq : entry.1.2 = some position)
    (seam : path.seamAccuracy ≤ (quarterRadius 1 path.sampling.depth) ^ 2) :
    ∃ (target : ParameterPoint overlaps path.sampling.stage) (row : Fin cycle.edges.length),
      entry.2.2 = (target.get row, target.affine row) ∧
        target.affine row = (path.chords[position.val]'position.isLt).2.affine entry.1.1 ∧
          Gaussian.Norm.Basic.normSq
            ((path.chords[position.val]'position.isLt).2.get entry.1.1 - target.get row) ≤
              (quarterRadius 1 path.sampling.depth) ^ 2 := by
  let chord := path.chords[position.val]'position.isLt
  rcases polygon.joinedReadings_target member positionEq with original | ⟨row, actual, middle⟩
  · refine ⟨chord.2, entry.1.1, original, rfl, ?_⟩
    rewrite [Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero]
    exact Arithmetic.sq_nonneg_direct _
  · refine ⟨path.first, overlaps.next row, actual,
      (path.seam_base row).symm.trans (congrArg Prod.snd middle).symm, ?_⟩
    have same : (path.chords[position.val]'position.isLt).2.get entry.1.1 = path.last.get row :=
      congrArg Prod.fst middle
    rewrite [same]
    exact (path.seam_close_bound row).le.trans seam

/-- Paid original residuals and seam gaps control both graph expansions of every retained joined edge.

The target provenance supplies either the original endpoint or the exact
outgoing seam point. Both original owners remain explicit when the shared
row coefficient is applied to the actual cached source and target values.
-/
theorem joinedReadings_bounds_of_paid (polygon : Polygon path)
    (residual : quarterRadius 1 path.sampling.stage + quarterRadius 1 path.sampling.stage ≤
      (quarterRadius 1 path.sampling.depth) ^ 2)
    (seam : path.seamAccuracy ≤ (quarterRadius 1 path.sampling.depth) ^ 2)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) :
    Gaussian.Norm.Basic.normSq (entry.2.1.1 - entry.2.2.1 -
      (GCD.derivative curve.polynomial).eval entry.2.2.2 * (entry.2.1.2 - entry.2.2.2) /
        (GCD.derivative path.sampling.powerPolynomial).eval entry.2.2.1) ≤
      16 * overlaps.remainderBound entry.1.1 1 1 * (quarterRadius 1 path.sampling.depth) ^ 2 ∧
    Gaussian.Norm.Basic.normSq (entry.2.2.1 - entry.2.1.1 -
      (GCD.derivative curve.polynomial).eval entry.2.1.2 * (entry.2.2.2 - entry.2.1.2) /
        (GCD.derivative path.sampling.powerPolynomial).eval entry.2.1.1) ≤
      16 * overlaps.remainderBound entry.1.1 1 1 * (quarterRadius 1 path.sampling.depth) ^ 2 ∧
    (overlaps.cap.neighborhoods.separation higher).margin *
        Gaussian.Norm.Basic.normSq (entry.2.1.2 - entry.2.2.2) / path.sampling.lipschitz ≤
      Gaussian.Norm.Basic.normSq ((GCD.derivative curve.polynomial).eval entry.2.2.2 *
        (entry.2.1.2 - entry.2.2.2) / (GCD.derivative path.sampling.powerPolynomial).eval entry.2.2.1) ∧
    (overlaps.cap.neighborhoods.separation higher).margin *
        Gaussian.Norm.Basic.normSq (entry.2.2.2 - entry.2.1.2) / path.sampling.lipschitz ≤
      Gaussian.Norm.Basic.normSq ((GCD.derivative curve.polynomial).eval entry.2.1.2 *
        (entry.2.2.2 - entry.2.1.2) / (GCD.derivative path.sampling.powerPolynomial).eval entry.2.1.1) := by
  obtain ⟨position, positionEq⟩ := polygon.joinedReadings_position member
  let chord := path.chords[position.val]'position.isLt
  have included : chord ∈ path.chords := List.getElem_mem position.isLt
  have small := (path.displacement chord included).le
  have source := polygon.joinedReadings_source member
  unfold Segment.parameterEdge Segment.affineEdge at source
  rewrite [Segment.read, positionEq, Segment.read, positionEq] at source
  change entry.2.1 = (chord.1.get entry.1.1, chord.1.affine entry.1.1) at source
  have targetData := polygon.joinedReadings_target_point member positionEq seam
  obtain ⟨target, row, actual, affine, gap⟩ := targetData
  have unit : 0 ≤ quarterRadius 1 path.sampling.depth ∧ quarterRadius 1 path.sampling.depth ≤ 1 :=
    ⟨quarterRadius_nonneg (by decide) _, quarterRadius_le_scale (by decide) _⟩
  rewrite [source, actual]
  exact ⟨chord.1.retarget_remainder_bound path.sampling chord.2 target entry.1.1 row
      unit small residual gap affine,
    chord.1.retarget_remainder_bound_at_source path.sampling chord.2 target entry.1.1 row
      unit small residual gap affine,
    chord.1.linear_displacement_lower path.sampling target entry.1.1 row,
    target.linear_displacement_lower path.sampling chord.1 row entry.1.1⟩

/-- Every actual prepared joined edge has quadratic graph remainders about both retained endpoints.

The original direction preparation computes the residual and seam budgets
internally. Each expansion uses the actual derivative at its cached base
vertex and the original row's same retained unit remainder coefficient.
-/
theorem joinedReadings_remainders {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) :
    Gaussian.Norm.Basic.normSq (entry.2.1.1 - entry.2.2.1 -
      (GCD.derivative curve.polynomial).eval entry.2.2.2 * (entry.2.1.2 - entry.2.2.2) /
        (GCD.derivative path.sampling.powerPolynomial).eval entry.2.2.1) ≤
      16 * overlaps.remainderBound entry.1.1 1 1 * (quarterRadius 1 path.sampling.depth) ^ 2 ∧
    Gaussian.Norm.Basic.normSq (entry.2.2.1 - entry.2.1.1 -
      (GCD.derivative curve.polynomial).eval entry.2.1.2 * (entry.2.2.2 - entry.2.1.2) /
        (GCD.derivative path.sampling.powerPolynomial).eval entry.2.1.1) ≤
      16 * overlaps.remainderBound entry.1.1 1 1 * (quarterRadius 1 path.sampling.depth) ^ 2 := by
  cases pathEq
  let refined := prepared.refineSeams
  have seam : refined.path.seamAccuracy ≤ (quarterRadius 1 refined.path.sampling.depth) ^ 2 :=
    (refined.path_seamAccuracy.trans_le prepared.refineSeams_accuracy_le).trans_eq
      (congrArg (fun depth => (quarterRadius 1 depth) ^ 2)
        (refined.path_depth.trans prepared.refineSeams_depth)).symm
  have bounds := polygon.joinedReadings_bounds_of_paid refined.path_residual_paid.le seam member
  exact ⟨bounds.1, bounds.2.1⟩

/-- Joined edges sharing their actual paired vertex have nonopposing common-vertex linearizations.

Their exact affine readbacks follow original oriented rectangle edges.
The shared affine point excludes opposite sides, while the retained unit
parameter order and common complex multiplier preserve nonnegative dot.
-/
theorem joinedReadings_nonopposing (polygon : Polygon path)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (joined : first.2.2 = last.2.1) :
    0 ≤
      ((GCD.derivative curve.polynomial).eval first.2.2.2 * (first.2.2.2 - first.2.1.2) /
        (GCD.derivative path.sampling.powerPolynomial).eval first.2.2.1).re *
      ((GCD.derivative curve.polynomial).eval last.2.1.2 * (last.2.2.2 - last.2.1.2) /
        (GCD.derivative path.sampling.powerPolynomial).eval last.2.1.1).re +
      ((GCD.derivative curve.polynomial).eval first.2.2.2 * (first.2.2.2 - first.2.1.2) /
        (GCD.derivative path.sampling.powerPolynomial).eval first.2.2.1).im *
      ((GCD.derivative curve.polynomial).eval last.2.1.2 * (last.2.2.2 - last.2.1.2) /
        (GCD.derivative path.sampling.powerPolynomial).eval last.2.1.1).im := by
  obtain ⟨firstPosition, firstChoice⟩ := polygon.joinedReadings_position firstMember
  obtain ⟨lastPosition, lastChoice⟩ := polygon.joinedReadings_position lastMember
  let firstChord := path.chords[firstPosition.val]'firstPosition.isLt
  let lastChord := path.chords[lastPosition.val]'lastPosition.isLt
  have firstIncluded : firstChord ∈ path.chords := List.getElem_mem firstPosition.isLt
  have lastIncluded : lastChord ∈ path.chords := List.getElem_mem lastPosition.isLt
  have firstEdge := polygon.joinedReadings_affine firstMember
  have lastEdge := polygon.joinedReadings_affine lastMember
  unfold Segment.affineEdge at firstEdge lastEdge
  rewrite [Segment.read, firstChoice] at firstEdge
  rewrite [Segment.read, lastChoice] at lastEdge
  change (first.2.1.2, first.2.2.2) = (firstChord.1.affine first.1.1, firstChord.2.affine first.1.1) at firstEdge
  change (last.2.1.2, last.2.2.2) = (lastChord.1.affine last.1.1, lastChord.2.affine last.1.1) at lastEdge
  have firstEnd : first.2.2.2 = firstChord.2.affine first.1.1 := congrArg Prod.snd firstEdge
  have lastStart : last.2.1.2 = lastChord.1.affine last.1.1 := congrArg Prod.fst lastEdge
  have sameAffine : first.2.2.2 = last.2.1.2 := congrArg Prod.snd joined
  have sameParameter : first.2.2.1 = last.2.1.1 := congrArg Prod.fst joined
  have shared := firstEnd.symm.trans (sameAffine.trans lastStart)
  let incoming := boundary.occurrence (cycle.source first.1.1).position
  let outgoing := boundary.occurrence (cycle.source last.1.1).position
  have lines : Affine.line incoming.key.1 (incoming.key.2 - incoming.key.1) firstChord.2.endpoint.parameter =
      Affine.line outgoing.key.1 (outgoing.key.2 - outgoing.key.1) lastChord.1.endpoint.parameter := by
    rewrite [firstChord.2.affine_eq, lastChord.1.affine_eq, Occurrence.point_eq, Occurrence.point_eq] at shared
    exact shared
  have original := PreparedBoxBoundary.boundaryEdges_dot_nonneg_at_point cells.depth
    (faces.holes[hole.val]'hole.isLt).cell.box (faces.holes[hole.val]'hole.isLt).cell.box_proper
    (boundary.key_hole_member (cycle.source first.1.1).position)
    (boundary.key_hole_member (cycle.source last.1.1).position)
    (1 - firstChord.2.endpoint.parameter) (1 - lastChord.1.endpoint.parameter)
    (by
      change Affine.line incoming.key.2 (incoming.key.1 - incoming.key.2) _ =
        Affine.line outgoing.key.2 (outgoing.key.1 - outgoing.key.2) _
      rewrite [Affine.Segment.line_reverse, Affine.Segment.line_reverse]
      exact lines)
  have keyBound : 0 ≤ (incoming.key.2 - incoming.key.1).re * (outgoing.key.2 - outgoing.key.1).re +
      (incoming.key.2 - incoming.key.1).im * (outgoing.key.2 - outgoing.key.1).im :=
    original.trans_eq (by
      change (incoming.key.1 - incoming.key.2).re * (outgoing.key.1 - outgoing.key.2).re +
        (incoming.key.1 - incoming.key.2).im * (outgoing.key.1 - outgoing.key.2).im = _
      simp only [-eq_self, -iff_self, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
      ring1)
  have affineIdentity :
      (firstChord.2.affine first.1.1 - firstChord.1.affine first.1.1).re *
          (lastChord.2.affine last.1.1 - lastChord.1.affine last.1.1).re +
        (firstChord.2.affine first.1.1 - firstChord.1.affine first.1.1).im *
          (lastChord.2.affine last.1.1 - lastChord.1.affine last.1.1).im =
      ((firstChord.2.endpoint.parameter - firstChord.1.endpoint.parameter) *
        (lastChord.2.endpoint.parameter - lastChord.1.endpoint.parameter)) *
          ((incoming.key.2 - incoming.key.1).re * (outgoing.key.2 - outgoing.key.1).re +
            (incoming.key.2 - incoming.key.1).im * (outgoing.key.2 - outgoing.key.1).im) := by
    rewrite [firstChord.2.affine_eq, firstChord.1.affine_eq, lastChord.2.affine_eq, lastChord.1.affine_eq,
      Occurrence.point_eq, Occurrence.point_eq, Occurrence.point_eq, Occurrence.point_eq]
    simp only [-eq_self, -iff_self, Affine.line, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1
  have affineBound := (Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct (path.ordered firstChord firstIncluded))
      (Arithmetic.sub_nonneg_direct (path.ordered lastChord lastIncluded))) keyBound).trans_eq affineIdentity.symm
  have actualDot := congrArg₂ (fun left right : Canonical × Canonical =>
    (left.2 - left.1).re * (right.2 - right.1).re + (left.2 - left.1).im * (right.2 - right.1).im)
      firstEdge lastEdge
  have cachedBound := affineBound.trans_eq actualDot.symm
  have multiply (source target left right : Canonical)
      (nonopposing : 0 ≤ left.re * right.re + left.im * right.im) :
      0 ≤ (source * left / target).re * (source * right / target).re +
        (source * left / target).im * (source * right / target).im := by
    have bounded := Arithmetic.mul_nonneg_direct (Gaussian.Norm.Basic.normSq_nonneg (source * target⁻¹))
      nonopposing
    exact bounded.trans_eq (by
      change _ = (source * left * target⁻¹).re * (source * right * target⁻¹).re +
        (source * left * target⁻¹).im * (source * right * target⁻¹).im
      simp only [-eq_self, -iff_self, Gaussian.Norm.Basic.normSq, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
      ring1)
  rewrite [← sameAffine] at cachedBound
  rewrite [← sameAffine, ← sameParameter]
  exact multiply _ _ _ _ cachedBound

/-- Both actual joined-edge linearizations dominate twice their same retained quadratic error budget.

The exact cached affine displacement and the original factor-thirty-two
row request pay each endpoint expansion separately. No additional spatial
search, seam refinement or derivative comparison is supplied by the caller.
-/
theorem joinedReadings_small {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) :
    2 * (16 * overlaps.remainderBound entry.1.1 1 1 *
      (quarterRadius 1 path.sampling.depth) ^ 2) <
      Gaussian.Norm.Basic.normSq ((GCD.derivative curve.polynomial).eval entry.2.2.2 *
        (entry.2.1.2 - entry.2.2.2) /
          (GCD.derivative path.sampling.powerPolynomial).eval entry.2.2.1) ∧
    2 * (16 * overlaps.remainderBound entry.1.1 1 1 *
      (quarterRadius 1 path.sampling.depth) ^ 2) <
      Gaussian.Norm.Basic.normSq ((GCD.derivative curve.polynomial).eval entry.2.1.2 *
        (entry.2.2.2 - entry.2.1.2) /
          (GCD.derivative path.sampling.powerPolynomial).eval entry.2.1.1) := by
  cases pathEq
  let refined := prepared.refineSeams
  let path := refined.path
  let width := quarterRadius 1 path.sampling.depth
  have seam : path.seamAccuracy ≤ width ^ 2 :=
    (refined.path_seamAccuracy.trans_le prepared.refineSeams_accuracy_le).trans_eq
      (congrArg (fun depth => (quarterRadius 1 depth) ^ 2)
        (refined.path_depth.trans prepared.refineSeams_depth)).symm
  have bounds := polygon.joinedReadings_bounds_of_paid refined.path_residual_paid.le seam member
  have firstLower := bounds.2.2.1
  have lastLower := bounds.2.2.2
  have actual := polygon.joinedReadings_affine_displacement member
  have reverse := (Gaussian.Norm.Bounds.normSq_sub_symm entry.2.2.2 entry.2.1.2).trans actual
  rewrite [actual] at firstLower
  rewrite [reverse] at lastLower
  have paid := refined.width_paid entry.1.1 refined.path_depth.ge
  rewrite [← refined.path_lipschitz] at paid
  have payment := ParameterSampling.DirectionPreparation.scaled_direction_budget _ _ _ _ _
    (Fraction.Order.Basic.le_refl (32 : Fraction.Rational)) path.sampling.lipschitz_positive
    (overlaps.remainderBound_positive entry.1.1 (show (0 : Fraction.Rational) < 1 by decide))
    (quarterRadius_pos (by decide) path.sampling.depth) paid
  have twice : 2 * (16 * overlaps.remainderBound entry.1.1 1 1 * width ^ 2) =
      32 * (overlaps.remainderBound entry.1.1 1 1 * width ^ 2) := by ring1
  exact ⟨twice.trans_lt (payment.trans_le firstLower), twice.trans_lt (payment.trans_le lastLower)⟩

/-- Every cached joined parameter edge is injective in its affine-line parameter.

Its actual source expansion has error strictly smaller than the retained
nonzero linear direction. The parameter displacement is therefore nonzero,
and the same rational affine line identifies equal parameter readings.
-/
theorem joined_parameter_injective {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    {edge : Canonical × Canonical} (member : edge ∈ polygon.joinedParameterEdges) :
    Function.Injective (Affine.line edge.1 (edge.2 - edge.1)) := by
  cases pathEq
  rewrite [polygon.joinedParameterEdges_eq] at member
  obtain ⟨entry, included, same⟩ := List.Map.mem_map.mp member
  cases same
  let path := prepared.refineSeams.path
  let error := 16 * overlaps.remainderBound entry.1.1 1 1 * (quarterRadius 1 path.sampling.depth) ^ 2
  have bounded := (joinedReadings_remainders prepared path rfl polygon included).2
  have small := (joinedReadings_small prepared path rfl polygon included).2
  have errorNonnegative : 0 ≤ error :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (show (0 : Fraction.Rational) ≤ 16 by decide)
        (overlaps.remainderBound_positive entry.1.1 (show (0 : Fraction.Rational) < 1 by decide)).le)
      (Arithmetic.sq_nonneg_direct _)
  have twice : error ≤ 2 * error :=
    (Fraction.Field.one_mul error).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (show (1 : Fraction.Rational) ≤ 2 by decide) errorNonnegative)
  have nonzero : entry.2.2.1 - entry.2.1.1 ≠ 0 := by
    intro zero
    rewrite [zero, Gaussian.Basic.zero_sub, Gaussian.Norm.Basic.normSq_neg] at bounded
    have impossible := (bounded.trans twice).trans_lt small
    exact impossible.2 (Fraction.Order.Basic.le_refl _)
  exact Affine.line_injective _ _ nonzero

/-- Two actual joined edges with the same retained middle vertex meet only at that vertex.

Both endpoint remainders use that same actual paired observation. Their
computed factor-thirty-two budgets and rectangle directions exclude a
nontrivial cancellation of the incoming and outgoing parameter vectors.
-/
theorem joinedReadings_point_eq_iff {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (joined : first.2.2 = last.2.1) {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime =
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime ↔ firstTime = 1 ∧ lastTime = 0 := by
  cases pathEq
  let path := prepared.refineSeams.path
  let firstLinear := (GCD.derivative curve.polynomial).eval first.2.2.2 * (first.2.2.2 - first.2.1.2) /
    (GCD.derivative path.sampling.powerPolynomial).eval first.2.2.1
  let lastLinear := (GCD.derivative curve.polynomial).eval last.2.1.2 * (last.2.2.2 - last.2.1.2) /
    (GCD.derivative path.sampling.powerPolynomial).eval last.2.1.1
  have reverse (first last firstBase lastBase source target : Canonical) :
      (last - first) - source * (lastBase - firstBase) / target =
        -(first - last - source * (firstBase - lastBase) / target) := by
    change (last - first) - source * (lastBase - firstBase) * target⁻¹ =
      -(first - last - source * (firstBase - lastBase) * target⁻¹)
    ring1
  have reverseLinear (first last source target : Canonical) :
      source * (first - last) / target = -(source * (last - first) / target) := by
    change source * (first - last) * target⁻¹ = -(source * (last - first) * target⁻¹)
    ring1
  have firstError := (joinedReadings_remainders prepared path rfl polygon firstMember).1
  have firstClose : Gaussian.Norm.Basic.normSq ((first.2.2.1 - first.2.1.1) - firstLinear) ≤
      16 * overlaps.remainderBound first.1.1 1 1 * (quarterRadius 1 path.sampling.depth) ^ 2 :=
    (congrArg Gaussian.Norm.Basic.normSq (reverse _ _ _ _ _ _)).trans_le
      ((Gaussian.Norm.Basic.normSq_neg _).trans_le firstError)
  have firstSmall := (joinedReadings_small prepared path rfl polygon firstMember).1
  have reverseNorm : Gaussian.Norm.Basic.normSq
      ((GCD.derivative curve.polynomial).eval first.2.2.2 * (first.2.1.2 - first.2.2.2) /
        (GCD.derivative path.sampling.powerPolynomial).eval first.2.2.1) =
          Gaussian.Norm.Basic.normSq firstLinear :=
    (congrArg Gaussian.Norm.Basic.normSq (reverseLinear _ _ _ _)).trans (Gaussian.Norm.Basic.normSq_neg _)
  have firstPaid := firstSmall.trans_eq reverseNorm
  have lastClose := (joinedReadings_remainders prepared path rfl polygon lastMember).2
  have lastPaid := (joinedReadings_small prepared path rfl polygon lastMember).2
  have sameParameter : first.2.2.1 = last.2.1.1 := congrArg Prod.fst joined
  change Gaussian.Norm.Basic.normSq ((last.2.2.1 - last.2.1.1) - lastLinear) ≤ _ at lastClose
  rewrite [← sameParameter] at lastClose
  constructor
  · intro same
    rewrite [← sameParameter] at same
    exact Affine.Segment.parameters_eq_join_of_approximations _ _ _ firstLinear lastLinear
      firstClose lastClose firstPaid lastPaid (polygon.joinedReadings_nonopposing firstMember lastMember joined)
      firstUnit lastUnit same
  · rintro ⟨rfl, rfl⟩
    rewrite [Affine.Segment.line_segment_one, Affine.Segment.line_segment_zero, sameParameter]
    rfl

/-- Consecutive actual cached joined edges intersect only at their retained shared endpoint.

The original ordered cache word supplies its paired endpoint incidence.
Both geometric edges may have absorbed their own seam connector; their
bounds are computed from the same original preparation in either case.
-/
theorem joined_consecutive_point_eq_iff {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    (first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical)))
    (before after : List (Segment path × ((Canonical × Canonical) × (Canonical × Canonical))))
    (word : polygon.joinedReadings = before ++ first :: last :: after)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime =
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime ↔ firstTime = 1 ∧ lastTime = 0 := by
  cases pathEq
  have firstMember : first ∈ polygon.joinedReadings := by
    rewrite [word]
    exact List.Membership.mem_append.mpr (Or.inr (.head _))
  have lastMember : last ∈ polygon.joinedReadings := by
    rewrite [word]
    exact List.Membership.mem_append.mpr (Or.inr (.tail _ (.head _)))
  exact joinedReadings_point_eq_iff prepared _ rfl polygon firstMember lastMember
    (polygon.joined_closed.adjacent_word word) firstUnit lastUnit

/-- The final and first actual joined edges meet only at their same original closed anchor.

The retained word's head and final occurrence supply both original owners.
Its exact paired closure identifies their common endpoint before applying
the same two-sided geometric comparison as every other joined pair.
-/
theorem joined_cyclic_point_eq_iff {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    (first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical)))
    (middle : List (Segment path × ((Canonical × Canonical) × (Canonical × Canonical))))
    (word : polygon.joinedReadings = last :: (middle ++ [first]))
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime =
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime ↔ firstTime = 1 ∧ lastTime = 0 := by
  cases pathEq
  have firstMember : first ∈ polygon.joinedReadings := by
    rewrite [word]
    exact .tail _ (List.Membership.mem_append.mpr (Or.inr (.head _)))
  have lastMember : last ∈ polygon.joinedReadings := by
    rewrite [word]
    exact .head _
  have closed := polygon.joined_closed
  rewrite [word] at closed
  have start := closed.cons_start
  obtain ⟨_point, _initial, ending⟩ := closed.cons_tail.split_append
  have finish := ending.cons_tail.nil_eq
  exact joinedReadings_point_eq_iff prepared _ rfl polygon firstMember lastMember
    (finish.trans start) firstUnit lastUnit

/-- Every actual prepared joined segment satisfies the curve equation to the same paid quadratic width budget.

Both original endpoint equations and cached Taylor coefficients control
interpolation in the synchronized affine and parameter channels. The
seam target retains its original affine point and the same fourth-order
gap, so twice the original row coefficient pays the complete segment.
-/
theorem joinedReadings_residual {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      (curve.polynomial.eval (Affine.line entry.2.1.2 (entry.2.2.2 - entry.2.1.2) time) -
        (Affine.line entry.2.1.1 (entry.2.2.1 - entry.2.1.1) time) ^ sheets) ≤
      2 * overlaps.remainderBound entry.1.1 1 1 * (quarterRadius 1 path.sampling.depth) ^ 2 := by
  cases pathEq
  let refined := prepared.refineSeams
  have seam : refined.path.seamAccuracy ≤ (quarterRadius 1 refined.path.sampling.depth) ^ 2 :=
    (refined.path_seamAccuracy.trans_le prepared.refineSeams_accuracy_le).trans_eq
      (congrArg (fun depth => (quarterRadius 1 depth) ^ 2)
        (refined.path_depth.trans prepared.refineSeams_depth)).symm
  obtain ⟨position, positionEq⟩ := polygon.joinedReadings_position member
  let chord := refined.path.chords[position.val]'position.isLt
  have included : chord ∈ refined.path.chords := List.getElem_mem position.isLt
  have source := polygon.joinedReadings_source member
  unfold Segment.parameterEdge Segment.affineEdge at source
  rewrite [Segment.read, positionEq, Segment.read, positionEq] at source
  change entry.2.1 = (chord.1.get entry.1.1, chord.1.affine entry.1.1) at source
  obtain ⟨target, row, actual, affine, gap⟩ := polygon.joinedReadings_target_point member positionEq seam
  rewrite [source, actual]
  exact chord.1.retarget_segment_residual_bound refined.path.sampling chord.2 target entry.1.1 row
    ⟨quarterRadius_nonneg (by decide) _, quarterRadius_le_scale (by decide) _⟩
    (refined.path.displacement chord included).le refined.path_residual_paid.le gap affine unit

/-- A complete initial joined segment stays inside its actual predecessor's retained incoming sheet box.

Both original chord endpoints have the displayed short initial parameters.
The target may be the exact outgoing observation supplied by an absorbed
cyclic connector. Its same retained seam payment and the original common
movement receipt keep both endpoints in the predecessor's box; convexity
then covers the entire actual joined segment.
-/
theorem joinedReadings_inside_predecessor {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) {position : Fin path.chords.length}
    (positionEq : entry.1.2 = some position) (index : Fin cycle.edges.length)
    (rowEq : entry.1.1 = overlaps.next index)
    (sourceSmall : (path.chords[position.val]'position.isLt).1.endpoint.parameter ^ 2 ≤
      quarterRadius 1 path.sampling.depth)
    (targetSmall : (path.chords[position.val]'position.isLt).2.endpoint.parameter ^ 2 ≤
      quarterRadius 1 path.sampling.depth)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    (path.last.sheetBox index).Contains
      (Affine.line entry.2.1.1 (entry.2.2.1 - entry.2.1.1) time) := by
  cases pathEq
  let path := prepared.refineSeams.path
  let chord := path.chords[position.val]'position.isLt
  let width := quarterRadius 1 path.sampling.depth
  let clearance := path.seams.clearance index
  have source := polygon.joinedReadings_source member
  unfold Segment.parameterEdge Segment.affineEdge at source
  rewrite [Segment.read, positionEq, Segment.read, positionEq] at source
  change entry.2.1 = (chord.1.get entry.1.1, chord.1.affine entry.1.1) at source
  have sourceRead : entry.2.1.1 = chord.1.get (overlaps.next index) :=
    (congrArg Prod.fst source).trans (congrArg chord.1.get rowEq)
  have sourceInside : (path.last.sheetBox index).Contains entry.2.1.1 :=
    sourceRead.symm ▸ prepared.refineSeams_inside_predecessor index chord.1 sourceSmall
  have seam : path.seamAccuracy ≤ width ^ 2 :=
    (prepared.refineSeams.path_seamAccuracy.trans_le prepared.refineSeams_accuracy_le).trans_eq
      (congrArg (fun depth => (quarterRadius 1 depth) ^ 2)
        (prepared.refineSeams.path_depth.trans prepared.refineSeams_depth)).symm
  obtain ⟨target, row, actual, _affine, gap⟩ := polygon.joinedReadings_target_point member positionEq seam
  have targetNear : Gaussian.Norm.Basic.normSq (chord.2.get entry.1.1 - path.last.get index) < clearance / 32 :=
    (congrArg Gaussian.Norm.Basic.normSq (congrArg (fun selected => chord.2.get selected - path.last.get index)
      rowEq)).trans_lt (prepared.refineSeams_near_predecessor index chord.2 targetSmall)
  have widthNonneg := quarterRadius_nonneg (show (0 : Fraction.Rational) ≤ 1 by decide) path.sampling.depth
  have widthLeOne := quarterRadius_le_scale (show (0 : Fraction.Rational) ≤ 1 by decide) path.sampling.depth
  have squareSmall : width ^ 2 ≤ width := by
    rewrite [pow_two]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct widthLeOne widthNonneg).trans_eq (Fraction.Field.one_mul _)
  have paid : width < clearance / 64 :=
    (prepared.refineSeams.width_paid_clearance index prepared.refineSeams.path_depth.ge).trans_eq
      (congrArg (fun value : Fraction.Rational => value / 64) (prepared.refineSeams.path_clearance index).symm)
  have smallGap : Gaussian.Norm.Basic.normSq (target.get row - chord.2.get entry.1.1) ≤ clearance / 64 :=
    ((Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le gap).trans (squareSmall.trans paid.le)
  have combined := (Gaussian.Norm.Bounds.normSq_sub_le_via
    (target.get row) (chord.2.get entry.1.1) (path.last.get index)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct smallGap targetNear.le)
        (show (0 : Fraction.Rational) ≤ 2 by decide))
  have quarter64 : clearance / 64 ≤ clearance / 4 :=
    Fraction.Order.Field.div_le_div_of_nonneg_left_direct (path.seams.clearance_positive index).le
      (Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide))
      (Fraction.Cast.Order.natCast_le_direct (m := 4) (n := 64) (by decide))
  have quarter32 : clearance / 32 ≤ clearance / 4 :=
    Fraction.Order.Field.div_le_div_of_nonneg_left_direct (path.seams.clearance_positive index).le
      (Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide))
      (Fraction.Cast.Order.natCast_le_direct (m := 4) (n := 32) (by decide))
  have allowance : 2 * (clearance / 64 + clearance / 32) ≤ clearance :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct quarter64 quarter32)
      (show (0 : Fraction.Rational) ≤ 2 by decide)).trans_eq
        ((show 2 * (clearance / 4 + clearance / 4) = (clearance / 4) * 4 by ring1).trans
          (Fraction.Field.div_mul_cancel_of_ne clearance 4
            (Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide)).ne'))
  have targetInside : (path.last.sheetBox index).Contains entry.2.2.1 :=
    (congrArg Prod.fst actual).symm ▸ path.contains_of_near_last index (combined.trans allowance)
  exact Box.contains_line sourceInside targetInside unit

/-- The actual first joined chord of a successor lies wholly in its predecessor's original incoming sheet box.

The original bounded chord position supplies both small-parameter bounds
from the retained zero endpoint and exact dyadic displacement. The result
also includes a target retargeted by the final connector of a one-chord row.
-/
theorem joinedReadings_first_inside_predecessor {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) {position : Fin path.chords.length}
    (positionEq : entry.1.2 = some position) (initial : position.val = 0)
    (index : Fin cycle.edges.length) (rowEq : entry.1.1 = overlaps.next index)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    (path.last.sheetBox index).Contains
      (Affine.line entry.2.1.1 (entry.2.2.1 - entry.2.1.1) time) := by
  let chord := path.chords[position.val]'position.isLt
  have zero := path.first_chord_time position initial
  have sourceSmall : chord.1.endpoint.parameter ^ 2 ≤ quarterRadius 1 path.sampling.depth := by
    change (path.chords[position.val]'position.isLt).1.endpoint.parameter ^ 2 ≤ _
    rewrite [zero]
    exact (show (0 : Fraction.Rational) ^ 2 = 0 by rfl).trans_le (quarterRadius_nonneg (by decide) _)
  have reverse : chord.2.endpoint.parameter ^ 2 =
      (chord.1.endpoint.parameter - chord.2.endpoint.parameter) ^ 2 := by
    change _ = ((path.chords[position.val]'position.isLt).1.endpoint.parameter - chord.2.endpoint.parameter) ^ 2
    rewrite [zero]
    ring1
  have targetSmall := (reverse.trans (path.displacement chord (List.getElem_mem position.isLt))).le
  exact polygon.joinedReadings_inside_predecessor prepared path pathEq member positionEq index rowEq
    sourceSmall targetSmall unit

/-- A first outgoing joined segment avoids every distinct incoming row over its actual predecessor's base occurrence.

The outgoing segment stays in the predecessor's original sheet box.
The other incoming row retains its own box, and distinct packet rows at
the same base occurrence have distinct actual sheets and separated boxes.
-/
theorem joined_ne_of_nonmatching_predecessor {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    {position : Fin path.chords.length} (positionEq : last.1.2 = some position) (initial : position.val = 0)
    (predecessor : Fin cycle.edges.length) (rowEq : last.1.1 = overlaps.next predecessor)
    (basePosition : (cycle.source first.1.1).position = (cycle.source predecessor).position)
    (different : first.1.1 ≠ predecessor)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime := by
  have distinctSheets : (cycle.source first.1.1).sheet ≠ (cycle.source predecessor).sheet := by
    intro sameSheet
    exact different (cycle.source_index_eq basePosition sameSheet)
  exact (path.first.sheetBox_separated path.last basePosition distinctSheets).points_ne
    (polygon.joinedReadings_inside_sheetBox firstMember firstUnit)
    (polygon.joinedReadings_first_inside_predecessor prepared path pathEq lastMember positionEq initial
      predecessor rowEq lastUnit)

/-- The retained common affine step separates two complete joined parameter segments from arbitrary rows.

The common spatial request pays each original row coefficient against the
same positive squared step. Its two actual curve residuals then contradict
the original source inverse bound at coincident parameter readings. One
common affine gap suffices for both independently retained rows.
-/
theorem joined_ne_of_affine_gap {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (gap : prepared.stepBound * quarterRadius 1 path.sampling.depth ≤
      Gaussian.Norm.Basic.normSq
        (Affine.line first.2.1.2 (first.2.2.2 - first.2.1.2) firstTime -
          Affine.line last.2.1.2 (last.2.2.2 - last.2.1.2) lastTime)) :
    Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime := by
  cases pathEq
  intro same
  let refined := prepared.refineSeams
  let path := refined.path
  let width := quarterRadius 1 path.sampling.depth
  let coefficient (row : Fin cycle.edges.length) := overlaps.remainderBound row 1 1
  let direction := prepared.stepBound
  let firstBase := Affine.line first.2.1.2 (first.2.2.2 - first.2.1.2) firstTime
  let lastBase := Affine.line last.2.1.2 (last.2.2.2 - last.2.1.2) lastTime
  let distance := Gaussian.Norm.Basic.normSq (firstBase - lastBase)
  let margin := (overlaps.cap.neighborhoods.separation higher).margin
  have inverse := (Fraction.Order.Field.le_div_iff_pos (neighborhoods.separation higher).margin_pos).mp
    (domains.inverse_bound (faces.holes[hole.val]'hole.isLt).index
      (polygon.joinedReadings_affine_inside firstMember firstUnit)
      (polygon.joinedReadings_affine_inside lastMember lastUnit))
  have marginEq := congrArg (fun family : Neighborhoods curve => (family.separation higher).margin)
    overlaps.cap.neighborhoods_eq
  rewrite [← marginEq] at inverse
  have firstError := joinedReadings_residual prepared path rfl polygon firstMember firstUnit
  have lastResidual := joinedReadings_residual prepared path rfl polygon lastMember lastUnit
  have lastError := (congrArg (fun point : Canonical =>
    Gaussian.Norm.Basic.normSq (curve.polynomial.eval lastBase - point ^ sheets)) same).trans_le lastResidual
  have values := (Gaussian.Norm.Bounds.normSq_sub_le_via
    (curve.polynomial.eval firstBase)
    ((Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime) ^ sheets)
    (curve.polynomial.eval lastBase)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct firstError ((Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le lastError))
        (show (0 : Fraction.Rational) ≤ 2 by decide))
  have upper : margin * distance ≤
      16 * (coefficient first.1.1 * width ^ 2 + coefficient last.1.1 * width ^ 2) :=
    (Fraction.Field.mul_comm _ _).trans_le (inverse.trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct values
        (show (0 : Fraction.Rational) ≤ 4 by decide)).trans_eq (by
          change 4 * (2 * (2 * coefficient first.1.1 * width ^ 2 +
            2 * coefficient last.1.1 * width ^ 2)) =
              16 * (coefficient first.1.1 * width ^ 2 + coefficient last.1.1 * width ^ 2)
          ring1)))
  have paid (row : Fin cycle.edges.length) :
      32 * (coefficient row * width ^ 2) < margin * distance := by
    have widthPaid := refined.width_paid_common row refined.path_depth.ge
    rewrite [prepared.refineSeams_stepBound] at widthPaid
    rewrite [← refined.path_lipschitz] at widthPaid
    have small := ParameterSampling.DirectionPreparation.scaled_direction_budget
      (factor := 32) margin direction path.sampling.lipschitz (coefficient row) width
      (Fraction.Order.Basic.le_refl _) path.sampling.lipschitz_positive
      (overlaps.remainderBound_positive row (show (0 : Fraction.Rational) < 1 by decide))
      (quarterRadius_pos (by decide) path.sampling.depth) widthPaid
    have nonnegative : 0 ≤ margin * (direction * width) :=
      Arithmetic.mul_nonneg_direct (overlaps.cap.neighborhoods.separation higher).margin_pos.le
        (Arithmetic.mul_nonneg_direct prepared.stepBound_positive.le (quarterRadius_nonneg (by decide) _))
    have quotient : margin * (direction * width) / path.sampling.lipschitz ≤
        margin * (direction * width) :=
      (Fraction.Order.Field.div_le_iff_pos path.sampling.lipschitz_positive).mpr
        ((Fraction.Field.mul_one_direct _).symm.trans_le
          (Arithmetic.mul_le_mul_of_nonneg_left_direct path.sampling.one_le_lipschitz nonnegative))
    exact (small.trans_le quotient).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct gap
        (overlaps.cap.neighborhoods.separation higher).margin_pos.le)
  have combined := Arithmetic.add_lt_add_direct (paid first.1.1) (paid last.1.1)
  have left : 32 * (coefficient first.1.1 * width ^ 2) + 32 * (coefficient last.1.1 * width ^ 2) =
      32 * (coefficient first.1.1 * width ^ 2 + coefficient last.1.1 * width ^ 2) := by ring1
  have right : margin * distance + margin * distance = 2 * (margin * distance) := by ring1
  have strict := left.symm.trans_lt (combined.trans_eq right)
  have doubled := Arithmetic.mul_le_mul_of_nonneg_left_direct upper (show (0 : Fraction.Rational) ≤ 2 by decide)
  have scalar : 2 * (16 * (coefficient first.1.1 * width ^ 2 + coefficient last.1.1 * width ^ 2)) =
      32 * (coefficient first.1.1 * width ^ 2 + coefficient last.1.1 * width ^ 2) := by ring1
  have impossible := (doubled.trans_eq scalar).trans_lt strict
  exact impossible.not_ge (Fraction.Order.Basic.le_refl _)

/-- Original row edges sharing their affine vertex give both endpoint-distance lower bounds throughout.

The retained affine readings stay on the two original perimeter edges.
Their forward directions have nonnegative dot product, so the squared
separation dominates each row's squared distance from that common vertex.
-/
theorem joinedReadings_vertex_gap (polygon : Polygon path)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (baseJoin : (boundary.occurrence (cycle.source first.1.1).position).key.2 =
      (boundary.occurrence (cycle.source last.1.1).position).key.1)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Gaussian.Norm.Basic.normSq
        ((boundary.occurrence (cycle.source first.1.1).position).key.2 -
          (boundary.occurrence (cycle.source first.1.1).position).key.1) *
        (1 - first.1.parameter firstTime) ^ 2 ≤
      Gaussian.Norm.Basic.normSq
        (Affine.line first.2.1.2 (first.2.2.2 - first.2.1.2) firstTime -
          Affine.line last.2.1.2 (last.2.2.2 - last.2.1.2) lastTime) ∧
    Gaussian.Norm.Basic.normSq
        ((boundary.occurrence (cycle.source last.1.1).position).key.2 -
          (boundary.occurrence (cycle.source last.1.1).position).key.1) *
        (last.1.parameter lastTime) ^ 2 ≤
      Gaussian.Norm.Basic.normSq
        (Affine.line first.2.1.2 (first.2.2.2 - first.2.1.2) firstTime -
          Affine.line last.2.1.2 (last.2.2.2 - last.2.1.2) lastTime) := by
  let incoming := boundary.occurrence (cycle.source first.1.1).position
  let outgoing := boundary.occurrence (cycle.source last.1.1).position
  change incoming.key.2 = outgoing.key.1 at baseJoin
  have firstBase := (congrArg (fun edge : Canonical × Canonical =>
    Affine.line edge.1 (edge.2 - edge.1) firstTime) (polygon.joinedReadings_affine firstMember)).trans
      (first.1.affine_eq firstTime)
  have lastBase := (congrArg (fun edge : Canonical × Canonical =>
    Affine.line edge.1 (edge.2 - edge.1) lastTime) (polygon.joinedReadings_affine lastMember)).trans
      (last.1.affine_eq lastTime)
  have original := PreparedBoxBoundary.boundaryEdges_dot_nonneg_at_point cells.depth
    (faces.holes[hole.val]'hole.isLt).cell.box (faces.holes[hole.val]'hole.isLt).cell.box_proper
    (boundary.key_hole_member (cycle.source first.1.1).position)
    (boundary.key_hole_member (cycle.source last.1.1).position) 0 1 (by
      change Affine.line incoming.key.2 (incoming.key.1 - incoming.key.2) 0 =
        Affine.line outgoing.key.2 (outgoing.key.1 - outgoing.key.2) 1
      rewrite [Affine.Segment.line_segment_zero, Affine.Segment.line_segment_one]
      exact baseJoin)
  let dot := (incoming.key.2 - incoming.key.1).re * (outgoing.key.2 - outgoing.key.1).re +
    (incoming.key.2 - incoming.key.1).im * (outgoing.key.2 - outgoing.key.1).im
  have dotNonnegative : 0 ≤ dot := original.trans_eq (by
    change (incoming.key.1 - incoming.key.2).re * (outgoing.key.1 - outgoing.key.2).re +
      (incoming.key.1 - incoming.key.2).im * (outgoing.key.1 - outgoing.key.2).im = dot
    dsimp only [dot]
    simp only [-eq_self, -iff_self, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1)
  let firstParameter := first.1.parameter firstTime
  let lastParameter := last.1.parameter lastTime
  let firstTerm := Gaussian.Norm.Basic.normSq (incoming.key.2 - incoming.key.1) * (1 - firstParameter) ^ 2
  let lastTerm := Gaussian.Norm.Basic.normSq (outgoing.key.2 - outgoing.key.1) * lastParameter ^ 2
  let mixed := (2 * ((1 - firstParameter) * lastParameter)) * dot
  have firstPositive : 0 ≤ firstTerm := Arithmetic.mul_nonneg_direct (Gaussian.Norm.Basic.normSq_nonneg _)
    (Arithmetic.sq_nonneg_direct _)
  have lastPositive : 0 ≤ lastTerm := Arithmetic.mul_nonneg_direct (Gaussian.Norm.Basic.normSq_nonneg _)
    (Arithmetic.sq_nonneg_direct _)
  have mixedPositive : 0 ≤ mixed := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (show (0 : Fraction.Rational) ≤ 2 by decide)
      (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct (first.1.parameter_inside firstUnit).2)
        (last.1.parameter_inside lastUnit).1)) dotNonnegative
  have identity : Gaussian.Norm.Basic.normSq
      (Affine.line first.2.1.2 (first.2.2.2 - first.2.1.2) firstTime -
        Affine.line last.2.1.2 (last.2.2.2 - last.2.1.2) lastTime) = firstTerm + lastTerm + mixed := by
    rewrite [firstBase, lastBase, Occurrence.point_eq, Occurrence.point_eq]
    dsimp only [firstTerm, lastTerm, mixed, dot, firstParameter, lastParameter]
    rewrite [← baseJoin]
    simp only [-eq_self, -iff_self, Gaussian.Norm.Basic.normSq, Affine.line,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1
  constructor
  · exact Arithmetic.le_of_sub_nonneg_direct
      (((Fraction.Field.zero_add 0).symm.trans_le
        (Arithmetic.add_le_add_direct lastPositive mixedPositive)).trans_eq (by rewrite [identity]; ring1))
  · exact Arithmetic.le_of_sub_nonneg_direct
      (((Fraction.Field.zero_add 0).symm.trans_le
        (Arithmetic.add_le_add_direct firstPositive mixedPositive)).trans_eq (by rewrite [identity]; ring1))

/-- A full dyadic gap from a shared original affine vertex gives the common affine distance floor.

Either original row's endpoint parameter supplies a squared gap. Its same
retained affine-step lower bound and the two original vertex-distance
inequalities control the complete affine readings on both closed segments.
-/
theorem joinedReadings_vertex_affine_gap {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (polygon : Polygon path)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (baseJoin : (boundary.occurrence (cycle.source first.1.1).position).key.2 =
      (boundary.occurrence (cycle.source last.1.1).position).key.1)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (gap : quarterRadius 1 path.sampling.depth ≤ (1 - first.1.parameter firstTime) ^ 2 ∨
      quarterRadius 1 path.sampling.depth ≤ (last.1.parameter lastTime) ^ 2) :
    prepared.stepBound * quarterRadius 1 path.sampling.depth ≤
      Gaussian.Norm.Basic.normSq
        (Affine.line first.2.1.2 (first.2.2.2 - first.2.1.2) firstTime -
          Affine.line last.2.1.2 (last.2.2.2 - last.2.1.2) lastTime) := by
  have affine := polygon.joinedReadings_vertex_gap firstMember lastMember baseJoin firstUnit lastUnit
  rcases gap with incoming | outgoing
  · exact ((Arithmetic.mul_le_mul_of_nonneg_right_direct (prepared.stepBound_le first.1.1)
      (quarterRadius_nonneg (by decide) path.sampling.depth)).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct incoming (Gaussian.Norm.Basic.normSq_nonneg _))).trans affine.1
  · exact ((Arithmetic.mul_le_mul_of_nonneg_right_direct (prepared.stepBound_le last.1.1)
      (quarterRadius_nonneg (by decide) path.sampling.depth)).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct outgoing (Gaussian.Norm.Basic.normSq_nonneg _))).trans affine.2

/-- One full dyadic parameter gap from a shared original base vertex separates the actual joined segments.

Either incoming or outgoing distance supplies the common affine gap. Both
original row coefficients use the same retained common-step preparation,
independently of the two actual transported sheet labels.
-/
theorem joined_ne_of_vertex_gap {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (baseJoin : (boundary.occurrence (cycle.source first.1.1).position).key.2 =
      (boundary.occurrence (cycle.source last.1.1).position).key.1)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (gap : quarterRadius 1 path.sampling.depth ≤ (1 - first.1.parameter firstTime) ^ 2 ∨
      quarterRadius 1 path.sampling.depth ≤ (last.1.parameter lastTime) ^ 2) :
    Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime := by
  exact joined_ne_of_affine_gap prepared path pathEq polygon firstMember lastMember firstUnit lastUnit
    (joinedReadings_vertex_affine_gap prepared path polygon firstMember lastMember baseJoin firstUnit lastUnit gap)

/-- A directed base join separates complete joined segments unless the outgoing row is the actual cyclic successor.

A positive outgoing chord index supplies a full original parameter gap.
At the first chord, the actual predecessor has the same incoming boundary
position, and its distinct retained sheet box separates the complete
outgoing segment from the other incoming row.
-/
theorem joined_ne_of_nonmatching_join {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (baseJoin : (boundary.occurrence (cycle.source first.1.1).position).key.2 =
      (boundary.occurrence (cycle.source last.1.1).position).key.1)
    (different : last.1.1 ≠ overlaps.next first.1.1)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime := by
  obtain ⟨position, positionEq⟩ := polygon.joinedReadings_position lastMember
  by_cases initial : position.val = 0
  · apply polygon.joined_ne_of_nonmatching_predecessor prepared path pathEq firstMember lastMember
      positionEq initial (overlaps.previous last.1.1) (overlaps.next_previous last.1.1).symm
      (overlaps.previous_position first.1.1 last.1.1 baseJoin) ?_ firstUnit lastUnit
    intro same
    exact different ((congrArg overlaps.next same).trans (overlaps.next_previous last.1.1)).symm
  · apply polygon.joined_ne_of_vertex_gap prepared path pathEq firstMember lastMember baseJoin firstUnit lastUnit
    apply Or.inr
    unfold Segment.parameter
    rewrite [positionEq]
    exact path.parameter_gap_from_source_index position (Nat.pos_of_ne_zero initial) lastUnit

/-- An intersection across a directed base join uses the incoming final chord and outgoing initial chord.

Any remaining incoming successor or outgoing predecessor supplies a full
dyadic parameter gap on the same original word. The retained common-step
payment excludes that intersection, leaving exactly the two endpoint
positions without a supplied chord decomposition.
-/
theorem joined_join_positions_of_point_eq {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (baseJoin : (boundary.occurrence (cycle.source first.1.1).position).key.2 =
      (boundary.occurrence (cycle.source last.1.1).position).key.1)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (same : Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime =
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime) :
    ∃ firstPosition lastPosition : Fin path.chords.length,
      first.1.2 = some firstPosition ∧ last.1.2 = some lastPosition ∧
        firstPosition.val + 1 = path.chords.length ∧ lastPosition.val = 0 := by
  obtain ⟨firstPosition, firstSelected⟩ := polygon.joinedReadings_position firstMember
  obtain ⟨lastPosition, lastSelected⟩ := polygon.joinedReadings_position lastMember
  refine ⟨firstPosition, lastPosition, firstSelected, lastSelected, ?_, ?_⟩
  · rcases Nat.lt_or_eq_of_le firstPosition.isLt with following | terminal
    · have gap : quarterRadius 1 path.sampling.depth ≤ (1 - first.1.parameter firstTime) ^ 2 := by
        unfold Segment.parameter
        rewrite [firstSelected]
        exact path.parameter_gap_to_target_index firstPosition following firstUnit
      exact False.elim (polygon.joined_ne_of_vertex_gap prepared path pathEq firstMember lastMember baseJoin
        firstUnit lastUnit (Or.inl gap) same)
    · exact terminal
  · rcases Nat.eq_zero_or_pos lastPosition.val with initial | preceding
    · exact initial
    · have gap : quarterRadius 1 path.sampling.depth ≤ (last.1.parameter lastTime) ^ 2 := by
        unfold Segment.parameter
        rewrite [lastSelected]
        exact path.parameter_gap_from_source_index lastPosition preceding lastUnit
      exact False.elim (polygon.joined_ne_of_vertex_gap prepared path pathEq firstMember lastMember baseJoin
        firstUnit lastUnit (Or.inr gap) same)

/-- A retained chord following the incoming interval excludes intersection across the shared original base vertex.

The complete original chord word supplies a full dyadic gap to the vertex.
The outgoing reading may lie anywhere in its unit interval and carry any
transported sheet label; the common affine-step payment handles both rows.
-/
theorem joined_ne_of_following_chord {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (baseJoin : (boundary.occurrence (cycle.source first.1.1).position).key.2 =
      (boundary.occurrence (cycle.source last.1.1).position).key.1)
    (position : Fin path.chords.length) (selected : first.1.2 = some position)
    (following : ParameterChord overlaps path.sampling.stage)
    (before between after : List (ParameterChord overlaps path.sampling.stage))
    (word : path.chords = before ++ (path.chords[position.val]'position.isLt) ::
      (between ++ following :: after))
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime := by
  apply joined_ne_of_vertex_gap prepared path pathEq polygon firstMember lastMember baseJoin firstUnit lastUnit
  apply Or.inl
  unfold Segment.parameter
  rewrite [selected]
  exact path.parameter_gap_to_target _ following before between after word firstUnit

/-- A retained chord preceding the outgoing interval excludes intersection across the shared original base vertex.

The complete original chord word supplies a full dyadic gap from zero.
The incoming reading may lie anywhere in its unit interval, independently
of either original transported sheet label.
-/
theorem joined_ne_of_preceding_chord {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (baseJoin : (boundary.occurrence (cycle.source first.1.1).position).key.2 =
      (boundary.occurrence (cycle.source last.1.1).position).key.1)
    (position : Fin path.chords.length) (selected : last.1.2 = some position)
    (preceding : ParameterChord overlaps path.sampling.stage)
    (before between after : List (ParameterChord overlaps path.sampling.stage))
    (word : path.chords = before ++ preceding ::
      (between ++ (path.chords[position.val]'position.isLt) :: after))
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime := by
  apply joined_ne_of_vertex_gap prepared path pathEq polygon firstMember lastMember baseJoin firstUnit lastUnit
  apply Or.inr
  unfold Segment.parameter
  rewrite [selected]
  exact path.parameter_gap_from_source preceding _ before between after word lastUnit

/-- An intervening original chord gives two same-row joined readings the common affine distance floor.

The original bounded positions retain their actual affine endpoint
readbacks. The connected chord word and its skipped dyadic step control
every pair of unit parameters, including readings whose targets absorbed
the following original seam.
-/
theorem joinedReadings_nonadjacent_affine_gap {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (polygon : Polygon path)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (sameRow : first.1.1 = last.1.1)
    (firstPosition lastPosition : Fin path.chords.length)
    (firstSelected : first.1.2 = some firstPosition) (lastSelected : last.1.2 = some lastPosition)
    (skipped : ParameterChord overlaps path.sampling.stage)
    (before between after : List (ParameterChord overlaps path.sampling.stage))
    (word : path.chords = before ++ (path.chords[firstPosition.val]'firstPosition.isLt) ::
      (between ++ skipped :: (path.chords[lastPosition.val]'lastPosition.isLt) :: after))
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    prepared.stepBound * quarterRadius 1 path.sampling.depth ≤
      Gaussian.Norm.Basic.normSq
        (Affine.line first.2.1.2 (first.2.2.2 - first.2.1.2) firstTime -
          Affine.line last.2.1.2 (last.2.2.2 - last.2.1.2) lastTime) := by
  let firstChord := path.chords[firstPosition.val]'firstPosition.isLt
  let lastChord := path.chords[lastPosition.val]'lastPosition.isLt
  have firstIncluded : firstChord ∈ path.chords := List.getElem_mem firstPosition.isLt
  have lastIncluded : lastChord ∈ path.chords := List.getElem_mem lastPosition.isLt
  have firstActual := polygon.joinedReadings_affine firstMember
  have lastActual := polygon.joinedReadings_affine lastMember
  unfold Segment.affineEdge at firstActual lastActual
  rewrite [Segment.read, firstSelected] at firstActual
  rewrite [Segment.read, lastSelected] at lastActual
  change (first.2.1.2, first.2.2.2) = (firstChord.1.affine first.1.1, firstChord.2.affine first.1.1) at firstActual
  change (last.2.1.2, last.2.2.2) = (lastChord.1.affine last.1.1, lastChord.2.affine last.1.1) at lastActual
  rewrite [← sameRow] at lastActual
  have firstStart : first.2.1.2 = firstChord.1.affine first.1.1 := congrArg Prod.fst firstActual
  have firstEnd : first.2.2.2 = firstChord.2.affine first.1.1 := congrArg Prod.snd firstActual
  have lastStart : last.2.1.2 = lastChord.1.affine first.1.1 := congrArg Prod.fst lastActual
  have lastEnd : last.2.2.2 = lastChord.2.affine first.1.1 := congrArg Prod.snd lastActual
  have gap := path.nonadjacent_parameter_gap firstChord skipped lastChord before between after word
  have firstBetween := path.parameter_between firstChord firstIncluded firstUnit
  have lastBetween := path.parameter_between lastChord lastIncluded lastUnit
  have parameterGap := Arithmetic.sub_le_sub_direct lastBetween.1 firstBetween.2
  have squaredGap := gap.2.trans
    (Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct gap.1) parameterGap 2)
  let direction := Gaussian.Norm.Basic.normSq
    ((boundary.occurrence (cycle.source first.1.1).position).key.2 -
      (boundary.occurrence (cycle.source first.1.1).position).key.1)
  have affineDistance : Gaussian.Norm.Basic.normSq
      (Affine.line first.2.1.2 (first.2.2.2 - first.2.1.2) firstTime -
        Affine.line last.2.1.2 (last.2.2.2 - last.2.1.2) lastTime) =
      direction * (lastChord.parameter lastTime - firstChord.parameter firstTime) ^ 2 := by
    rewrite [firstStart, firstEnd, lastStart, lastEnd, firstChord.affine_point_eq, lastChord.affine_point_eq,
      Occurrence.point_eq, Occurrence.point_eq, Affine.normSq_line_sub]
    exact congrArg (fun value => direction * value) (show
      (firstChord.parameter firstTime - lastChord.parameter lastTime) ^ 2 =
        (lastChord.parameter lastTime - firstChord.parameter firstTime) ^ 2 by ring1)
  have firstGap :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct squaredGap (Gaussian.Norm.Basic.normSq_nonneg _)).trans_eq
      affineDistance.symm
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct (prepared.stepBound_le first.1.1)
    (quarterRadius_nonneg (by decide) path.sampling.depth)).trans firstGap

/-- Two joined edges from the same original row with a retained intervening chord are disjoint throughout.

Their bounded labels identify the exact original affine intervals, even
when either parameter target absorbed its following seam. The connected
original chord word supplies a full dyadic gap without a numerical
separation certificate from the caller.
-/
theorem joined_nonadjacent_point_ne {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (sameRow : first.1.1 = last.1.1)
    (firstPosition lastPosition : Fin path.chords.length)
    (firstSelected : first.1.2 = some firstPosition) (lastSelected : last.1.2 = some lastPosition)
    (skipped : ParameterChord overlaps path.sampling.stage)
    (before between after : List (ParameterChord overlaps path.sampling.stage))
    (word : path.chords = before ++ (path.chords[firstPosition.val]'firstPosition.isLt) ::
      (between ++ skipped :: (path.chords[lastPosition.val]'lastPosition.isLt) :: after))
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime := by
  exact joined_ne_of_affine_gap prepared path pathEq polygon firstMember lastMember firstUnit lastUnit
    (joinedReadings_nonadjacent_affine_gap prepared path polygon firstMember lastMember sameRow
      firstPosition lastPosition firstSelected lastSelected skipped before between after word firstUnit lastUnit)

/-- Nonneighbor bounded chord indices in the same original row give disjoint complete joined segments.

The two original positions determine their exact retained subwords and an
intervening original chord. The common-step separation theorem consumes
that decomposition internally, preserving both cached joined readings.
-/
theorem joined_ne_of_index_gap {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (sameRow : first.1.1 = last.1.1) (firstPosition lastPosition : Fin path.chords.length)
    (firstSelected : first.1.2 = some firstPosition) (lastSelected : last.1.2 = some lastPosition)
    (gap : firstPosition.val + 1 < lastPosition.val)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime := by
  obtain ⟨before, between, skipped, after, word⟩ := List.Prefix.Take.split_separated_getElem
    path.chords firstPosition.val lastPosition.val firstPosition.isLt lastPosition.isLt gap
  exact polygon.joined_nonadjacent_point_ne prepared path pathEq firstMember lastMember sameRow
    firstPosition lastPosition firstSelected lastSelected skipped before between after word firstUnit lastUnit

end Polygon

end ParameterPath

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
