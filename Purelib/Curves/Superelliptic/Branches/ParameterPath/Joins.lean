module

public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions
import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Tactic.Ring
import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.List.Membership
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field

/-!
# Parameter chord geometry at the original cyclic packet joins

The actual incoming and outgoing endpoint programs retain independent
observations. Their paid seam comparison controls a common-vertex graph
linearization without replacing either original point or sample cache.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_pos quarterRadius_nonneg quarterRadius_le_scale)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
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

namespace ParameterPath

variable {overlaps : BranchOverlaps cycle start}

/-- A near-terminal incoming observation stays quadratically close to the retained outgoing vertex.

The original signed occurrence controls movement to its own terminal
observation. The retained cyclic comparison controls the remaining change
to the outgoing vertex, using the same complete endpoint caches.
-/
theorem join_movement_bound (path : ParameterPath overlaps requested)
    (point : ParameterPoint overlaps path.sampling.stage) (index : Fin cycle.edges.length)
    {width : Fraction.Rational} (inside : 0 ≤ width ∧ width ≤ 1)
    (small : (point.endpoint.parameter - 1) ^ 2 ≤ width)
    (residual : quarterRadius 1 path.sampling.stage + quarterRadius 1 path.sampling.stage ≤ width ^ 2)
    (seam : path.seamAccuracy ≤ width ^ 2) :
    Gaussian.Norm.Basic.normSq (point.get index - path.first.get (overlaps.next index)) ≤
      4 * (16 * ((boundary.occurrence (cycle.source index).position).movementScale + 1) /
        (boundary.occurrence (cycle.source index).position).derivativeMargin) * width := by
  have timeSmall : (point.endpoint.parameter - path.last.endpoint.parameter) ^ 2 ≤ width := by
    rewrite [path.last_time]
    exact small
  have narrow := point.retarget_movement_bound path.sampling path.last path.first index (overlaps.next index)
    inside timeSmall residual ((path.seam_close_bound index).le.trans seam)
  have nonnegative := (Gaussian.Norm.Basic.normSq_nonneg _).trans narrow
  exact narrow.trans (((Fraction.Field.one_mul _).symm.trans_le
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (show (1 : Fraction.Rational) ≤ 2 by decide)
      nonnegative)).trans_eq (by ring1))

/-- An incoming observation has a quadratic graph remainder about the actual outgoing vertex.

The affine bases at the original cyclic join agree exactly. The original
incoming inverse estimate and paid seam comparison bound the mixed-row
parameter movement, so the same retained Taylor coefficient controls this
common-vertex linearization with a factor of sixteen.
-/
theorem join_remainder_bound (path : ParameterPath overlaps requested)
    (point : ParameterPoint overlaps path.sampling.stage) (index : Fin cycle.edges.length)
    {width : Fraction.Rational} (inside : 0 ≤ width ∧ width ≤ 1)
    (small : (point.endpoint.parameter - 1) ^ 2 ≤ width)
    (residual : quarterRadius 1 path.sampling.stage + quarterRadius 1 path.sampling.stage ≤ width ^ 2)
    (seam : path.seamAccuracy ≤ width ^ 2) :
    Gaussian.Norm.Basic.normSq (point.get index - path.first.get (overlaps.next index) -
      (Dense.Gaussian.GCD.derivative curve.polynomial).eval (path.first.affine (overlaps.next index)) *
        (point.affine index - path.first.affine (overlaps.next index)) /
          (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval
            (path.first.get (overlaps.next index))) ≤
      16 * overlaps.remainderBound index 1 1 * width ^ 2 := by
  have timeSmall : (point.endpoint.parameter - path.last.endpoint.parameter) ^ 2 ≤ width := by
    rewrite [path.last_time]
    exact small
  exact point.retarget_remainder_bound path.sampling path.last path.first index (overlaps.next index)
    inside timeSmall residual ((path.seam_close_bound index).le.trans seam) (path.seam_base index).symm

/-- Incoming and outgoing common-vertex linearizations have nonnegative mutual dot product.

Both derivatives are evaluated at the same actual outgoing observation.
The original rectangle boundary supplies its own nonopposing consecutive
side directions; affine unit parameters and one common complex multiplier
preserve their nonnegative dot product.
-/
theorem join_directions_nonopposing (path : ParameterPath overlaps requested)
    (first last : ParameterPoint overlaps path.sampling.stage) (index : Fin cycle.edges.length) :
    0 ≤
      ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (path.first.affine (overlaps.next index)) *
        (path.first.affine (overlaps.next index) - first.affine index) /
          (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval
            (path.first.get (overlaps.next index))).re *
      ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (path.first.affine (overlaps.next index)) *
        (last.affine (overlaps.next index) - path.first.affine (overlaps.next index)) /
          (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval
            (path.first.get (overlaps.next index))).re +
      ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (path.first.affine (overlaps.next index)) *
        (path.first.affine (overlaps.next index) - first.affine index) /
          (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval
            (path.first.get (overlaps.next index))).im *
      ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (path.first.affine (overlaps.next index)) *
        (last.affine (overlaps.next index) - path.first.affine (overlaps.next index)) /
          (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval
            (path.first.get (overlaps.next index))).im := by
  let incoming := boundary.occurrence (cycle.source index).position
  let outgoing := boundary.occurrence (cycle.source (overlaps.next index)).position
  have joined : incoming.key.2 = outgoing.key.1 := by
    have same := path.seam_base index
    rewrite [path.last.affine_eq, path.first.affine_eq, path.last_time, path.first_time,
      Occurrence.point_eq, Occurrence.point_eq, Affine.line_one, Affine.line_zero] at same
    exact same
  have original := PreparedBoxBoundary.boundaryEdges_dot_nonneg cells.depth
    (faces.holes[hole.val]'hole.isLt).cell.box (faces.holes[hole.val]'hole.isLt).cell.box_proper
    (boundary.key_hole_member (cycle.source (overlaps.next index)).position)
    (boundary.key_hole_member (cycle.source index).position) joined.symm
  have keyBound : 0 ≤ (incoming.key.2 - incoming.key.1).re * (outgoing.key.2 - outgoing.key.1).re +
      (incoming.key.2 - incoming.key.1).im * (outgoing.key.2 - outgoing.key.1).im :=
    original.trans_eq (by
      change (outgoing.key.1 - outgoing.key.2).re * (incoming.key.1 - incoming.key.2).re +
        (outgoing.key.1 - outgoing.key.2).im * (incoming.key.1 - incoming.key.2).im = _
      simp only [-eq_self, -iff_self, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
      ring1)
  have affineIdentity :
      (path.first.affine (overlaps.next index) - first.affine index).re *
          (last.affine (overlaps.next index) - path.first.affine (overlaps.next index)).re +
        (path.first.affine (overlaps.next index) - first.affine index).im *
          (last.affine (overlaps.next index) - path.first.affine (overlaps.next index)).im =
      ((1 - first.endpoint.parameter) * last.endpoint.parameter) *
        ((incoming.key.2 - incoming.key.1).re * (outgoing.key.2 - outgoing.key.1).re +
          (incoming.key.2 - incoming.key.1).im * (outgoing.key.2 - outgoing.key.1).im) := by
    rewrite [first.affine_eq index, last.affine_eq (overlaps.next index),
      path.first.affine_eq (overlaps.next index), path.first_time,
      Occurrence.point_eq, Occurrence.point_eq, Occurrence.point_eq, Affine.line_zero]
    change _ = ((1 - first.endpoint.parameter) * last.endpoint.parameter) *
      ((incoming.key.2 - incoming.key.1).re * (outgoing.key.2 - outgoing.key.1).re +
        (incoming.key.2 - incoming.key.1).im * (outgoing.key.2 - outgoing.key.1).im)
    rewrite [← joined]
    simp only [-eq_self, -iff_self, Affine.line, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1
  have affineBound := (Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct first.endpoint.inside.2)
      last.endpoint.inside.1) keyBound).trans_eq affineIdentity.symm
  let source := (Dense.Gaussian.GCD.derivative curve.polynomial).eval
    (path.first.affine (overlaps.next index))
  let target := (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval
    (path.first.get (overlaps.next index))
  have multiplied := Arithmetic.mul_nonneg_direct (Gaussian.Norm.Basic.normSq_nonneg (source * target⁻¹))
    affineBound
  exact multiplied.trans_eq (by
    change _ =
      (source * (path.first.affine (overlaps.next index) - first.affine index) * target⁻¹).re *
          (source * (last.affine (overlaps.next index) - path.first.affine (overlaps.next index)) * target⁻¹).re +
        (source * (path.first.affine (overlaps.next index) - first.affine index) * target⁻¹).im *
          (source * (last.affine (overlaps.next index) - path.first.affine (overlaps.next index)) * target⁻¹).im
    simp only [-eq_self, -iff_self, Gaussian.Norm.Basic.normSq, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
    ring1)

end ParameterPath

namespace ParameterSampling.DirectionPreparation

variable {overlaps : BranchOverlaps cycle start} {originalSampling : ParameterSampling overlaps requested}

/-- The terminal incoming chord and initial outgoing chord meet only at the retained outgoing vertex after joining.

Both chord positions come from the original computed dyadic word. Its
endpoint incidence supplies the exact original observations. Fourth-order
seam and residual payments bound their common-vertex remainders, and the
original rectangle directions exclude nontrivial cancellation. No angle,
width or analytic comparison certificate is supplied by the caller.
-/
theorem join_point_eq_iff (prepared : originalSampling.DirectionPreparation)
    (incoming outgoing : ParameterChord overlaps prepared.refineSeams.path.sampling.stage)
    (before after : List (ParameterChord overlaps prepared.refineSeams.path.sampling.stage))
    (incomingWord : prepared.refineSeams.path.chords = before ++ [incoming])
    (outgoingWord : prepared.refineSeams.path.chords = outgoing :: after) (index : Fin cycle.edges.length)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Affine.line (incoming.1.get index)
        (prepared.refineSeams.path.first.get (overlaps.next index) - incoming.1.get index) firstTime =
      outgoing.point (overlaps.next index) lastTime ↔ firstTime = 1 ∧ lastTime = 0 := by
  let refined := prepared.refineSeams
  let path := refined.path
  let width := quarterRadius 1 path.sampling.depth
  let source := (Dense.Gaussian.GCD.derivative curve.polynomial).eval (path.first.affine (overlaps.next index))
  let target := (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval
    (path.first.get (overlaps.next index))
  let firstLinear := source * (path.first.affine (overlaps.next index) - incoming.1.affine index) / target
  let lastLinear := source *
    (outgoing.2.affine (overlaps.next index) - path.first.affine (overlaps.next index)) / target
  have incomingPath := path.endpoints
  rewrite [incomingWord] at incomingPath
  obtain ⟨_point, _prefix, terminal⟩ := incomingPath.split_append
  have finish : incoming.2 = path.last := terminal.cons_tail.nil_eq
  have outgoingPath := path.endpoints
  rewrite [outgoingWord] at outgoingPath
  have start : outgoing.1 = path.first := outgoingPath.cons_start.symm
  have incomingMember : incoming ∈ path.chords := by
    rewrite [incomingWord]
    exact List.Membership.mem_append.mpr (Or.inr (.head _))
  have outgoingMember : outgoing ∈ path.chords := by
    rewrite [outgoingWord]
    exact .head _
  have firstWidth : (incoming.1.endpoint.parameter - 1) ^ 2 ≤ width := by
    have actual := path.displacement incoming incomingMember
    rewrite [finish, path.last_time] at actual
    exact actual.le
  have lastWidth : (outgoing.2.endpoint.parameter - path.first.endpoint.parameter) ^ 2 ≤ width := by
    have actual := path.displacement outgoing outgoingMember
    rewrite [start] at actual
    exact (show _ = (path.first.endpoint.parameter - outgoing.2.endpoint.parameter) ^ 2 by ring1).trans_le actual.le
  have seamPaid : path.seamAccuracy ≤ width ^ 2 :=
    (refined.path_seamAccuracy.trans_le prepared.refineSeams_accuracy_le).trans_eq
      (congrArg (fun depth => (quarterRadius 1 depth) ^ 2)
        (refined.path_depth.trans prepared.refineSeams_depth)).symm
  have firstError := path.join_remainder_bound incoming.1 index
    ⟨quarterRadius_nonneg (by decide) path.sampling.depth, quarterRadius_le_scale (by decide) path.sampling.depth⟩
    firstWidth refined.path_residual_paid.le seamPaid
  have reverseError (first last firstBase lastBase : Gaussian.Basic.Canonical) :
      (last - first) - source * (lastBase - firstBase) / target =
        -(first - last - source * (firstBase - lastBase) / target) := by
    change (last - first) - source * (lastBase - firstBase) * target⁻¹ =
      -(first - last - source * (firstBase - lastBase) * target⁻¹)
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
        Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im] <;> ring1
  have firstClose : Gaussian.Norm.Basic.normSq
      ((path.first.get (overlaps.next index) - incoming.1.get index) - firstLinear) ≤
        16 * overlaps.remainderBound index 1 1 * width ^ 2 :=
    (congrArg Gaussian.Norm.Basic.normSq (reverseError _ _ _ _)).trans_le
      ((Gaussian.Norm.Basic.normSq_neg _).trans_le firstError)
  have lastClose := (outgoing.2.interval_remainder_bound path.sampling path.first (overlaps.next index)
    lastWidth refined.path_residual_paid.le).trans
      (overlaps.remainderBound_quadratic (overlaps.next index)
        ⟨quarterRadius_nonneg (by decide) path.sampling.depth,
          quarterRadius_le_scale (by decide) path.sampling.depth⟩)
  have firstDistance : Gaussian.Norm.Basic.normSq
      (incoming.1.affine index - path.first.affine (overlaps.next index)) =
      Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source index).position).key.2 -
        (boundary.occurrence (cycle.source index).position).key.1) * width := by
    rewrite [← path.seam_base index, ← finish, Gaussian.Norm.Bounds.normSq_sub_symm]
    exact path.affine_displacement incoming incomingMember index
  have lastDistance : Gaussian.Norm.Basic.normSq
      (outgoing.2.affine (overlaps.next index) - path.first.affine (overlaps.next index)) =
      Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source (overlaps.next index)).position).key.2 -
        (boundary.occurrence (cycle.source (overlaps.next index)).position).key.1) * width := by
    rewrite [← start]
    exact path.affine_displacement outgoing outgoingMember (overlaps.next index)
  have firstLinearReverse :
      source * (incoming.1.affine index - path.first.affine (overlaps.next index)) / target = -firstLinear := by
    change source * (incoming.1.affine index - path.first.affine (overlaps.next index)) * target⁻¹ =
      -(source * (path.first.affine (overlaps.next index) - incoming.1.affine index) * target⁻¹)
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
        Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im] <;> ring1
  have firstLower := incoming.1.linear_displacement_lower path.sampling path.first index (overlaps.next index)
  rewrite [firstDistance, firstLinearReverse, Gaussian.Norm.Basic.normSq_neg] at firstLower
  have lastLower := outgoing.2.linear_displacement_lower path.sampling path.first
    (overlaps.next index) (overlaps.next index)
  rewrite [lastDistance] at lastLower
  have payment (row : Fin cycle.edges.length) {factor : Fraction.Rational} (small : factor ≤ 32) :
      factor * (overlaps.remainderBound row 1 1 * width ^ 2) <
        (overlaps.cap.neighborhoods.separation higher).margin *
          (Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source row).position).key.2 -
            (boundary.occurrence (cycle.source row).position).key.1) * width) / path.sampling.lipschitz := by
    have paid := refined.width_paid row refined.path_depth.ge
    rewrite [← refined.path_lipschitz] at paid
    exact scaled_direction_budget _ _ _ _ _ small path.sampling.lipschitz_positive
      (overlaps.remainderBound_positive row (show (0 : Fraction.Rational) < 1 by decide))
      (quarterRadius_pos (by decide) path.sampling.depth) paid
  have firstSmall : 2 * (16 * overlaps.remainderBound index 1 1 * width ^ 2) <
      Gaussian.Norm.Basic.normSq firstLinear :=
    (show _ = 32 * (overlaps.remainderBound index 1 1 * width ^ 2) by ring1).trans_lt
      ((payment index (Basic.le_refl _)).trans_le firstLower)
  have lastSmall : 2 * (overlaps.remainderBound (overlaps.next index) 1 1 * width ^ 2) <
      Gaussian.Norm.Basic.normSq lastLinear :=
    (payment (overlaps.next index)
      (Fraction.Cast.Order.natCast_le_direct (m := 2) (n := 32) (by decide))).trans_le lastLower
  constructor
  · intro same
    have actual : Affine.line (incoming.1.get index)
        (path.first.get (overlaps.next index) - incoming.1.get index) firstTime =
        Affine.line (path.first.get (overlaps.next index))
          (outgoing.2.get (overlaps.next index) - path.first.get (overlaps.next index)) lastTime := by
      rewrite [ParameterChord.point, start] at same
      exact same
    exact Affine.Segment.parameters_eq_join_of_approximations _ _ _ firstLinear lastLinear
      firstClose lastClose firstSmall lastSmall (path.join_directions_nonopposing incoming.1 outgoing.2 index)
      firstUnit lastUnit actual
  · rintro ⟨rfl, rfl⟩
    change Affine.line (incoming.1.get index)
        (path.first.get (overlaps.next index) - incoming.1.get index) 1 =
      Affine.line (outgoing.1.get (overlaps.next index))
        (outgoing.2.get (overlaps.next index) - outgoing.1.get (overlaps.next index)) 0
    rewrite [Affine.Segment.line_segment_one, Affine.Segment.line_segment_zero, start]
    rfl

end ParameterSampling.DirectionPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
