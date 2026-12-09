module

import Purelib.Curves.Superelliptic.Branches.Polygon.Directions
public import Purelib.Curves.Superelliptic.Branches.Polygon
public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions
import Purelib.Geometry.Rational.Affine.Segment.Directions
public import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Stability.Dot
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.List.Map
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Dependent
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Tactic.Ring

/-!
# Paid balanced directions on the original joined polygon

A common bound reads the already retained row coefficients. Original graph
remainders and affine-step margins turn a finite depth payment into
quantitative nonopposition of the actual cached incident displacements.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Geometry
open Purelib.Geometry.Rational
open Purelib.Algebra.Field (ExplicitField)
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

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare}

/-- A nonnegative scalar is at most the square of its sum with one. -/
private theorem le_square_add_one {value : Fraction.Rational} (nonnegative : 0 ≤ value) :
    value ≤ (value + 1) ^ 2 := by
  have extra := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct value) nonnegative)
      (show (0 : Fraction.Rational) ≤ 1 by decide)
  have translated := Arithmetic.add_le_add_right_direct extra value
  exact (show value = ((0 + 0) + 0) + value by ring1).trans_le (translated.trans_eq (by ring1))

/-- The cached unit graph coefficient already bounds the squared original inverse movement factor. -/
private theorem movement_sq_le_coefficient {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (index : Fin cycle.edges.length) :
    let occurrence := boundary.occurrence (cycle.source index).position
    (16 * (occurrence.movementScale + 1) / occurrence.derivativeMargin) ^ 2 ≤ prepared.coefficient index := by
  let occurrence := boundary.occurrence (cycle.source index).position
  let movement := 16 * (occurrence.movementScale + 1) / occurrence.derivativeMargin
  let source := overlaps.cap.neighborhoods.sourceTaylor higher (faces.holes[hole.val]'hole.isLt).index
  let target := overlaps.cap.coefficient
  let direction := Gaussian.Norm.Basic.normSq (occurrence.key.2 - occurrence.key.1)
  let total := source * direction ^ 2 + target * movement ^ 2 + 1
  have sourceNonnegative := Arithmetic.mul_nonneg_direct
    (overlaps.cap.neighborhoods.sourceTaylor_positive higher (faces.holes[hole.val]'hole.isLt).index).le
    (Arithmetic.sq_nonneg_direct direction)
  have targetOne : 1 ≤ target := by
    change 1 ≤ overlaps.cap.coefficient
    rewrite [overlaps.cap.coefficient_eq]
    exact Basic.le_max_left _ _
  have targetBound : movement ^ 2 ≤ target * movement ^ 2 :=
    (show movement ^ 2 = 1 * movement ^ 2 by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct targetOne (Arithmetic.sq_nonneg_direct movement))
  have inside : movement ^ 2 ≤ total := by
    have bound := Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct sourceNonnegative targetBound) (show (0 : Fraction.Rational) ≤ 1 by decide)
    exact (show movement ^ 2 = (0 + movement ^ 2) + 0 by ring1).trans_le bound
  have totalNonnegative := (Arithmetic.sq_nonneg_direct movement).trans inside
  have quadrupled : total ≤ 4 * total :=
    (show total = 1 * total by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (show (1 : Fraction.Rational) ≤ 4 by decide) totalNonnegative)
  have marginSmall : overlaps.parameters.derivativeMargin ≤ 1 :=
    (Basic.min_le_left _ _).trans (by decide : (1 / 8 : Fraction.Rational) ≤ 1)
  have divided : 4 * total ≤ 4 * total / overlaps.parameters.derivativeMargin :=
    (Field.le_div_iff_pos overlaps.parameters.derivativeMargin_positive).mpr
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct marginSmall
        (Arithmetic.mul_nonneg_direct (by decide : (0 : Fraction.Rational) ≤ 4) totalNonnegative)).trans_eq
          (by ring1))
  have coefficient : prepared.coefficient index = 4 * total / overlaps.parameters.derivativeMargin := by
    rewrite [prepared.coefficient_eq index]
    simp only [-eq_self, -iff_self, remainderBound, Fraction.Field.mul_one_direct]
    rfl
  exact inside.trans (quadrupled.trans (divided.trans_eq coefficient.symm))

/-- The same unit coefficient bounds its unsquared movement factor by the common coefficient plus one. -/
public theorem movement_le_coefficient_add_one {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) {coefficient : Fraction.Rational}
    (coefficientNonnegative : 0 ≤ coefficient) (bounded : ∀ index, prepared.coefficient index ≤ coefficient)
    (index : Fin cycle.edges.length) :
    let occurrence := boundary.occurrence (cycle.source index).position
    16 * (occurrence.movementScale + 1) / occurrence.derivativeMargin ≤ coefficient + 1 := by
  have radiusNonnegative : 0 ≤ coefficient + 1 :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct coefficientNonnegative (by decide : (0 : Fraction.Rational) ≤ 1))
  exact Arithmetic.le_of_sq_le_sq_direct radiusNonnegative
    (((movement_sq_le_coefficient prepared index).trans (bounded index)).trans
      (le_square_add_one coefficientNonnegative))

namespace ParameterPath.Polygon

variable {path : ParameterPath overlaps requested}

/-- A cached joined displacement obeys the same common coefficient's linear squared-step bound. -/
public theorem joined_edge_upper {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (polygon : Polygon path)
    {coefficient : Fraction.Rational} (coefficientNonnegative : 0 ≤ coefficient)
    (bounded : ∀ index, prepared.coefficient index ≤ coefficient)
    (residual : quarterRadius 1 path.sampling.stage + quarterRadius 1 path.sampling.stage ≤
      (quarterRadius 1 path.sampling.depth) ^ 2)
    (seam : path.seamAccuracy ≤ (quarterRadius 1 path.sampling.depth) ^ 2)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) :
    Gaussian.Norm.Basic.normSq (entry.2.2.1 - entry.2.1.1) ≤
      (2 * coefficient + 4) * quarterRadius 1 path.sampling.depth := by
  let width := quarterRadius 1 path.sampling.depth
  have widthNonnegative := quarterRadius_nonneg (by decide : (0 : Fraction.Rational) ≤ 1) path.sampling.depth
  have widthSmall := quarterRadius_le_scale (by decide : (0 : Fraction.Rational) ≤ 1) path.sampling.depth
  have squareSmall : width ^ 2 ≤ width :=
    (show width ^ 2 = width * width by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct widthSmall widthNonnegative).trans_eq (by ring1))
  obtain ⟨position, positionEq⟩ := polygon.joinedReadings_position member
  let chord := path.chords[position.val]'position.isLt
  let occurrence := boundary.occurrence (cycle.source entry.1.1).position
  have included : chord ∈ path.chords := List.getElem_mem position.isLt
  have source := polygon.joinedReadings_source member
  unfold Segment.parameterEdge Segment.affineEdge at source
  rewrite [Segment.read, positionEq, Segment.read, positionEq] at source
  change entry.2.1 = (chord.1.get entry.1.1, chord.1.affine entry.1.1) at source
  have sourceEq : entry.2.1.1 = chord.1.get entry.1.1 := congrArg Prod.fst source
  have movement := chord.1.movement_bound chord.2 entry.1.1
  have gap := path.displacement chord included
  rewrite [gap] at movement
  have inputs := Arithmetic.add_le_add_direct
    (Basic.le_refl (occurrence.movementScale * width)) (residual.trans squareSmall)
  have inputIdentity : occurrence.movementScale * width +
      (quarterRadius 1 path.sampling.stage + quarterRadius 1 path.sampling.stage) =
      occurrence.movementScale * width + quarterRadius 1 path.sampling.stage +
        quarterRadius 1 path.sampling.stage := by ring1
  rewrite [inputIdentity] at inputs
  have chordBound : Gaussian.Norm.Basic.normSq (chord.2.get entry.1.1 - chord.1.get entry.1.1) ≤
      (coefficient + 1) * width := by
    have boundedMovement := movement.trans (Field.divide_mono
      (Arithmetic.mul_le_mul_of_nonneg_left_direct inputs (by decide : (0 : Fraction.Rational) ≤ 16))
        occurrence.derivativeMargin_positive)
    have factorBound := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (movement_le_coefficient_add_one prepared coefficientNonnegative bounded entry.1.1) widthNonnegative
    exact (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le
      (boundedMovement.trans ((show 16 * (occurrence.movementScale * width + width) /
          occurrence.derivativeMargin =
        (16 * (occurrence.movementScale + 1) / occurrence.derivativeMargin) * width by
          rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
          ring1).trans_le factorBound))
  have targetGap : Gaussian.Norm.Basic.normSq (entry.2.2.1 - chord.2.get entry.1.1) ≤ width ^ 2 := by
    rcases polygon.joinedReadings_target member positionEq with original | ⟨row, actual, middle⟩
    · rewrite [congrArg Prod.fst original, Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero]
      exact Arithmetic.sq_nonneg_direct width
    · have originalTarget : chord.2.get entry.1.1 = path.last.get row := congrArg Prod.fst middle
      rewrite [congrArg Prod.fst actual, originalTarget]
      exact (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le
        ((path.seam_close_bound row).le.trans seam)
  have triangle := Gaussian.Norm.Bounds.normSq_sub_le_via entry.2.2.1 (chord.2.get entry.1.1) entry.2.1.1
  have sourceChord : Gaussian.Norm.Basic.normSq (chord.2.get entry.1.1 - entry.2.1.1) ≤
      (coefficient + 1) * width :=
    (congrArg (fun point => Gaussian.Norm.Basic.normSq (chord.2.get entry.1.1 - point)) sourceEq).trans_le chordBound
  exact triangle.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (targetGap.trans squareSmall) sourceChord)
    (by decide : (0 : Fraction.Rational) ≤ 2)).trans_eq (by ring1))

/-- Reversing the displayed affine displacement negates its original linearization. -/
private theorem reference_reverse (slope first last denominator : Canonical) :
    slope * (last - first) / denominator = -(slope * (first - last) / denominator) := by
  rewrite [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
  ring1

/-- An actual displacement and its graph remainder bound the reference quadrance. -/
private theorem reference_upper (actual reference : Canonical)
    {coefficient width : Fraction.Rational} (coefficientNonnegative : 0 ≤ coefficient)
    (widthNonnegative : 0 ≤ width) (widthSmall : width ≤ 1)
    (actualBound : Gaussian.Norm.Basic.normSq actual ≤ (2 * coefficient + 4) * width)
    (errorBound : Gaussian.Norm.Basic.normSq (actual - reference) ≤ 16 * coefficient * width ^ 2) :
    Gaussian.Norm.Basic.normSq reference ≤ (36 * coefficient + 8) * width := by
  have squareSmall : width ^ 2 ≤ width :=
    (show width ^ 2 = width * width by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct widthSmall widthNonnegative).trans_eq (by ring1))
  have error := errorBound.trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct squareSmall
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Fraction.Rational) ≤ 16) coefficientNonnegative))
  have triangle := Gaussian.Norm.Bounds.normSq_sub_le_two actual (actual - reference)
  have same : actual - (actual - reference) = reference := by ring1
  rewrite [same] at triangle
  exact triangle.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct actualBound error) (by decide : (0 : Fraction.Rational) ≤ 2)).trans_eq
      (by ring1))

/-- The paid quadratic remainder leaves one quarter of the original linear quadrance margin. -/
private theorem four_norm_lower (actual reference : Canonical)
    {coefficient width margin : Fraction.Rational} (widthNonnegative : 0 ≤ width)
    (referenceLower : margin * width ≤ Gaussian.Norm.Basic.normSq reference)
    (errorBound : Gaussian.Norm.Basic.normSq (actual - reference) ≤ 16 * coefficient * width ^ 2)
    (paid : 64 * coefficient * width ≤ margin) :
    margin * width ≤ 4 * Gaussian.Norm.Basic.normSq actual := by
  have triangle := Gaussian.Norm.Bounds.normSq_sub_le_two actual (actual - reference)
  have same : actual - (actual - reference) = reference := by ring1
  rewrite [same] at triangle
  have upper := referenceLower.trans (triangle.trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Basic.le_refl _) errorBound) (by decide : (0 : Fraction.Rational) ≤ 2)))
  have twice := Arithmetic.mul_le_mul_of_nonneg_left_direct upper (by decide : (0 : Fraction.Rational) ≤ 2)
  have payment := Arithmetic.mul_le_mul_of_nonneg_right_direct paid widthNonnegative
  have bound : 2 * (margin * width) ≤ margin * width + 4 * Gaussian.Norm.Basic.normSq actual :=
    (twice.trans_eq (by ring1)).trans
      ((Arithmetic.add_le_add_direct payment (Basic.le_refl (4 * Gaussian.Norm.Basic.normSq actual))).trans_eq
        (by ring1))
  exact (show margin * width = 2 * (margin * width) - margin * width by ring1).trans_le
    ((Arithmetic.sub_le_sub_right_direct bound (margin * width)).trans_eq (by ring1))

/-- The original quadrance lower bound gives a common linear lower bound on the coordinate absolute sum. -/
private theorem length_lower (actual : Canonical) {margin step : Fraction.Rational}
    (marginPositive : 0 < margin) (stepNonnegative : 0 ≤ step)
    (lower : margin * step ^ 2 ≤ 4 * Gaussian.Norm.Basic.normSq actual) :
    min 1 (margin / 4) * step ≤ Fraction.abs actual.re + Fraction.abs actual.im := by
  let length := min 1 (margin / 4)
  let actualLength := Fraction.abs actual.re + Fraction.abs actual.im
  have lengthPositive : 0 < length := Basic.lt_min (by decide)
    (Field.div_pos_direct marginPositive (by decide))
  have squareLength : length ^ 2 ≤ margin / 4 :=
    ((show length ^ 2 = length * length by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.min_le_left _ _) lengthPositive.le).trans_eq
        (by ring1))).trans (Basic.min_le_right _ _)
  have scaledLength := (Field.le_div_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mp squareLength
  have cross := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Fraction.Rational) ≤ 2)
      (Arithmetic.abs_nonneg_direct actual.re)) (Arithmetic.abs_nonneg_direct actual.im)
  have normBound : Gaussian.Norm.Basic.normSq actual ≤ actualLength ^ 2 := by
    have translated := Arithmetic.add_le_add_right_direct cross (Gaussian.Norm.Basic.normSq actual)
    have realSquare := Bounds.Abs.abs_sq_direct actual.re
    have imaginarySquare := Bounds.Abs.abs_sq_direct actual.im
    exact (show Gaussian.Norm.Basic.normSq actual = 0 + Gaussian.Norm.Basic.normSq actual by ring1).trans_le
      (translated.trans_eq (by
        dsimp only [actualLength]
        rewrite [show (Fraction.abs actual.re + Fraction.abs actual.im) ^ 2 =
          Fraction.abs actual.re ^ 2 + Fraction.abs actual.im ^ 2 +
            2 * Fraction.abs actual.re * Fraction.abs actual.im by ring1, realSquare, imaginarySquare]
        unfold Gaussian.Norm.Basic.normSq
        ring1))
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct scaledLength
    (Arithmetic.pow_nonneg_direct stepNonnegative 2)
  have normScaled := Arithmetic.mul_le_mul_of_nonneg_left_direct normBound
    (by decide : (0 : Fraction.Rational) ≤ 4)
  have fourSquares : (length * step) ^ 2 * 4 ≤ actualLength ^ 2 * 4 :=
    (show (length * step) ^ 2 * 4 = (length ^ 2 * 4) * step ^ 2 by ring1).trans_le
      (scaled.trans (lower.trans (normScaled.trans_eq (by ring1))))
  have actualNonnegative : 0 ≤ actualLength :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.abs_nonneg_direct actual.re) (Arithmetic.abs_nonneg_direct actual.im))
  exact Arithmetic.le_of_sq_le_sq_direct actualNonnegative
    (Arithmetic.le_of_mul_le_mul_right_direct fourSquares (show (0 : Fraction.Rational) < 4 by decide))

/-- A paid common depth controls the dot product and both original incident lengths.

The original coefficient maximum, affine-step floor and derivative
margins supply every scalar bound. Both members retain their actual
paired common vertex, including the original cyclic seam retargeting.
-/
private theorem joined_estimates_of_paid {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    (coefficient : Fraction.Rational) (coefficientPositive : 0 < coefficient)
    (bounded : ∀ index, prepared.coefficient index ≤ coefficient)
    (step : Fraction.Rational) (stepPositive : 0 < step)
    (stepSquared : step ^ 2 = quarterRadius 1 path.sampling.depth)
    (linearPaid : 64 * coefficient * quarterRadius 1 path.sampling.depth ≤
      (overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound / path.sampling.lipschitz)
    (conePaid : 4 * (2 * (16 * coefficient + 1) * (36 * coefficient + 9) + (16 * coefficient + 1) ^ 2) * step ≤
      (min 1 (((overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound /
        path.sampling.lipschitz) / 4)) ^ 2)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (joined : first.2.2 = last.2.1) :
    let incoming := first.2.2.1 - first.2.1.1;
    let outgoing := last.2.2.1 - last.2.1.1;
    let length := min 1 (((overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound /
      path.sampling.lipschitz) / 4);
    (-((Fraction.abs incoming.re + Fraction.abs incoming.im) *
        (Fraction.abs outgoing.re + Fraction.abs outgoing.im)) / 4 ≤
      incoming.re * outgoing.re + incoming.im * outgoing.im) ∧
    length * step ≤ Fraction.abs incoming.re + Fraction.abs incoming.im ∧
    length * step ≤ Fraction.abs outgoing.re + Fraction.abs outgoing.im := by
  cases pathEq
  let refined := prepared.refineSeams
  let path := refined.path
  let width := quarterRadius 1 path.sampling.depth
  let margin := (overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound / path.sampling.lipschitz
  let incoming := first.2.2.1 - first.2.1.1
  let outgoing := last.2.2.1 - last.2.1.1
  let incomingReference := (GCD.derivative curve.polynomial).eval first.2.2.2 * (first.2.2.2 - first.2.1.2) /
    (GCD.derivative path.sampling.powerPolynomial).eval first.2.2.1
  let outgoingReference := (GCD.derivative curve.polynomial).eval last.2.1.2 * (last.2.2.2 - last.2.1.2) /
    (GCD.derivative path.sampling.powerPolynomial).eval last.2.1.1
  have widthNonnegative := quarterRadius_nonneg (by decide : (0 : Fraction.Rational) ≤ 1) path.sampling.depth
  have widthSmall := quarterRadius_le_scale (by decide : (0 : Fraction.Rational) ≤ 1) path.sampling.depth
  have stepSmall : step ≤ 1 := Arithmetic.le_of_sq_le_sq_direct (by decide : (0 : Fraction.Rational) ≤ 1)
    (stepSquared.trans_le (widthSmall.trans_eq (by decide : (1 : Fraction.Rational) = 1 ^ 2)))
  have marginPositive : 0 < margin := Field.div_pos_direct
    (Arithmetic.mul_pos_direct (overlaps.cap.neighborhoods.separation higher).margin_pos prepared.stepBound_positive)
    path.sampling.lipschitz_positive
  have residual := refined.path_residual_paid.le
  have seam : path.seamAccuracy ≤ width ^ 2 :=
    (refined.path_seamAccuracy.trans_le prepared.refineSeams_accuracy_le).trans_eq
      (congrArg (fun depth => (quarterRadius 1 depth) ^ 2)
        (refined.path_depth.trans prepared.refineSeams_depth)).symm
  have firstBounds := polygon.joinedReadings_bounds_of_paid residual seam firstMember
  have lastBounds := polygon.joinedReadings_bounds_of_paid residual seam lastMember
  have errorScale (index : Fin cycle.edges.length) :
      16 * overlaps.remainderBound index 1 1 * width ^ 2 ≤ 16 * coefficient * width ^ 2 :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (((prepared.coefficient_eq index).symm.trans_le (bounded index)))
        (by decide : (0 : Fraction.Rational) ≤ 16)) (Arithmetic.sq_nonneg_direct width)
  have incomingReverse := reference_reverse ((GCD.derivative curve.polynomial).eval first.2.2.2)
    first.2.1.2 first.2.2.2 ((GCD.derivative path.sampling.powerPolynomial).eval first.2.2.1)
  have incomingError : Gaussian.Norm.Basic.normSq (incoming - incomingReference) ≤ 16 * coefficient * width ^ 2 := by
    have same : incoming - incomingReference =
        -(first.2.1.1 - first.2.2.1 -
          (GCD.derivative curve.polynomial).eval first.2.2.2 * (first.2.1.2 - first.2.2.2) /
            (GCD.derivative path.sampling.powerPolynomial).eval first.2.2.1) := by
      dsimp only [incoming, incomingReference]
      rewrite [incomingReverse]
      ring1
    exact ((congrArg Gaussian.Norm.Basic.normSq same).trans
      (Gaussian.Norm.Basic.normSq_neg _)).trans_le (firstBounds.1.trans (errorScale first.1.1))
  have outgoingError : Gaussian.Norm.Basic.normSq (outgoing - outgoingReference) ≤ 16 * coefficient * width ^ 2 :=
    lastBounds.2.1.trans (errorScale last.1.1)
  have affineLower (entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical)))
      (member : entry ∈ polygon.joinedReadings) :
      margin * width ≤ (overlaps.cap.neighborhoods.separation higher).margin *
        Gaussian.Norm.Basic.normSq (entry.2.1.2 - entry.2.2.2) / path.sampling.lipschitz := by
    have displacement := polygon.joinedReadings_affine_displacement member
    have bound := Field.divide_mono
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_of_nonneg_right_direct (prepared.stepBound_le entry.1.1) widthNonnegative)
          (overlaps.cap.neighborhoods.separation higher).margin_pos.le) path.sampling.lipschitz_positive
    exact (show margin * width = (overlaps.cap.neighborhoods.separation higher).margin *
        (prepared.stepBound * width) / path.sampling.lipschitz by
          dsimp only [margin]
          rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
          ring1).trans_le (bound.trans_eq
            (congrArg (fun value => (overlaps.cap.neighborhoods.separation higher).margin * value /
              path.sampling.lipschitz) displacement.symm))
  have incomingLower : margin * width ≤ Gaussian.Norm.Basic.normSq incomingReference :=
    ((affineLower first firstMember).trans firstBounds.2.2.1).trans_eq
      ((congrArg Gaussian.Norm.Basic.normSq incomingReverse).trans (Gaussian.Norm.Basic.normSq_neg _)).symm
  have outgoingAffine : Gaussian.Norm.Basic.normSq (last.2.1.2 - last.2.2.2) =
      Gaussian.Norm.Basic.normSq (last.2.2.2 - last.2.1.2) := Gaussian.Norm.Bounds.normSq_sub_symm _ _
  have outgoingLower : margin * width ≤ Gaussian.Norm.Basic.normSq outgoingReference :=
    ((affineLower last lastMember).trans_eq
      (congrArg (fun value => (overlaps.cap.neighborhoods.separation higher).margin * value /
        path.sampling.lipschitz) outgoingAffine)).trans lastBounds.2.2.2
  have incomingUpper := joined_edge_upper prepared polygon coefficientPositive.le bounded residual seam firstMember
  have outgoingUpper := joined_edge_upper prepared polygon coefficientPositive.le bounded residual seam lastMember
  have firstReference := reference_upper incoming incomingReference coefficientPositive.le widthNonnegative widthSmall
    incomingUpper incomingError
  have secondReference := reference_upper outgoing outgoingReference coefficientPositive.le widthNonnegative widthSmall
    outgoingUpper outgoingError
  have scaleNonnegative : 0 ≤ 36 * coefficient + 8 :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct
          (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 36) (by decide)) coefficientPositive.le)
        (by decide))
  have referenceSquare : 36 * coefficient + 8 ≤ (36 * coefficient + 9) ^ 2 :=
    (le_square_add_one scaleNonnegative).trans_eq (by ring1)
  have errorNonnegative : 0 ≤ 16 * coefficient :=
    Arithmetic.mul_nonneg_direct (by decide : (0 : Fraction.Rational) ≤ 16) coefficientPositive.le
  have errorSquare : 16 * coefficient ≤ (16 * coefficient + 1) ^ 2 := le_square_add_one errorNonnegative
  have firstReferenceBound : Gaussian.Norm.Basic.normSq incomingReference ≤ (36 * coefficient + 9) ^ 2 * step ^ 2 :=
    firstReference.trans ((Arithmetic.mul_le_mul_of_nonneg_right_direct referenceSquare widthNonnegative).trans_eq
      (congrArg (fun value => (36 * coefficient + 9) ^ 2 * value) stepSquared.symm))
  have secondReferenceBound : Gaussian.Norm.Basic.normSq outgoingReference ≤ (36 * coefficient + 9) ^ 2 * step ^ 2 :=
    secondReference.trans ((Arithmetic.mul_le_mul_of_nonneg_right_direct referenceSquare widthNonnegative).trans_eq
      (congrArg (fun value => (36 * coefficient + 9) ^ 2 * value) stepSquared.symm))
  have closeBound : 16 * coefficient * width ^ 2 ≤ (16 * coefficient + 1) ^ 2 * step ^ 4 :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct errorSquare (Arithmetic.sq_nonneg_direct width)).trans_eq
      ((congrArg (fun value => (16 * coefficient + 1) ^ 2 * value ^ 2) stepSquared.symm).trans (by ring1))
  have firstClose : Gaussian.Norm.Basic.normSq (incoming - incomingReference) ≤
      (16 * coefficient + 1) ^ 2 * step ^ 4 := incomingError.trans closeBound
  have secondClose : Gaussian.Norm.Basic.normSq (outgoing - outgoingReference) ≤
      (16 * coefficient + 1) ^ 2 * step ^ 4 := outgoingError.trans closeBound
  have firstLength := length_lower incoming marginPositive stepPositive.le
    ((congrArg (fun value => margin * value) stepSquared).trans_le
      (four_norm_lower incoming incomingReference widthNonnegative incomingLower incomingError linearPaid))
  have secondLength := length_lower outgoing marginPositive stepPositive.le
    ((congrArg (fun value => margin * value) stepSquared).trans_le
      (four_norm_lower outgoing outgoingReference widthNonnegative outgoingLower outgoingError linearPaid))
  have referenceNonnegative : 0 ≤ 36 * coefficient + 9 :=
    scaleNonnegative.trans (Arithmetic.add_le_add_direct (Basic.le_refl (36 * coefficient))
      (show (8 : Fraction.Rational) ≤ 9 by decide))
  have errorRadiusNonnegative : 0 ≤ 16 * coefficient + 1 :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct errorNonnegative (by decide))
  have lengthNonnegative : 0 ≤ min 1 (margin / 4) :=
    (Basic.lt_min (by decide : (0 : Fraction.Rational) < 1)
      (Field.div_pos_direct marginPositive (by decide))).le
  refine ⟨Gaussian.Norm.Stability.dot_nonopposing_of_scaled_close incoming outgoing incomingReference outgoingReference
    referenceNonnegative errorRadiusNonnegative lengthNonnegative stepPositive.le stepSmall
    firstReferenceBound secondReferenceBound firstClose secondClose
    (polygon.joinedReadings_nonopposing firstMember lastMember joined) firstLength secondLength conePaid,
    firstLength, secondLength⟩

/-- The original prepared joined displacement is nonzero at every retained occurrence. -/
private theorem joined_edge_ne_zero {originalSampling : ParameterSampling overlaps requested}
    (prepared : originalSampling.DirectionPreparation) (pathEq : path = prepared.refineSeams.path)
    (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) : entry.2.2.1 - entry.2.1.1 ≠ 0 := by
  have edgeMember : (entry.2.1.1, entry.2.2.1) ∈ polygon.joinedParameterEdges := by
    rewrite [polygon.joinedParameterEdges_eq]
    exact List.Map.mem_map_of_mem member
  have injective := polygon.joined_parameter_injective prepared path pathEq edgeMember
  intro zero
  have endpoints : entry.2.1.1 = entry.2.2.1 :=
    (Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero).symm
  have meeting : Affine.line entry.2.1.1 (entry.2.2.1 - entry.2.1.1) 0 =
      Affine.line entry.2.1.1 (entry.2.2.1 - entry.2.1.1) 1 :=
    (Affine.line_zero _ _).trans (endpoints.trans (Affine.line_one _ _).symm)
  exact (by decide : (0 : Fraction.Rational) ≠ 1) (injective meeting)

section

variable {originalSampling : ParameterSampling overlaps requested}
  (prepared : originalSampling.DirectionPreparation) (path : ParameterPath overlaps requested)
  (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
  (coefficient : Fraction.Rational) (coefficientPositive : 0 < coefficient)
  (bounded : ∀ index, prepared.coefficient index ≤ coefficient)
  (step : Fraction.Rational) (stepPositive : 0 < step)
  (stepSquared : step ^ 2 = quarterRadius 1 path.sampling.depth)
  (linearPaid : 64 * coefficient * quarterRadius 1 path.sampling.depth ≤
    (overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound / path.sampling.lipschitz)
  (conePaid : 4 * (2 * (16 * coefficient + 1) * (36 * coefficient + 9) + (16 * coefficient + 1) ^ 2) * step ≤
    (min 1 (((overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound /
      path.sampling.lipschitz) / 4)) ^ 2)

include prepared pathEq coefficient coefficientPositive bounded step stepPositive stepSquared linearPaid conePaid

/-- A paid common depth makes actual cached incident displacements quantitatively nonopposing. -/
public theorem joined_nonopposing_of_paid
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (joined : first.2.2 = last.2.1) :
    let incoming := first.2.2.1 - first.2.1.1;
    let outgoing := last.2.2.1 - last.2.1.1;
    -((Fraction.abs incoming.re + Fraction.abs incoming.im) *
        (Fraction.abs outgoing.re + Fraction.abs outgoing.im)) / 4 ≤
      incoming.re * outgoing.re + incoming.im * outgoing.im :=
  (joined_estimates_of_paid prepared path pathEq polygon coefficient coefficientPositive bounded
    step stepPositive stepSquared linearPaid conePaid firstMember lastMember joined).1

/-- Prepare one original corner together with its quantitative scalar bounds.

The original observation table and its positive retained count are value
arguments. The proof subtype erases; its value is the same forward
direction used by the materialized bank.
-/
private def balanced_corner
    (entries : List (Segment path × ((Canonical × Canonical) × (Canonical × Canonical))))
    (positive : 0 < entries.length) (entriesEq : entries = polygon.joinedReadings)
    (index previous : Fin entries.length)
    (previousEq : previous = Predecessor.cyclicPredecessor positive index) :
    let incoming := entries[previous.val]'previous.isLt;
    let outgoing := entries[index.val]'index.isLt;
    let length := min 1 (((overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound /
      path.sampling.lipschitz) / 4);
    {direction : Affine.Segment.ForwardDirection incoming.2.1.1 outgoing.2.1.1 outgoing.2.2.1 //
      Gaussian.Norm.Basic.normSq direction.val ≤ 4 ∧
      length * step / 4 ≤ Rational.Polygon.Collar.projection incoming.2.1.1 outgoing.2.1.1 direction.val ∧
      length * step / 4 ≤ Rational.Polygon.Collar.projection outgoing.2.1.1 outgoing.2.2.1 direction.val} := by
  cases entriesEq
  let incoming := polygon.joinedReadings[previous.val]'previous.isLt
  let outgoing := polygon.joinedReadings[index.val]'index.isLt
  have incomingMember : incoming ∈ polygon.joinedReadings := List.getElem_mem previous.isLt
  have outgoingMember : outgoing ∈ polygon.joinedReadings := List.getElem_mem index.isLt
  have joined : incoming.2.2 = outgoing.2.1 := by
    have closed := polygon.joined_closed.cyclic_get positive previous
    have nextEq : Successor.cyclicSuccessor positive previous = index :=
      (congrArg (Successor.cyclicSuccessor positive) previousEq).trans
        (Successor.successor_predecessor positive index)
    exact closed.trans (congrArg (fun position : Fin polygon.joinedReadings.length =>
      (polygon.joinedReadings[position.val]'position.isLt).2.1) nextEq)
  have actualIncoming : incoming.2.2.1 - incoming.2.1.1 = outgoing.2.1.1 - incoming.2.1.1 :=
    congrArg (fun point => point - incoming.2.1.1) (congrArg Prod.fst joined)
  have incomingNonzero : outgoing.2.1.1 - incoming.2.1.1 ≠ 0 := by
    intro zero
    exact joined_edge_ne_zero prepared pathEq polygon incomingMember (actualIncoming.trans zero)
  have outgoingNonzero := joined_edge_ne_zero prepared pathEq polygon outgoingMember
  have estimates := joined_estimates_of_paid prepared path pathEq polygon coefficient coefficientPositive bounded
    step stepPositive stepSquared linearPaid conePaid incomingMember outgoingMember joined
  have transported := Eq.mp (congrArg (fun vector : Canonical =>
      -((Fraction.abs vector.re + Fraction.abs vector.im) *
        (Fraction.abs (outgoing.2.2.1 - outgoing.2.1.1).re +
          Fraction.abs (outgoing.2.2.1 - outgoing.2.1.1).im)) / 4 ≤
        vector.re * (outgoing.2.2.1 - outgoing.2.1.1).re + vector.im * (outgoing.2.2.1 - outgoing.2.1.1).im)
      actualIncoming) estimates.1
  let direction := Affine.Segment.ForwardDirection.balanced incoming.2.1.1 outgoing.2.1.1 outgoing.2.2.1
    incomingNonzero outgoingNonzero transported
  refine ⟨direction, Affine.Segment.ForwardDirection.balanced_normSq_le _ _ _ _ _ _, ?_, ?_⟩
  · have bound := estimates.2.1.trans_eq (congrArg
      (fun vector : Canonical => Fraction.abs vector.re + Fraction.abs vector.im) actualIncoming)
    have quarter := Field.divide_mono bound (by decide : (0 : Fraction.Rational) < 4)
    have projection := Affine.Segment.ForwardDirection.balanced_incoming incoming.2.1.1 outgoing.2.1.1
      outgoing.2.2.1 incomingNonzero outgoingNonzero transported
    simpa only [Rational.Polygon.Collar.projection, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] using
      quarter.trans projection
  · have quarter := Field.divide_mono estimates.2.2 (by decide : (0 : Fraction.Rational) < 4)
    have projection := Affine.Segment.ForwardDirection.balanced_outgoing incoming.2.1.1 outgoing.2.1.1
      outgoing.2.2.1 incomingNonzero outgoingNonzero transported
    simpa only [Rational.Polygon.Collar.projection, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] using
      quarter.trans projection

/-- Materialize balanced directions at every original bounded corner of the same cached joined polygon.

The original count and observation table are retained outside the entry
producer. Each entry balances its actual incoming and outgoing edges;
the shared coefficient and scalar depth payments prove its premise.
-/
public def balancedDirections : polygon.CornerDirections :=
  let entries := polygon.joinedReadings
  let count := entries.length
  let positive : 0 < count := polygon.joinedReadings_pos
  DependentVector.ofFn fun index : Fin count =>
    let previous := Predecessor.cyclicPredecessor positive index
    (balanced_corner prepared path pathEq polygon coefficient coefficientPositive bounded
      step stepPositive stepSquared linearPaid conePaid entries positive rfl index previous rfl).val

/-- A selected original bank entry is the corresponding prepared forward direction. -/
private theorem balancedDirections_get (index : Fin polygon.joinedReadings.length) :
    (balancedDirections prepared path pathEq polygon coefficient coefficientPositive bounded
      step stepPositive stepSquared linearPaid conePaid).get index =
      (balanced_corner prepared path pathEq polygon coefficient coefficientPositive bounded
        step stepPositive stepSquared linearPaid conePaid polygon.joinedReadings polygon.joinedReadings_pos
          rfl index (Predecessor.cyclicPredecessor polygon.joinedReadings_pos index) rfl).val :=
  DependentVector.ofFn_get (fun position =>
    (balanced_corner prepared path pathEq polygon coefficient coefficientPositive bounded
      step stepPositive stepSquared linearPaid conePaid polygon.joinedReadings polygon.joinedReadings_pos
        rfl position (Predecessor.cyclicPredecessor polygon.joinedReadings_pos position) rfl).val) index

/-- Every retained balanced corner direction has squared norm at most four. -/
public theorem balancedDirections_normSq_le (index : Fin polygon.joinedReadings.length) :
    Gaussian.Norm.Basic.normSq ((balancedDirections prepared path pathEq polygon coefficient coefficientPositive bounded
      step stepPositive stepSquared linearPaid conePaid).get index).val ≤ 4 := by
  have directionEq := congrArg Subtype.val
    (balancedDirections_get prepared path pathEq polygon coefficient coefficientPositive bounded
      step stepPositive stepSquared linearPaid conePaid index)
  exact (congrArg Gaussian.Norm.Basic.normSq directionEq).trans_le
    (balanced_corner prepared path pathEq polygon coefficient coefficientPositive bounded
      step stepPositive stepSquared linearPaid conePaid polygon.joinedReadings polygon.joinedReadings_pos
        rfl index (Predecessor.cyclicPredecessor polygon.joinedReadings_pos index) rfl).property.1

/-- Each original corner direction has a common quantitative floor on both incident projections. -/
private theorem balancedDirections_incident (index : Fin polygon.joinedReadings.length) :
    let previous := Predecessor.cyclicPredecessor polygon.joinedReadings_pos index;
    let incoming := polygon.joinedReadings[previous.val]'previous.isLt;
    let outgoing := polygon.joinedReadings[index.val]'index.isLt;
    let direction := ((balancedDirections prepared path pathEq polygon coefficient coefficientPositive bounded
      step stepPositive stepSquared linearPaid conePaid).get index).val;
    let length := min 1 (((overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound /
      path.sampling.lipschitz) / 4);
    (length * step / 4 ≤ Rational.Polygon.Collar.projection incoming.2.1.1 outgoing.2.1.1 direction) ∧
      length * step / 4 ≤ Rational.Polygon.Collar.projection outgoing.2.1.1 outgoing.2.2.1 direction := by
  let previous := Predecessor.cyclicPredecessor polygon.joinedReadings_pos index
  let incoming := polygon.joinedReadings[previous.val]'previous.isLt
  let outgoing := polygon.joinedReadings[index.val]'index.isLt
  have directionEq := congrArg Subtype.val
    (balancedDirections_get prepared path pathEq polygon coefficient coefficientPositive bounded
      step stepPositive stepSquared linearPaid conePaid index)
  have bounds := (balanced_corner prepared path pathEq polygon coefficient coefficientPositive bounded
    step stepPositive stepSquared linearPaid conePaid polygon.joinedReadings polygon.joinedReadings_pos
      rfl index previous rfl).property.2
  exact ⟨bounds.1.trans_eq (congrArg (fun direction : Canonical =>
    Rational.Polygon.Collar.projection incoming.2.1.1 outgoing.2.1.1 direction) directionEq.symm),
    bounds.2.trans_eq (congrArg (fun direction : Canonical =>
      Rational.Polygon.Collar.projection outgoing.2.1.1 outgoing.2.2.1 direction) directionEq.symm)⟩

/-- The same original edge has a quarter-length floor on both endpoint direction projections.

The source and cyclic successor read the same retained balanced bank.
The original closed-path equality identifies the successor's incoming
endpoint with this edge's target; no replacement coordinate word is built.
-/
public theorem balancedDirections_projections (index : Fin polygon.joinedReadings.length) :
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index;
    let entry := polygon.joinedReadings[index.val]'index.isLt;
    let directions := balancedDirections prepared path pathEq polygon coefficient coefficientPositive bounded
      step stepPositive stepSquared linearPaid conePaid;
    let length := min 1 (((overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound /
      path.sampling.lipschitz) / 4);
    (length * step / 4 ≤ Rational.Polygon.Collar.projection entry.2.1.1 entry.2.2.1 (directions.get index).val) ∧
      length * step / 4 ≤ Rational.Polygon.Collar.projection entry.2.1.1 entry.2.2.1 (directions.get next).val := by
  refine ⟨(balancedDirections_incident prepared path pathEq polygon coefficient coefficientPositive bounded
    step stepPositive stepSquared linearPaid conePaid index).2, ?_⟩
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  have bound := (balancedDirections_incident prepared path pathEq polygon coefficient coefficientPositive bounded
    step stepPositive stepSquared linearPaid conePaid next).1
  have sourceEq := congrArg (fun position : Fin polygon.joinedReadings.length =>
    (polygon.joinedReadings[position.val]'position.isLt).2.1.1)
      (Successor.predecessor_successor polygon.joinedReadings_pos index)
  have onSource := bound.trans_eq (congrArg (fun source => Rational.Polygon.Collar.projection source
    (polygon.joinedReadings[next.val]'next.isLt).2.1.1
      ((balancedDirections prepared path pathEq polygon coefficient coefficientPositive bounded
        step stepPositive stepSquared linearPaid conePaid).get next).val) sourceEq)
  have joined := congrArg Prod.fst (polygon.joined_closed.cyclic_get polygon.joinedReadings_pos index)
  exact onSource.trans_eq (congrArg (fun target => Rational.Polygon.Collar.projection
    (polygon.joinedReadings[index.val]'index.isLt).2.1.1 target
      ((balancedDirections prepared path pathEq polygon coefficient coefficientPositive bounded
        step stepPositive stepSquared linearPaid conePaid).get next).val) joined.symm)

end

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
