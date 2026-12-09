module

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve.Interpolation
public import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Curves.Superelliptic.Branches.Polygon.Directions.Balanced
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The mixed span inside one retained annular strip row -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Framed (ChartDomains)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow quarterRadius_le_scale)
open Purelib.Geometry.Rational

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
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square}

/-- One retained row's mixed-span coefficient from its original common direction scale. -/
@[expose] public def mixedSecantCoefficient (G : SeparatedBalancedPreparation cycle overlaps requested) :
    Fraction.Rational :=
  40 * G.localPreparation.balanced.1.val + 40

/-- The mixed-span scale at the original joined row's dyadic step. -/
@[expose] public def mixedSecantScale (G : SeparatedBalancedPreparation cycle overlaps requested) :
    Fraction.Rational :=
  G.mixedSecantCoefficient * (1 / 2 : Fraction.Rational) ^ G.retainedPath.sampling.depth

/-- The scalar mixed-span coefficient is at least one. -/
private theorem mixed_coefficient_ge_one (coefficient : Fraction.Rational) (nonnegative : 0 ≤ coefficient) :
    1 ≤ 40 * coefficient + 40 := by
  have product : 0 ≤ 40 * coefficient :=
    Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 40) (by decide)) nonnegative
  exact (Fraction.Cast.Order.natCast_le_direct (m := 1) (n := 40) (by decide)).trans
    ((show (40 : Fraction.Rational) = 0 + 40 by ring1).trans_le
      (Arithmetic.add_le_add_right_direct product 40))

/-- The retained mixed-span scale is nonnegative. -/
public theorem mixedSecantScale_nonnegative (G : SeparatedBalancedPreparation cycle overlaps requested) :
    0 ≤ G.mixedSecantScale :=
  Arithmetic.mul_nonneg_direct
    ((show (0 : Fraction.Rational) ≤ 1 by decide).trans
      (mixed_coefficient_ge_one _ G.localPreparation.balanced.1.property.1.le))
    (Arithmetic.pow_nonneg_direct (by decide) _)

/-- Add the interpolation, chord displacement and saved offset bounds at their common step. -/
private theorem mixed_span_of_bounds (first affine sample inner : Canonical)
    (step squared coefficient : Fraction.Rational) (nonnegative : 0 ≤ coefficient)
    (square : step ^ 2 = squared)
    (near : normSq (sample - affine) ≤ (8 * coefficient + 2) * squared)
    (affineNear : normSq (affine - first) ≤ (2 * coefficient + 4) * squared)
    (offset : normSq (first - inner) ≤ 4 * squared) :
    normSq (sample - inner) ≤ ((40 * coefficient + 40) * step) ^ 2 := by
  let movement := 2 * coefficient + 4
  let interpolation := 8 * coefficient + 2
  have squaredNonnegative : 0 ≤ squared := square ▸ Arithmetic.sq_nonneg_direct step
  have firstToInner : normSq (affine - inner) ≤ 2 * (movement * squared + 4 * squared) :=
    (congrArg normSq (show affine - inner = (affine - first) + (first - inner) by ring1)).trans_le
      ((Gaussian.Norm.Bounds.normSq_add_le_two _ _).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct affineNear offset) (by decide)))
  have all : normSq (sample - inner) ≤ 2 * (interpolation * squared + 2 * (movement * squared + 4 * squared)) :=
    (congrArg normSq (show sample - inner = (sample - affine) + (affine - inner) by ring1)).trans_le
      ((Gaussian.Norm.Bounds.normSq_add_le_two _ _).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct near firstToInner) (by decide)))
  have coefficientBound : 24 * coefficient + 36 ≤ (40 * coefficient + 40) := by
    apply Arithmetic.le_of_sub_nonneg_direct
    have product : 0 ≤ 16 * coefficient :=
      Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 16) (by decide)) nonnegative
    exact (Arithmetic.add_pos_of_nonneg_of_pos_direct product
      (show (0 : Fraction.Rational) < 4 by decide)).le.trans_eq (by ring1)
  have one : 1 ≤ (40 * coefficient + 40) := mixed_coefficient_ge_one coefficient nonnegative
  have enlarge : (40 * coefficient + 40) ≤ (40 * coefficient + 40) ^ 2 :=
    ((Fraction.Field.one_mul _).symm.trans_le (Arithmetic.mul_le_mul_of_nonneg_right_direct one
      ((show (0 : Fraction.Rational) ≤ 1 by decide).trans one))).trans_eq (by ring1)
  have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct (coefficientBound.trans enlarge) squaredNonnegative
  have final : (40 * coefficient + 40) ^ 2 * squared = ((40 * coefficient + 40) * step) ^ 2 := by
    rw [← square]
    ring1
  exact (all.trans_eq (by dsimp only [interpolation, movement]; ring1)).trans (paid.trans_eq final)

set_option cleanup.letToHave false in
/-- A later sample of any actual outer row point is close to the original inner start.

The bound uses the fourth-order interpolation error of the held outer
name, the original joined chord and the original proportional collar
width. It is paid by the same dyadic step at every original row time.
-/
public theorem outer_inner_start_normSq (G : SeparatedBalancedPreparation cycle overlaps requested)
    {index : Fin G.polygon.joinedReadings.length} {time : Fraction.Rational}
    {unit : 0 ≤ time ∧ time ≤ 1}
    (outer : BoundaryCurve.Preparation G.polygon index time unit)
    (stage : Nat) (later : G.retainedPath.sampling.stage ≤ stage) :
    let polygon := G.polygon
    let collar := G.collar
    normSq ((outer.readings.overlap (BoundaryCurve.row polygon index)).input.sample stage -
      Collar.innerPoint polygon collar index 0) ≤ G.mixedSecantScale ^ 2 := by
  intro polygon collar
  let prep := G.localPreparation
  let path := prep.2.1.val
  let actual := prep.1.2.2.val
  let coefficient := prep.1.1.val
  let movement := 2 * coefficient + 4
  let interpolation := 8 * coefficient + 2
  let squared := quarterRadius 1 path.sampling.depth
  let step := (1 / 2 : Fraction.Rational) ^ path.sampling.depth
  let entry := polygon.joinedReadings[index.val]'index.isLt
  let first := entry.2.1.1
  let last := entry.2.2.1
  let affine := Affine.line first (last - first) time
  let sample := (outer.readings.overlap (BoundaryCurve.row polygon index)).input.sample stage
  let inner := Collar.innerPoint polygon collar index 0
  let direction := (prep.2.2.2.1.get index).val
  let scales := G.scales
  let length := scales.length.val
  let ratio := scales.ratio.val.val
  have nonnegative : 0 ≤ coefficient := prep.1.1.property.1.le
  have bounded (packet : Fin cycle.edges.length) : actual.coefficient packet ≤ coefficient :=
    prep.1.coefficient_le packet
  have pathDepth : path.sampling.depth = actual.depth :=
    (congrArg (fun value : ParameterPath overlaps G.samplingPreparation.budget => value.sampling.depth)
      prep.2.1.property).trans (actual.refineSeams.path_depth.trans actual.refineSeams_depth)
  have residual : quarterRadius 1 path.sampling.stage + quarterRadius 1 path.sampling.stage ≤ squared ^ 2 :=
    Eq.mp (congrArg (fun value : ParameterPath overlaps G.samplingPreparation.budget =>
      quarterRadius 1 value.sampling.stage + quarterRadius 1 value.sampling.stage ≤
        (quarterRadius 1 value.sampling.depth) ^ 2) prep.2.1.property.symm) actual.refineSeams.path_residual_paid.le
  have seam : path.seamAccuracy ≤ squared ^ 2 :=
    ((congrArg (fun value : ParameterPath overlaps G.samplingPreparation.budget => value.seamAccuracy)
      prep.2.1.property).trans actual.refineSeams.path_seamAccuracy).trans_le
        (actual.refineSeams_accuracy_le.trans_eq
          (congrArg (fun depth => (quarterRadius 1 depth) ^ 2) pathDepth.symm))
  have move : normSq (last - first) ≤ movement * squared :=
    Polygon.joined_edge_upper actual polygon nonnegative bounded residual seam (List.getElem_mem index.isLt)
  have square : step ^ 2 = squared :=
    (Dyadic.half_pow_sq path.sampling.depth).trans
      (((Fraction.Field.one_mul _).symm.trans (quarterRadius_eq_mul_pow 1 path.sampling.depth).symm))
  have squaredUnit : squared ≤ 1 := quarterRadius_le_scale (by decide) _
  have squaredNonnegative : 0 ≤ squared := square ▸ Arithmetic.sq_nonneg_direct step
  have interpNonnegative : 0 ≤ interpolation :=
    (Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.mul_nonneg_direct (by decide) nonnegative) (by decide)).le
  have coarseInterpolation : normSq (affine - sample) ≤ interpolation * squared ^ 2 :=
    BoundaryCurve.Preparation.interpolation_error_bound (sampling := G.samplingPreparation.sampling)
      actual (path := path) prep.2.1.property (polygon := polygon) outer coefficient bounded (readingStage := stage)
      later
  have powerBound : squared ^ 2 ≤ squared :=
    (show squared ^ 2 = squared * squared by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct squaredUnit squaredNonnegative).trans_eq
        (Fraction.Field.mul_one_direct _))
  have near : normSq (sample - affine) ≤ interpolation * squared :=
    ((Gaussian.Norm.Bounds.normSq_sub_symm sample affine).trans_le coarseInterpolation).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct powerBound interpNonnegative)
  have affineNear : normSq (affine - first) ≤ movement * squared := by
    have unitSquare : time ^ 2 ≤ 1 :=
      (Arithmetic.pow_le_pow_direct unit.1 unit.2 2).trans_eq (by decide)
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct unitSquare (Gaussian.Norm.Basic.normSq_nonneg
      (last - first))
    exact ((congrArg (fun x => normSq (affine - x)) (Affine.line_zero first (last - first)).symm).trans
      ((Affine.normSq_line_sub first (last - first) time 0).trans (by ring1))).trans_le
        ((scaled.trans_eq (Fraction.Field.mul_one_direct _)).trans move)
  have lengthEq := scales.length.property.2.trans
    (Collar.lengthFloor_eq overlaps G.samplingPreparation.sampling G.initial)
  have lengthBound : length ≤ 1 := lengthEq.trans_le (Basic.min_le_left _ _)
  have ratioBound : ratio ≤ length / 80 := scales.ratio.property.1.trans_le
    (Collar.widthRatio_bounds scales.length.property.1 scales.clearance.property.1).2.1
  have lengthPositive : 0 < length := scales.length.property.1
  let eighty : Fraction.Rational := 80
  have oneLeEighty : 1 ≤ eighty := Fraction.Cast.Order.natCast_le_direct (m := 1) (n := 80) (by decide)
  have ratioUnit : ratio ≤ 1 := ratioBound.trans
    ((Field.divide_le_self lengthPositive.le oneLeEighty).trans lengthBound)
  have ratioNonnegative : 0 ≤ ratio := scales.ratio.val.property.1.le
  have width : collar.width = ratio * step := prep.2.2.2.2.property.1.trans
    (congrArg (fun depth => ratio * (1 / 2 : Fraction.Rational) ^ depth) pathDepth.symm)
  have widthBound : collar.width ^ 2 ≤ squared :=
    (congrArg (· ^ 2) width).trans_le
      (((show (ratio * step) ^ 2 = ratio ^ 2 * step ^ 2 by ring1).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_right_direct
          ((Arithmetic.pow_le_pow_direct ratioNonnegative ratioUnit 2).trans_eq (by decide))
          (Arithmetic.sq_nonneg_direct step))).trans_eq ((Fraction.Field.one_mul _).trans square))
  have innerRead : inner = Purelib.Geometry.Rational.Polygon.Collar.point first direction collar.width :=
    (Collar.inner_point_eq polygon collar index 0).trans ((Affine.line_zero _ _).trans (collar.inner_eq index))
  have offset : normSq (first - inner) ≤ 4 * squared :=
    ((Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans
      ((congrArg (fun x => normSq (x - first)) innerRead).trans
        (Purelib.Geometry.Rational.Polygon.Collar.point_normSq_sub first direction collar.width))).trans_le
      ((Arithmetic.mul_le_mul_direct widthBound (prep.2.2.2.2.property.2.1 index)
        (Gaussian.Norm.Basic.normSq_nonneg _) squaredNonnegative).trans_eq (by ring1))
  exact mixed_span_of_bounds first affine sample inner step squared coefficient nonnegative square
    near affineNear offset

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
