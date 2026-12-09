module

public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation
import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Quantitative affine-to-parameter separation

The original branch inverse estimate and retained cap power multiplier
transfer a paid affine gap to a lower bound on actual parameter distance.
Both displayed residuals and both original box memberships are retained.
The fixed-gap estimate also consumes the original clipped accuracy payment.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)

/-- A paid quadratic error leaves a quantitative fraction of the original affine margin.

The retained multiplier is at least one. Multiplying the upper estimate by
four and the paid error by three removes the error without taking roots or
discarding the remaining squared-distance allowance.
-/
private theorem distance_lower_of_paid_error
    {margin gap coefficient width lipschitz distance : Fraction.Rational}
    (oneLe : 1 ≤ lipschitz) (coefficientNonnegative : 0 ≤ coefficient) (widthNonnegative : 0 ≤ width)
    (paid : 64 * coefficient * width ≤ margin * gap / lipschitz)
    (upper : margin * gap * width ≤ 16 * lipschitz * distance + 48 * coefficient * width ^ 2) :
    (margin * gap / (64 * lipschitz)) * width ≤ distance := by
  have lipschitzPositive : 0 < lipschitz := (by decide : (0 : Fraction.Rational) < 1).trans_le oneLe
  have scaled := (Field.le_div_iff_pos lipschitzPositive).mp paid
  have scaledWidth := Arithmetic.mul_le_mul_of_nonneg_right_direct scaled widthNonnegative
  have errorNonnegative : 0 ≤ 64 * coefficient * width ^ 2 :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le
        coefficientNonnegative) (Arithmetic.sq_nonneg_direct width)
  have enlarged : 64 * coefficient * width ^ 2 ≤ (64 * coefficient * width ^ 2) * lipschitz :=
    (show 64 * coefficient * width ^ 2 = 1 * (64 * coefficient * width ^ 2) by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct oneLe errorNonnegative).trans_eq (by ring1))
  have errorBound : 64 * coefficient * width ^ 2 ≤ margin * gap * width :=
    enlarged.trans ((show (64 * coefficient * width ^ 2) * lipschitz =
      (64 * coefficient * width * lipschitz) * width by ring1).trans_le scaledWidth)
  have fourUpper := Arithmetic.mul_le_mul_of_nonneg_left_direct upper
    (by decide : (0 : Fraction.Rational) ≤ 4)
  have threeError := Arithmetic.mul_le_mul_of_nonneg_left_direct errorBound
    (by decide : (0 : Fraction.Rational) ≤ 3)
  have regrouped : 4 * (margin * gap * width) ≤
      64 * lipschitz * distance + 3 * (margin * gap * width) :=
    (fourUpper.trans_eq (show 4 * (16 * lipschitz * distance + 48 * coefficient * width ^ 2) =
      64 * lipschitz * distance + 3 * (64 * coefficient * width ^ 2) by ring1)).trans
        (Arithmetic.add_le_add_direct (Basic.le_refl (64 * lipschitz * distance)) threeError)
  have subtracted := Arithmetic.sub_le_sub_right_direct regrouped (3 * (margin * gap * width))
  have direct : margin * gap * width ≤ 64 * lipschitz * distance :=
    (show margin * gap * width = 4 * (margin * gap * width) - 3 * (margin * gap * width) by ring1).trans_le
      (subtracted.trans_eq (by ring1))
  have denominatorPositive : 0 < 64 * lipschitz :=
    Arithmetic.mul_pos_direct (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)) lipschitzPositive
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := 64 * lipschitz) _ denominatorPositive
  have cancel : ((margin * gap / (64 * lipschitz)) * width) * (64 * lipschitz) =
      margin * gap * width :=
    (show ((margin * gap / (64 * lipschitz)) * width) * (64 * lipschitz) =
      ((margin * gap / (64 * lipschitz)) * (64 * lipschitz)) * width by ring1).trans
        (congrArg (fun value : Fraction.Rational => value * width)
          (Fraction.Field.div_mul_cancel_of_ne (margin * gap) (64 * lipschitz) denominatorPositive.ne'))
  exact cancel.trans_le (direct.trans_eq (by ring1))

/-- The original clipped accuracy payment leaves a fixed fraction of the paid affine gap. -/
private theorem distance_lower_of_fixed_error
    {target lipschitz accuracy budget distance : Fraction.Rational}
    (oneLe : 1 ≤ lipschitz) (accuracyNonnegative : 0 ≤ accuracy)
    (accuracyPaid : 4 * accuracy ≤ budget)
    (paid : (64 * lipschitz) * budget ≤ target)
    (upper : target ≤ 16 * lipschitz * distance +
      24 * (2 * (lipschitz * (4 * accuracy) + accuracy))) :
    target / (256 * lipschitz) ≤ distance := by
  have lipschitzPositive : 0 < lipschitz := (by decide : (0 : Fraction.Rational) < 1).trans_le oneLe
  have accuracyBound : accuracy ≤ lipschitz * accuracy :=
    (show accuracy = 1 * accuracy by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct oneLe accuracyNonnegative)
  have errorBound : 2 * (lipschitz * (4 * accuracy) + accuracy) ≤ 10 * lipschitz * accuracy :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Basic.le_refl (lipschitz * (4 * accuracy))) accuracyBound)
        (by decide : (0 : Fraction.Rational) ≤ 2)).trans_eq (by ring1)
  have enlarged : target ≤ 16 * lipschitz * distance + 24 * (10 * lipschitz * accuracy) :=
    upper.trans (Arithmetic.add_le_add_direct (Basic.le_refl (16 * lipschitz * distance))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct errorBound
        (Fraction.Cast.Order.natCast_pos_direct (n := 24) (by decide)).le))
  have accuracyBudget : (64 * lipschitz) * (4 * accuracy) ≤ target :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct accuracyPaid
      (Arithmetic.mul_nonneg_direct
        (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le lipschitzPositive.le)).trans paid
  have sixteenUpper := Arithmetic.mul_le_mul_of_nonneg_left_direct enlarged
    (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide)).le
  have fifteenPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct accuracyBudget
    (Fraction.Cast.Order.natCast_pos_direct (n := 15) (by decide)).le
  have regrouped : 16 * target ≤ 256 * lipschitz * distance + 15 * target :=
    (sixteenUpper.trans_eq (show
      16 * (16 * lipschitz * distance + 24 * (10 * lipschitz * accuracy)) =
        256 * lipschitz * distance + 15 * ((64 * lipschitz) * (4 * accuracy)) by ring1)).trans
      (Arithmetic.add_le_add_direct (Basic.le_refl (256 * lipschitz * distance)) fifteenPaid)
  have subtracted := Arithmetic.sub_le_sub_right_direct regrouped (15 * target)
  have lower : target ≤ 256 * lipschitz * distance :=
    (show target = 16 * target - 15 * target by ring1).trans_le (subtracted.trans_eq (by ring1))
  have denominatorPositive : 0 < 256 * lipschitz := Arithmetic.mul_pos_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide)) lipschitzPositive
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := 256 * lipschitz) _ denominatorPositive
  exact (Fraction.Field.div_mul_cancel_of_ne target (256 * lipschitz) denominatorPositive.ne').trans_le
    (lower.trans_eq (by ring1))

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

public section

namespace ParameterSampling

/-- A paid original affine gap gives a quantitative lower bound between the displayed parameter points.

The original branch cell supplies the inverse estimate for the two affine
points. Both parameter points stay in the original cap, so its same cached
power multiplier bounds their power difference. The two quadratic residuals
use the supplied common coefficient and width; the retained payment leaves
the displayed fraction of the original affine margin.
-/
theorem distance_lower_of_affine_gap (sampling : ParameterSampling overlaps requested)
    (firstAffine lastAffine firstParameter lastParameter : Canonical)
    {gap coefficient width : Fraction.Rational}
    (firstAffineInside : (domains.val.bank.cell (faces.holes[hole.val]'hole.isLt).index).box.Contains firstAffine)
    (lastAffineInside : (domains.val.bank.cell (faces.holes[hole.val]'hole.isLt).index).box.Contains lastAffine)
    (firstParameterInside : overlaps.cap.box.Contains firstParameter)
    (lastParameterInside : overlaps.cap.box.Contains lastParameter)
    (coefficientNonnegative : 0 ≤ coefficient) (widthNonnegative : 0 ≤ width)
    (lower : gap * width ≤ Gaussian.Norm.Basic.normSq (firstAffine - lastAffine))
    (firstResidual : Gaussian.Norm.Basic.normSq (curve.polynomial.eval firstAffine - firstParameter ^ sheets) ≤
      2 * coefficient * width ^ 2)
    (lastResidual : Gaussian.Norm.Basic.normSq (curve.polynomial.eval lastAffine - lastParameter ^ sheets) ≤
      2 * coefficient * width ^ 2)
    (paid : 64 * coefficient * width ≤
      (overlaps.cap.neighborhoods.separation higher).margin * gap / sampling.lipschitz) :
    ((overlaps.cap.neighborhoods.separation higher).margin * gap / (64 * sampling.lipschitz)) * width ≤
      Gaussian.Norm.Basic.normSq (firstParameter - lastParameter) := by
  let margin := (overlaps.cap.neighborhoods.separation higher).margin
  let distance := Gaussian.Norm.Basic.normSq (firstParameter - lastParameter)
  have marginEq : margin = (neighborhoods.separation higher).margin :=
    congrArg (fun family : Neighborhoods curve => (family.separation higher).margin) overlaps.cap.neighborhoods_eq
  have inverse := (Field.le_div_iff_pos (neighborhoods.separation higher).margin_pos).mp
    (domains.inverse_bound (faces.holes[hole.val]'hole.isLt).index firstAffineInside lastAffineInside)
  rewrite [← marginEq] at inverse
  have powers := sampling.power_bound firstParameterInside lastParameterInside
  have lastError : Gaussian.Norm.Basic.normSq (lastParameter ^ sheets - curve.polynomial.eval lastAffine) ≤
      2 * coefficient * width ^ 2 :=
    (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le lastResidual
  have secondPart := (Gaussian.Norm.Bounds.normSq_sub_le_via
    (firstParameter ^ sheets) (lastParameter ^ sheets) (curve.polynomial.eval lastAffine)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct powers lastError)
        (by decide : (0 : Fraction.Rational) ≤ 2))
  have values := (Gaussian.Norm.Bounds.normSq_sub_le_via
    (curve.polynomial.eval firstAffine) (firstParameter ^ sheets) (curve.polynomial.eval lastAffine)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct firstResidual secondPart)
        (by decide : (0 : Fraction.Rational) ≤ 2))
  have gapBound := Arithmetic.mul_le_mul_of_nonneg_left_direct lower
    (overlaps.cap.neighborhoods.separation higher).margin_pos.le
  have upper : margin * gap * width ≤ 16 * sampling.lipschitz * distance + 48 * coefficient * width ^ 2 :=
    ((show margin * gap * width = margin * (gap * width) by ring1).trans_le gapBound).trans
      (((Fraction.Field.mul_comm _ _).trans_le inverse).trans
        ((Arithmetic.mul_le_mul_of_nonneg_left_direct values (by decide : (0 : Fraction.Rational) ≤ 4)).trans_eq
          (show 4 * (2 * (2 * coefficient * width ^ 2 +
            2 * (sampling.lipschitz * distance + 2 * coefficient * width ^ 2))) =
              16 * sampling.lipschitz * distance + 48 * coefficient * width ^ 2 by ring1)))
  exact distance_lower_of_paid_error sampling.one_le_lipschitz coefficientNonnegative widthNonnegative paid upper

/-- The original fixed affine payment gives a quantitative lower bound on parameter distance.

Both affine readings stay in the original branch box and both parameter
readings stay in the original cap. Their displayed residuals use the same
clipped accuracy and power multiplier. The existing accuracy payment leaves
one sixteenth of the affine margin before division by that multiplier.
-/
theorem distance_lower_of_fixed_affine_gap (sampling : ParameterSampling overlaps requested)
    (firstAffine lastAffine firstParameter lastParameter : Canonical)
    {gap : Fraction.Rational}
    (firstAffineInside : (domains.val.bank.cell (faces.holes[hole.val]'hole.isLt).index).box.Contains firstAffine)
    (lastAffineInside : (domains.val.bank.cell (faces.holes[hole.val]'hole.isLt).index).box.Contains lastAffine)
    (firstParameterInside : overlaps.cap.box.Contains firstParameter)
    (lastParameterInside : overlaps.cap.box.Contains lastParameter)
    (lower : gap ≤ Gaussian.Norm.Basic.normSq (firstAffine - lastAffine))
    (firstResidual : Gaussian.Norm.Basic.normSq (curve.polynomial.eval firstAffine - firstParameter ^ sheets) ≤
      2 * (sampling.lipschitz * (4 * sampling.accuracy) + sampling.accuracy))
    (lastResidual : Gaussian.Norm.Basic.normSq (curve.polynomial.eval lastAffine - lastParameter ^ sheets) ≤
      2 * (sampling.lipschitz * (4 * sampling.accuracy) + sampling.accuracy))
    (paid : (64 * sampling.lipschitz) * requested ≤
      (overlaps.cap.neighborhoods.separation higher).margin * gap) :
    (overlaps.cap.neighborhoods.separation higher).margin * gap / (256 * sampling.lipschitz) ≤
      Gaussian.Norm.Basic.normSq (firstParameter - lastParameter) := by
  let margin := (overlaps.cap.neighborhoods.separation higher).margin
  let distance := Gaussian.Norm.Basic.normSq (firstParameter - lastParameter)
  let error := 2 * (sampling.lipschitz * (4 * sampling.accuracy) + sampling.accuracy)
  have marginEq : margin = (neighborhoods.separation higher).margin :=
    congrArg (fun family : Neighborhoods curve => (family.separation higher).margin) overlaps.cap.neighborhoods_eq
  have inverse := (Field.le_div_iff_pos (neighborhoods.separation higher).margin_pos).mp
    (domains.inverse_bound (faces.holes[hole.val]'hole.isLt).index firstAffineInside lastAffineInside)
  rewrite [← marginEq] at inverse
  have powers := sampling.power_bound firstParameterInside lastParameterInside
  have lastError : Gaussian.Norm.Basic.normSq (lastParameter ^ sheets - curve.polynomial.eval lastAffine) ≤ error :=
    (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le lastResidual
  have secondPart := (Gaussian.Norm.Bounds.normSq_sub_le_via
    (firstParameter ^ sheets) (lastParameter ^ sheets) (curve.polynomial.eval lastAffine)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct powers lastError)
        (by decide : (0 : Fraction.Rational) ≤ 2))
  have values := (Gaussian.Norm.Bounds.normSq_sub_le_via
    (curve.polynomial.eval firstAffine) (firstParameter ^ sheets) (curve.polynomial.eval lastAffine)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct firstResidual secondPart)
        (by decide : (0 : Fraction.Rational) ≤ 2))
  have gapBound := Arithmetic.mul_le_mul_of_nonneg_left_direct lower
    (overlaps.cap.neighborhoods.separation higher).margin_pos.le
  have upper : margin * gap ≤ 16 * sampling.lipschitz * distance + 24 * error :=
    gapBound.trans (((Fraction.Field.mul_comm _ _).trans_le inverse).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct values (by decide : (0 : Fraction.Rational) ≤ 4)).trans_eq
        (show 4 * (2 * (error + 2 * (sampling.lipschitz * distance + error))) =
          16 * sampling.lipschitz * distance + 24 * error by ring1)))
  exact distance_lower_of_fixed_error sampling.one_le_lipschitz sampling.accuracy_positive.le
    sampling.accuracy_paid paid upper

end ParameterSampling

end

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
