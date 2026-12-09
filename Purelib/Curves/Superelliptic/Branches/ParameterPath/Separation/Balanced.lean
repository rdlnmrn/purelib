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
public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation.Sheets
import Purelib.Curves.Superelliptic.Branches.Polygon.Directions
import Purelib.Curves.Superelliptic.Branches.Polygon.Comparison
import Purelib.Data.List.Map
import Purelib.Data.List.Prefix.Take
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Topology.Chain.PathBoundary.Cyclic
public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions.Balanced
import Purelib.Curves.Superelliptic.Branches.Polygon

/-!
# Automatic balanced separation of the original parameter polygon

The affine and sheet banks are retained before point production. One
balanced direction request selects the common depth, and one original
path and polygon consume those same caches. The original nonneighbor
clearance uses the resulting quantitative payments directly.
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
  {exteriors : refined.Exteriors}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : refined.VertexBank}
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

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Data.Fin.Cyclic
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
  {exteriors : refined.Exteriors}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : refined.VertexBank}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare}

public section

namespace ParameterPath.Separation

/-- The minimum coefficient pays the near affine, fixed affine and fixed sheet separation cases. -/
def clearanceCoefficient (overlaps : BranchOverlaps cycle start capSquare) (separated : Separation overlaps requested)
    (sheet : SheetClearance cycle overlaps.coordinates) : Fraction.Rational :=
  let margin := (overlaps.cap.neighborhoods.separation higher).margin
  let lipschitz := separated.path.sampling.lipschitz
  min (margin * separated.directions.stepBound / (64 * lipschitz))
    (min (margin * separated.bank.bound / (256 * lipschitz)) sheet.val)

/-- The clearance coefficient reads the original near, affine and sheet floors with their exact factors. -/
theorem clearanceCoefficient_eq (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested) (sheet : SheetClearance cycle overlaps.coordinates) :
    clearanceCoefficient overlaps separated sheet =
      min ((overlaps.cap.neighborhoods.separation higher).margin * separated.directions.stepBound /
          (64 * separated.path.sampling.lipschitz))
        (min ((overlaps.cap.neighborhoods.separation higher).margin * separated.bank.bound /
          (256 * separated.path.sampling.lipschitz)) sheet.val) := by
  unfold clearanceCoefficient
  rfl

/-- All three original geometric coefficients are positive. -/
theorem clearanceCoefficient_positive (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested) (sheet : SheetClearance cycle overlaps.coordinates) :
    0 < clearanceCoefficient overlaps separated sheet :=
  Basic.lt_min
    (Field.div_pos_direct
      (Arithmetic.mul_pos_direct (overlaps.cap.neighborhoods.separation higher).margin_pos
        separated.directions.stepBound_positive)
      (Arithmetic.mul_pos_direct (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))
        separated.path.sampling.lipschitz_positive))
    (Basic.lt_min
      (Field.div_pos_direct
        (Arithmetic.mul_pos_direct (overlaps.cap.neighborhoods.separation higher).margin_pos separated.bank.positive)
        (Arithmetic.mul_pos_direct (Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide))
          separated.path.sampling.lipschitz_positive)) sheet.property.1)

/-- The retained joined reading keeps both channels and its original row and bounded chord labels. -/
private abbrev Reading {accuracy : Fraction.Rational} (path : ParameterPath overlaps accuracy) :=
  ParameterPath.Segment path × ((Canonical × Canonical) × (Canonical × Canonical))

/-- Read an original bounded occurrence without changing its retained label or either channel. -/
private abbrev entry {accuracy : Fraction.Rational} {path : ParameterPath overlaps accuracy}
    (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) : Reading path :=
  polygon.joinedReadings[index.val]'index.isLt

/-- The actual bounded occurrence belongs to the same original retained joined word. -/
private theorem entry_mem {accuracy : Fraction.Rational} {path : ParameterPath overlaps accuracy}
    (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    entry polygon index ∈ polygon.joinedReadings :=
  List.getElem_mem index.isLt

/-- A retained joined reading stays in the original cap at every unit parameter. -/
private theorem parameter_inside {accuracy : Fraction.Rational} {path : ParameterPath overlaps accuracy}
    (polygon : Polygon path) (reading : Reading path) (included : reading ∈ polygon.joinedReadings)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    overlaps.cap.box.Contains (Affine.line reading.2.1.1 (reading.2.2.1 - reading.2.1.1) time) := by
  have mapped : (reading.2.1.1, reading.2.2.1) ∈ polygon.joinedParameterEdges := by
    rewrite [polygon.joinedParameterEdges_eq]
    exact List.Map.mem_map_of_mem included
  exact Polygon.joined_parameter_inside (path := path) polygon
    (edge := (reading.2.1.1, reading.2.2.1)) mapped unit

/-- A common retained row coefficient pays the actual joined reading's quadratic residual. -/
private theorem residual_lower {accuracy : Fraction.Rational}
    {sampling : ParameterSampling overlaps accuracy} (prepared : sampling.DirectionPreparation)
    (path : ParameterPath overlaps accuracy) (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    (coefficient : Fraction.Rational) (bounded : ∀ index, prepared.coefficient index ≤ coefficient)
    (reading : Reading path) (included : reading ∈ polygon.joinedReadings)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      (curve.polynomial.eval (Affine.line reading.2.1.2 (reading.2.2.2 - reading.2.1.2) time) -
        Affine.line reading.2.1.1 (reading.2.2.1 - reading.2.1.1) time ^ sheets) ≤
      2 * coefficient * (quarterRadius 1 path.sampling.depth) ^ 2 := by
  have rowBound := (prepared.coefficient_eq reading.1.1).symm.trans_le (bounded reading.1.1)
  exact (Polygon.joinedReadings_residual prepared path pathEq polygon included unit).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct rowBound (by decide : (0 : Fraction.Rational) ≤ 2))
      (Arithmetic.sq_nonneg_direct _))

/-- A paid local affine gap gives the parameter gap at every smaller common coefficient. -/
private theorem near_lower {accuracy : Fraction.Rational}
    {sampling : ParameterSampling overlaps accuracy} (prepared : sampling.DirectionPreparation)
    (path : ParameterPath overlaps accuracy) (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    (coefficient : Fraction.Rational) (coefficientPositive : 0 < coefficient)
    (bounded : ∀ index, prepared.coefficient index ≤ coefficient)
    (paid : 64 * coefficient * quarterRadius 1 path.sampling.depth ≤
      (overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound / path.sampling.lipschitz)
    (common : Fraction.Rational)
    (commonLe : common ≤ (overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound /
      (64 * path.sampling.lipschitz))
    (first last : Reading path) (firstMember : first ∈ polygon.joinedReadings)
    (lastMember : last ∈ polygon.joinedReadings) {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (gap : prepared.stepBound * quarterRadius 1 path.sampling.depth ≤ Gaussian.Norm.Basic.normSq
      (Affine.line first.2.1.2 (first.2.2.2 - first.2.1.2) firstTime -
        Affine.line last.2.1.2 (last.2.2.2 - last.2.1.2) lastTime)) :
    common * quarterRadius 1 path.sampling.depth ≤ Gaussian.Norm.Basic.normSq
      (Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime -
        Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime) := by
  have lower := path.sampling.distance_lower_of_affine_gap _ _ _ _
    (polygon.joinedReadings_affine_inside firstMember firstUnit)
    (polygon.joinedReadings_affine_inside lastMember lastUnit)
    (parameter_inside polygon first firstMember firstUnit) (parameter_inside polygon last lastMember lastUnit)
    coefficientPositive.le (quarterRadius_nonneg (by decide) _) gap
    (residual_lower prepared path pathEq polygon coefficient bounded first firstMember firstUnit)
    (residual_lower prepared path pathEq polygon coefficient bounded last lastMember lastUnit) paid
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct commonLe (quarterRadius_nonneg (by decide) _)).trans lower

/-- The common minimum is bounded by its original local affine coefficient. -/
private theorem clearance_le_near (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested)
    (sheet : SheetClearance cycle overlaps.coordinates) :
    clearanceCoefficient overlaps separated sheet ≤
      (overlaps.cap.neighborhoods.separation higher).margin * separated.directions.stepBound /
        (64 * separated.path.sampling.lipschitz) :=
  Basic.min_le_left _ _

/-- The common minimum is bounded by its original fixed affine coefficient. -/
private theorem clearance_le_far (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested)
    (sheet : SheetClearance cycle overlaps.coordinates) :
    clearanceCoefficient overlaps separated sheet ≤
      (overlaps.cap.neighborhoods.separation higher).margin * separated.bank.bound /
        (256 * separated.path.sampling.lipschitz) :=
  (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)

/-- Multiplying by the original squared dyadic step can only decrease the positive common coefficient. -/
private theorem clearance_times_width_le (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested) (sheet : SheetClearance cycle overlaps.coordinates) :
    clearanceCoefficient overlaps separated sheet * quarterRadius 1 separated.path.sampling.depth ≤
      clearanceCoefficient overlaps separated sheet :=
  (Arithmetic.mul_le_mul_of_nonneg_left_direct (quarterRadius_le_scale (by decide) _)
    (clearanceCoefficient_positive overlaps separated sheet).le).trans_eq (Fraction.Field.mul_one_direct _)

/-- The common squared-step bound is no larger than the retained sheet clearance. -/
private theorem clearance_le_sheet (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested)
    (sheet : SheetClearance cycle overlaps.coordinates) :
    clearanceCoefficient overlaps separated sheet * quarterRadius 1 separated.path.sampling.depth ≤ sheet.val :=
  (clearance_times_width_le overlaps separated sheet).trans
    ((Basic.min_le_right _ _).trans (Basic.min_le_right _ _))

/-- Consecutive original labels are consecutive bounded positions in the same embedded joined word. -/
private theorem no_consecutive {accuracy : Fraction.Rational} {path : ParameterPath overlaps accuracy}
    (polygon : Polygon path) (embedded : polygon.Embedded) (first last : Fin polygon.joinedReadings.length)
    (notNext : Successor.cyclicSuccessor polygon.joinedReadings_pos first ≠ last)
    (consecutive : (entry polygon first).1.Consecutive (entry polygon last).1) : False := by
  have direct := congrArg Prod.fst
    (polygon.joinedReadings_consecutive (entry_mem polygon first) (entry_mem polygon last) consecutive)
  have cyclic := congrArg Prod.fst (polygon.joined_closed.cyclic_get polygon.joinedReadings_pos first)
  exact notNext (polygon.joined_source_injective embedded _ _ (cyclic.symm.trans direct))

/-- Nonneighboring ordered original chord positions have the paid local parameter gap. -/
private theorem ordered_lower (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested)
    (polygon : Polygon separated.path) (sheet : SheetClearance cycle overlaps.coordinates)
    (coefficient : Fraction.Rational) (coefficientPositive : 0 < coefficient)
    (bounded : ∀ index, separated.directions.coefficient index ≤ coefficient)
    (paid : 64 * coefficient * quarterRadius 1 separated.path.sampling.depth ≤
      (overlaps.cap.neighborhoods.separation higher).margin * separated.directions.stepBound /
        separated.path.sampling.lipschitz)
    (first last : Fin polygon.joinedReadings.length)
    (notNext : Successor.cyclicSuccessor polygon.joinedReadings_pos first ≠ last)
    (sameRow : (entry polygon first).1.1 = (entry polygon last).1.1)
    (firstPosition lastPosition : Fin separated.path.chords.length)
    (firstSelected : (entry polygon first).1.2 = some firstPosition)
    (lastSelected : (entry polygon last).1.2 = some lastPosition)
    (before : firstPosition.val < lastPosition.val)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    clearanceCoefficient overlaps separated sheet * quarterRadius 1 separated.path.sampling.depth ≤
      Gaussian.Norm.Basic.normSq
        (Affine.line (entry polygon first).2.1.1
            ((entry polygon first).2.2.1 - (entry polygon first).2.1.1) firstTime -
          Affine.line (entry polygon last).2.1.1
            ((entry polygon last).2.2.1 - (entry polygon last).2.1.1) lastTime) := by
  have nextOrGap : firstPosition.val + 1 ≤ lastPosition.val := before
  rcases Nat.lt_or_eq_of_le nextOrGap with gap | adjacent
  · obtain ⟨before, between, skipped, after, word⟩ := List.Prefix.Take.split_separated_getElem
      separated.path.chords firstPosition.val lastPosition.val firstPosition.isLt lastPosition.isLt gap
    exact near_lower separated.directions separated.path separated.path_eq polygon
      coefficient coefficientPositive bounded paid _ (clearance_le_near overlaps separated sheet)
      _ _ (entry_mem polygon first) (entry_mem polygon last) firstUnit lastUnit
      (Polygon.joinedReadings_nonadjacent_affine_gap separated.directions separated.path polygon
        (entry_mem polygon first) (entry_mem polygon last) sameRow firstPosition lastPosition
        firstSelected lastSelected skipped before between after word firstUnit lastUnit)
  · exact False.elim (no_consecutive polygon (separated.embedded polygon) first last notNext
      ⟨firstPosition, lastPosition, firstSelected, lastSelected, Or.inl ⟨sameRow, adjacent⟩⟩)

/-- Nonneighboring rows at one original base vertex have a local affine or retained sheet gap. -/
private theorem vertex_lower (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested)
    (polygon : Polygon separated.path) (sheet : SheetClearance cycle overlaps.coordinates)
    (coefficient : Fraction.Rational) (coefficientPositive : 0 < coefficient)
    (bounded : ∀ index, separated.directions.coefficient index ≤ coefficient)
    (paid : 64 * coefficient * quarterRadius 1 separated.path.sampling.depth ≤
      (overlaps.cap.neighborhoods.separation higher).margin * separated.directions.stepBound /
        separated.path.sampling.lipschitz)
    (first last : Fin polygon.joinedReadings.length)
    (notNext : Successor.cyclicSuccessor polygon.joinedReadings_pos first ≠ last)
    (baseJoin : (boundary.occurrence (cycle.source (entry polygon first).1.1).position).key.2 =
      (boundary.occurrence (cycle.source (entry polygon last).1.1).position).key.1)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    clearanceCoefficient overlaps separated sheet * quarterRadius 1 separated.path.sampling.depth ≤
      Gaussian.Norm.Basic.normSq
        (Affine.line (entry polygon first).2.1.1
            ((entry polygon first).2.2.1 - (entry polygon first).2.1.1) firstTime -
          Affine.line (entry polygon last).2.1.1
            ((entry polygon last).2.2.1 - (entry polygon last).2.1.1) lastTime) := by
  obtain ⟨firstPosition, firstSelected⟩ := polygon.joinedReadings_position (entry_mem polygon first)
  obtain ⟨lastPosition, lastSelected⟩ := polygon.joinedReadings_position (entry_mem polygon last)
  rcases Nat.lt_or_eq_of_le firstPosition.isLt with following | terminal
  · have gap : quarterRadius 1 separated.path.sampling.depth ≤
        (1 - (entry polygon first).1.parameter firstTime) ^ 2 := by
      unfold ParameterPath.Segment.parameter
      rewrite [firstSelected]
      exact separated.path.parameter_gap_to_target_index firstPosition following firstUnit
    exact near_lower separated.directions separated.path separated.path_eq polygon
      coefficient coefficientPositive bounded paid _ (clearance_le_near overlaps separated sheet)
      _ _ (entry_mem polygon first) (entry_mem polygon last) firstUnit lastUnit
      (Polygon.joinedReadings_vertex_affine_gap separated.directions separated.path polygon
        (entry_mem polygon first) (entry_mem polygon last) baseJoin firstUnit lastUnit (Or.inl gap))
  · rcases Nat.eq_zero_or_pos lastPosition.val with initial | preceding
    · by_cases nextRow : (entry polygon last).1.1 = overlaps.next (entry polygon first).1.1
      · exact False.elim (no_consecutive polygon (separated.embedded polygon) first last notNext
          ⟨firstPosition, lastPosition, firstSelected, lastSelected, Or.inr ⟨nextRow, terminal, initial⟩⟩)
      · have different : (entry polygon first).1.1 ≠ overlaps.previous (entry polygon last).1.1 := by
          intro same
          exact nextRow
            ((congrArg overlaps.next same).trans (overlaps.next_previous (entry polygon last).1.1)).symm
        exact (clearance_le_sheet overlaps separated sheet).trans
          (SheetClearance.joined_predecessor_distance_lower cycle overlaps.coordinates sheet overlaps rfl
            separated.directions separated.path separated.path_eq polygon
            (entry_mem polygon first) (entry_mem polygon last) lastSelected initial
            (overlaps.previous (entry polygon last).1.1) (overlaps.next_previous (entry polygon last).1.1).symm
            (overlaps.previous_position (entry polygon first).1.1 (entry polygon last).1.1 baseJoin)
            different firstUnit lastUnit)
    · have gap : quarterRadius 1 separated.path.sampling.depth ≤
          ((entry polygon last).1.parameter lastTime) ^ 2 := by
        unfold ParameterPath.Segment.parameter
        rewrite [lastSelected]
        exact separated.path.parameter_gap_from_source_index lastPosition preceding lastUnit
      exact near_lower separated.directions separated.path separated.path_eq polygon
        coefficient coefficientPositive bounded paid _ (clearance_le_near overlaps separated sheet)
        _ _ (entry_mem polygon first) (entry_mem polygon last) firstUnit lastUnit
        (Polygon.joinedReadings_vertex_affine_gap separated.directions separated.path polygon
          (entry_mem polygon first) (entry_mem polygon last) baseJoin firstUnit lastUnit (Or.inr gap))

/-- An original successful affine box check pays the uniform coefficient throughout both joined edges. -/
private theorem far_lower (overlaps : BranchOverlaps cycle start capSquare) (separated : Separation overlaps requested)
    (polygon : Polygon separated.path) (sheet : SheetClearance cycle overlaps.coordinates)
    (first last : Fin polygon.joinedReadings.length)
    (found : ∃ certificate, separated.bank.pair (cycle.source (entry polygon first).1.1).position
      (cycle.source (entry polygon last).1.1).position = some certificate)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    clearanceCoefficient overlaps separated sheet * quarterRadius 1 separated.path.sampling.depth ≤
      Gaussian.Norm.Basic.normSq
        (Affine.line (entry polygon first).2.1.1
            ((entry polygon first).2.2.1 - (entry polygon first).2.1.1) firstTime -
          Affine.line (entry polygon last).2.1.1
            ((entry polygon last).2.2.1 - (entry polygon last).2.1.1) lastTime) := by
  obtain ⟨certificate, found⟩ := found
  have affineLower := separated.bank.distance_lower _ _ found
    ((entry polygon first).1.parameter_inside firstUnit) ((entry polygon last).1.parameter_inside lastUnit)
  have firstAffine :
      Affine.line (entry polygon first).2.1.2
          ((entry polygon first).2.2.2 - (entry polygon first).2.1.2) firstTime =
        (boundary.occurrence (cycle.source (entry polygon first).1.1).position).point
          ((entry polygon first).1.parameter firstTime) :=
    (congrArg (fun edge : Canonical × Canonical => Affine.line edge.1 (edge.2 - edge.1) firstTime)
      (polygon.joinedReadings_affine (entry_mem polygon first))).trans ((entry polygon first).1.affine_eq firstTime)
  have lastAffine :
      Affine.line (entry polygon last).2.1.2
          ((entry polygon last).2.2.2 - (entry polygon last).2.1.2) lastTime =
        (boundary.occurrence (cycle.source (entry polygon last).1.1).position).point
          ((entry polygon last).1.parameter lastTime) :=
    (congrArg (fun edge : Canonical × Canonical => Affine.line edge.1 (edge.2 - edge.1) lastTime)
      (polygon.joinedReadings_affine (entry_mem polygon last))).trans ((entry polygon last).1.affine_eq lastTime)
  have lower := affineLower.trans_eq (congrArg Gaussian.Norm.Basic.normSq
    (congrArg₂ (fun first last : Canonical => first - last) firstAffine.symm lastAffine.symm))
  have marginEq := congrArg (fun family : Neighborhoods curve => (family.separation higher).margin)
    overlaps.cap.neighborhoods_eq
  have fixedPaid := separated.payment.trans_eq
    (congrArg (fun value : Fraction.Rational => value * separated.bank.bound) marginEq.symm)
  exact ((clearance_times_width_le overlaps separated sheet).trans
    (clearance_le_far overlaps separated sheet)).trans
    (separated.path.sampling.distance_lower_of_fixed_affine_gap _ _ _ _
      (polygon.joinedReadings_affine_inside (entry_mem polygon first) firstUnit)
      (polygon.joinedReadings_affine_inside (entry_mem polygon last) lastUnit)
      (parameter_inside polygon _ (entry_mem polygon first) firstUnit)
      (parameter_inside polygon _ (entry_mem polygon last) lastUnit) lower
      (polygon.joinedReadings_power_error_bound (entry_mem polygon first) firstUnit).le
      (polygon.joinedReadings_power_error_bound (entry_mem polygon last) lastUnit).le fixedPaid)

/-- The three retained coefficients cover every original bounded nonneighbor pair at every unit parameter. -/
private theorem pairs_lower (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested)
    (polygon : Polygon separated.path) (sheet : SheetClearance cycle overlaps.coordinates)
    (coefficient : Fraction.Rational) (coefficientPositive : 0 < coefficient)
    (bounded : ∀ index, separated.directions.coefficient index ≤ coefficient)
    (paid : 64 * coefficient * quarterRadius 1 separated.path.sampling.depth ≤
      (overlaps.cap.neighborhoods.separation higher).margin * separated.directions.stepBound /
        separated.path.sampling.lipschitz) :
    ∀ (first last : Fin polygon.joinedReadings.length),
      (first ≠ last ∧ Successor.cyclicSuccessor polygon.joinedReadings_pos first ≠ last ∧
        Successor.cyclicSuccessor polygon.joinedReadings_pos last ≠ first) →
      ∀ (firstTime lastTime : Fraction.Rational),
        (0 ≤ firstTime ∧ firstTime ≤ 1) → (0 ≤ lastTime ∧ lastTime ≤ 1) →
        clearanceCoefficient overlaps separated sheet * quarterRadius 1 separated.path.sampling.depth ≤
          Gaussian.Norm.Basic.normSq
            (Affine.line (entry polygon first).2.1.1
                ((entry polygon first).2.2.1 - (entry polygon first).2.1.1) firstTime -
              Affine.line (entry polygon last).2.1.1
                ((entry polygon last).2.2.1 - (entry polygon last).2.1.1) lastTime) := by
  intro first last nonneighbors firstTime lastTime firstUnit lastUnit
  cases found : separated.bank.pair (cycle.source (entry polygon first).1.1).position
      (cycle.source (entry polygon last).1.1).position with
  | some certificate =>
      exact far_lower overlaps separated polygon sheet first last ⟨certificate, found⟩ firstUnit lastUnit
  | none =>
      rcases separated.bank.pair_none_classification _ _ found with samePosition | forward | backward
      · by_cases sameRow : (entry polygon first).1.1 = (entry polygon last).1.1
        · obtain ⟨firstPosition, firstSelected⟩ := polygon.joinedReadings_position (entry_mem polygon first)
          obtain ⟨lastPosition, lastSelected⟩ := polygon.joinedReadings_position (entry_mem polygon last)
          rcases Nat.lt_trichotomy firstPosition.val lastPosition.val with before | identical | after
          · exact ordered_lower overlaps separated polygon sheet coefficient coefficientPositive bounded paid
              first last nonneighbors.2.1 sameRow firstPosition lastPosition
              firstSelected lastSelected before firstUnit lastUnit
          · have labels : (entry polygon first).1 = (entry polygon last).1 := Prod.ext sameRow
              (firstSelected.trans ((congrArg Option.some (Fin.ext identical)).trans lastSelected.symm))
            have actual := polygon.joinedReadings_label_eq (entry_mem polygon first) (entry_mem polygon last) labels
            exact False.elim (nonneighbors.1 (polygon.joined_source_injective (separated.embedded polygon) first last
              (congrArg (fun reading : Reading separated.path => reading.2.1.1) actual)))
          · exact (ordered_lower overlaps separated polygon sheet coefficient coefficientPositive bounded paid
              last first nonneighbors.2.2 sameRow.symm lastPosition firstPosition lastSelected firstSelected
              after lastUnit firstUnit).trans_eq (Gaussian.Norm.Bounds.normSq_sub_symm _ _)
        · have differentSheet :
              (cycle.source (entry polygon first).1.1).sheet ≠ (cycle.source (entry polygon last).1.1).sheet := by
            intro sameSheet
            exact sameRow (cycle.source_index_eq samePosition sameSheet)
          exact (clearance_le_sheet overlaps separated sheet).trans
            (SheetClearance.joined_distance_lower cycle overlaps.coordinates sheet overlaps rfl separated.path polygon
              (entry_mem polygon first) (entry_mem polygon last) samePosition differentSheet firstUnit lastUnit)
      · exact vertex_lower overlaps separated polygon sheet coefficient coefficientPositive bounded paid
          first last nonneighbors.2.1 forward firstUnit lastUnit
      · exact (vertex_lower overlaps separated polygon sheet coefficient coefficientPositive bounded paid
          last first nonneighbors.2.2 backward lastUnit firstUnit).trans_eq
            (Gaussian.Norm.Bounds.normSq_sub_symm _ _)

/-- Construct the original nonneighbor-clearance subtype at the computed uniform coefficient times the squared step.

The original separation, sheet summary and common row coefficient are
retained values. The paid linear depth allowance supplies all local gaps;
fixed affine and sheet gaps cover the other original rows. No segment
minimum, polygon search, path or coordinate bank is produced again.
-/
def globalClearance (overlaps : BranchOverlaps cycle start capSquare) (separated : Separation overlaps requested)
    (polygon : Polygon separated.path) (sheet : SheetClearance cycle overlaps.coordinates)
    (coefficient : Fraction.Rational) (coefficientPositive : 0 < coefficient)
    (bounded : ∀ index, separated.directions.coefficient index ≤ coefficient)
    (paid : 64 * coefficient * quarterRadius 1 separated.path.sampling.depth ≤
      (overlaps.cap.neighborhoods.separation higher).margin * separated.directions.stepBound /
        separated.path.sampling.lipschitz) : polygon.NonneighborClearance :=
  ⟨clearanceCoefficient overlaps separated sheet * quarterRadius 1 separated.path.sampling.depth,
    Arithmetic.mul_pos_direct (clearanceCoefficient_positive overlaps separated sheet)
      (quarterRadius_pos (by decide) _),
    pairs_lower overlaps separated polygon sheet coefficient coefficientPositive bounded paid⟩

/-- The retained clearance is exactly the computed coefficient times the original path's squared dyadic step. -/
theorem globalClearance_val (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested)
    (polygon : Polygon separated.path) (sheet : SheetClearance cycle overlaps.coordinates)
    (coefficient : Fraction.Rational) (coefficientPositive : 0 < coefficient)
    (bounded : ∀ index, separated.directions.coefficient index ≤ coefficient)
    (paid : 64 * coefficient * quarterRadius 1 separated.path.sampling.depth ≤
      (overlaps.cap.neighborhoods.separation higher).margin * separated.directions.stepBound /
        separated.path.sampling.lipschitz) :
    (globalClearance overlaps separated polygon sheet coefficient coefficientPositive bounded paid).val =
      clearanceCoefficient overlaps separated sheet * quarterRadius 1 separated.path.sampling.depth := by
  rfl

end ParameterPath.Separation

end

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Data.Fin.Cyclic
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
  {exteriors : refined.Exteriors}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : refined.VertexBank}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare}

public section

namespace ParameterPath.Separation

open ParameterSampling (DirectionPreparation)

/-- The actual retained directions pay their common coefficient and both finite depth allowances.

The linear allowance controls local affine separation. The half-step
allowance controls the original balanced corner directions. Both concern
the same path depth, multiplier and saved affine-step floor.
-/
@[expose] def DirectionPayments (overlaps : BranchOverlaps cycle start capSquare)
    {sampling : ParameterSampling overlaps requested} (directions : sampling.DirectionPreparation)
    (path : ParameterPath overlaps requested) (coefficient : Fraction.Rational) : Prop :=
  (∀ index, directions.coefficient index ≤ coefficient) ∧
  (64 * coefficient * quarterRadius 1 path.sampling.depth ≤
    (overlaps.cap.neighborhoods.separation higher).margin * directions.stepBound /
      path.sampling.lipschitz) ∧
  4 * (2 * (16 * coefficient + 1) * (36 * coefficient + 9) + (16 * coefficient + 1) ^ 2) *
      (1 / 2 : Fraction.Rational) ^ path.sampling.depth ≤
    (min 1 (((overlaps.cap.neighborhoods.separation higher).margin * directions.stepBound /
      path.sampling.lipschitz) / 4)) ^ 2

/-- Scalar readbacks transport the original balanced payments to the single retained separation path. -/
theorem selected_payments (overlaps : BranchOverlaps cycle start capSquare)
    (sampling : ParameterSampling overlaps requested) (initial : sampling.DirectionPreparation)
    {selectTarget : DirectionPreparation.Target sampling initial}
    (selected : DirectionPreparation.BalancedPreparation overlaps sampling initial selectTarget)
    (path : ParameterPath overlaps requested) (pathEq : path = selected.2.2.val.refineSeams.path) :
    DirectionPayments overlaps selected.2.2.val path selected.1.val := by
  let actual := selected.2.2.val
  let margin := (overlaps.cap.neighborhoods.separation higher).margin
  have pathDepth : path.sampling.depth = actual.depth :=
    (congrArg (fun value : ParameterPath overlaps requested => value.sampling.depth) pathEq).trans
      (actual.refineSeams.path_depth.trans actual.refineSeams_depth)
  have pathMultiplier : path.sampling.lipschitz = sampling.lipschitz :=
    (congrArg (fun value : ParameterPath overlaps requested => value.sampling.lipschitz) pathEq).trans
      actual.refineSeams.path_lipschitz
  have originalStep : actual.stepBound = initial.stepBound :=
    (congrArg (fun value : sampling.DirectionPreparation => value.stepBound)
      selected.2.2.property.1).trans (initial.withDepthFloor_stepBound selected.2.1.stage)
  have alphaSame : margin * actual.stepBound / path.sampling.lipschitz =
      margin * initial.stepBound / sampling.lipschitz := by
    rewrite [originalStep, pathMultiplier]
    rfl
  have linearPaid : 64 * selected.1.val * quarterRadius 1 path.sampling.depth ≤
      margin * actual.stepBound / path.sampling.lipschitz :=
    (congrArg (fun depth => 64 * selected.1.val * quarterRadius 1 depth) pathDepth).trans_le
      (selected.2.2.property.2.1.trans_eq
        (congrArg (fun multiplier => margin * actual.stepBound / multiplier)
          (actual.sampling_lipschitz.trans pathMultiplier.symm)))
  have conePaid :
      4 * (2 * (16 * selected.1.val + 1) * (36 * selected.1.val + 9) + (16 * selected.1.val + 1) ^ 2) *
          (1 / 2 : Fraction.Rational) ^ path.sampling.depth ≤
        (min 1 ((margin * actual.stepBound / path.sampling.lipschitz) / 4)) ^ 2 :=
    (congrArg (fun depth =>
      4 * (2 * (16 * selected.1.val + 1) * (36 * selected.1.val + 9) + (16 * selected.1.val + 1) ^ 2) *
        (1 / 2 : Fraction.Rational) ^ depth) pathDepth).trans_le
      (selected.2.2.property.2.2.trans_eq
        (congrArg (fun allowance => (min 1 (allowance / 4)) ^ 2) alphaSame.symm))
  exact ⟨selected.coefficient_le, linearPaid, conePaid⟩

/-- The original separation value built from the supplied selected direction cache, with its scalar payments. -/
@[expose] def SelectedSeparation (overlaps : BranchOverlaps cycle start capSquare)
    (seed : SamplingPreparation overlaps requested) (directions : seed.sampling.DirectionPreparation)
    (coefficient : Fraction.Rational) : Type 2 :=
  {value : Separation overlaps requested // value = ofDirections overlaps seed directions ∧
    DirectionPayments overlaps value.directions value.path coefficient}

/-- The original joined polygon and fixed sheet summary with their exact quantitative nonneighbor clearance. -/
@[expose] def Realization (cycle : lifted.Cycle base) (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested) : Type 1 :=
  (polygon : Polygon separated.path) ×
  (sheet : SheetClearance cycle overlaps.coordinates) ×
  {clearance : polygon.NonneighborClearance //
    clearance.val = clearanceCoefficient overlaps separated sheet * quarterRadius 1 separated.path.sampling.depth}

namespace Realization

/-- The exact original nonneighbor-clearance type of this realization's retained polygon. -/
@[expose] def Clearance {cycle : lifted.Cycle base} {overlaps : BranchOverlaps cycle start capSquare}
    {separated : Separation overlaps requested} (realized : Realization cycle overlaps separated) : Type :=
  realized.1.NonneighborClearance

/-- Read the same original nonneighbor clearance directly from its retained realization. -/
@[expose] def clearance {cycle : lifted.Cycle base} {overlaps : BranchOverlaps cycle start capSquare}
    {separated : Separation overlaps requested} (realized : Realization cycle overlaps separated) :
    Clearance realized := realized.2.2.val

end Realization

/-- The actual sampling stage, balanced request, original separation path, polygon and uniform clearance.

The nominal record retains the original caches and their exact ownership.
Its final value is the original nonneighbor-clearance subtype at the
computed coefficient times the same path's squared dyadic step.
-/
structure BalancedPreparation (cycle : lifted.Cycle base) (overlaps : BranchOverlaps cycle start capSquare)
    (requested : Fraction.Rational) : Type 2 where
  /-- The retained affine sampling preparation stored before point production. -/
  seed : SamplingPreparation overlaps requested
  /-- The retained initial direction preparation before balanced depth refinement. -/
  initial : seed.sampling.DirectionPreparation
  /-- The retained balanced coefficient, request and refined direction preparation. -/
  selected : DirectionPreparation.BalancedPreparation overlaps seed.sampling initial
  /-- The retained separation path with its identity and direction payments. -/
  separatedData : SelectedSeparation overlaps seed selected.2.2.val selected.1.val
  /-- The retained polygon, sheet clearance and uniform nonneighbor clearance. -/
  realizationData : Realization cycle overlaps separatedData.val

/-- Produce one separation path from the same original selected directions and retain its quantitative payments. -/
private def selectSeparation (overlaps : BranchOverlaps cycle start capSquare)
    (seed : SamplingPreparation overlaps requested) (initial : seed.sampling.DirectionPreparation)
    (selected : DirectionPreparation.BalancedPreparation overlaps seed.sampling initial) :
    SelectedSeparation overlaps seed selected.2.2.val selected.1.val := by
  let separated := ofDirections overlaps seed selected.2.2.val
  have paid : DirectionPayments overlaps separated.directions separated.path selected.1.val :=
    selected_payments overlaps seed.sampling initial selected separated.path separated.path_eq
  exact ⟨separated, rfl, paid⟩

/-- Produce the original joined polygon and its clearance from the same actual separation and fixed sheet summary. -/
private def realize (cycle : lifted.Cycle base) (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested) (sheet : SheetClearance cycle overlaps.coordinates)
    (coefficient : Fraction.Rational) (positive : 0 < coefficient)
    (paid : DirectionPayments overlaps separated.directions separated.path coefficient) :
    Realization cycle overlaps separated := by
  let polygon := Polygon.ofPath separated.path
  let clearance := globalClearance overlaps separated polygon sheet coefficient positive paid.1 paid.2.1
  exact ⟨polygon, sheet, clearance,
    globalClearance_val overlaps separated polygon sheet coefficient positive paid.1 paid.2.1⟩

/-- Assemble the original retained stages through the exact dependent tuple view. -/
private def assemble (cycle : lifted.Cycle base) (overlaps : BranchOverlaps cycle start capSquare)
    (seed : SamplingPreparation overlaps requested) (initial : seed.sampling.DirectionPreparation)
    (selected : DirectionPreparation.BalancedPreparation overlaps seed.sampling initial)
    (separated : SelectedSeparation overlaps seed selected.2.2.val selected.1.val)
    (realization : Realization cycle overlaps separated.val) : BalancedPreparation cycle overlaps requested :=
  ⟨seed, initial, selected, separated, realization⟩

/-- Select the joint depth before constructing the original path and its uniform nonneighbor clearance.

One affine preparation, original direction bank, sheet summary and finite
balanced request precede one path and polygon. The original clearance
constructor consumes those exact retained values and paid inequalities;
no numerical or geometric certificate is supplied by the caller.
-/
def prepareBalanced (boundary : exteriors.HoleBoundary neighbors hole)
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    (cycle : lifted.Cycle base) {start : Nat} (overlaps : BranchOverlaps cycle start capSquare)
    (requested : Fraction.Rational) (positive : 0 < requested) :
    BalancedPreparation cycle overlaps requested := by
  let seed := prepareSampling boundary overlaps requested positive
  let initial := seed.sampling.prepareDirections
  let sheet := prepareSheets cycle overlaps overlaps.coordinates
  let selected := DirectionPreparation.prepareBalanced overlaps seed.sampling initial
  let separated := selectSeparation overlaps seed initial selected
  let realization := realize cycle overlaps separated.val sheet selected.1.val selected.1.property.1
    separated.property.2
  exact assemble cycle overlaps seed initial selected separated realization

namespace BalancedPreparation

variable {cycle : lifted.Cycle base} {overlaps : BranchOverlaps cycle start capSquare}

/-- Read the original affine sampling preparation stored before point production. -/
@[expose] def samplingPreparation (prepared : BalancedPreparation cycle overlaps requested) :
    SamplingPreparation overlaps requested := prepared.seed

/-- Read the original direction bank before the single balanced depth refinement. -/
@[expose] def initialDirections (prepared : BalancedPreparation cycle overlaps requested) :
    prepared.samplingPreparation.sampling.DirectionPreparation := prepared.initial

/-- Read the same common coefficient, finite request and original refined direction bank. -/
@[expose] def selection (prepared : BalancedPreparation cycle overlaps requested) :
    DirectionPreparation.BalancedPreparation overlaps
      prepared.samplingPreparation.sampling prepared.initialDirections :=
  prepared.selected

/-- Read the original separation preparation and its same single retained path. -/
@[expose] def separation (prepared : BalancedPreparation cycle overlaps requested) :
    Separation overlaps requested := prepared.separatedData.val

/-- The stored separation was built from the same selected original directions and sampling stage. -/
theorem separation_eq (prepared : BalancedPreparation cycle overlaps requested) :
    prepared.separation = ofDirections overlaps prepared.samplingPreparation prepared.selection.2.2.val :=
  prepared.separatedData.property.1

/-- Read the same retained polygon, sheet summary and exact clearance as one original realization. -/
@[expose] def realization (prepared : BalancedPreparation cycle overlaps requested) :
    Realization cycle overlaps prepared.separation := prepared.realizationData

/-- Read the actual joined polygon built once from the retained separation path. -/
@[expose] def polygon (prepared : BalancedPreparation cycle overlaps requested) :
    Polygon prepared.separation.path := prepared.realization.1

/-- Read the same depth-independent summary of the original source-sheet boxes. -/
@[expose] def sheetClearance (prepared : BalancedPreparation cycle overlaps requested) :
    SheetClearance cycle overlaps.coordinates := prepared.realization.2.1

/-- Read the original nonneighbor-clearance certificate for the same stored polygon. -/
@[expose] def nonneighborClearance (prepared : BalancedPreparation cycle overlaps requested) :
    Realization.Clearance prepared.realization := Realization.clearance prepared.realization

/-- Read the one computed maximum of the original retained row coefficients. -/
@[expose] def coefficient (prepared : BalancedPreparation cycle overlaps requested) : Fraction.Rational :=
  prepared.selection.1.val

/-- The stored common coefficient is positive. -/
theorem coefficient_positive (prepared : BalancedPreparation cycle overlaps requested) : 0 < prepared.coefficient :=
  prepared.selection.1.property.1

/-- The actual stored path pays both finite allowances using its same direction bank and common coefficient. -/
theorem directions_paid (prepared : BalancedPreparation cycle overlaps requested) :
    DirectionPayments overlaps prepared.separation.directions prepared.separation.path prepared.coefficient :=
  prepared.separatedData.property.2

/-- The retained clearance uses the computed uniform coefficient and the same path's squared dyadic step. -/
theorem clearance_val (prepared : BalancedPreparation cycle overlaps requested) :
    prepared.nonneighborClearance.val = clearanceCoefficient overlaps prepared.separation prepared.sheetClearance *
      quarterRadius 1 prepared.separation.path.sampling.depth := prepared.realizationData.2.2.property

end BalancedPreparation

end ParameterPath.Separation

end

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
