module

public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation.Sheets
public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions.Balanced
public import Purelib.Data.Gaussian.Norm.Stability
public import Purelib.Geometry.Rational.Box.Interior
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Pre-path scalar targets for the original geometric collar

The retained sampling seed, original directions, fixed sheet clearance
and inner cap determine positive depth-independent constants. A target
callback consumes those actual scalar values and the single retained
common coefficient. Its payments control displacement, interpolation
tubes and signed-side errors; they do not prove local strip injectivity.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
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

public section

namespace ParameterPath.Polygon.Collar

open ParameterSampling (DirectionPreparation)

/-- The original derivative margin, affine-step floor and multiplier determine a positive common length scale. -/
def lengthFloor (overlaps : BranchOverlaps cycle start capSquare) (sampling : ParameterSampling overlaps requested)
    (initial : sampling.DirectionPreparation) : Fraction.Rational :=
  min 1 (((overlaps.cap.neighborhoods.separation higher).margin * initial.stepBound / sampling.lipschitz) / 4)

/-- The common length reads the original margin, affine-step floor and retained multiplier. -/
theorem lengthFloor_eq (overlaps : BranchOverlaps cycle start capSquare)
    (sampling : ParameterSampling overlaps requested)
    (initial : sampling.DirectionPreparation) :
    lengthFloor overlaps sampling initial =
      min 1 (((overlaps.cap.neighborhoods.separation higher).margin * initial.stepBound / sampling.lipschitz) / 4) := by
  unfold lengthFloor
  rfl

/-- The retained common length scale is strictly positive. -/
theorem lengthFloor_positive (overlaps : BranchOverlaps cycle start capSquare)
    (sampling : ParameterSampling overlaps requested)
    (initial : sampling.DirectionPreparation) : 0 < lengthFloor overlaps sampling initial :=
  Basic.lt_min (by decide)
    (Field.div_pos_direct
      (Field.div_pos_direct
        (Arithmetic.mul_pos_direct (overlaps.cap.neighborhoods.separation higher).margin_pos
          initial.stepBound_positive) sampling.lipschitz_positive) (by decide))

/-- The original seed and sheet summary determine the uniform squared-step separation coefficient before any path. -/
def separationCoefficient (overlaps : BranchOverlaps cycle start capSquare)
    (seed : Separation.SamplingPreparation overlaps requested) (initial : seed.sampling.DirectionPreparation)
    (sheet : Separation.SheetClearance cycle overlaps.coordinates) : Fraction.Rational :=
  let margin := (overlaps.cap.neighborhoods.separation higher).margin
  let multiplier := seed.sampling.lipschitz
  min (margin * initial.stepBound / (64 * multiplier))
    (min (margin * seed.bank.bound / (256 * multiplier)) sheet.val)

/-- The pre-path coefficient reads the original retained near, affine and sheet floors. -/
theorem separationCoefficient_eq (overlaps : BranchOverlaps cycle start capSquare)
    (seed : Separation.SamplingPreparation overlaps requested) (initial : seed.sampling.DirectionPreparation)
    (sheet : Separation.SheetClearance cycle overlaps.coordinates) :
    separationCoefficient overlaps seed initial sheet =
      min ((overlaps.cap.neighborhoods.separation higher).margin * initial.stepBound / (64 * seed.sampling.lipschitz))
        (min ((overlaps.cap.neighborhoods.separation higher).margin * seed.bank.bound /
          (256 * seed.sampling.lipschitz)) sheet.val) := by
  unfold separationCoefficient
  rfl

/-- Each original near, fixed affine and fixed sheet coefficient is positive. -/
theorem separationCoefficient_positive (overlaps : BranchOverlaps cycle start capSquare)
    (seed : Separation.SamplingPreparation overlaps requested) (initial : seed.sampling.DirectionPreparation)
    (sheet : Separation.SheetClearance cycle overlaps.coordinates) :
    0 < separationCoefficient overlaps seed initial sheet :=
  Basic.lt_min
    (Field.div_pos_direct
      (Arithmetic.mul_pos_direct (overlaps.cap.neighborhoods.separation higher).margin_pos initial.stepBound_positive)
      (Arithmetic.mul_pos_direct (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))
        seed.sampling.lipschitz_positive))
    (Basic.lt_min
      (Field.div_pos_direct
        (Arithmetic.mul_pos_direct (overlaps.cap.neighborhoods.separation higher).margin_pos seed.bank.positive)
        (Arithmetic.mul_pos_direct (Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide))
          seed.sampling.lipschitz_positive)) sheet.property.1)

/-- The proportional width ratio is bounded by the original local length and global clearance scales. -/
def widthRatio (length clearance : Fraction.Rational) : Fraction.Rational :=
  min (length / 80) (min 1 (clearance / 32))

/-- Positive scalar length and clearance floors give a positive ratio with both geometric width payments. -/
theorem widthRatio_bounds {length clearance : Fraction.Rational}
    (lengthPositive : 0 < length) (clearancePositive : 0 < clearance) :
    0 < widthRatio length clearance ∧ widthRatio length clearance ≤ length / 80 ∧
      widthRatio length clearance ≤ 1 ∧ 16 * widthRatio length clearance ^ 2 < clearance := by
  let ratio := widthRatio length clearance
  have ratioPositive : 0 < ratio := Basic.lt_min
    (Field.div_pos_direct lengthPositive (Fraction.Cast.Order.natCast_pos_direct (n := 80) (by decide)))
    (Basic.lt_min (by decide)
      (Field.div_pos_direct clearancePositive (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide))))
  have ratioLength : ratio ≤ length / 80 := Basic.min_le_left _ _
  have ratioUnit : ratio ≤ 1 := (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
  have ratioClearance : ratio ≤ clearance / 32 := (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
  have squared : ratio ^ 2 ≤ ratio :=
    (show ratio ^ 2 = ratio * ratio by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct ratioUnit ratioPositive.le).trans_eq
        (Fraction.Field.one_mul ratio))
  have scaled : ratio * 32 ≤ clearance :=
    (Field.le_div_iff_pos (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide))).mp ratioClearance
  have halfBound : 16 * ratio ≤ clearance / 2 :=
    (Field.le_div_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
      ((show (16 * ratio) * 2 = ratio * 32 by ring1).trans_le scaled)
  have halfLt : clearance / 2 < clearance :=
    (Field.div_lt_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
      ((Fraction.Field.mul_one_direct clearance).symm.trans_lt
        (Arithmetic.mul_lt_mul_of_pos_left_direct clearancePositive (by decide)))
  exact ⟨ratioPositive, ratioLength, ratioUnit,
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct squared
      (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide)).le).trans halfBound).trans_lt halfLt⟩

/-- The original chart margin, inner-cap gap and winding floor give one fixed squared displacement tolerance. -/
def fixedTolerance (overlaps : BranchOverlaps cycle start capSquare) (inner : InnerCap overlaps) : Fraction.Rational :=
  let chartGap := Box.Interior.strictBoxGap overlaps.cap.box
    (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index)
  let innerGap := Gaussian.Norm.Stability.normGapDistanceSq (overlaps.parameters.lower / 4)
    (2 * inner.val.radius ^ 2) (2 * overlaps.cap.radius ^ 2 + 2 * inner.val.radius ^ 2)
  min ((chartGap / 2) ^ 2) (min innerGap (overlaps.parameters.lower / 8))

/-- The same original strict chart, inner-cap and winding gaps make the fixed tolerance positive. -/
theorem fixedTolerance_positive (overlaps : BranchOverlaps cycle start capSquare) (inner : InnerCap overlaps) :
    0 < fixedTolerance overlaps inner := by
  have totalNonnegative : 0 ≤ 2 * overlaps.cap.radius ^ 2 + 2 * inner.val.radius ^ 2 :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct overlaps.cap.radius))
        (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct inner.val.radius)))
  exact Basic.lt_min
    (Arithmetic.pow_pos_direct
      (Field.div_pos_direct (Box.Interior.strictBoxGap_pos overlaps.cap.strict_neighborhood) (by decide)) 2)
    (Basic.lt_min (Gaussian.Norm.Stability.normGapDistanceSq_positive inner.property.2.2.2 totalNonnegative)
      (Field.div_pos_direct overlaps.parameters.positive (by decide)))

/-- The fixed tolerance pays the original strict chart's half-gap square. -/
theorem fixedTolerance_le_chart (overlaps : BranchOverlaps cycle start capSquare) (inner : InnerCap overlaps) :
    fixedTolerance overlaps inner ≤
      (Box.Interior.strictBoxGap overlaps.cap.box
        (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index) / 2) ^ 2 :=
  Basic.min_le_left _ _

/-- The fixed tolerance pays the original inner-cap quadrance-gap distance. -/
theorem fixedTolerance_le_inner (overlaps : BranchOverlaps cycle start capSquare) (inner : InnerCap overlaps) :
    fixedTolerance overlaps inner ≤ Gaussian.Norm.Stability.normGapDistanceSq (overlaps.parameters.lower / 4)
      (2 * inner.val.radius ^ 2) (2 * overlaps.cap.radius ^ 2 + 2 * inner.val.radius ^ 2) :=
  (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)

/-- The fixed tolerance pays the original boundary's winding-transport floor. -/
theorem fixedTolerance_le_winding (overlaps : BranchOverlaps cycle start capSquare) (inner : InnerCap overlaps) :
    fixedTolerance overlaps inner ≤ overlaps.parameters.lower / 8 :=
  (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)

/-- The scalar depth menu pays the offset, interpolation-tube and signed-side allowances. -/
def geometricAllowance (length clearance ratio tolerance coefficient : Fraction.Rational) : Fraction.Rational :=
  let error := 8 * coefficient + 2
  let edge := 2 * coefficient + 4
  min (tolerance / (4 * ratio ^ 2 + 1))
    (min (clearance / (8 * (error + 1))) ((ratio * length) ^ 2 / (64 * edge * error + 1)))

/-- The original coefficient's interpolation and edge constants are positive. -/
private theorem coefficient_constants_positive {coefficient : Fraction.Rational} (positive : 0 < coefficient) :
    0 < 8 * coefficient + 2 ∧ 0 < 2 * coefficient + 4 := by
  constructor
  · exact Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.mul_nonneg_direct (by decide) positive.le) (by decide)
  · exact Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.mul_nonneg_direct (by decide) positive.le) (by decide)

/-- Adding one to a nonnegative scalar gives a positive denominator. -/
private theorem denominator_positive {value : Fraction.Rational} (nonnegative : 0 ≤ value) : 0 < value + 1 :=
  Arithmetic.add_pos_of_nonneg_of_pos_direct nonnegative (by decide)

/-- Positive original scalar floors give a positive target for all three geometric payments. -/
theorem geometricAllowance_positive {length clearance ratio tolerance coefficient : Fraction.Rational}
    (lengthPositive : 0 < length) (clearancePositive : 0 < clearance) (ratioPositive : 0 < ratio)
    (tolerancePositive : 0 < tolerance) (coefficientPositive : 0 < coefficient) :
    0 < geometricAllowance length clearance ratio tolerance coefficient := by
  have constants := coefficient_constants_positive coefficientPositive
  exact Basic.lt_min
    (Field.div_pos_direct tolerancePositive
      (denominator_positive (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct ratio))))
    (Basic.lt_min
      (Field.div_pos_direct clearancePositive
        (Arithmetic.mul_pos_direct (by decide) (denominator_positive constants.1.le)))
      (Field.div_pos_direct (Arithmetic.pow_pos_direct (Arithmetic.mul_pos_direct ratioPositive lengthPositive) 2)
        (denominator_positive
          (Arithmetic.mul_nonneg_direct
            (Arithmetic.mul_nonneg_direct
              (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le constants.2.le) constants.1.le))))

/-- Paying the scalar menu pays each original geometric quotient separately. -/
theorem geometricAllowance_paid {length clearance ratio tolerance coefficient width : Fraction.Rational}
    (paid : width < geometricAllowance length clearance ratio tolerance coefficient) :
    width < tolerance / (4 * ratio ^ 2 + 1) ∧
      width < clearance / (8 * ((8 * coefficient + 2) + 1)) ∧
        width < (ratio * length) ^ 2 / (64 * (2 * coefficient + 4) * (8 * coefficient + 2) + 1) :=
  ⟨paid.trans_le (Basic.min_le_left _ _),
    paid.trans_le ((Basic.min_le_right _ _).trans (Basic.min_le_left _ _)),
    paid.trans_le ((Basic.min_le_right _ _).trans (Basic.min_le_right _ _))⟩

/-- Paying a denominator enlarged by one strictly pays its nonnegative component product. -/
private theorem component_product_lt {factor width tolerance : Fraction.Rational}
    (factorNonnegative : 0 ≤ factor) (widthNonnegative : 0 ≤ width)
    (paid : width < tolerance / (factor + 1)) : factor * width < tolerance := by
  have scaled := (Field.lt_div_iff_pos (denominator_positive factorNonnegative)).mp paid
  have factorLe : factor ≤ factor + 1 :=
    (show factor = factor + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide : (0 : Fraction.Rational) ≤ 1))
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct factorLe widthNonnegative).trans_lt
    ((show (factor + 1) * width = width * (factor + 1) by ring1).trans_lt scaled)

/-- The paid geometric menu gives the actual offset, nonneighbor-tube and signed-side scalar bounds.

These are finite rational inequalities on the retained scalar values.
They do not assert local injectivity or construct a strip attachment.
-/
theorem geometricAllowance_bounds {length clearance ratio tolerance coefficient width : Fraction.Rational}
    (coefficientPositive : 0 < coefficient) (widthPositive : 0 < width)
    (paid : width < geometricAllowance length clearance ratio tolerance coefficient) :
    4 * ratio ^ 2 * width < tolerance ∧
      4 * (8 * coefficient + 2) * width ^ 2 < clearance * width ∧
        64 * (2 * coefficient + 4) * (8 * coefficient + 2) * width < (ratio * length) ^ 2 := by
  have individual := geometricAllowance_paid paid
  have constants := coefficient_constants_positive coefficientPositive
  have first := component_product_lt
    (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct ratio)) widthPositive.le individual.1
  have secondScaled := (Field.lt_div_iff_pos
    (Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < 8)
      (denominator_positive constants.1.le))).mp individual.2.1
  have errorLe : 8 * coefficient + 2 ≤ (8 * coefficient + 2) + 1 :=
    (show 8 * coefficient + 2 = (8 * coefficient + 2) + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide : (0 : Fraction.Rational) ≤ 1))
  have factorLe : 4 * (8 * coefficient + 2) ≤ 8 * ((8 * coefficient + 2) + 1) :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (4 : Fraction.Rational) ≤ 8) constants.1.le).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct errorLe (by decide : (0 : Fraction.Rational) ≤ 8))
  have second : 4 * (8 * coefficient + 2) * width < clearance :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct factorLe widthPositive.le).trans_lt
      ((show 8 * ((8 * coefficient + 2) + 1) * width =
        width * (8 * ((8 * coefficient + 2) + 1)) by ring1).trans_lt secondScaled)
  have secondBound := Arithmetic.mul_lt_mul_of_pos_right_direct second widthPositive
  have third := component_product_lt
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le
        constants.2.le) constants.1.le) widthPositive.le individual.2.2
  exact ⟨first, (show 4 * (8 * coefficient + 2) * width ^ 2 =
    (4 * (8 * coefficient + 2) * width) * width by ring1).trans_lt secondBound, third⟩

/-- Refine the original balanced request with a geometric menu over the same retained scalar values.

Length, clearance, ratio and tolerance are actual value arguments. They
can be computed once before this callback is formed and reused for the
post-path width and geometric comparisons. The callback receives the
single original common coefficient and supplies a smaller positive target.
-/
def geometricTarget (sampling : ParameterSampling overlaps requested) (initial : sampling.DirectionPreparation)
    (length clearance ratio tolerance : Fraction.Rational)
    (lengthPositive : 0 < length) (clearancePositive : 0 < clearance) (ratioPositive : 0 < ratio)
    (tolerancePositive : 0 < tolerance) : DirectionPreparation.Target sampling initial := by
  intro coefficient coefficientPositive
  let original := DirectionPreparation.balancedTarget sampling initial coefficient
  let geometric := geometricAllowance length clearance ratio tolerance coefficient
  exact ⟨min original geometric,
    Basic.lt_min (DirectionPreparation.balancedTarget_positive sampling initial coefficientPositive)
      (geometricAllowance_positive lengthPositive clearancePositive ratioPositive
        tolerancePositive coefficientPositive),
    Basic.min_le_left _ _⟩

/-- The target callback retains the exact minimum of the original balanced and geometric requests. -/
theorem geometricTarget_val (sampling : ParameterSampling overlaps requested) (initial : sampling.DirectionPreparation)
    (length clearance ratio tolerance : Fraction.Rational)
    (lengthPositive : 0 < length) (clearancePositive : 0 < clearance) (ratioPositive : 0 < ratio)
    (tolerancePositive : 0 < tolerance) (coefficient : Fraction.Rational) (coefficientPositive : 0 < coefficient) :
    (geometricTarget sampling initial length clearance ratio tolerance lengthPositive clearancePositive
      ratioPositive tolerancePositive coefficient coefficientPositive).val =
      min (DirectionPreparation.balancedTarget sampling initial coefficient)
        (geometricAllowance length clearance ratio tolerance coefficient) := by
  unfold geometricTarget
  rfl

/-- Every width paying the retained target also pays all three original geometric quotient requests. -/
theorem geometricTarget_paid (sampling : ParameterSampling overlaps requested) (initial : sampling.DirectionPreparation)
    (length clearance ratio tolerance : Fraction.Rational)
    (lengthPositive : 0 < length) (clearancePositive : 0 < clearance) (ratioPositive : 0 < ratio)
    (tolerancePositive : 0 < tolerance) (coefficient : Fraction.Rational) (coefficientPositive : 0 < coefficient)
    {width : Fraction.Rational}
    (paid : width < (geometricTarget sampling initial length clearance ratio tolerance lengthPositive clearancePositive
      ratioPositive tolerancePositive coefficient coefficientPositive).val) :
    width < tolerance / (4 * ratio ^ 2 + 1) ∧
      width < clearance / (8 * ((8 * coefficient + 2) + 1)) ∧
        width < (ratio * length) ^ 2 / (64 * (2 * coefficient + 4) * (8 * coefficient + 2) + 1) := by
  have same := geometricTarget_val sampling initial length clearance ratio tolerance lengthPositive clearancePositive
    ratioPositive tolerancePositive coefficient coefficientPositive
  exact geometricAllowance_paid ((paid.trans_eq same).trans_le (Basic.min_le_right _ _))

/-- Every positive width paying the retained target has its actual geometric product bounds. -/
theorem geometricTarget_bounds (sampling : ParameterSampling overlaps requested)
    (initial : sampling.DirectionPreparation)
    (length clearance ratio tolerance : Fraction.Rational)
    (lengthPositive : 0 < length) (clearancePositive : 0 < clearance) (ratioPositive : 0 < ratio)
    (tolerancePositive : 0 < tolerance) (coefficient : Fraction.Rational) (coefficientPositive : 0 < coefficient)
    {width : Fraction.Rational} (widthPositive : 0 < width)
    (paid : width < (geometricTarget sampling initial length clearance ratio tolerance lengthPositive clearancePositive
      ratioPositive tolerancePositive coefficient coefficientPositive).val) :
    4 * ratio ^ 2 * width < tolerance ∧
      4 * (8 * coefficient + 2) * width ^ 2 < clearance * width ∧
        64 * (2 * coefficient + 4) * (8 * coefficient + 2) * width < (ratio * length) ^ 2 := by
  have same := geometricTarget_val sampling initial length clearance ratio tolerance lengthPositive clearancePositive
    ratioPositive tolerancePositive coefficient coefficientPositive
  exact geometricAllowance_bounds coefficientPositive widthPositive
    ((paid.trans_eq same).trans_le (Basic.min_le_right _ _))

end ParameterPath.Polygon.Collar

end

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
