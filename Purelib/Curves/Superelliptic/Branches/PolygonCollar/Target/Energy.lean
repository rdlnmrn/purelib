module

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Target
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Pay an annular energy reserve before preparing the original path -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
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

/-- The common signed annular charge from the original direction coefficient and number of source edges.

The original outer segment scale is bounded by the coefficient plus one.
The inner contour has its own proportional scale; its squared term also
contributes to the signed energy reserve.
-/
@[expose] def annularEnergyScale (coefficient : Fraction.Rational) (count : Nat) : Fraction.Rational :=
  let inner := (3 / 4 : Fraction.Rational) * (2 * coefficient + 4)
  (40 * coefficient + 40) * (count * (coefficient + 1 + inner)) + 2 * count * inner ^ 2

/-- The annular charge scale is nonnegative at the fixed positive direction coefficient. -/
theorem annularEnergyScale_nonneg {coefficient : Fraction.Rational} (nonnegative : 0 ≤ coefficient)
    (count : Nat) : 0 ≤ annularEnergyScale coefficient count := by
  have countNonnegative : 0 ≤ (count : Fraction.Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.zero_le count)
  have innerNonnegative : 0 ≤ (3 / 4 : Fraction.Rational) * (2 * coefficient + 4) :=
    Arithmetic.mul_nonneg_direct (by decide)
      (add_nonneg (Arithmetic.mul_nonneg_direct (by decide) nonnegative) (by decide))
  have fortyNonnegative : (0 : Fraction.Rational) ≤ 40 :=
    (Fraction.Cast.Order.natCast_pos_direct (n := 40) (by decide)).le
  have outerNonnegative : 0 ≤ 40 * coefficient + 40 :=
    add_nonneg (Arithmetic.mul_nonneg_direct fortyNonnegative nonnegative) fortyNonnegative
  exact add_nonneg (Arithmetic.mul_nonneg_direct outerNonnegative (Arithmetic.mul_nonneg_direct countNonnegative
    (add_nonneg (add_nonneg nonnegative (by decide)) innerNonnegative)))
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) countNonnegative)
      (Arithmetic.sq_nonneg_direct _))

variable {sampling : ParameterSampling overlaps requested} {initial : sampling.DirectionPreparation}

/-- Tighten the original target to pay a signed annular reserve at the single chosen path depth.

The callback consumes the same original folded coefficient and original
cycle length. Its slope and requested reserve are already fixed before
any refined path or primitive observation is constructed.
-/
def annularEnergyTarget (original : DirectionPreparation.Target sampling initial)
    (slope reserve : Fraction.Rational) (slopeNonnegative : 0 ≤ slope) (reservePositive : 0 < reserve) :
    DirectionPreparation.Target sampling initial := by
  intro coefficient coefficientPositive
  let retained := original coefficient coefficientPositive
  let charge := slope * annularEnergyScale coefficient cycle.edges.length
  have chargeNonnegative := Arithmetic.mul_nonneg_direct slopeNonnegative
    (annularEnergyScale_nonneg coefficientPositive.le cycle.edges.length)
  let energy := reserve / (charge + 1)
  have energyPositive : 0 < energy := Field.div_pos_direct reservePositive
    (Arithmetic.add_pos_of_nonneg_of_pos_direct chargeNonnegative (by decide))
  exact ⟨min retained.val (energy ^ 2),
    Basic.lt_min retained.property.1 (Arithmetic.pow_pos_direct energyPositive 2),
    (Basic.min_le_left _ _).trans retained.property.2⟩

/-- The refined target still pays the exact callback that selected the original geometry. -/
theorem annularEnergyTarget_le (original : DirectionPreparation.Target sampling initial)
    (slope reserve : Fraction.Rational) (slopeNonnegative : 0 ≤ slope) (reservePositive : 0 < reserve)
    (coefficient : Fraction.Rational) (positive : 0 < coefficient) :
    (annularEnergyTarget original slope reserve slopeNonnegative reservePositive coefficient positive).val ≤
      (original coefficient positive).val :=
  Basic.min_le_left _ _

/-- The actual depth in the retained balanced preparation pays the signed annular reserve.

The selected quarter radius bounds the square of the original half-step.
The enlarged denominator leaves a strict reserve at that same depth.
-/
theorem annularEnergyTarget_paid (original : DirectionPreparation.Target sampling initial)
    (slope reserve : Fraction.Rational) (slopeNonnegative : 0 ≤ slope) (reservePositive : 0 < reserve)
    (balanced : DirectionPreparation.BalancedPreparation overlaps sampling initial
      (annularEnergyTarget original slope reserve slopeNonnegative reservePositive)) :
    slope * (1 / 2 : Fraction.Rational) ^ balanced.2.2.val.depth *
      annularEnergyScale balanced.1.val cycle.edges.length < reserve := by
  let coefficient := balanced.1.val
  let depth := balanced.2.2.val.depth
  let scale := annularEnergyScale coefficient cycle.edges.length
  let charge := slope * scale
  let step := (1 / 2 : Fraction.Rational) ^ depth
  let energy := reserve / (charge + 1)
  have chargeNonnegative := Arithmetic.mul_nonneg_direct slopeNonnegative
    (annularEnergyScale_nonneg balanced.1.property.1.le cycle.edges.length)
  have denominatorPositive : 0 < charge + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct chargeNonnegative (by decide)
  have energyNonnegative : 0 ≤ energy := (Field.div_pos_direct reservePositive denominatorPositive).le
  have squaredStep : step ^ 2 = quarterRadius 1 depth :=
    (Dyadic.half_pow_sq depth).trans ((Fraction.Field.one_mul _).symm.trans
      (quarterRadius_eq_mul_pow 1 depth).symm)
  have paid : quarterRadius 1 depth ≤ energy ^ 2 :=
    balanced.target_paid.le.trans (Basic.min_le_right _ _)
  have stepPaid : step ≤ energy :=
    Arithmetic.le_of_sq_le_sq_direct energyNonnegative (squaredStep.trans_le paid)
  have payment := (Field.le_div_iff_pos denominatorPositive).mp stepPaid
  have stepPositive : 0 < step := Arithmetic.pow_pos_direct (by decide) depth
  have strictDenominator : charge < charge + 1 :=
    (show charge = charge + 0 by ring1).trans_lt
      (Arithmetic.add_lt_add_left_direct (by decide : (0 : Fraction.Rational) < 1) charge)
  exact ((show slope * step * scale = step * charge by dsimp [charge]; ring1).trans_lt
    (Arithmetic.mul_lt_mul_of_pos_left_direct stepPositive strictDenominator)).trans_le payment

end ParameterPath.Polygon.Collar

end

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
