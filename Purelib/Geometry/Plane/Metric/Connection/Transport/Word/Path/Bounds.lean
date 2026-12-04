module

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Actual piecewise connection residuals paid by the retained word request

The original quotient and secant certificates bound each genuine covariant
residual. Stored prefix normalization restores the original initial metric
units. The same finite request that paid endpoint-word refinement pays these
actual interval residuals on its saved bank and every further continuation.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat hiding Interval
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Integration.Partition (Interval)
open Purelib.Integration.Partition.Uniform
open Purelib.Approximation.Rational.Geometric

variable {scale : RationalFunction 2} {map : RationalMap}
  {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}

/-- A genuine bounded frozen generator has a squared residual paid by the actual squared interval width. -/
private theorem freezing_le {coefficient delta width maximum : Rational}
    (deltaNonnegative : 0 ≤ delta) (deltaLe : delta ≤ width) (widthLe : width ≤ 1)
    (coefficientLe : coefficient ^ 2 ≤ maximum) :
    coefficient ^ 2 * (-coefficient * delta / 2) ^ 4 ≤ maximum ^ 3 * width ^ 2 := by
  have widthNonnegative := deltaNonnegative.trans deltaLe
  have maximumNonnegative := (Arithmetic.sq_nonneg_direct coefficient).trans coefficientLe
  have deltaSquare := Arithmetic.pow_le_pow_direct deltaNonnegative deltaLe 2
  have widthSquare := (Arithmetic.pow_le_pow_direct widthNonnegative widthLe 2).trans_eq (one_pow 2)
  have fourth := Arithmetic.mul_le_mul_direct deltaSquare (deltaSquare.trans widthSquare)
    (Arithmetic.sq_nonneg_direct delta) (Arithmetic.sq_nonneg_direct width)
  have cube := Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct coefficient) coefficientLe 3
  have product := Arithmetic.mul_le_mul_direct cube fourth
    (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct delta) (Arithmetic.sq_nonneg_direct delta))
    (Arithmetic.pow_nonneg_direct maximumNonnegative 3)
  have smaller := Field.divide_le_self
    (Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct (Arithmetic.sq_nonneg_direct coefficient) 3)
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct delta) (Arithmetic.sq_nonneg_direct delta)))
    (show (1 : Rational) ≤ 16 by decide)
  calc
    _ = (coefficient ^ 2) ^ 3 * (delta ^ 2 * delta ^ 2) * ((2 : Rational)⁻¹) ^ 4 := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = ((coefficient ^ 2) ^ 3 * (delta ^ 2 * delta ^ 2)) / 16 := by
      rewrite [show ((2 : Rational)⁻¹) ^ 4 = (16 : Rational)⁻¹ by decide,
        Fraction.Field.div_eq_mul_inv_direct]
      rfl
    _ ≤ (coefficient ^ 2) ^ 3 * (delta ^ 2 * delta ^ 2) := smaller
    _ ≤ maximum ^ 3 * (width ^ 2 * 1) := product
    _ = _ := by ring1

namespace Path

variable {bank : Bank scale path source}

/-- The actual original interval residual has a uniform squared-width bound in the supplied cached metric.

Whole-unit quotient/secant certificates derive the true varying and frozen
coefficients. The original chain and stored unit prefixes restore the same
initial metric units. Bounds concern the selected original occurrence and
actual time, not an unrelated endpoint difference or assigned solution.
-/
theorem defect_le (reading : Path bank) (index : Index bank)
    (circleDifferential : (Purelib.RationalFunctions.Curve.Canonical.Circle.circle 1).Differential)
    (time width : Rational)
    (chain : Interval.Chain 0 1 (bank.entries.map Entry.interval))
    (within : ∀ entry ∈ bank.entries, entry.interval.Within 0 1)
    (widths : ∀ entry ∈ bank.entries, entry.interval.finish - entry.interval.start ≤ width)
    (widthLe : width ≤ 1)
    (timeLower : (reading.entry index).interval.start ≤ time)
    (timeUpper : time ≤ (reading.entry index).interval.finish)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) :
    data.form.quadrance (reading.defect index time connection) ≤
      2 * (scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
        (secantBound / (floor * floor) + (valueBound / floor) ^ 3) * width ^ 2 := by
  have member := List.getElem_mem index.isLt
  have parent := within (reading.entry index) member
  have timeDomain := bounds.2.2.2.1 time (parent.1.trans timeLower) (timeUpper.trans parent.2.2)
  have startDomain := bounds.2.2.2.1 (reading.entry index).interval.start
    parent.1 (parent.2.1.trans parent.2.2)
  have endpoints : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish := by
    intro entry member
    have retained := within entry member
    exact ⟨bounds.2.2.2.1 _ retained.1 (retained.2.1.trans retained.2.2),
      bounds.2.2.2.1 _ (retained.1.trans retained.2.1) retained.2.2⟩
  have stepBound := (reading.entry index).values.defect_le circleDifferential path source time
    timeDomain startDomain connection rfl expression original floor secantBound
    (bounds.2.2.2.2.1 _ _ (parent.1.trans timeLower) (timeUpper.trans parent.2.2)
      parent.1 (parent.2.1.trans parent.2.2))
  have deltaNonnegative := Arithmetic.sub_nonneg_direct timeLower
  have deltaLe := (Arithmetic.sub_le_sub_right_direct timeUpper (reading.entry index).interval.start).trans
    (widths (reading.entry index) member)
  have frozen := Step.angular_value_bound scale path source (reading.entry index).interval.start startDomain
    expression original floor valueBound (bounds.2.2.2.2.2 _ parent.1 (parent.2.1.trans parent.2.2))
  have first := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.pow_le_pow_direct deltaNonnegative deltaLe 2)
    (Field.div_nonneg_direct bounds.2.1 (Arithmetic.mul_nonneg_direct bounds.1.le bounds.1.le))
  have second := freezing_le deltaNonnegative deltaLe widthLe frozen
  have uniform := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct first second)
    (Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 2 by decide)
      (Arithmetic.sq_nonneg_direct
        (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)))))
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct (stepBound.trans uniform)
    (Canonical.normSq_nonneg (reading.physicalPrefix index.val index.isLt.le))
  rewrite [reading.defect_quadrance index time connection timeDomain]
  apply paid.trans_eq
  have normalization := reading.physicalPrefix_quadrance index 0 1 chain
    (bounds.2.2.2.1 0 (by decide) (by decide)) endpoints
  calc
    _ = 2 * ((scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩))) ^ 2 *
        (reading.physicalPrefix index.val index.isLt.le).normSq) *
          (secantBound / (floor * floor) + (valueBound / floor) ^ 3) * width ^ 2 := by ring1
    _ = _ := by rewrite [normalization]; rfl

/-- The same actual dyadic bank has its genuine interval residual paid by the original endpoint-word allowance. -/
theorem unit_defect_le (values : At scale path source Grid.unitInterval) (depth : Nat)
    (originalBank : bank = (Bank.ofUnit values).advance depth)
    (reading : Path bank) (index : Index bank)
    (circleDifferential : (Purelib.RationalFunctions.Curve.Canonical.Circle.circle 1).Differential)
    (time : Rational) (timeLower : (reading.entry index).interval.start ≤ time)
    (timeUpper : time ≤ (reading.entry index).interval.finish)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) :
    data.form.quadrance (reading.defect index time connection) ≤
      quarterRadius ((scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
        (4 * refinementScale floor secantBound valueBound)) depth := by
  have chain : Interval.Chain 0 1 (bank.entries.map Entry.interval) := by
    rewrite [originalBank]
    exact (Bank.ofUnit values).advance_chain 0 1 (Bank.ofUnit_chain values) depth
  have within : ∀ entry ∈ bank.entries, entry.interval.Within 0 1 := by
    rewrite [originalBank]
    exact (Bank.ofUnit values).advance_within 0 1 (Bank.ofUnit_within values) depth
  have widths : ∀ entry ∈ bank.entries,
      entry.interval.finish - entry.interval.start ≤ (1 / 2 : Rational) ^ depth := by
    rewrite [originalBank]
    intro entry member
    exact ((Bank.ofUnit values).advance_width (Bank.ofUnit_width values) depth entry member).le
  have bound := reading.defect_le index circleDifferential time ((1 / 2 : Rational) ^ depth)
    chain within widths (dyadic_width_bounds depth).2 timeLower timeUpper expression original
    floor secantBound valueBound bounds connection
  have scaleLe : 2 * (scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
      (secantBound / (floor * floor) + (valueBound / floor) ^ 3) ≤
        (scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
          (4 * refinementScale floor secantBound valueBound) := by
    have sumNonnegative := Arithmetic.add_le_add_direct
      (Field.div_nonneg_direct bounds.2.1 (Arithmetic.mul_nonneg_direct bounds.1.le bounds.1.le))
      (Arithmetic.pow_nonneg_direct (Field.div_nonneg_direct bounds.2.2.1 bounds.1.le) 3)
    have smaller := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Fraction.Cast.Order.natCast_le_direct (m := 2) (n := 32) (by decide))
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.sq_nonneg_direct (scale.eval (Point.environment (map.eval ⟨0, 0⟩)))) sumNonnegative)
    exact (show _ = 2 * ((scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
      (secantBound / (floor * floor) + (valueBound / floor) ^ 3)) by ring1).trans_le
        (smaller.trans_eq (by dsimp only [refinementScale]; ring1))
  have larger := Arithmetic.mul_le_mul_of_nonneg_right_direct scaleLe
    (Arithmetic.sq_nonneg_direct ((1 / 2 : Rational) ^ depth))
  exact bound.trans (larger.trans_eq (by
    rewrite [dyadic_width_square, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    ring1))

end Path

namespace Bank.Paid

/-- The original positive request pays every actual interval residual of its same returned bank.

The same original finite search/payment and retained seed equation are used
for endpoint refinement and genuine covariant residuals. Numeric connection
and metric caches are supplied at the selected actual time; no preceding
bank, prefix, endpoint or differential is reconstructed by this theorem.
-/
theorem residual {values : At scale path source Grid.unitInterval} {bank : Bank scale path source}
    {current : Nat} {target : Rational}
    (expression : RationalPolynomial) (originalExpression : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (paid : Paid bank current ((scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
      (4 * refinementScale floor secantBound valueBound)) target)
    (original : bank = (ofUnit values).advance current) (reading : Path paid.bank) (index : Path.Index paid.bank)
    (circleDifferential : (Purelib.RationalFunctions.Curve.Canonical.Circle.circle 1).Differential)
    (time : Rational) (timeLower : (reading.entry index).interval.start ≤ time)
    (timeUpper : time ≤ (reading.entry index).interval.finish)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) :
    data.form.quadrance (reading.defect index time connection) < target :=
  (Path.unit_defect_le values paid.index (paid.seed_eq original) reading index circleDifferential
    time timeLower timeUpper expression originalExpression floor secantBound valueBound bounds connection).trans_lt
      paid.payment

/-- Every actual finite continuation of the same saved requested bank retains that request's residual payment.

The supplied reading adopts the actual continued bank. Original occurrence
bounds, whole-interval coefficient witnesses and numeric metric/connection
caches remain explicit. The original finite quarter schedule is decreasing,
so no new request or preceding-stage reconstruction is needed.
-/
theorem residual_tail {values : At scale path source Grid.unitInterval} {bank : Bank scale path source}
    {current : Nat} {target : Rational}
    (expression : RationalPolynomial) (originalExpression : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (paid : Paid bank current ((scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
      (4 * refinementScale floor secantBound valueBound)) target)
    (original : bank = (ofUnit values).advance current) (later : Nat)
    (continuedBank : Bank scale path source) (continued_eq : continuedBank = paid.bank.advance later)
    (reading : Path continuedBank) (index : Path.Index continuedBank)
    (circleDifferential : (Purelib.RationalFunctions.Curve.Canonical.Circle.circle 1).Differential)
    (time : Rational) (timeLower : (reading.entry index).interval.start ≤ time)
    (timeUpper : time ≤ (reading.entry index).interval.finish)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) :
    data.form.quadrance (reading.defect index time connection) < target := by
  have continued : continuedBank = (ofUnit values).advance (paid.index + later) := by
    rewrite [continued_eq, paid.seed_eq original, advance_add]
    rfl
  have bound := Path.unit_defect_le values (paid.index + later) continued reading index circleDifferential
    time timeLower timeUpper expression originalExpression floor secantBound valueBound bounds connection
  have nonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.sq_nonneg_direct (scale.eval (Point.environment (map.eval ⟨0, 0⟩))))
    (Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 4 by decide)
      (refinementScale_nonnegative bounds.1 bounds.2.1 bounds.2.2.1))
  exact (bound.trans (quarterRadius_antitone nonnegative (Nat.le_add_right paid.index later))).trans_lt
    paid.payment

end Bank.Paid

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word
