module

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors.Values
public import Purelib.Riemann.RootContinuation.CertifiedSquareRoot.Sampling.Product
public import Purelib.Riemann.Topology.SquareRootContinuationChain.Exact
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.SquareResidual
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Tactic.Ring

open Purelib.Data.Rat (AccuracyRequest)
/-! # Sampling the original signed factor values in two common root squares -/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors.Values

open Purelib
open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Rational
open Purelib.Riemann.RootContinuation.CertifiedSquareRoot
open Purelib.Riemann.RootContinuation.CertifiedSquareRoot.Sampling
open Purelib.Riemann.Topology.SquareRootContinuationChain (Owner)
open Purelib.Riemann.Topology.SquareRootContinuationChain.Owner.Exact (Seed)

variable {site : Fin 2} {parameter : Canonical} {point : Canonical}
variable {unit : Owner ((unitPolynomial site).eval point)}
variable {normal : Owner (Clearance.normalizedRadicand site parameter point)}

/-- Both paid observations and their single paired-product Reading on the same actual factor values. -/
@[expose] def Samples (values : Values site parameter point unit normal)
    (unitAccuracy normalAccuracy : AccuracyRequest) :=
  Σ cofactor : ResidualObservation values.unitRoot unitAccuracy,
    Σ ordinate : ResidualObservation values.normalRoot normalAccuracy,
      { product : Equivalence.Observation.Reading values.value //
        product = cofactor.productReading ordinate values.value values.value_eq }

namespace Samples

variable {values : Values site parameter point unit normal}
variable {unitAccuracy normalAccuracy : AccuracyRequest}

/-- Sample each retained factor certificate once and use both exact observations for the original product. -/
def build (values : Values site parameter point unit normal) (unitAccuracy normalAccuracy : AccuracyRequest) :
    Samples values unitAccuracy normalAccuracy :=
  let cofactor := Sampling.request values.unitRoot unitAccuracy
  let ordinate := Sampling.request values.normalRoot normalAccuracy
  let product := cofactor.productReading ordinate values.value values.value_eq
  ⟨cofactor, ordinate, product, rfl⟩

/-- The retained cofactor residual observation. -/
@[expose] def cofactor (samples : Samples values unitAccuracy normalAccuracy) := samples.1

/-- The retained normalized residual observation. -/
@[expose] def ordinate (samples : Samples values unitAccuracy normalAccuracy) := samples.2.1

/-- The retained product observation on both original factor states. -/
@[expose] def product (samples : Samples values unitAccuracy normalAccuracy) := samples.2.2.val

/-- The original product observation is the unchanged function of both retained factor observations. -/
theorem product_eq (samples : Samples values unitAccuracy normalAccuracy) :
    samples.product = samples.cofactor.productReading samples.ordinate values.value values.value_eq :=
  samples.2.2.property

/-- An actual cofactor candidate stays inside the original unit root square. -/
theorem cofactor_inside (samples : Samples values unitAccuracy normalAccuracy)
    (refines : unit.track.initial.box.Refines (UnitRoot.box site))
    {state : optParam values.unitRoot.value.name.process.State samples.cofactor.state} {candidate : Canonical}
    (possible : values.unitRoot.value.name.process.Possible state candidate) :
    (UnitRoot.box site).Contains candidate :=
  refines.contains (candidate_in_initial_box unit values.unitRoot_eq possible)

/-- An actual normalized candidate stays inside the exact retained source signed square. -/
theorem ordinate_inside (samples : Samples values unitAccuracy normalAccuracy)
    {center : Canonical} (seed : Seed center)
    (refines : normal.track.initial.box.Refines seed.owner.track.initial.box)
    {state : optParam values.normalRoot.value.name.process.State samples.ordinate.state} {candidate : Canonical}
    (possible : values.normalRoot.value.name.process.Possible state candidate) :
    (Box.Square.Centered.Affine.centeredSquare center seed.separation.radius seed.separation.positive.le).Contains
      candidate := by
  have original := refines.contains (candidate_in_initial_box normal values.normalRoot_eq possible)
  rw [seed.box_eq] at original
  exact original

/-- Every actual paired-product candidate pays the original two-factor norm floor. -/
theorem candidate_normSq_lower (samples : Samples values unitAccuracy normalAccuracy)
    {center : Canonical} (seed : Seed center)
    (unitRefines : unit.track.initial.box.Refines (UnitRoot.box site))
    (normalRefines : normal.track.initial.box.Refines seed.owner.track.initial.box) {candidate : Canonical}
    (possible : values.value.name.process.Possible samples.product.state candidate) :
    seed.separation.radius ^ 2 / 4 ≤ normSq candidate := by
  rw [samples.product_eq, ResidualObservation.productReading_state] at possible
  rcases samples.cofactor.product_components samples.ordinate values.value values.value_eq possible with
    ⟨cofactor, ordinate, cofactorPossible, ordinatePossible, equal⟩
  have unitLower := (UnitRoot.zeroSide site).margin_le_normSq_sub
    (samples.cofactor_inside unitRefines cofactorPossible)
  rw [UnitRoot.zeroSide_margin, Basic.sub_zero] at unitLower
  have normalLower := seed.separation.zero.margin_le_normSq_sub
    (samples.ordinate_inside seed normalRefines ordinatePossible)
  rw [seed.separation.zero_margin, Basic.sub_zero] at normalLower
  rw [equal, Norm.Basic.normSq_mul, Field.div_eq_mul_inv_direct, Field.mul_comm]
  exact mul_le_mul_direct unitLower normalLower (sq_nonneg_direct _) (Norm.Basic.normSq_nonneg _)

/-- A normalized sample obeys the original signed square's radius-dependent norm ceiling. -/
theorem ordinate_normSq_le (samples : Samples values unitAccuracy normalAccuracy)
    {center : Canonical} (seed : Seed center)
    (refines : normal.track.initial.box.Refines seed.owner.track.initial.box) {candidate : Canonical}
    (possible : values.normalRoot.value.name.process.Possible samples.ordinate.state candidate) :
    normSq candidate ≤ 20 * seed.separation.radius ^ 2 := by
  have displacement := Box.Square.Centered.centeredSquare_normSq_sub_center_le center
    seed.separation.positive.le (samples.ordinate_inside seed refines possible)
  have sum := Norm.Bounds.normSq_add_le_two (candidate - center) center
  rw [show candidate - center + center = candidate by ring1] at sum
  exact (sum.trans (mul_le_mul_of_nonneg_left_direct (add_le_add_direct displacement seed.separation.norm_le)
    (by decide +kernel))).trans_eq (by ring1)

end Samples

/-- Change of two cofactor readings using both residual tolerances and the actual physical displacement. -/
@[expose] def unitMovement (first last : Canonical) (left right : AccuracyRequest) : Rational :=
  4 * (left.tolerance + right.tolerance) + 2 * normSq (first - last)

/-- Change of two normalized readings using the original signed source radius and the exact physical displacement. -/
@[expose] def normalMovement (site : Fin 2) (parameter : Canonical) (radiusSq : Rational)
    (first last : Canonical) (left right : AccuracyRequest) : Rational :=
  (4 * (left.tolerance + right.tolerance) +
    2 * ((Cast.fromInt 801 / 64) * normSq (halfGap site parameter) * normSq (first - last))) / (4 * radiusSq)

/-- The original two factor movements and magnitude bounds pay full-cubic product motion. -/
@[expose] def productMovement (site : Fin 2) (parameter : Canonical) (radiusSq : Rational)
    (first last : Canonical) (leftUnit leftNormal rightUnit rightNormal : AccuracyRequest) : Rational :=
  2 * ((UnitRoot.box site).normSqBound * normalMovement site parameter radiusSq first last leftNormal rightNormal +
    (20 * radiusSq) * unitMovement first last leftUnit rightUnit)

namespace Samples

variable {first last : Canonical}
variable {firstUnit : Owner ((unitPolynomial site).eval first)}
variable {lastUnit : Owner ((unitPolynomial site).eval last)}
variable {firstNormal : Owner (Clearance.normalizedRadicand site parameter first)}
variable {lastNormal : Owner (Clearance.normalizedRadicand site parameter last)}
variable {firstValues : Values site parameter first firstUnit firstNormal}
variable {lastValues : Values site parameter last lastUnit lastNormal}
variable {ua va na ma : AccuracyRequest}
variable (left : Samples firstValues ua na) (right : Samples lastValues va ma)

/-- Changes of actual cofactor candidates use their same two original signed unit boxes. -/
theorem cofactor_distance_le
    (leftRefines : firstUnit.track.initial.box.Refines (UnitRoot.box site))
    (rightRefines : lastUnit.track.initial.box.Refines (UnitRoot.box site))
    {a b : Canonical}
    (leftPossible : firstValues.unitRoot.value.name.process.Possible left.cofactor.state a)
    (rightPossible : lastValues.unitRoot.value.name.process.Possible right.cofactor.state b) :
    normSq (a - b) ≤ unitMovement first last ua va := by
  have firstResidual := left.cofactor.residual_lt (by rw [left.cofactor.observation_eq]; exact leftPossible)
  have lastResidual := right.cofactor.residual_lt (by rw [right.cofactor.observation_eq]; exact rightPossible)
  exact Norm.SquareResidual.distance_le
    (UnitRoot.box_sum_lower site (left.cofactor_inside leftRefines leftPossible)
      (right.cofactor_inside rightRefines rightPossible))
    firstResidual.le lastResidual.le (Clearance.cofactor_distance site first last).le

/-- Changes of actual normalized candidates use the same exact source signed square and current-fibre geometry. -/
theorem ordinate_distance_le {center : Canonical} (seed : Seed center) (original : UnitVertex)
    (regular : parameter ≠ criticalValue site)
    (leftInside : (Clearance.box site parameter original regular).Contains first)
    (rightInside : (Clearance.box site parameter original regular).Contains last)
    (leftRefines : firstNormal.track.initial.box.Refines seed.owner.track.initial.box)
    (rightRefines : lastNormal.track.initial.box.Refines seed.owner.track.initial.box)
    {a b : Canonical}
    (leftPossible : firstValues.normalRoot.value.name.process.Possible left.ordinate.state a)
    (rightPossible : lastValues.normalRoot.value.name.process.Possible right.ordinate.state b) :
    normSq (a - b) ≤ normalMovement site parameter (seed.separation.radius ^ 2) first last na ma := by
  have firstResidual := left.ordinate.residual_lt (by rw [left.ordinate.observation_eq]; exact leftPossible)
  have lastResidual := right.ordinate.residual_lt (by rw [right.ordinate.observation_eq]; exact rightPossible)
  exact Norm.SquareResidual.distance_le_of_sum_lower
    (mul_pos_direct (by decide +kernel) (pow_pos_direct seed.separation.positive 2))
    (seed.separation.sum_normSq_lower (left.ordinate_inside seed leftRefines leftPossible)
      (right.ordinate_inside seed rightRefines rightPossible))
    firstResidual.le lastResidual.le (Clearance.normalized_distance_le site parameter original regular
      leftInside rightInside)

/-- Bound two actual candidates in the retained product observations over the same factor-clear box.

The physical points may come from different original path pieces. Their exact
coordinates pay normalized and cofactor movement, and both original residual
observations and both shared signed root squares are used.
-/
theorem candidates_distance_le {center : Canonical} (seed : Seed center) (original : UnitVertex)
    (regular : parameter ≠ criticalValue site)
    (leftInside : (Clearance.box site parameter original regular).Contains first)
    (rightInside : (Clearance.box site parameter original regular).Contains last)
    (unitLeft : firstUnit.track.initial.box.Refines (UnitRoot.box site))
    (unitRight : lastUnit.track.initial.box.Refines (UnitRoot.box site))
    (normalLeft : firstNormal.track.initial.box.Refines seed.owner.track.initial.box)
    (normalRight : lastNormal.track.initial.box.Refines seed.owner.track.initial.box)
    {a b : Canonical}
    (leftPossible : firstValues.value.name.process.Possible left.product.state a)
    (rightPossible : lastValues.value.name.process.Possible right.product.state b) :
    normSq (a - b) ≤ productMovement site parameter (seed.separation.radius ^ 2) first last ua na va ma := by
  rw [left.product_eq, ResidualObservation.productReading_state] at leftPossible
  rw [right.product_eq, ResidualObservation.productReading_state] at rightPossible
  rcases left.cofactor.product_components left.ordinate firstValues.value firstValues.value_eq leftPossible with
    ⟨u, n, uPossible, nPossible, firstEq⟩
  rcases right.cofactor.product_components right.ordinate lastValues.value lastValues.value_eq rightPossible with
    ⟨v, m, vPossible, mPossible, lastEq⟩
  have unitClose := left.cofactor_distance_le right unitLeft unitRight uPossible vPossible
  have normalClose := left.ordinate_distance_le right seed original regular leftInside rightInside
    normalLeft normalRight nPossible mPossible
  have unitUpper := Box.normSq_le_normSqBound (left.cofactor_inside unitLeft uPossible)
  have normalUpper := right.ordinate_normSq_le seed normalRight mPossible
  rw [firstEq, lastEq, Basic.mul_comm u n, Basic.mul_comm v m]
  have difference := Norm.Bounds.normSq_mul_sub_mul_le n u m v
  have normalTerm := mul_le_mul_direct normalClose unitUpper (Norm.Basic.normSq_nonneg _)
    ((Norm.Basic.normSq_nonneg _).trans normalClose)
  have unitTerm := mul_le_mul_direct normalUpper unitClose (Norm.Basic.normSq_nonneg _)
    ((Norm.Basic.normSq_nonneg _).trans normalUpper)
  exact (difference.trans (mul_le_mul_of_nonneg_left_direct (add_le_add_direct normalTerm unitTerm)
    (by decide +kernel))).trans_eq (by unfold productMovement; ring1)

end Samples

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors.Values

end
